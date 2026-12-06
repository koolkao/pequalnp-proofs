import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_522

open PEqualNP.CircuitLowerBounds

private theorem lookup {xs ys : List Bool} (h : List.Forall₂ (· ≤ ·) xs ys) (i : ℕ) :
    xs.getD i false ≤ ys.getD i false := by
  induction h generalizing i with
  | nil => exact le_rfl
  | cons hab _ ih => cases i with
    | zero => exact hab
    | succ i => exact ih i

private theorem inputs {n : ℕ} {x y : Fin n → Bool} (h : ∀ i, x i ≤ y i) :
    List.Forall₂ (· ≤ ·) (List.ofFn x) (List.ofFn y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ]
    exact .cons (h 0) (ih (fun i => h i.succ))

private def step (w : List Bool) (g : Gate) :=
  w ++ [g.op.eval (g.inputs.map (fun i => w.getD i false))]

private theorem gatesMono (gs : List Gate)
    (hm : ∀ g ∈ gs, g.op = .and ∨ g.op = .or) {x y : List Bool}
    (h : List.Forall₂ (· ≤ ·) x y) :
    List.Forall₂ (· ≤ ·) (gs.foldl step x) (gs.foldl step y) := by
  induction gs generalizing x y with
  | nil => exact h
  | cons g gs ih =>
    apply ih (fun k hk => hm k (List.mem_cons_of_mem _ hk))
    apply List.rel_append h
    apply List.Forall₂.cons _ .nil
    apply Bool.le_iff_imp.mpr
    rcases hm g (by simp) with ha | ho
    · simp [ha, GateOp.eval, List.all_eq_true]
      intro hall i hi
      exact Bool.le_iff_imp.mp (lookup h i) (hall i hi)
    · simp [ho, GateOp.eval, List.any_eq_true]
      intro i hi hv
      exact ⟨i, hi, Bool.le_iff_imp.mp (lookup h i) hv⟩

private def wf (gs : List Gate) := ∀ g ∈ gs,
  (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2
private abbrev Inp (n : ℕ) := Fin n → Bool
private def tape (gs : List Gate) (x : List Bool) := gs.foldl step x

private theorem tape_len (gs : List Gate) (x : List Bool) : (tape gs x).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp [tape]
  | cons g gs ih => simpa [tape,step,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (step x g)

private theorem tape_old (gs : List Gate) (x : List Bool) (i : ℕ) (h : i < x.length) :
    (tape gs x).getD i false = x.getD i false := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    change (tape gs (step x g)).getD i false = _
    rw [ih (step x g) (by simp [step]; omega),step,List.getD_append _ _ _ _ h]

private def avail {n} (gs : List Gate) (f : Inp n → Bool) :=
  f = (fun _ => false) ∨ ∃ i < n + gs.length, ∀ x, (tape gs (List.ofFn x)).getD i false = f x

private theorem avail_more {n} {gs : List Gate} {f : Inp n → Bool} (h : avail gs f) (ls : List Gate) :
    avail (gs ++ ls) f := by
  rcases h with h | ⟨i,hi,he⟩
  · exact Or.inl h
  · refine Or.inr ⟨i,by simp; omega,fun x => ?_⟩
    simp only [tape,List.foldl_append]
    change (tape ls (tape gs (List.ofFn x))).getD i false = _
    rw [tape_old _ _ _ (by simpa [tape_len] using hi),he]

private theorem readAvail {n} {gs : List Gate} {f : Inp n → Bool} (h : avail gs f) :
    ∃ i, ∀ x, (tape gs (List.ofFn x)).getD i false = f x := by
  rcases h with rfl | ⟨i,_,hi⟩
  · exact ⟨n+gs.length,fun x => List.getD_eq_default _ _ (by simp [tape_len])⟩
  · exact ⟨i,hi⟩

private def build {n} (gs : List Gate) (cost : ℕ) (f : Inp n → Bool) :=
  ∃ ls : List Gate, wf ls ∧ ls.length ≤ cost ∧ avail (gs ++ ls) f

private theorem buildOne {n} (gs : List Gate) (op : GateOp) (hop : op = .and ∨ op = .or)
    (args : List (Inp n → Bool)) (hlen : args.length ≤ 2) (ha : ∀ a ∈ args, avail gs a) :
    build gs 1 (fun x => op.eval (args.map (fun a => a x))) := by
  classical
  let wire (a : Inp n → Bool) := if h : avail gs a then (readAvail h).choose else 0
  let g : Gate := ⟨op,args.map wire⟩
  refine ⟨[g],?_,by simp,Or.inr ⟨n+gs.length,by simp,fun x => ?_⟩⟩
  · intro g' hg
    obtain rfl := List.mem_singleton.mp hg
    exact ⟨hop,by simpa [g] using hlen⟩
  · simp only [tape,List.foldl_append,List.foldl_cons,List.foldl_nil,step]
    have hl := tape_len gs (List.ofFn x)
    simp only [List.length_ofFn] at hl
    change ((tape gs (List.ofFn x)) ++ [_]).getD _ false = _
    rw [← hl,List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self]
    change op.eval ((args.map wire).map _) = _
    apply congrArg op.eval
    rw [List.map_map]
    apply List.map_congr_left
    intro a ham
    change (tape gs (List.ofFn x)).getD (wire a) false = _
    simp only [wire,dite_eq_left (ha a ham)]
    exact (readAvail (ha a ham)).choose_spec x

private theorem buildCongr {n gs cost} {f g : Inp n → Bool} (h : build gs cost f)
    (e : ∀ x, f x = g x) : build gs cost g := funext e ▸ h

private theorem buildFalse {n} (gs : List Gate) : build gs 0 (fun _ : Inp n => false) :=
  ⟨[],by simp [wf],by simp,Or.inl rfl⟩

private theorem buildTrue {n} (gs : List Gate) : build gs 1 (fun _ : Inp n => true) :=
  buildOne gs .and (.inl rfl) [] (by simp) (by simp)

private theorem joinBuild {n gs a b} {f g : Inp n → Bool} (h : build gs a f)
    (next : ∀ ls, avail (gs ++ ls) f → build (gs ++ ls) b g) : build gs (a+b) g := by
  obtain ⟨ls,hw,hl,ha⟩ := h
  obtain ⟨ls',hw',hl',ha'⟩ := next ls ha
  exact ⟨ls++ls',fun i hi => (List.mem_append.mp hi).elim (hw i) (hw' i),
    by simpa using Nat.add_le_add hl hl',by simpa [List.append_assoc] using ha'⟩

private theorem foldOr {n} {I : Type} (T : Finset I) (gs : List Gate) (f : I → Inp n → Bool)
    (ha : ∀ i ∈ T, avail gs (f i)) :
    build gs T.card (fun x => decide (∃ i ∈ T, f i x = true)) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using buildFalse (n := n) gs
  | insert i T hi ih =>
    rw [Finset.card_insert_of_notMem hi]
    apply joinBuild (ih (fun j hj => ha j (Finset.mem_insert_of_mem hj)))
    intro ls hs
    let prev := fun x => decide (∃ j ∈ T, f j x = true)
    refine buildCongr (buildOne (gs ++ ls) .or (.inr rfl) [f i,prev] (by simp) ?_) ?_
    · intro a ha'
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at ha'
      rcases ha' with rfl | rfl
      · exact avail_more (ha _ (Finset.mem_insert_self ..)) ls
      · exact hs
    · intro x
      apply Bool.eq_iff_iff.mpr
      simp [GateOp.eval,prev]

private theorem buildLe {n gs a b} {f : Inp n → Bool} (h : build gs a f) (hab : a ≤ b) : build gs b f := by
  obtain ⟨ls,hw,hl,ha⟩ := h
  exact ⟨ls,hw,hl.trans hab,ha⟩

private theorem foldAnd {n} {I : Type} (T : Finset I) (gs : List Gate) (f : I → Inp n → Bool)
    (a : ℕ) (ha : ∀ i ∈ T, ∀ ls, build (gs ++ ls) a (f i)) :
    build gs ((a+1)*T.card+1) (fun x => decide (∀ i ∈ T, f i x = true)) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using buildTrue (n := n) gs
  | insert i T hi ih =>
    rw [Finset.card_insert_of_notMem hi,Nat.mul_succ]
    rw [show (a+1)*T.card+(a+1)+1 = ((a+1)*T.card+1)+(a+1) by omega]
    apply joinBuild (ih (fun j hj => ha j (Finset.mem_insert_of_mem hj)))
    intro ls hs
    apply joinBuild (ha i (Finset.mem_insert_self ..) ls)
    intro ls' hf
    let prev := fun x => decide (∀ j ∈ T, f j x = true)
    refine buildCongr (buildOne _ .and (.inl rfl) [f i,prev] (by simp) ?_) ?_
    · intro h hh
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hh
      rcases hh with rfl | rfl
      · exact hf
      · exact avail_more hs ls'
    · intro x
      apply Bool.eq_iff_iff.mpr
      simp [GateOp.eval,prev]

private theorem binaryVal (c : ZMod 2) : c = 0 ∨ c = 1 := by
  revert c
  decide

private def form {d : ℕ} (w : Fin d → ZMod 2) :=
  dotProductBilin (ZMod 2) (ZMod 2) w

private theorem coords {d : ℕ} (p : Module.Dual (ZMod 2) (Fin d → ZMod 2))
    (u : Fin d → ZMod 2) :
    ∑ i, p (Pi.basisFun (ZMod 2) (Fin d) i) * u i = p u := by
  have h := congrArg p ((Pi.basisFun (ZMod 2) (Fin d)).sum_repr u)
  simpa [map_sum, Pi.basisFun_repr, mul_comm] using h

private theorem spanIff {a d} (v : Fin a → Fin d → ZMod 2) (t : Fin d → ZMod 2) (z : Fin a → Bool) :
    t ∈ Submodule.span (ZMod 2) (Set.image v {j : Fin a | z j = true}) ↔
      ∀ w : Fin d → ZMod 2, ∑ i : Fin d, w i * t i = 1 →
        ∃ j : Fin a, z j = true ∧ ∑ i : Fin d, w i * v j i = 1 := by
  classical
  constructor
  · intro ht w hw
    by_contra hn
    have hk : Submodule.span (ZMod 2) (Set.image v {j | z j = true}) ≤
        (form w).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j, hj, rfl⟩
      apply LinearMap.mem_ker.mpr
      exact (binaryVal _).resolve_right (fun hv => hn ⟨j, hj, hv⟩)
    have hz := LinearMap.mem_ker.mp (hk ht)
    change ∑ i, w i * t i = 0 at hz
    exact zero_ne_one (hz.symm.trans hw)
  · intro hall
    by_contra hn
    obtain ⟨p, hp, hk⟩ := Submodule.exists_le_ker_of_notMem hn
    obtain ⟨j, hj, he⟩ := hall (fun i => p (Pi.basisFun (ZMod 2) (Fin d) i))
      ((coords p t).trans ((binaryVal _).resolve_left hp))
    have hz : p (v j) = 0 := LinearMap.mem_ker.mp (hk
      (Submodule.subset_span ⟨j, hj, rfl⟩))
    rw [coords, hz] at he
    exact zero_ne_one he

open Classical in
private theorem spanBuild {n r d} (gs : List Gate) (v : Fin r → Fin d → ZMod 2) (t : Fin d → ZMod 2)
    (z : Fin r → Inp n → Bool) (hz : ∀ i, avail gs (z i)) :
    build gs (2*r*2^d+1) (fun x => decide (t ∈ Submodule.span (ZMod 2) (v '' {j | z j x = true}))) := by
  classical
  by_cases hr : r = 0
  · subst r
    by_cases ht : t = 0
    · simpa [ht] using buildTrue (n := n) gs
    · have he (x : Inp n) : {j : Fin 0 | z j x = true} = ∅ := Set.eq_empty_of_isEmpty _
      simpa [he,ht] using buildLe (buildFalse (n := n) gs) (by decide : 0 ≤ 1)
  let W := Finset.univ.filter (fun w : Fin d → ZMod 2 => ∑ i, w i * t i = 1)
  let S (w : Fin d → ZMod 2) := Finset.univ.filter (fun j => ∑ i, w i * v j i = 1)
  let f (w : Fin d → ZMod 2) (x : Inp n) := decide (∃ j ∈ S w, z j x = true)
  have hf w (_ : w ∈ W) (ls) : build (gs ++ ls) r (f w) :=
    buildLe (buildCongr (foldOr (S w) _ z (fun j _ => avail_more (hz j) ls)) (fun x => by simp [f]))
      (by simpa using Finset.card_le_univ (S w))
  refine buildCongr (buildLe (foldAnd W gs f r hf) ?_) ?_
  · have hw : W.card ≤ 2^d := by simpa [Fintype.card_fun,ZMod.card] using Finset.card_le_univ W
    exact Nat.add_le_add_right (Nat.mul_le_mul (by omega : r+1 ≤ 2*r) hw) 1
  · intro x
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,spanIff]
    simp [W,S,f,and_comm]

private theorem existsBits {n g r d} (M : Circuit) (hm : MetaComplexity.Monotone2 M)
    (lab : Fin g → Fin r → ℕ) (v : Fin g → Fin r → Fin d → ZMod 2) (t : Fin g → Fin d → ZMod 2)
    (x : Inp n) : ∃ b : Fin g → Bool, ∀ i, b i = true ↔ t i ∈ Submodule.span (ZMod 2)
      (v i '' {j | (M.wires (List.ofFn x ++ List.ofFn b)).getD (lab i j) false = true}) := by
  classical
  let F : (Fin g → Bool) →o (Fin g → Bool) :=
    { toFun := fun b i => decide (t i ∈ Submodule.span (ZMod 2)
          (v i '' {j | (M.wires (List.ofFn x ++ List.ofFn b)).getD (lab i j) false = true}))
      monotone' := by
        intro a b hab i
        apply Bool.le_iff_imp.mpr
        simp only [decide_eq_true_eq]
        apply Set.mem_of_subset_of_mem
        apply SetLike.coe_subset_coe.mpr
        apply Submodule.span_mono
        apply Set.image_mono
        intro j
        apply Bool.le_iff_imp.mp
        apply lookup (gatesMono M.gates (fun G hG => by simpa using (hm G hG).1)
          (List.rel_append (inputs (x := x) (fun _ => le_rfl)) (inputs hab))) }
  refine ⟨F.lfp,fun i => ?_⟩
  conv_lhs => rw [← F.map_lfp]
  exact decide_eq_true_iff

private theorem sat {n : ℕ} {I : Type} [Fintype I] (F : I → Inp n → Bool) (cost : I → ℕ) :
    ∃ gs : List Gate, wf gs ∧ gs.length ≤ ∑ i, cost i ∧
      ∀ i, build gs (cost i) (F i) →
        avail gs (F i) := by
  classical
  let pool := Finset.univ.filter (fun S : Finset I => ∃ gs, wf gs ∧ gs.length ≤ ∑ i ∈ S, cost i ∧
    ∀ i ∈ S, avail gs (F i))
  have h0 : ∅ ∈ pool := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,[], by simp [wf], by simp,by simp⟩
  obtain ⟨S,hS,hmax⟩ := Finset.exists_max_image pool Finset.card ⟨∅,h0⟩
  obtain ⟨gs,hw,hl,ha⟩ := (Finset.mem_filter.mp hS).2
  refine ⟨gs,hw,hl.trans (Finset.sum_le_sum_of_subset (Finset.subset_univ S)),fun i h => ?_⟩
  by_cases hi : i ∈ S
  · exact ha i hi
  obtain ⟨ls,hw',hl',ha'⟩ := h
  have hn : insert i S ∈ pool := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,gs++ls,fun j hj =>
      (List.mem_append.mp hj).elim (hw j) (hw' j),?_,?_⟩
    · rw [List.length_append,Finset.sum_insert hi]
      omega
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ha'
      · exact avail_more (ha _ hj) ls
  have H := hmax _ hn
  rw [Finset.card_insert_of_notMem hi] at H
  omega

private theorem translate {n g r d} (M : Circuit) (hm : MetaComplexity.Monotone2 M)
    (lab : Fin g → Fin r → ℕ) (pos : Fin g → ℕ) (v : Fin g → Fin r → Fin d → ZMod 2)
    (t : Fin g → Fin d → ZMod 2) (hl : ∀ i j, lab i j < pos i)
    (hd : ∀ i j i', lab i j = n + i'.val → i' < i)
    (hg : ∀ i, ∀ G ∈ M.gates.take (pos i - (n+g)), ∀ i' : Fin g, n+i'.val ∈ G.inputs → i' < i) :
    ∃ D : Circuit, MetaComplexity.Monotone2 D ∧ D.size ≤ M.size + g*(2*r*2^d+1) ∧
      ∀ x : Inp n, ∃ b : Fin g → Bool, (∀ i, b i = true ↔ t i ∈ Submodule.span (ZMod 2)
        (v i '' {j | (M.wires (List.ofFn x ++ List.ofFn b)).getD (lab i j) false = true})) ∧
        D.eval (List.ofFn x) = M.eval (List.ofFn x ++ List.ofFn b) := by
  classical
  choose b hb using fun x : Inp n => existsBits M hm lab v t x
  let inp (x : Inp n) := List.ofFn x ++ List.ofFn (b x)
  let bits (i : Fin g) (x : Inp n) := b x i
  let read (a : ℕ) (x : Inp n) := (M.wires (inp x)).getD a false
  let F : Fin M.gates.length ⊕ Fin g → Inp n → Bool :=
    Sum.elim (fun j => read (n+g+j.val)) bits
  let cost : Fin M.gates.length ⊕ Fin g → ℕ := Sum.elim (fun _ => 1) (fun _ => 2*r*2^d+1)
  obtain ⟨gs,hw,hsize,close⟩ := sat F cost
  have hlen x : (inp x).length = n+g := by simp [inp]
  have base (a) (ha : a < n) : avail gs (read a) := by
    refine Or.inr ⟨a,by omega,fun x => ?_⟩
    change _ = (tape M.gates (inp x)).getD _ _
    rw [tape_old _ _ _ (by simp; omega),tape_old _ _ _ (by rw [hlen]; omega)]
    exact (List.getD_append _ _ _ _ (by simpa using ha)).symm
  have bit (i : Fin g) : read (n+i.val) = bits i := by
    funext x
    change (tape M.gates (inp x)).getD _ _ = _
    rw [tape_old _ _ _ (by rw [hlen]; omega)]
    dsimp only [inp]
    rw [List.getD_append_right _ _ _ _ (by simp)]
    simp [bits,List.getD_eq_getElem?_getD]
  have invalid (a) (ha : n+g+M.gates.length ≤ a) : avail gs (read a) := by
    apply Or.inl
    funext x
    apply List.getD_eq_default
    change (tape M.gates (inp x)).length ≤ a
    rwa [tape_len,hlen]
  let part (j : ℕ) (x : Inp n) := tape (M.gates.take j) (inp x)
  have partLen j x (hj : j ≤ M.gates.length) : (part j x).length = n+g+j := by
    simp [part,tape_len,hlen,Nat.min_eq_left hj]
  have old j x a (ha : a < (part j x).length) : (part j x).getD a false = read a x := by
    have hh := tape_old (M.gates.drop j) _ a ha
    rw [← hh]
    change _ = (tape M.gates (inp x)).getD a false
    simp only [part,tape,← List.foldl_append,List.take_append_drop]
  have gate (j : Fin M.gates.length)
      (dep : ∀ i : Fin g, n+i.val ∈ M.gates[j.val].inputs → avail gs (bits i))
      (earlier : ∀ a : Fin M.gates.length, a < j → avail gs (read (n+g+a.val))) :
      avail gs (read (n+g+j.val)) := by
    apply close (.inl j)
    let G := M.gates[j.val]
    let arg (a : ℕ) (x : Inp n) := (part j.val x).getD a false
    have ha (a) (h : a ∈ G.inputs) : avail gs (arg a) := by
      by_cases hj : a < n+g+j.val
      · have he : arg a = read a := funext fun x => old j x a (by rwa [partLen _ _ j.isLt.le])
        rw [he]
        by_cases hx : a < n
        · exact base a hx
        by_cases hx' : a < n+g
        · let i : Fin g := ⟨a-n,by omega⟩
          have hh : a = n+i.val := by dsimp [i]; omega
          rw [hh,bit]
          exact dep i (hh ▸ h)
        · let i : Fin M.gates.length := ⟨a-(n+g),by omega⟩
          have hh : a = n+g+i.val := by dsimp [i]; omega
          rw [hh]
          exact earlier i (by change a-(n+g) < j.val; omega)
      · apply Or.inl
        funext x
        apply List.getD_eq_default
        rw [partLen _ _ j.isLt.le]
        omega
    have hwG := hm G (List.getElem_mem _)
    refine buildCongr (buildOne gs G.op (by simpa using hwG.1) (G.inputs.map arg)
      (by simpa using hwG.2) (fun a ha' => ?_)) ?_
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha'
      exact ha i hi
    · intro x
      change _ = read (n+g+j.val) x
      rw [← old (j.val+1) _ _ (by rw [partLen _ _ j.isLt]; omega)]
      simp only [part,List.take_succ_eq_append_getElem j.isLt,tape,List.foldl_append,List.foldl_cons,List.foldl_nil,step]
      change _ = (part j.val x ++ [_]).getD _ false
      rw [List.getD_append_right _ _ _ _ (by rw [partLen _ _ j.isLt.le]),partLen _ _ j.isLt.le,Nat.sub_self]
      simp only [List.getD_cons_zero,List.map_map,Function.comp_def,G,arg,part,tape]
  have segment (lim : ℕ) (dep : ∀ G ∈ M.gates.take lim, ∀ i : Fin g,
      n+i.val ∈ G.inputs → avail gs (bits i)) (j : Fin M.gates.length) (hle : j.val < lim) :
      avail gs (read (n+g+j.val)) := by
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      apply gate j (dep _ (List.mem_iff_getElem.mpr ⟨j.val,by simp [hle,j.isLt],List.getElem_take⟩))
      intro a ha
      exact ih a ha (lt_trans ha hle)
  have decode (a : ℕ) (dep : ∀ i : Fin g, a = n+i.val → avail gs (bits i))
      (node : ∀ j : Fin M.gates.length, a = n+g+j.val → avail gs (read (n+g+j.val))) :
      avail gs (read a) := by
    by_cases h : a < n
    · exact base a h
    by_cases h' : a < n+g
    · let i : Fin g := ⟨a-n,by omega⟩
      have he : a = n+i.val := by dsimp [i]; omega
      rw [he,bit]
      exact dep _ he
    by_cases h'' : a < n+g+M.gates.length
    · let j : Fin M.gates.length := ⟨a-(n+g),by omega⟩
      have he : a = n+g+j.val := by dsimp [j]; omega
      rw [he]
      exact node _ he
    exact invalid a (by omega)
  have allBits (i : Fin g) : avail gs (bits i) := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      apply close (.inr i)
      refine buildCongr (spanBuild gs (v i) (t i) (fun j => read (lab i j)) (fun j => ?_)) ?_
      · apply decode
        · exact fun i' h => ih i' (hd i j i' h)
        · intro a he
          apply segment (pos i - (n+g)) (fun G hG i' hi' => ih _ (hg i G hG i' hi'))
          have := hl i j
          omega
      · intro x
        exact Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans (hb x i).symm)
  have out := decode M.output (fun i _ => allBits i) (fun j _ =>
    segment M.gates.length (fun _ _ i _ => allBits i) j j.isLt)
  obtain ⟨o,ho⟩ := readAvail out
  refine ⟨⟨gs,o⟩,fun G hG => by simpa using hw G hG,?_,fun x => ⟨b x,hb x,ho x⟩⟩
  simpa [cost,Fintype.sum_sum_type,Circuit.size] using hsize


private def flower {α : Type} [DecidableEq α] (F : Finset (Finset α)) (p : ℕ) :=
  ∃ P ⊆ F, P.card = p ∧ ∃ C : Finset α, (∀ a ∈ P, C ⊆ a) ∧
    ∀ a ∈ P, ∀ b ∈ P, a ≠ b → a ∩ b = C

private theorem large_flower {α : Type} [DecidableEq α] (l p : ℕ) (hp : 2 ≤ p)
    (F : Finset (Finset α)) (hu : ∀ a ∈ F, a.card ≤ l)
    (ha : ∀ a ∈ F, ∀ b ∈ F, a ⊆ b → a = b)
    (h : l.factorial * (p-1)^l < F.card) : flower F p := by
  classical
  induction l generalizing F with
  | zero =>
    have hh : F ⊆ {∅} := by
      intro a hA
      simpa using Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hu _ hA))
    have := Finset.card_le_card hh
    simp at this h
    omega
  | succ l ih =>
    let pool := F.powerset.filter fun (B : Finset (Finset α)) => (↑B : Set (Finset α)).PairwiseDisjoint id
    obtain ⟨B, hB, hmax⟩ := Finset.exists_max_image pool Finset.card
      (show pool.Nonempty from ⟨∅, by simp [pool]⟩)
    obtain ⟨hBF', hd⟩ := Finset.mem_filter.mp hB
    have hBF := Finset.mem_powerset.mp hBF'
    by_cases hb : p ≤ B.card
    · obtain ⟨P, hP, hPc⟩ := Finset.exists_subset_card_eq hb
      refine ⟨P, hP.trans hBF, hPc, ∅, fun _ _ => Finset.empty_subset _, ?_⟩
      intro a hA b hB hab
      exact Finset.disjoint_iff_inter_eq_empty.mp (hd (hP hA) (hP hB) hab)
    let V := B.biUnion id
    have hv : V.card ≤ (l+1)*(p-1) := calc
      V.card ≤ ∑ a ∈ B, a.card := Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ B, (l+1) := Finset.sum_le_sum (fun a hA => hu a (hBF hA))
      _ ≤ _ := by simp [Nat.mul_comm (l+1)]; omega
    have hit (a : Finset α) (hA : a ∈ F) : ∃ x ∈ V, x ∈ a := by
      by_contra! he
      have hne : a.Nonempty := by
        by_contra! hh
        have hzero : a = ∅ := by simpa using hh
        have hs : F ⊆ {a} := fun b hbf => by
          simpa using (ha a hA b hbf (by simp [hzero])).symm
        have hc := Finset.card_le_card hs
        simp only [Finset.card_singleton] at hc
        have hp' : 0 < p - 1 := by omega
        have hpw := Nat.pow_pos hp' (n := l+1)
        have hf := Nat.factorial_pos (l+1)
        nlinarith
      have dis (b : Finset α) (hbB : b ∈ B) : Disjoint a b := by
        apply Finset.disjoint_left.mpr
        intro x hxa hxb
        exact he x (Finset.mem_biUnion.mpr ⟨b,hbB,hxb⟩) hxa
      have hn : a ∉ B := by
        intro hm
        obtain ⟨x,hx⟩ := hne
        exact Finset.disjoint_left.mp (dis a hm) hx hx
      have hin : insert a B ∈ pool := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_powerset.mpr (Finset.insert_subset hA hBF), ?_⟩
        intro b hbb c hcc hbc
        rcases Finset.mem_insert.mp hbb with rfl | hmem
        · rcases Finset.mem_insert.mp hcc with rfl | hcc
          · exact (hbc rfl).elim
          · exact dis c hcc
        · rcases Finset.mem_insert.mp hcc with rfl | hcc
          · exact (dis b hmem).symm
          · exact hd hmem hcc hbc
      have := hmax _ hin
      rw [Finset.card_insert_of_notMem hn] at this
      omega
    let group := fun x : α => F.filter fun a => x ∈ a
    have cover : F ⊆ V.biUnion group := by
      intro a hA
      obtain ⟨x,hx, hxa⟩ := hit a hA
      exact Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_filter.mpr ⟨hA,hxa⟩⟩
    obtain ⟨x, _, hx⟩ : ∃ x ∈ V, l.factorial * (p-1)^l < (group x).card := by
      by_contra! hh
      have hc := calc
        F.card ≤ (V.biUnion group).card := Finset.card_le_card cover
        _ ≤ ∑ x ∈ V, (group x).card := Finset.card_biUnion_le
        _ ≤ ∑ _x ∈ V, l.factorial * (p-1)^l := Finset.sum_le_sum hh
        _ ≤ ((l+1)*(p-1)) * (l.factorial * (p-1)^l) := by simpa using Nat.mul_le_mul_right (l.factorial * (p-1)^l) hv
      rw [Nat.factorial_succ, pow_succ] at h
      nlinarith only [h, hc]
    let G := (group x).image (fun a => a.erase x)
    have hinj : Set.InjOn (fun a : Finset α => a.erase x) ↑(group x) := by
      intro a hA b hB he
      simpa [Finset.insert_erase (Finset.mem_filter.mp hA).2,
        Finset.insert_erase (Finset.mem_filter.mp hB).2] using congrArg (insert x) he
    have liftG {a : Finset α} (hm : a ∈ G) : insert x a ∈ F ∧ x ∉ a := by
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨hbf,hxb⟩ := Finset.mem_filter.mp hb
      simp [Finset.insert_erase hxb,hbf]
    have huc (a : Finset α) (hm : a ∈ G) : a.card ≤ l := by
      obtain ⟨h1,h2⟩ := liftG hm
      have := hu _ h1
      rw [Finset.card_insert_of_notMem h2] at this
      omega
    have hac (a : Finset α) (hA : a ∈ G) (b : Finset α) (hb : b ∈ G) (hs : a ⊆ b) : a = b := by
      have he := ha _ (liftG hA).1 _ (liftG hb).1 (Finset.insert_subset_insert _ hs)
      simpa [(liftG hA).2,(liftG hb).2] using congrArg (fun s : Finset α => s.erase x) he
    obtain ⟨P,hP,hPc,C,hC,hI⟩ := ih G huc hac (by rwa [Finset.card_image_of_injOn hinj])
    refine ⟨P.image (insert x), ?_, ?_, insert x C, ?_, ?_⟩
    · intro a hm
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hm
      exact (liftG (hP hb)).1
    · rw [Finset.card_image_of_injOn, hPc]
      intro a hA b hb he
      simpa [(liftG (hP hA)).2,(liftG (hP hb)).2] using congrArg (fun s : Finset α => s.erase x) he
    · intro a hm
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hm
      exact Finset.insert_subset_insert _ (hC b hb)
    · intro a hA b hb hab
      obtain ⟨a',ha',rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨b',hb',rfl⟩ := Finset.mem_image.mp hb
      rw [← hI a' ha' b' hb' (fun he => hab (he ▸ rfl))]
      ext z
      simp
      tauto


private def wt {X : Type} (w : X → ℝ) (A : Finset X) := ∑ x ∈ A, w x

private theorem wt_mono {X : Type} {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) {A B : Finset X}
    (h : A ⊆ B) : wt w A ≤ wt w B :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun x _ _ => hw x)

private theorem wt_union {X : Type} [DecidableEq X] {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) (A B : Finset X) :
    wt w (A ∪ B) ≤ wt w A + wt w B := by
  have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := w)
  have hn : 0 ≤ ∑ x ∈ A ∩ B, w x := Finset.sum_nonneg (fun x _ => hw x)
  unfold wt
  linarith

private def up {α : Type} [DecidableEq α] (F : Finset (Finset α)) (K : Finset α) :=
  ∃ a ∈ F, a ⊆ K

private theorem shrink {α X : Type} [DecidableEq α] [DecidableEq X]
    (l p : ℕ) (hp : 2 ≤ p) (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (H : Finset α → Finset X) (hH : ∀ a b : Finset α, a ⊆ b → H b ⊆ H a)
    (r : ℝ) (hr : 0 ≤ r)
    (hf : ∀ P : Finset (Finset α), P.card = p → (∀ a ∈ P, a.card ≤ l) →
      ∀ C, (∀ a ∈ P, C ⊆ a) → (∀ a ∈ P, ∀ b ∈ P, a ≠ b → a ∩ b = C) →
        wt w (H C \ P.biUnion H) ≤ r)
    (F : Finset (Finset α)) (hu : ∀ a ∈ F, a.card ≤ l) :
    ∃ G : Finset (Finset α), G.card ≤ l.factorial * (p-1)^l ∧
      (∀ a ∈ G, a.card ≤ l) ∧ (∀ K, up F K → up G K) ∧
      wt w (G.biUnion H \ F.biUnion H) ≤ F.card * r := by
  classical
  by_cases hs : F.card ≤ l.factorial * (p-1)^l
  · refine ⟨F, hs, hu, fun _ h => h, ?_⟩
    simp [wt, mul_nonneg, hr]
  have step (G : Finset (Finset α)) (hcard : G.card < F.card)
      (hgu : ∀ a ∈ G, a.card ≤ l) (hup : ∀ K, up F K → up G K)
      (herr : wt w (G.biUnion H \ F.biUnion H) ≤ r) :
      ∃ A : Finset (Finset α), A.card ≤ l.factorial * (p-1)^l ∧
        (∀ a ∈ A, a.card ≤ l) ∧ (∀ K, up F K → up A K) ∧
        wt w (A.biUnion H \ F.biUnion H) ≤ F.card * r := by
    obtain ⟨A, hc, hA, hpA, heA⟩ := shrink l p hp w hw H hH r hr hf G hgu
    refine ⟨A, hc, hA, fun K h => hpA K (hup K h), ?_⟩
    apply le_trans (wt_mono hw (B := (A.biUnion H \ G.biUnion H) ∪ (G.biUnion H \ F.biUnion H)) ?_)
    · exact (wt_union hw _ _).trans ((add_le_add heA herr).trans (by
        have ht : (G.card : ℝ) + 1 ≤ F.card := by exact_mod_cast hcard
        nlinarith [mul_le_mul_of_nonneg_right ht hr]))
    · intro x hx
      simp only [Finset.mem_sdiff, Finset.mem_union] at hx ⊢
      tauto
  by_cases ha : ∀ a ∈ F, ∀ b ∈ F, a ⊆ b → a = b
  · obtain ⟨P,hP,hpc,C,hC,hI⟩ := large_flower l p hp F hu ha (by omega)
    have hpne : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a,haP⟩ := hpne
    apply step (insert C (F \ P))
    · have hc := Finset.card_insert_le C (F \ P)
      rw [Finset.card_sdiff_of_subset hP] at hc
      have := Finset.card_le_card hP
      omega
    · intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact (Finset.card_le_card (hC a haP)).trans (hu a (hP haP))
      · exact hu _ (Finset.mem_sdiff.mp hb).1
    · rintro K ⟨b,hb,hbk⟩
      by_cases hbp : b ∈ P
      · exact ⟨C,Finset.mem_insert_self ..,(hC b hbp).trans hbk⟩
      · exact ⟨b,Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hb,hbp⟩),hbk⟩
    · apply le_trans (wt_mono hw (B := H C \ P.biUnion H) ?_)
      · exact hf P hpc (fun b hb => hu _ (hP hb)) C hC hI
      · intro x hx
        obtain ⟨hm,hn⟩ := Finset.mem_sdiff.mp hx
        obtain ⟨b,hb,hxb⟩ := Finset.mem_biUnion.mp hm
        refine Finset.mem_sdiff.mpr ⟨?_, fun h => ?_⟩
        · rcases Finset.mem_insert.mp hb with rfl | hb
          · exact hxb
          · exact (hn (Finset.mem_biUnion.mpr ⟨b,(Finset.mem_sdiff.mp hb).1,hxb⟩)).elim
        · obtain ⟨a,ha,hxa⟩ := Finset.mem_biUnion.mp h
          exact hn (Finset.mem_biUnion.mpr ⟨a,hP ha,hxa⟩)
  · push Not at ha
    obtain ⟨a,ha,b,hb,hab,hn⟩ := ha
    apply step (F.erase b) (Finset.card_erase_lt_of_mem hb) (fun c hc => hu c (Finset.mem_of_mem_erase hc))
    · rintro K ⟨c,hc,hck⟩
      by_cases he : c = b
      · exact ⟨a,Finset.mem_erase.mpr ⟨hn,ha⟩,hab.trans (he ▸ hck)⟩
      · exact ⟨c,Finset.mem_erase.mpr ⟨he,hc⟩,hck⟩
    · have he : (F.erase b).biUnion H ⊆ F.biUnion H := Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.erase_subset ..)
      simp [Finset.sdiff_eq_empty_iff_subset.mpr he, wt,hr]
termination_by F.card


private abbrev Edge (N : ℕ) := ↥((Finset.univ : Finset (Fin N)).powersetCard 2)
private abbrev Bits (N : ℕ) := Fin (N * (N-1) / 2)
private abbrev Graph (N : ℕ) := Bits N → Bool
private abbrev Vert (N : ℕ) := Finset (Fin N)

private def idx {N : ℕ} (i j : Fin N) := j.val.choose 2 + i.val

private def code {N : ℕ} (s : Vert N) :=
  if h : s.Nonempty then idx (s.min' h) (s.max' h) else 0

private theorem sorted {N : ℕ} (e : Edge N) : ∃ i j : Fin N, i < j ∧ e.val = {i,j} := by
  obtain ⟨i,j,hij,he⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp e.property).2
  rcases lt_or_gt_of_ne hij with h | h
  · exact ⟨i,j,h,he⟩
  · exact ⟨j,i,h,he.trans (Finset.pair_comm ..)⟩

private theorem code_pair {N : ℕ} {i j : Fin N} (hij : i < j) : code {i,j} = idx i j := by
  simp [code, Finset.min'_insert i {j} (by simp), Finset.max'_insert i {j} (by simp),
    min_eq_left hij.le, max_eq_right hij.le]

private theorem idx_lt {N : ℕ} {i j : Fin N} (hij : i < j) : idx i j < (j.val+1).choose 2 := by
  have h := Nat.choose_succ_succ j.val 1
  simp [idx, Nat.choose_one_right] at *
  omega

private def encode {N : ℕ} (e : Edge N) : Bits N :=
  ⟨code e.val, by
    obtain ⟨i,j,h,he⟩ := sorted e
    rw [he,code_pair h,← Nat.choose_two_right]
    exact (idx_lt h).trans_le (Nat.choose_le_choose _ j.isLt)⟩

private noncomputable def numbering (N : ℕ) : Edge N ≃ Bits N :=
  Equiv.ofBijective encode ((Fintype.bijective_iff_injective_and_card _).2 ⟨by
    intro a b hab
    obtain ⟨i,j,hij,ha⟩ := sorted a
    obtain ⟨u,v,huv,hb⟩ := sorted b
    have he := congrArg Fin.val hab
    change code a.val = code b.val at he
    rw [ha,hb,code_pair hij,code_pair huv] at he
    have hjv : j = v := by
      rcases lt_trichotomy j v with h | h | h
      · have hl := (idx_lt hij).trans_le (Nat.choose_le_choose 2 (show j.val+1 ≤ v.val from h))
        unfold idx at *
        omega
      · exact h
      · have hl := (idx_lt huv).trans_le (Nat.choose_le_choose 2 (show v.val+1 ≤ j.val from h))
        unfold idx at *
        omega
    subst v
    have hiu : i = u := Fin.ext (Nat.add_left_cancel he)
    exact Subtype.ext (ha.trans (hiu ▸ hb.symm)), by simp [Nat.choose_two_right]⟩)

private noncomputable def clique {N : ℕ} (s : Vert N) : Finset (Graph N) :=
  Finset.univ.filter (fun x => ∀ e : Edge N, e.val ⊆ s → x (numbering N e) = true)

private theorem clique_antitone {N : ℕ} (a b : Vert N) (h : a ⊆ b) : clique b ⊆ clique a :=
  fun _ hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e he => (Finset.mem_filter.mp hx).2 e (he.trans h)⟩

private theorem clique_iff {N : ℕ} (s : Vert N) (x : Graph N) : x ∈ clique s ↔
    ∀ i ∈ s, ∀ j ∈ s, i.val < j.val →
      (List.ofFn x).getD (j.val * (j.val-1) / 2 + i.val) false = true := by
  simp only [clique, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h i hi j hj hij
    let e : Edge N := ⟨{i,j}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,Finset.card_pair (ne_of_lt (show i < j from hij))⟩⟩
    have he := h e (Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj))
    have hc : (numbering N e).val = j.val * (j.val-1) / 2 + i.val := by
      change code {i,j} = _
      rw [code_pair hij,idx,Nat.choose_two_right]
    simpa [← hc,List.getD_eq_getElem?_getD] using he
  · intro h e hs
    obtain ⟨i,j,hij,he⟩ := sorted e
    rw [he] at hs
    have hx := h i (hs (by simp)) j (hs (by simp)) hij
    have hc : (numbering N e).val = j.val * (j.val-1) / 2 + i.val := by
      change code e.val = _
      rw [he,code_pair hij,idx,Nat.choose_two_right]
    simpa [← hc,List.getD_eq_getElem?_getD] using hx

private noncomputable def planted {N : ℕ} (K : Vert N) : Graph N :=
  fun b => decide (((numbering N).symm b).val ⊆ K)

private theorem planted_mem {N : ℕ} (K : Vert N) : planted K ∈ clique K := by
  simp [clique,planted]

private theorem count_large {N k l : ℕ} (a : Vert N) (ha : l < a.card) :
    (((Finset.univ : Vert N).powersetCard k).filter fun K => a ⊆ K).card ≤
      (N-l-1).choose (k-l-1) := by
  obtain ⟨b,hba,hbc⟩ := Finset.exists_subset_card_eq (show l+1 ≤ a.card from ha)
  let s := ((Finset.univ : Vert N) \ b).powersetCard (k-l-1)
  have hc : s.card = (N-l-1).choose (k-l-1) := by
    simp [s,Finset.card_sdiff_of_subset (Finset.subset_univ b),hbc,Nat.sub_sub]
  rw [← hc]
  apply Finset.card_le_card_of_injOn (fun K => K \ b)
  · intro K hK
    obtain ⟨hm,hs⟩ := Finset.mem_filter.mp hK
    refine Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) (by rfl), ?_⟩
    rw [Finset.card_sdiff_of_subset (hba.trans hs),(Finset.mem_powersetCard.mp hm).2,hbc]
    omega
  · intro K hK L hL he
    have hbK := hba.trans (Finset.mem_filter.mp hK).2
    have hbL := hba.trans (Finset.mem_filter.mp hL).2
    simpa [Finset.sdiff_union_of_subset hbK, Finset.sdiff_union_of_subset hbL] using congrArg (fun t : Vert N => t ∪ b) he


private abbrev bound (l p : ℕ) := l.factorial * (p-1)^l
private abbrev Ks (N k : ℕ) := (Finset.univ : Vert N).powersetCard k
private abbrev fam (N : ℕ) := Finset (Vert N)
private def good {N : ℕ} (l p : ℕ) (A : fam N) := A.card ≤ bound l p ∧ ∀ a ∈ A, a.card ≤ l
private def mix (t : Bool) (a b : Prop) := if t then a ∧ b else a ∨ b
private noncomputable def cap {N : ℕ} (A : fam N) := A.biUnion clique

private def compressible {N : ℕ} (l p : ℕ) (w : Graph N → ℝ) (r : ℝ) :=
  ∀ F : fam N, (∀ a ∈ F, a.card ≤ l) → ∃ G : fam N, good l p G ∧
    (∀ K, up F K → up G K) ∧ wt w (cap G \ cap F) ≤ F.card * r

private theorem bound_two (l p : ℕ) (hl : 2 ≤ l) (hp : 2 ≤ p) : 2 ≤ bound l p := by
  have hf := Nat.factorial_le (show 2 ≤ l from hl)
  have ht := Nat.pow_pos (show 0 < p-1 by omega) (n := l)
  norm_num at hf
  unfold bound
  nlinarith

private theorem binary {N k l p : ℕ} (hl : 2 ≤ l) (hp : 2 ≤ p)
    {w : Graph N → ℝ} {r : ℝ} (hr : 0 ≤ r) (hc : compressible l p w r)
    (A B : fam N) (hA : good l p A) (hB : good l p B) (t : Bool) :
    ∃ G : fam N, ∃ E : fam N, ∃ Z : Finset (Graph N), good l p G ∧
      E.card ≤ bound l p ^ 2 * (N-l-1).choose (k-l-1) ∧ wt w Z ≤ (bound l p : ℝ)^2 * r ∧
      (∀ K ∈ Ks N k, K ∉ E → mix t (up A K) (up B K) → up G K) ∧
      (∀ x ∉ Z, x ∈ cap G → mix t (x ∈ cap A) (x ∈ cap B)) := by
  classical
  let F : fam N := if t then (A ×ˢ B).image (fun ab => ab.1 ∪ ab.2) else A ∪ B
  have hFc : F.card ≤ bound l p ^ 2 := by
    have hm := bound_two l p hl hp
    cases t
    · simp only [F, Bool.false_eq_true, ite_false]
      have := Finset.card_union_le A B
      have h1 := hA.1
      have h2 := hB.1
      nlinarith only [this,h1,h2,Nat.mul_le_mul_right (bound l p) hm]
    · simp only [F, ite_true]
      exact Finset.card_image_le.trans (by rw [Finset.card_product,pow_two]; exact Nat.mul_le_mul hA.1 hB.1)
  let small := F.filter (fun a => a.card ≤ l)
  let big := F.filter (fun a => l < a.card)
  let E := big.biUnion (fun a => (Ks N k).filter (fun K => a ⊆ K))
  have he : E.card ≤ bound l p ^ 2 * (N-l-1).choose (k-l-1) := calc
    E.card ≤ _ := Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ big, (N-l-1).choose (k-l-1) := Finset.sum_le_sum fun a ha =>
      count_large a (Finset.mem_filter.mp ha).2
    _ ≤ _ := by simp only [Finset.sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ ((Finset.card_filter_le ..).trans hFc)
  obtain ⟨G,hG,hup,herr⟩ := hc small (fun _ ha => (Finset.mem_filter.mp ha).2)
  refine ⟨G,E,cap G \ cap small,hG,he, herr.trans (mul_le_mul_of_nonneg_right ?_ hr), ?_, ?_⟩
  · exact_mod_cast (Finset.card_filter_le ..).trans hFc
  · intro K hK hn hm
    have hh : up F K := by
      cases t
      · rcases (show up A K ∨ up B K from hm) with ⟨a,ha,hs⟩ | ⟨a,ha,hs⟩
        · exact ⟨a,Finset.mem_union_left _ ha,hs⟩
        · exact ⟨a,Finset.mem_union_right _ ha,hs⟩
      · obtain ⟨⟨a,ha,hsa⟩,b,hb,hsb⟩ := (show up A K ∧ up B K from hm)
        exact ⟨a ∪ b,Finset.mem_image.mpr ⟨(a,b), Finset.mem_product.mpr ⟨ha,hb⟩,rfl⟩,Finset.union_subset hsa hsb⟩
    obtain ⟨a,ha,hs⟩ := hh
    apply hup K
    refine ⟨a,Finset.mem_filter.mpr ⟨ha,?_⟩,hs⟩
    by_contra! h
    exact hn (Finset.mem_biUnion.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,h⟩,Finset.mem_filter.mpr ⟨hK,hs⟩⟩)
  · intro x hZ hx
    have hm : x ∈ cap small := by simpa [hx] using hZ
    obtain ⟨a,ha,hxa⟩ := Finset.mem_biUnion.mp hm
    have haF := (Finset.mem_filter.mp ha).1
    cases t
    · rcases Finset.mem_union.mp haF with hb | hb
      · exact Or.inl (Finset.mem_biUnion.mpr ⟨a,hb,hxa⟩)
      · exact Or.inr (Finset.mem_biUnion.mpr ⟨a,hb,hxa⟩)
    · obtain ⟨⟨b,c⟩,hbc,rfl⟩ := Finset.mem_image.mp haF
      obtain ⟨hb,hc'⟩ := Finset.mem_product.mp hbc
      exact ⟨Finset.mem_biUnion.mpr ⟨b,hb,clique_antitone _ _ Finset.subset_union_left hxa⟩,
        Finset.mem_biUnion.mpr ⟨c,hc',clique_antitone _ _ Finset.subset_union_right hxa⟩⟩

open CircuitLowerBounds

private def gateVal (g : Gate) (v : ℕ → Bool) := g.op.eval (g.inputs.map v)

private theorem gate_approx {N k l p : ℕ} (hl : 2 ≤ l) (hp : 2 ≤ p)
    {w : Graph N → ℝ} {r : ℝ} (hr : 0 ≤ r) (hc : compressible l p w r)
    (W : ℕ → fam N) (hW : ∀ i, good l p (W i)) (g : Gate)
    (hg : (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) :
    ∃ G : fam N, ∃ E : fam N, ∃ Z : Finset (Graph N), good l p G ∧
      E.card ≤ bound l p ^ 2 * (N-l-1).choose (k-l-1) ∧ wt w Z ≤ (bound l p : ℝ)^2 * r ∧
      (∀ K ∈ Ks N k, K ∉ E → ∀ v, (∀ i, v i = true → up (W i) K) → gateVal g v = true → up G K) ∧
      (∀ x ∉ Z, ∀ v, (∀ i, x ∈ cap (W i) → v i = true) → x ∈ cap G → gateVal g v = true) := by
  classical
  have hz : wt w ∅ ≤ (bound l p : ℝ)^2 * r := by simp only [wt,Finset.sum_empty]; positivity
  obtain ⟨op,ins⟩ := g
  obtain ⟨hop,hlen⟩ := hg
  change op = _ ∨ op = _ at hop
  change ins.length ≤ 2 at hlen
  cases ins with
  | nil =>
    rcases hop with rfl | rfl
    · refine ⟨{∅},∅,∅,⟨by simp; have := bound_two l p hl hp; omega,by simp⟩,by simp,hz,?_,?_⟩
      · intro K _ _ _ _ _
        exact ⟨∅,by simp,Finset.empty_subset _⟩
      · simp [gateVal,GateOp.eval]
    · refine ⟨∅,∅,∅,⟨by simp,by simp⟩,by simp,hz,?_,?_⟩ <;> simp [gateVal,GateOp.eval,cap]
  | cons i ins =>
    cases ins with
    | nil =>
      refine ⟨W i,∅,∅,hW i,by simp,hz,?_,?_⟩
      · intro K _ _ v hv h
        apply hv i
        rcases hop with rfl | rfl <;> simpa [gateVal,GateOp.eval] using h
      · intro x _ v hv h
        rcases hop with rfl | rfl <;> simpa [gateVal,GateOp.eval] using hv i h
    | cons j ins =>
      have he : ins = [] := by simpa using hlen
      subst ins
      let t := decide (op = GateOp.and)
      obtain ⟨G,E,Z,hG,hE,hZ,hpos,hneg⟩ := binary (k := k) hl hp hr hc (W i) (W j) (hW i) (hW j) t
      refine ⟨G,E,Z,hG,hE,hZ,?_,?_⟩
      · intro K hK hn v hv h
        apply hpos K hK hn
        rcases hop with rfl | rfl <;> simp [t,mix,gateVal,GateOp.eval] at h ⊢ <;> aesop
      · intro x hn v hv h
        have hh := hneg x hn h
        rcases hop with rfl | rfl <;> simp [t,mix,gateVal,GateOp.eval] at hh ⊢ <;> aesop


private def tick (v : List Bool) (g : Gate) := v ++ [gateVal g (fun i => v.getD i false)]

private def run {N : ℕ} (gs : List Gate) (x : Graph N) := gs.foldl tick (List.ofFn x)

private theorem run_len {N : ℕ} (gs : List Gate) (x : Graph N) :
    (run gs x).length = N*(N-1)/2 + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [run]
  | append_singleton gs g ih => simpa [run,List.foldl_append,tick,Nat.add_assoc] using (show (run gs x).length + 1 = N*(N-1)/2 + gs.length + 1 from congrArg (· + 1) ih)

private theorem read_tick (v : List Bool) (g : Gate) (i : ℕ) :
    (tick v g).getD i false = if i = v.length then gateVal g (fun j => v.getD j false) else v.getD i false := by
  by_cases h : i < v.length
  · rw [tick,List.getD_append _ _ _ _ h,ite_eq_right (by omega)]
  · simp only [tick,List.getD_eq_getElem?_getD,List.getElem?_append,ite_eq_right h,List.getElem?_eq_none (by omega : v.length ≤ i)]
    by_cases he : i = v.length
    · simp [he]
    · have hpos : 0 < i - v.length := by omega
      cases hn : i - v.length with
      | zero => omega
      | succ j => simp [he]

private theorem circuit_approx {N k l p : ℕ} (hl : 2 ≤ l) (hp : 2 ≤ p)
    {w : Graph N → ℝ} (hw : ∀ x, 0 ≤ w x) {r : ℝ} (hr : 0 ≤ r) (hc : compressible l p w r)
    (gs : List Gate) (hg : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) :
    ∃ W : ℕ → fam N, ∃ E : fam N, ∃ Z : Finset (Graph N), (∀ i, good l p (W i)) ∧
      E.card ≤ gs.length * (bound l p ^ 2 * (N-l-1).choose (k-l-1)) ∧
      wt w Z ≤ gs.length * ((bound l p : ℝ)^2 * r) ∧
      (∀ K ∈ Ks N k, K ∉ E → ∀ i, (run gs (planted K)).getD i false = true → up (W i) K) ∧
      (∀ x ∉ Z, ∀ i, x ∈ cap (W i) → (run gs x).getD i false = true) := by
  classical
  induction gs using List.reverseRecOn with
  | nil =>
    let W (i : ℕ) : fam N := if h : i < N*(N-1)/2 then {((numbering N).symm ⟨i,h⟩).val} else ∅
    refine ⟨W,∅,∅,?_,by simp,by simp [wt],?_,?_⟩
    · intro i
      dsimp [W]
      split
      next h =>
        have he := (Finset.mem_powersetCard.mp ((numbering N).symm ⟨i,h⟩).property).2
        exact ⟨by simp; have := bound_two l p hl hp; omega,by simpa [he] using hl⟩
      next => exact ⟨by simp,by simp⟩
    · intro K _ _ i
      simp only [run,List.foldl_nil,List.getD_eq_getElem?_getD,List.getElem?_ofFn,W]
      split
      · simp [planted,up]
      · simp
    · intro x _ i
      simp only [run,List.foldl_nil,List.getD_eq_getElem?_getD,List.getElem?_ofFn,W]
      split
      next h =>
        intro hx
        have hm : x ∈ clique ((numbering N).symm ⟨i,h⟩).val := by simpa [cap] using hx
        simpa using (Finset.mem_filter.mp hm).2 ((numbering N).symm ⟨i,h⟩) (by rfl)
      next => simp [cap]
  | append_singleton gs g ih =>
    obtain ⟨W,E,Z,hW,hE,hZ,hP,hN⟩ := ih (fun a ha => hg a (by simp [ha]))
    obtain ⟨G,E',Z',hG,hE',hZ',hP',hN'⟩ := gate_approx (k := k) hl hp hr hc W hW g (hg g (by simp))
    let W' (i : ℕ) := if i = N*(N-1)/2 + gs.length then G else W i
    refine ⟨W',E ∪ E',Z ∪ Z',?_,?_,?_,?_,?_⟩
    · intro i
      dsimp [W']
      split <;> first | exact hG | exact hW i
    · exact (Finset.card_union_le ..).trans (by simpa [Nat.add_mul] using Nat.add_le_add hE hE')
    · exact (wt_union hw _ _).trans (by simpa [add_mul] using add_le_add hZ hZ')
    · intro K hK hn i
      have hKE : K ∉ E := fun he => hn (Finset.mem_union_left _ he)
      have hKE' : K ∉ E' := fun he => hn (Finset.mem_union_right _ he)
      have hrun : run (gs ++ [g]) (planted K) = tick (run gs (planted K)) g := by simp [run,List.foldl_append]
      rw [hrun]
      simp only [read_tick,run_len,W']
      split
      · exact hP' K hK hKE' _ (hP K hK hKE)
      · exact hP K hK hKE i
    · intro x hn i
      have hxZ : x ∉ Z := fun he => hn (Finset.mem_union_left _ he)
      have hxZ' : x ∉ Z' := fun he => hn (Finset.mem_union_right _ he)
      change x ∈ cap (W' i) → (run (gs ++ [g]) x).getD i false = true
      have hrun : run (gs ++ [g]) x = tick (run gs x) g := by simp [run,List.foldl_append]
      rw [hrun]
      simp only [read_tick,run_len,W']
      split
      · exact hN' x hxZ' _ (hN x hxZ)
      · exact hN x hxZ i


private theorem finish {N k l p : ℕ} {ε τ : ℝ} (hl : 2 ≤ l) (hp : 2 ≤ p)
    {w : Graph N → ℝ} (hw : ∀ x, 0 ≤ w x) (hr : 0 ≤ ε^p)
    (hsmall : ∀ a : Vert N, a.card ≤ l → 1-ε ≤ wt w (clique a))
    (hf : ∀ P : fam N, P.card = p → (∀ a ∈ P, a.card ≤ l) →
      ∀ C, (∀ a ∈ P, C ⊆ a) → (∀ a ∈ P, ∀ b ∈ P, a ≠ b → a ∩ b = C) →
        wt w (clique C \ P.biUnion clique) ≤ ε^p)
    (D : Circuit) (hm : MetaComplexity.Monotone2 D)
    (hyes : ∀ K ∈ Ks N k, D.eval (List.ofFn (planted K)) = true)
    (hwt : wt w (Finset.univ.filter (fun x => D.eval (List.ofFn x) = true)) ≤ τ) :
    min (((N.choose k : ℕ) : ℝ) / ((bound l p : ℝ)^2 * ((N-l-1).choose (k-l-1) : ℝ)))
        ((1-ε-τ) / ((bound l p : ℝ)^2 * ε^p)) ≤ (D.size : ℝ) := by
  classical
  have hc : compressible l p w (ε^p) := by
    intro F hu
    obtain ⟨G,hG,hgu,hup,he⟩ := shrink l p hp w hw clique clique_antitone _ hr hf F hu
    exact ⟨G,⟨hG,hgu⟩,hup,he⟩
  obtain ⟨W,E,Z,hW,hE,hZ,hP,hN⟩ := circuit_approx (k := k) hl hp hw hr hc D.gates hm
  have hb : 0 < (bound l p : ℝ) := by exact_mod_cast (show 0 < bound l p from lt_of_lt_of_le (by decide : 0 < 2) (bound_two l p hl hp))
  by_cases hne : (W D.output).Nonempty
  · apply le_trans (min_le_right ..)
    by_cases hz : ε^p = 0
    · simp [hz]
    · apply (div_le_iff₀ (mul_pos (sq_pos_of_pos hb) (lt_of_le_of_ne hr (Ne.symm hz)))).2
      obtain ⟨a,ha⟩ := hne
      have hs : clique a ⊆ (Finset.univ.filter (fun x => D.eval (List.ofFn x) = true)) ∪ Z := by
        intro x hx
        by_cases he : x ∈ Z
        · exact Finset.mem_union_right _ he
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hN x he _ (Finset.mem_biUnion.mpr ⟨a,ha,hx⟩)⟩)
      have he := (hsmall a ((hW _).2 _ ha)).trans ((wt_mono hw hs).trans ((wt_union hw _ _).trans (add_le_add hwt hZ)))
      change _ ≤ (D.gates.length : ℝ) * _ 
      linarith
  · apply le_trans (min_le_left ..)
    by_cases hz : (N-l-1).choose (k-l-1) = 0
    · simp [hz]
    · apply (div_le_iff₀ (mul_pos (sq_pos_of_pos hb) (by exact_mod_cast Nat.pos_of_ne_zero hz))).2
      have hs : Ks N k ⊆ E := by
        intro K hK
        by_contra hn
        obtain ⟨a,ha,_⟩ := hP K hK hn D.output (hyes K hK)
        exact hne ⟨a,ha⟩
      have he := (Finset.card_le_card hs).trans hE
      simp only [Ks, Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin] at he
      exact_mod_cast he

private abbrev Col (N m : ℕ) := Fin N → Fin m

private def rainbow {N m} (a : Vert N) (c : Col N m) := Set.InjOn c (a : Set (Fin N))

private theorem rainPair {N m} (i j : Fin N) (h : i ≠ j) (c : Col N m) :
    rainbow {i,j} c ↔ c i ≠ c j := by
  constructor
  · intro hr he
    exact h (hr (by simp) (by simp) he)
  · intro hn x hx y hy he
    simp only [Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> grind

private noncomputable def graphOf {N m} (c : Col N m) : Graph N := by
  classical
  exact fun b => decide (rainbow ((numbering N).symm b).val c)

private theorem graphClique {N m} (a : Vert N) (c : Col N m) :
    graphOf c ∈ clique a ↔ rainbow a c := by
  classical
  simp only [clique,Finset.mem_filter,Finset.mem_univ,true_and,graphOf,Equiv.symm_apply_apply,decide_eq_true_eq]
  constructor
  · intro h i hi j hj hij
    by_contra hn
    let e : Edge N := ⟨{i,j},Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,Finset.card_pair hn⟩⟩
    exact (rainPair i j hn c).mp (h e (Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj))) hij
  · intro h _ hs
    exact h.mono hs

private theorem colCount {N m} (S : Finset (Col N m)) (u v : Fin N) (huv : u ≠ v)
    (stable : ∀ c ∈ S, ∀ z, Function.update c u z ∈ S) :
    (S.filter (fun c => c u = c v)).card * m ≤ S.card := by
  classical
  let T := S.filter (fun c => c u = c v)
  let f (x : T × Fin m) : S := ⟨Function.update x.1.val u x.2,
    stable _ (Finset.mem_filter.mp x.1.property).1 _⟩
  have hf : Function.Injective f := by
    rintro ⟨⟨a,ha⟩,i⟩ ⟨⟨b,hb⟩,j⟩ he
    have he' : Function.update a u i = Function.update b u j := congrArg Subtype.val he
    have hv : a v = b v := by simpa [Function.update_of_ne huv.symm] using congrFun he' v
    refine Prod.ext (Subtype.ext (funext fun w => ?_)) (by simpa using congrFun he' u)
    by_cases hw : w = u
    · subst w
      exact (Finset.mem_filter.mp ha).2.trans (hv.trans (Finset.mem_filter.mp hb).2.symm)
    · simpa [Function.update_of_ne hw] using congrFun he' w
  simpa only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,T] using Fintype.card_le_of_injective f hf

open Classical in
private theorem failCount {N m} (S : Finset (Col N m)) (a C : Vert N)
    (hC : ∀ c ∈ S, rainbow C c)
    (stable : ∀ u ∈ a, u ∉ C → ∀ c ∈ S, ∀ z, Function.update c u z ∈ S) :
    (S.filter (fun c => ¬rainbow a c)).card * m ≤ (a.card.choose 2)*S.card := by
  classical
  let bad (e : Vert N) := S.filter fun c => ¬rainbow e c
  have he (e) (he : e ∈ a.powersetCard 2) : (bad e).card * m ≤ S.card := by
    obtain ⟨hes,hec⟩ := Finset.mem_powersetCard.mp he
    obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp hec
    have hi : i ∈ a := hes (by simp)
    have hj : j ∈ a := hes (by simp)
    by_cases hiC : i ∈ C
    · by_cases hjC : j ∈ C
      · have hh : bad {i,j} = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro c hc
          obtain ⟨hS,hn⟩ := Finset.mem_filter.mp hc
          exact hn ((hC c hS).mono (Finset.insert_subset hiC (Finset.singleton_subset_iff.mpr hjC)))
        simp [hh]
      · simpa [bad,rainPair i j hij,eq_comm] using colCount S j i hij.symm (stable j hj hjC)
    · simpa [bad,rainPair i j hij] using colCount S i j hij (stable i hi hiC)
  have hs : S.filter (fun c => ¬rainbow a c) ⊆ (a.powersetCard 2).biUnion bad := by
    intro c hc
    obtain ⟨hm,hn⟩ := Finset.mem_filter.mp hc
    unfold rainbow Set.InjOn at hn
    push Not at hn
    obtain ⟨i,hi,j,hj,heq,hij⟩ := hn
    exact Finset.mem_biUnion.mpr ⟨{i,j},Finset.mem_powersetCard.mpr
      ⟨Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj),Finset.card_pair hij⟩,
        Finset.mem_filter.mpr ⟨hm,fun h => (rainPair i j hij c).mp h heq⟩⟩
  calc
    _ ≤ (∑ e ∈ a.powersetCard 2, (bad e).card) * m :=
      Nat.mul_le_mul_right _ ((Finset.card_le_card hs).trans Finset.card_biUnion_le)
    _ ≤ ∑ _e ∈ a.powersetCard 2, S.card := by rw [Finset.sum_mul]; exact Finset.sum_le_sum he
    _ = _ := by simp

private theorem rainUpdate {N m} {a : Vert N} {u : Fin N} (h : u ∉ a) (c : Col N m) (z : Fin m) :
    rainbow a (Function.update c u z) ↔ rainbow a c := by
  have eq (i : Fin N) (hi : i ∈ a) : Function.update c u z i = c i :=
    Function.update_of_ne (show i ≠ u from fun he => h (he ▸ hi)) _ _
  constructor <;> intro H i hi j hj he
  · exact H hi hj (by simpa only [eq i hi,eq j hj] using he)
  · exact H hi hj (by simpa only [eq i hi,eq j hj] using he)

private noncomputable def failing {N m} (C : Vert N) (P : fam N) : Finset (Col N m) := by
  classical
  exact Finset.univ.filter (fun c => rainbow C c ∧ ∀ a ∈ P, ¬rainbow a c)

private theorem halfFail {N m l} (hm : 0 < m) (hl : 2*l.choose 2 ≤ m)
    (S : Finset (Col N m)) (a C : Vert N) (ha : a.card ≤ l)
    (hC : ∀ c ∈ S, rainbow C c)
    (stable : ∀ u ∈ a, u ∉ C → ∀ c ∈ S, ∀ z, Function.update c u z ∈ S) :
    open Classical in
    2*(S.filter (fun c => ¬rainbow a c)).card ≤ S.card := by
  classical
  have h := failCount S a C hC stable
  have he := Nat.choose_le_choose 2 ha
  have hle : 2*a.card.choose 2 ≤ m := by omega
  exact Nat.le_of_mul_le_mul_right (c := m) (by
    calc
      _ = 2*((S.filter (fun c => ¬rainbow a c)).card * m) := by ring
      _ ≤ 2*(a.card.choose 2 * S.card) := Nat.mul_le_mul_left 2 h
      _ ≤ S.card*m := by nlinarith [Nat.mul_le_mul_right S.card hle]) hm

private theorem flowerCount {N m l} (hm : 0 < m) (hl : 2*l.choose 2 ≤ m) (C : Vert N) (P : fam N)
    (ha : ∀ a ∈ P, a.card ≤ l)
    (hI : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → a ∩ b = C) :
    (failing (m := m) C P).card * 2^P.card ≤ Fintype.card (Col N m) := by
  classical
  induction P using Finset.induction_on with
  | empty => simpa using Finset.card_le_univ (failing (m := m) C ∅)
  | insert a P haP ih =>
    let S := failing (m := m) C P
    have h (p) (hp : p ∈ P) := Finset.mem_insert_of_mem (b := a) hp
    have hb := ih (fun p hp => ha p (h p hp)) (fun p hp q hq => hI p (h p hp) q (h q hq))
    have hi : failing (m := m) C (insert a P) = S.filter (fun c => ¬rainbow a c) := by
      ext c
      simp [failing,S,and_left_comm,and_comm]
    rw [hi,Finset.card_insert_of_notMem haP,pow_succ]
    have hf := halfFail hm hl S a C (ha a (Finset.mem_insert_self ..))
      (fun _ hc => (Finset.mem_filter.mp hc).2.1) (by
        intro u hu huC c hc z
        obtain ⟨hcC,hcP⟩ := (Finset.mem_filter.mp hc).2
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _,(rainUpdate huC c z).mpr hcC,fun p hp hr => hcP p hp ?_⟩
        apply (rainUpdate _ c z).mp hr
        intro hup
        apply huC
        rw [← hI a (Finset.mem_insert_self ..) p (h p hp) (fun he => haP (he ▸ hp))]
        exact Finset.mem_inter.mpr ⟨hu,hup⟩)
    calc
      _ = (2*(S.filter (fun c => ¬rainbow a c)).card)*2^P.card := by ring
      _ ≤ _ := (Nat.mul_le_mul_right _ hf).trans hb

private noncomputable def weight (N m : ℕ) (x : Graph N) : ℝ :=
  ((Finset.univ.filter (fun c : Col N m => graphOf c = x)).card : ℝ) / Fintype.card (Col N m)

private theorem massEq {N m} (S : Finset (Graph N)) : wt (weight N m) S =
    ((Finset.univ.filter (fun c : Col N m => graphOf c ∈ S)).card : ℝ) / Fintype.card (Col N m) := by
  unfold wt weight
  simp only [div_eq_mul_inv,← Finset.sum_mul]
  rw [← Nat.cast_sum,Finset.sum_card_fiberwise_eq_card_filter]

private theorem smallMass {N m l} (hm : 0 < m) (hl : 2*l.choose 2 ≤ m) (a : Vert N) (ha : a.card ≤ l) :
    1-(1/2 : ℝ) ≤ wt (weight N m) (clique a) := by
  classical
  have hf := halfFail (N := N) hm hl Finset.univ a ∅ ha (by simp [rainbow]) (by simp)
  rw [massEq]
  simp only [graphClique]
  let _ : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  have ht : 0 < (Fintype.card (Col N m) : ℝ) := by exact_mod_cast Fintype.card_pos
  apply (le_div_iff₀ ht).mpr
  have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Col N m))) (rainbow a)
  simp only [Finset.card_univ] at hf hc
  have hh : Fintype.card (Col N m) ≤ 2*(Finset.univ.filter (rainbow a : Col N m → Prop)).card := by omega
  have h' : (Fintype.card (Col N m) : ℝ) ≤ 2*((Finset.univ.filter (rainbow a : Col N m → Prop)).card : ℝ) :=
    by exact_mod_cast hh
  linarith

private theorem flowerMass {N m l p} (hm : 0 < m) (hl : 2*l.choose 2 ≤ m)
    (P : fam N) (hp : P.card = p) (ha : ∀ a ∈ P, a.card ≤ l) (C : Vert N)
    (_ : ∀ a ∈ P, C ⊆ a) (hI : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → a ∩ b = C) :
    wt (weight N m) (clique C \ P.biUnion clique) ≤ (1/2 : ℝ)^p := by
  classical
  rw [massEq]
  have he : Finset.univ.filter (fun c : Col N m => graphOf c ∈ clique C \ P.biUnion clique) = failing C P := by
    ext c
    simp [failing,graphClique]
  rw [he,div_pow,one_pow]
  let _ : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  apply (div_le_div_iff₀ (by exact_mod_cast Fintype.card_pos (α := Col N m)) (by positivity)).mpr
  rw [one_mul,← hp]
  exact_mod_cast flowerCount hm hl C P ha hI


private theorem chooseScale {q k u} (hu : 0 < u) (hq : u*k ≤ q) (a : ℕ) (ha : a ≤ k) :
    u^a * k.choose a ≤ q.choose a := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hs := ih (by omega)
    have hmul : u*(k-a) ≤ q-a := by
      have hka : k = (k-a)+a := by omega
      have hu' : a ≤ u*a := by nlinarith
      have hs : u*(k-a)+a ≤ q := calc
        _ ≤ u*(k-a)+u*a := Nat.add_le_add_left hu' _
        _ = u*k := by rw [← Nat.mul_add,← hka]
        _ ≤ q := hq
      omega
    apply Nat.le_of_mul_le_mul_right (c := a+1) _ (by omega)
    calc
      _ = (u^a * k.choose a) * (u*(k-a)) := by
        rw [pow_succ]
        have he := Nat.choose_succ_right_eq k a
        calc
          _ = u^a*u*(k.choose (a+1)*(a+1)) := by ring
          _ = _ := by rw [he]; ring
      _ ≤ q.choose a * (q-a) := Nat.mul_le_mul hs hmul
      _ = _ := (Nat.choose_succ_right_eq q a).symm

private theorem compareCount {q k u a} (hu : 0 < u) (hq : u*k ≤ q) (ha : a ≤ k) :
    u^a * (q-a).choose (k-a) ≤ q.choose k := by
  apply Nat.le_of_mul_le_mul_right (c := k.choose a) _ (Nat.choose_pos ha)
  rw [Nat.choose_mul ha]
  calc
    _ = (u^a*k.choose a)*(q-a).choose (k-a) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (chooseScale hu hq a ha)

private theorem plainBound {q k l} (hl : 2 ≤ l) (hk : l*(l-1) ≤ k-1)
    (D : Circuit) (hm : MetaComplexity.Monotone2 D)
    (correct : ∀ x : Graph q, D.eval (List.ofFn x) = true ↔
      ∃ K : Vert q, K.card = k ∧ x ∈ clique K) :
    (q / (4*k*l^4*(Nat.log 2 q+1)^2))^l ≤ D.size := by
  classical
  let L := Nat.log 2 q+1
  let H := 4*l^4*L^2
  let z := q/(4*k*l^4*L^2)
  change z^l ≤ _
  by_cases hz : z = 0
  · simp [hz,show l ≠ 0 by omega]
  have hk' : l < k := by
    have h₁ : 1 ≤ l-1 := by omega
    have h₂ := Nat.mul_le_mul_left l h₁
    simp only [Nat.mul_one] at h₂
    omega
  have hmpos : 0 < k-1 := by omega
  have hhalf : 2*l.choose 2 ≤ k-1 := by rw [Nat.choose_two_right]; omega
  have hL : 0 < L := Nat.succ_pos _
  have hH : 0 < H := by dsimp [H]; positivity
  have hq : (z*H)*k ≤ q := by
    have he : 4*k*l^4*L^2 = H*k := by dsimp [H]; ring
    change q/(4*k*l^4*L^2)*H*k ≤ q
    rw [he,Nat.mul_assoc]
    exact Nat.div_mul_le_self _ _
  have hU : 0 < z*H := Nat.mul_pos (Nat.pos_of_ne_zero hz) hH
  have hkq : k ≤ q := (Nat.le_mul_of_pos_left k hU).trans hq
  let p := 2*l*L
  have hp : 2 ≤ p := by dsimp [p]; nlinarith
  have hc : bound l p ≤ (l*p)^l := by
    rw [mul_pow]
    exact Nat.mul_le_mul (Nat.factorial_le_pow l) (Nat.pow_le_pow_left (by omega) l)
  have hm2 : (bound l p)^2 ≤ H^l := calc
    _ ≤ ((l*p)^l)^2 := Nat.pow_le_pow_left hc _
    _ = ((l*p)^2)^l := by rw [← pow_mul,← pow_mul,Nat.mul_comm l 2]
    _ = _ := by congr 1; dsimp [p,H]; ring
  have hmass : wt (weight q (k-1)) (Finset.univ.filter (fun x => D.eval (List.ofFn x) = true)) ≤ 0 := by
    rw [massEq]
    have he : (Finset.univ.filter (fun c : Col q (k-1) =>
        graphOf c ∈ Finset.univ.filter (fun x => D.eval (List.ofFn x) = true))) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro c hc'
      obtain ⟨K,hK,hr⟩ := (correct _).mp (Finset.mem_filter.mp (Finset.mem_filter.mp hc').2).2
      have hh := Finset.card_image_of_injOn ((graphClique K c).mp hr)
      have hle := Finset.card_le_univ (K.image c)
      rw [hh,hK,Fintype.card_fin] at hle
      omega
    rw [he]
    simp
  have he := finish (N := q) (k := k) (ε := 1/2) hl hp
    (fun x => by dsimp [weight]; positivity) (by positivity)
    (smallMass hmpos hhalf) (flowerMass hmpos hhalf) D hm
    (fun K hK => (correct _).mpr ⟨K,(Finset.mem_powersetCard.mp hK).2,planted_mem K⟩) hmass
  have hA : z^l * (bound l p)^2 ≤ (z*H)^l := by
    rw [mul_pow z H]
    exact Nat.mul_le_mul_left _ hm2
  have hpos : z^l * (bound l p)^2 * (q-l-1).choose (k-l-1) ≤ q.choose k := by
    have h := compareCount (a := l+1) hU hq (by omega)
    rw [← Nat.sub_sub,← Nat.sub_sub] at h
    exact (Nat.mul_le_mul_right _ (hA.trans (Nat.pow_le_pow_right hU (by omega : l ≤ l+1)))).trans h
  have hneg : 2*(z^l*(bound l p)^2) ≤ 2^p := by
    have h₁ : z*H ≤ q := (Nat.le_mul_of_pos_right _ (by omega : 0 < k)).trans hq
    have h₂ := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) q).le
    have h₃ : L*l+1 ≤ p := by dsimp [p]; nlinarith
    calc
      _ ≤ 2*((2^L)^l) := Nat.mul_le_mul_left 2 (hA.trans (Nat.pow_le_pow_left (h₁.trans h₂) l))
      _ = 2^(L*l+1) := by rw [pow_succ 2 (L*l),pow_mul]; ring
      _ ≤ _ := Nat.pow_le_pow_right (by decide) h₃
  have hmB : 0 < (bound l p : ℝ) := by exact_mod_cast (by have := bound_two l p hl hp; omega : 0 < bound l p)
  have hB : 0 < (((q-l-1).choose (k-l-1) : ℕ) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k-l-1 ≤ q-l-1)
  have hh : (z:ℝ)^l ≤ (D.size : ℝ) := le_trans (le_min (by
    apply (le_div_iff₀ (mul_pos (sq_pos_of_pos hmB) hB)).mpr
    rw [← mul_assoc]
    exact_mod_cast hpos) (by
    rw [sub_zero,div_pow,one_pow]
    apply (le_div_iff₀ (by positivity)).mpr
    rw [mul_one_div,← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    have h : (2:ℝ)*((z:ℝ)^l*(bound l p : ℝ)^2) ≤ (2:ℝ)^p := by exact_mod_cast hneg
    linarith)) he
  exact_mod_cast hh

end PEqualNP.Outside.L_clb_522

theorem PEqualNP.Outside.L_clb_522 : ∀ (q k l g r d : ℕ) (v : Fin g → Fin r → (Fin (d + 1) → ZMod 2)) (t : Fin g → (Fin (d + 1) → ZMod 2))
  (lab : Fin g → Fin r → ℕ) (pos : Fin g → ℕ) (M : PEqualNP.CircuitLowerBounds.Circuit),
  2 ≤ l → l * (l - 1) ≤ k - 1 →
  PEqualNP.MetaComplexity.Monotone2 M →
  (∀ (i : Fin g) (j : Fin r), lab i j < pos i) →
  (∀ (i : Fin g) (j : Fin r) (i' : Fin g), lab i j = q * (q - 1) / 2 + (i' : ℕ) → i' < i) →
  (∀ i : Fin g, ∀ G ∈ M.gates.take (pos i - (q * (q - 1) / 2 + g)), ∀ i' : Fin g,
    q * (q - 1) / 2 + (i' : ℕ) ∈ G.inputs → i' < i) →
  (∀ (x : Fin (q * (q - 1) / 2) → Bool) (b : Fin g → Bool),
    (∀ i : Fin g, b i = true ↔ t i ∈ Submodule.span (ZMod 2) (Set.image (v i)
      {j : Fin r | (M.wires (List.ofFn x ++ List.ofFn b)).getD (lab i j) false = true})) →
    (M.eval (List.ofFn x ++ List.ofFn b) = true ↔
      ∃ K : Finset (Fin q), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) →
        (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) →
  (q / (4 * k * l ^ 4 * (Nat.log 2 q + 1) ^ 2)) ^ l ≤ M.size + g * (2 * r * 2 ^ (d + 1) + 1) := by
  open PEqualNP.Outside.L_clb_522 in
  intro q k l g r d v t lab pos M hl hk hm hpos hdep hgate hall
  obtain ⟨D,hD,hs,he⟩ := translate (n := q*(q-1)/2) M hm lab pos v t hpos hdep hgate
  apply le_trans (plainBound hl hk D hD ?_) hs
  intro x
  obtain ⟨b,hb,hx⟩ := he x
  rw [hx,hall x b hb]
  simp only [clique_iff]
