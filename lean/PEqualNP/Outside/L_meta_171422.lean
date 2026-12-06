import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171422

open CircuitLowerBounds

private def run (gs : List Gate) (w : List Bool) :=
  gs.foldl (fun s g => s ++ [g.op.eval (g.inputs.map (fun j => s.getD j false))]) w

private def ok (gs : List Gate) :=
  ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set _) ∧ g.inputs.length ≤ 2

private theorem okAppend {gs hs : List Gate} (hg : ok gs) (hh : ok hs) : ok (gs ++ hs) := by
  intro g h
  rcases List.mem_append.mp h with h | h
  · exact hg g h
  · exact hh g h

private theorem runAppend (gs hs : List Gate) (w : List Bool) :
    run (gs ++ hs) w = run hs (run gs w) := by simp [run]

private theorem runLength (gs : List Gate) (w : List Bool) :
    (run gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [run]
  | cons g gs ih =>
    change (run gs (w ++ [_])).length = _
    rw [ih]
    simp
    omega

private theorem runOld (gs : List Gate) (w : List Bool) {j : ℕ} (hj : j < w.length) :
    (run gs w).getD j false = w.getD j false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (run gs (w ++ [_])).getD j false = _
    rw [ih (w ++ [_]) (by simp; omega)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]

private def keep (a j : ℕ) := if j < a then j else a + 1

private theorem readKeep (w : List Bool) (b : Bool) (j : ℕ) :
    (w ++ [b]).getD (keep w.length j) false = w.getD j false := by
  by_cases h : j < w.length
  · simp [keep, h, List.getD_eq_getElem?_getD, List.getElem?_append_left]
  · rw [List.getD_eq_default w _ (by omega)]
    apply List.getD_eq_default
    simp [keep, h]

private theorem readNew (w : List Bool) (b : Bool) :
    (w ++ [b]).getD w.length false = b := by
  simp [List.getD_eq_getElem?_getD]

private theorem readOther (w : List Bool) (b : Bool) (j : ℕ) (hj : j ≠ w.length) :
    (w ++ [b]).getD j false = w.getD j false := by
  by_cases h : j < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left, h]
  · rw [List.getD_eq_default w _ (by omega), List.getD_eq_default]
    simp
    omega

private theorem simulate {α : Type} (gs : List Gate) (hg : ok gs)
    (a b out : ℕ) (f : ℕ → ℕ) (x y : α → List Bool)
    (hx : ∀ z, (x z).length = a) (hy : ∀ z, (y z).length = b)
    (hf : ∀ z j, (y z).getD (f j) false = (x z).getD j false) :
    ∃ hs : List Gate, ∃ k : ℕ, ok hs ∧ hs.length = gs.length ∧
      ∀ z, (run hs (y z)).getD k false = (run gs (x z)).getD out false := by
  induction gs generalizing a b f x y with
  | nil => exact ⟨[], f out, by simp [ok], rfl, fun z => hf z out⟩
  | cons g gs ih =>
    let q : Gate := ⟨g.op, g.inputs.map f⟩
    let val (z : α) := g.op.eval (g.inputs.map (fun j => (x z).getD j false))
    have hval (z : α) : q.op.eval (q.inputs.map (fun j => (y z).getD j false)) = val z := by
      simp only [q, val, List.map_map, Function.comp_def, hf]
    let f' (j : ℕ) := if j = a then b else keep b (f j)
    have hf' (z : α) (j : ℕ) :
        (y z ++ [val z]).getD (f' j) false = (x z ++ [val z]).getD j false := by
      by_cases hj : j = a
      · simp only [f', hj, ↓reduceIte, ← hx z, ← hy z, readNew]
      · rw [show f' j = keep b (f j) by simp [f', hj], ← hy z, readKeep,
          readOther _ _ _ (by simpa [hx] using hj), hf]
    obtain ⟨hs, k, hm, hl, he⟩ := ih (fun p hp => hg p (by simp [hp])) (a+1) (b+1) f'
      (fun z => x z ++ [val z]) (fun z => y z ++ [val z]) (by simp [hx]) (by simp [hy]) hf'
    refine ⟨q :: hs, k, ?_, by simp [hl], ?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · simpa [q] using hg g (by simp)
      · exact hm p hp
    · intro z
      change (run hs (y z ++ [q.op.eval _])).getD k false = (run gs (x z ++ [val z])).getD out false
      rw [hval, he]

private def matchBits {P : ℕ} (M : ℕ) (F : Finset (Fin P)) (v : Fin P → Bool) (x : List Bool) :=
  ∀ i ∈ F, x.getD (M+i.val) false = v i

private def agree (Q : Finset ℕ) (x y : List Bool) :=
  ∀ j ∈ Q, x.getD j false = y.getD j false

private def stepV (g : Gate) (x : List Bool) := x ++ [g.op.eval (g.inputs.map fun i => x.getD i false)]

private theorem force_gate (g : Gate) (hg : g.op = .and ∨ g.op = .or) (i : ℕ) (hi : i ∈ g.inputs) :
    ∃ b : Bool, ∀ x : List Bool, x.getD i false = b →
      g.op.eval (g.inputs.map fun j => x.getD j false) = b := by
  rcases hg with h | h
  · refine ⟨false,fun x hx => ?_⟩
    simp only [h,GateOp.eval,List.all_eq_false]
    exact ⟨false,List.mem_map.mpr ⟨i,hi,hx⟩,by decide⟩
  · refine ⟨true,fun x hx => ?_⟩
    simp only [h,GateOp.eval,List.any_eq_true]
    exact ⟨true,List.mem_map.mpr ⟨i,hi,hx⟩,rfl⟩

private theorem back_step {M P t : ℕ} (g : Gate) (hg : (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2)
    (d : ℕ) (Q : Finset ℕ) (F : Finset (Fin P)) (v : Fin P → Bool) (hb : F.card ≤ t) :
    ∃ R : Finset ℕ, ∃ A : Finset (Fin P), ∃ u : Fin P → Bool,
      F ⊆ A ∧ (∀ i ∈ F, u i = v i) ∧ A.card ≤ t ∧
      R.card + 2*A.card ≤ Q.card + 1 + 2*F.card ∧
      (A.card < t → ∀ i : Fin P, i ∉ A → M+i.val ∈ R → M+i.val ∈ Q) ∧
      ∀ x y : List Bool, x.length = d → y.length = d → matchBits M A u x →
        matchBits M A u y → agree R x y → agree Q (stepV g x) (stepV g y) := by
  classical
  by_cases hd : d ∈ Q
  · have he := Finset.card_erase_add_one hd
    by_cases hh : F.card < t ∧ ∃ i : Fin P, i ∉ F ∧ M+i.val ∈ g.inputs
    · obtain ⟨ht,i,hi,hig⟩ := hh
      obtain ⟨b,hb'⟩ := force_gate g hg.1 _ hig
      let u := Function.update v i b
      refine ⟨Q.erase d,insert i F,u,Finset.subset_insert ..,?_,?_,?_,?_,?_⟩
      · intro j hj
        have hn : j ≠ i := fun h => hi (h ▸ hj)
        exact Function.update_of_ne hn _ _
      · rw [Finset.card_insert_of_notMem hi]; omega
      · rw [Finset.card_insert_of_notMem hi]; omega
      · exact fun _ _ _ hm => Finset.mem_of_mem_erase hm
      · intro x y hx hy hmx hmy hxy j hj
        by_cases heq : j = d
        · subst j
          have hbx := hmx i (Finset.mem_insert_self ..)
          have hby' := hmy i (Finset.mem_insert_self ..)
          simp only [u,Function.update_self] at hbx hby'
          simp only [stepV,← hx,readNew]
          rw [hx,← hy,readNew,hb' _ hbx,hb' _ hby']
        · rw [stepV,stepV,readOther _ _ _ (by omega),readOther _ _ _ (by omega)]
          exact hxy j (Finset.mem_erase.mpr ⟨heq,hj⟩)
    · let R := Q.erase d ∪ g.inputs.toFinset
      refine ⟨R,F,v,by rfl,fun _ _ => rfl,hb,?_,?_,?_⟩
      · have h1 := Finset.card_union_le (Q.erase d) g.inputs.toFinset
        have h2 := List.toFinset_card_le g.inputs
        have h3 := hg.2
        dsimp [R]; omega
      · intro ht i hn hi
        rcases Finset.mem_union.mp hi with hm | hm
        · exact Finset.mem_of_mem_erase hm
        · exact (hh ⟨ht,i,hn,List.mem_toFinset.mp hm⟩).elim
      · intro x y hx hy _ _ hxy j hj
        by_cases heq : j = d
        · subst j
          have heq : g.inputs.map (fun i => x.getD i false) = g.inputs.map (fun i => y.getD i false) :=
            List.map_congr_left fun i hi => hxy i (Finset.mem_union_right _ (List.mem_toFinset.mpr hi))
          rw [stepV,stepV,← hx,readNew,hx,← hy,readNew,heq]
        · rw [stepV,stepV,readOther _ _ _ (by omega),readOther _ _ _ (by omega)]
          exact hxy j (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨heq,hj⟩))
  · refine ⟨Q,F,v,by rfl,fun _ _ => rfl,hb,by omega,fun _ _ _ h => h,?_⟩
    intro x y hx hy _ _ hxy j hj
    have hn : j ≠ d := fun h => hd (h ▸ hj)
    rw [stepV,stepV,readOther _ _ _ (by omega),readOther _ _ _ (by omega)]
    exact hxy j hj

private theorem backwards {M P t : ℕ} (gs : List Gate) (hg : ok gs)
    (Q : Finset ℕ) (F : Finset (Fin P)) (v : Fin P → Bool) (hb : F.card ≤ t) :
    ∃ R : Finset ℕ, ∃ A : Finset (Fin P), ∃ u : Fin P → Bool,
      F ⊆ A ∧ (∀ i ∈ F, u i = v i) ∧ A.card ≤ t ∧
      R.card + 2*A.card ≤ Q.card + gs.length + 2*F.card ∧
      (A.card < t → ∀ i : Fin P, i ∉ A → M+i.val ∈ R → M+i.val ∈ Q) ∧
      ∀ x y : List Bool, x.length = M+P → y.length = M+P → matchBits M A u x →
        matchBits M A u y → agree R x y → agree Q (run gs x) (run gs y) := by
  induction gs using List.reverseRecOn generalizing Q F v with
  | nil => exact ⟨Q,F,v,by rfl,fun _ _ => rfl,hb,by simp,fun _ _ _ h => h,fun _ _ _ _ _ _ h => h⟩
  | append_singleton gs g ih =>
    obtain ⟨R,A,u,hFA,hu,hAt,hc,hp,he⟩ := back_step g (hg g (by simp)) (M+P+gs.length) Q F v hb
    obtain ⟨R',A',u',hAA,hu',hAt',hc',hp',he'⟩ := ih (fun a ha => hg a (by simp [ha])) R A u hAt
    refine ⟨R',A',u',hFA.trans hAA,fun i hi => (hu' i (hFA hi)).trans (hu i hi),hAt',?_,?_,?_⟩
    · simp only [List.length_append,List.length_singleton]; omega
    · intro ht i hi hm
      have := Finset.card_le_card hAA
      exact hp (by omega) i (fun h => hi (hAA h)) (hp' ht i hi hm)
    · intro x y hx hy hmx hmy hxy
      rw [runAppend,runAppend]
      apply he (run gs x) (run gs y) (by simp [runLength,hx]) (by simp [runLength,hy])
      · intro i hi
        rw [runOld _ _ (by have := i.isLt; omega),hmx _ (hAA hi),hu' _ hi]
      · intro i hi
        rw [runOld _ _ (by have := i.isLt; omega),hmy _ (hAA hi),hu' _ hi]
      · exact he' x y hx hy hmx hmy hxy


private abbrev edges (w : ℕ) := w*(w-1)/2

private def cliqueP (k w : ℕ) (x : List Bool) :=
  ∃ K : Finset (Fin w), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, i.val < j.val →
    x.getD (edges j.val + i.val) false = true

private theorem clique_nat (k w : ℕ) (x : List Bool) : cliqueP k w x ↔
    ∃ K : Finset ℕ, K.card = k ∧ (∀ j ∈ K, j < w) ∧
      ∀ i ∈ K, ∀ j ∈ K, i < j → x.getD (edges j + i) false = true := by
  constructor
  · rintro ⟨K,hc,hK⟩
    refine ⟨K.map Fin.valEmbedding,by simpa using hc,?_,?_⟩
    · intro j hj
      obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hj
      exact j.isLt
    · intro i hi j hj
      obtain ⟨i,hiK,rfl⟩ := Finset.mem_map.mp hi
      obtain ⟨j,hjK,rfl⟩ := Finset.mem_map.mp hj
      exact hK i hiK j hjK
  · rintro ⟨K,hc,hb,hK⟩
    exact ⟨K.attachFin hb,by simpa using hc,fun i hi j hj => hK _ ((Finset.mem_attachFin hb).mp hi) _ ((Finset.mem_attachFin hb).mp hj)⟩

private theorem zero_tail (x : List Bool) (a j : ℕ) :
    (x ++ List.replicate a false).getD j false = x.getD j false := by
  by_cases hj : j < x.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default x _ (by omega)]
    simp only [List.getD_eq_getElem?_getD,List.getElem?_append,ite_eq_right hj,List.getElem?_replicate]
    split <;> rfl

private theorem lift_clique {k w m : ℕ} (hk : 2 ≤ k) (hm : w ≤ m) (x : List Bool) (hl : x.length = edges w)
    (d : ℕ) : cliqueP k m (x ++ List.replicate d false) ↔ cliqueP k w x := by
  rw [clique_nat,clique_nat]
  simp only [zero_tail]
  constructor
  · rintro ⟨K,hc,_,he⟩
    refine ⟨K,hc,?_,he⟩
    intro j hj
    have hne : K.Nonempty := ⟨j,hj⟩
    let u := K.max' hne
    have hu : u ∈ K := Finset.max'_mem .. 
    have hju : j ≤ u := Finset.le_max' K j hj 
    obtain ⟨v,hv,hvu⟩ := Finset.exists_mem_ne (s := K) (a := u) (by omega : 1 < K.card)
    have hvlt : v < u := lt_of_le_of_ne (Finset.le_max' K v hv) hvu
    have hx := he v hv u hu hvlt
    by_contra! hh
    have hm' := Nat.choose_le_choose 2 (hh.trans hju)
    simp only [Nat.choose_two_right] at hm'
    rw [List.getD_eq_default x _ (by dsimp [edges] at *; omega)] at hx
    contradiction
  · rintro ⟨K,hc,hb,he⟩
    exact ⟨K,hc,fun j hj => (hb j hj).trans_le hm,he⟩

private abbrev used (gs : List Gate) (out : ℕ) (j : ℕ) := out = j ∨ ∃ g ∈ gs, j ∈ g.inputs

private theorem used_congr (gs : List Gate) (out : ℕ) (x y : List Bool) (hl : x.length = y.length)
    (he : ∀ j, used gs out j → x.getD j false = y.getD j false) :
    (run gs x).getD out false = (run gs y).getD out false := by
  induction gs generalizing x y with
  | nil => exact he out (Or.inl rfl)
  | cons g gs ih =>
    have hv : g.inputs.map (fun i => x.getD i false) = g.inputs.map (fun i => y.getD i false) :=
      List.map_congr_left fun i hi => he i (Or.inr ⟨g,by simp,hi⟩)
    apply ih (x ++ [_]) (y ++ [_]) (by simp [hl])
    intro j hj
    by_cases h : j = x.length
    · subst j
      rw [readNew,hl,readNew,hv]
    · rw [readOther _ _ _ h,readOther _ _ _ (by omega)]
      apply he
      rcases hj with ho | ⟨a,ha,hi⟩
      · exact Or.inl ho
      · exact Or.inr ⟨a,by simp [ha],hi⟩

private def pad {P : ℕ} (B : Finset (Fin P)) := List.ofFn (fun i => decide (i ∈ B))

private theorem pad_count {P : ℕ} (B : Finset (Fin P)) : (pad B).count true = B.card := by
  simp [pad,List.count_ofFn]

private theorem pad_at {P M : ℕ} (B : Finset (Fin P)) (x : List Bool) (hl : x.length = M) (i : Fin P) :
    (x ++ pad B).getD (M+i.val) false = decide (i ∈ B) := by
  simp [List.getD_eq_getElem?_getD,hl,pad]

private theorem pad_other {P M : ℕ} (B T : Finset (Fin P)) (x : List Bool) (hl : x.length = M) (j : ℕ)
    (hj : ∀ i ∈ T, M+i.val ≠ j) : (x ++ pad (B ∪ T)).getD j false = (x ++ pad B).getD j false := by
  by_cases h : j < M
  · rw [List.getD_append _ _ _ _ (by omega),List.getD_append _ _ _ _ (by omega)]
  by_cases h' : j < M+P
  · let i : Fin P := ⟨j-M, by omega⟩
    have he : M+i.val = j := by dsimp [i]; omega
    have hn : i ∉ T := fun hm => hj i hm he
    rw [← he,pad_at _ _ hl,pad_at _ _ hl]
    simp [hn]
  · rw [List.getD_eq_default _ _ (by simp [pad,hl]; omega),List.getD_eq_default _ _ (by simp [pad,hl]; omega)]

private theorem restrict_circuit {M c P : ℕ} (hc : c ≤ M) (B : Finset (Fin P))
    (C : Circuit) (hm : MetaComplexity.Monotone2 C) :
    ∃ D : Circuit, MetaComplexity.Monotone2 D ∧ D.size = C.size + 2 ∧
      ∀ z : Fin c → Bool, D.eval (List.ofFn z) =
        C.eval ((List.ofFn z ++ List.replicate (M-c) false) ++ pad B) := by
  let x (z : Fin c → Bool) := (List.ofFn z ++ List.replicate (M-c) false) ++ pad B
  let y (z : Fin c → Bool) := List.ofFn z ++ [true,false]
  let f (j : ℕ) := if j < c then j else if j < M then c+1 else
    if h : j-M < P then if (⟨j-M,h⟩ : Fin P) ∈ B then c else c+1 else c+1
  have hx (z) : (x z).length = M+P := by simp [x,pad]; omega
  have hy (z) : (y z).length = c+2 := by simp [y]
  have hf (z : Fin c → Bool) (j : ℕ) : (y z).getD (f j) false = (x z).getD j false := by
    have hl : (List.ofFn z ++ List.replicate (M-c) false).length = M := by simp; omega
    have htrue : (y z).getD c false = true := by simp [y,List.getD_eq_getElem?_getD]
    have hfalse : (y z).getD (c+1) false = false := by simp [y,List.getD_eq_getElem?_getD]
    by_cases h : j < c
    · simp [y,x,f,h,List.getD_eq_getElem?_getD,List.getElem?_append]
    by_cases h' : j < M
    · rw [show f j = c+1 by simp [f,h,h'],hfalse]
      unfold x
      rw [List.getD_append _ _ _ _ (by omega),zero_tail,List.getD_eq_default _ _ (by simp; omega)]
    by_cases hp : j-M < P
    · let i : Fin P := ⟨j-M,hp⟩
      have he : M+i.val = j := by dsimp [i]; omega
      have he' := pad_at B _ hl i
      rw [he] at he'
      rw [show (x z).getD j false = decide (i ∈ B) from he']
      by_cases hi : i ∈ B <;> simp [f,h,h',hp,← show (⟨j-M,hp⟩ : Fin P) = i from rfl] at hi ⊢ <;> simp_all [i]
    · rw [show f j = c+1 by simp [f,h,h',hp],hfalse,List.getD_eq_default _ _ (by rw [hx]; omega)]
  obtain ⟨gs,o,hg,hs,he⟩ := simulate C.gates hm _ _ C.output f x y hx hy hf
  let g₁ : Gate := ⟨.and,[]⟩
  let g₂ : Gate := ⟨.or,[]⟩
  refine ⟨⟨g₁ :: g₂ :: gs,o⟩,?_,?_,?_⟩
  · intro g h
    rcases List.mem_cons.mp h with rfl | h
    · simp [g₁]
    · rcases List.mem_cons.mp h with rfl | h
      · simp [g₂]
      · exact hg g h
  · simp [Circuit.size,hs]
  · intro z
    change (run gs ((List.ofFn z ++ [true]) ++ [false])).getD o false = _
    rw [List.append_assoc]
    exact he z


private def correctAt {m k P e : ℕ} (C : Circuit) :=
  ∀ x : List Bool, x.length = edges m → ∀ B : Finset (Fin P), x.count true + B.card = e →
    (C.eval (x ++ pad B) = true ↔ cliqueP k m x)

private def floorAt (w k S : ℕ) :=
  ∀ D : Circuit, MetaComplexity.Monotone2 D →
    (∀ z : Fin (edges w) → Bool, D.eval (List.ofFn z) = true ↔ cliqueP k w (List.ofFn z)) →
    S+3 ≤ D.size

private theorem obstruction {m k P w e S : ℕ} (hk : 2 ≤ k) (hm : w ≤ m) (he : edges w ≤ e)
    (heP : e ≤ P) (floor' : floorAt w k S) (C : Circuit) (hmono : MetaComplexity.Monotone2 C)
    (hcor : correctAt (m := m) (k := k) (P := P) (e := e) C) (hs : C.size ≤ S)
    (F T : Finset (Fin P)) (v : Fin P → Bool) (hf : F.card ≤ min (e-edges w) (P-e))
    (ht : T.card = edges w) (hdis : Disjoint F T)
    (hignore : ∀ x : List Bool, x.length = edges m → ∀ B U : Finset (Fin P), U ⊆ T →
      (∀ i ∈ F, decide (i ∈ B) = v i) →
      C.eval (x ++ pad (B ∪ U)) = C.eval (x ++ pad B)) : False := by
  classical
  let pos := F.filter (fun i => v i = true)
  let neg := F.filter (fun i => v i = false)
  let avail := Finset.univ \ (T ∪ neg)
  have hpos : pos ⊆ avail := by
    intro i hi
    obtain ⟨hi,hv⟩ := Finset.mem_filter.mp hi
    simp [avail,neg,Finset.disjoint_left.mp hdis hi,hv]
  have hc1 : pos.card ≤ e-edges w := (Finset.card_filter_le ..).trans (hf.trans (min_le_left ..))
  have hc2 : e-edges w ≤ avail.card := by
    have hn : neg.card ≤ P-e := (Finset.card_filter_le ..).trans (hf.trans (min_le_right ..))
    have hle := Finset.card_union_le T neg
    simp only [avail,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
    omega
  obtain ⟨B,hposB,hBa,hBc⟩ := Finset.exists_subsuperset_card_eq hpos hc1 hc2
  have hvB (i : Fin P) (hi : i ∈ F) : decide (i ∈ B) = v i := by
    cases hv : v i with
    | false =>
      have hn : i ∉ B := fun hb => (Finset.mem_sdiff.mp (hBa hb)).2
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi,hv⟩))
      simp [hn]
    | true => simp [hposB (Finset.mem_filter.mpr ⟨hi,hv⟩ : i ∈ pos)]
  have hcM : edges w ≤ edges m := by simpa only [Nat.choose_two_right] using Nat.choose_le_choose 2 hm
  obtain ⟨D,hD,hsize,hval⟩ := restrict_circuit hcM B C hmono
  have hfloor := floor' D hD (by
    intro z
    let x := List.ofFn z ++ List.replicate (edges m - edges w) false
    have hx : x.length = edges m := by simp [x]; omega
    have hz : (List.ofFn z).count true ≤ edges w := by simpa using List.count_le_length (a := true) (l := List.ofFn z)
    obtain ⟨U,hUT,hUc⟩ := Finset.exists_subset_card_eq (s := T) (n := edges w - (List.ofFn z).count true) (by omega)
    have hBU : Disjoint B U := Finset.disjoint_left.mpr fun i hi hu =>
      (Finset.mem_sdiff.mp (hBa hi)).2 (Finset.mem_union_left _ (hUT hu))
    have hct : x.count true + (B ∪ U).card = e := by
      rw [Finset.card_union_of_disjoint hBU,hBc,hUc]
      have hz0 : (List.replicate (edges m - edges w) false).count true = 0 := by simp [List.count_replicate]
      simp only [x,List.count_append,hz0,Nat.add_zero]
      omega
    rw [hval z,← hignore x hx B U hUT hvB]
    exact (hcor x hx _ hct).trans (lift_clique hk hm _ List.length_ofFn _))
  omega

private theorem first {m k P w e S : ℕ} (hk : 2 ≤ k) (hm : w ≤ m) (he : edges w ≤ e)
    (heP : e ≤ P) (floor' : floorAt w k S) (C : Circuit) (hmono : MetaComplexity.Monotone2 C)
    (hcor : correctAt (m := m) (k := k) (P := P) (e := e) C) (hs : C.size ≤ S) :
    P-edges w+1 ≤ (Finset.univ.filter (fun i : Fin P => used C.gates C.output (edges m+i.val))).card := by
  classical
  by_contra! h
  let Q := Finset.univ.filter (fun i : Fin P => used C.gates C.output (edges m+i.val))
  have hq : Q.card < P-edges w+1 := h
  obtain ⟨T,hT,hTc⟩ := Finset.exists_subset_card_eq (s := Finset.univ \ Q) (n := edges w) (by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]; omega)
  apply obstruction hk hm he heP floor' C hmono hcor hs ∅ T (fun _ => false) (by simp) hTc (by simp)
  intro x hx B U hU _
  apply used_congr
  · simp [pad]
  · intro j hj
    apply pad_other B U x hx
    intro i hi heq
    exact (Finset.mem_sdiff.mp (hT (hU hi))).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,heq ▸ hj⟩)

private theorem second {m k P w e S : ℕ} (hk : 2 ≤ k) (hm : w ≤ m) (he : edges w ≤ e)
    (heP : e ≤ P) (floor' : floorAt w k S) (C : Circuit) (hmono : MetaComplexity.Monotone2 C)
    (hcor : correctAt (m := m) (k := k) (P := P) (e := e) C) :
    min (S+1) (P-edges w+min (e-edges w) (P-e)) ≤ C.size := by
  classical
  by_contra! hh
  let t := min (e-edges w) (P-e)
  have hs : C.size ≤ S := by omega
  have hsize : C.gates.length < P-edges w+t := by change C.size < _; omega
  obtain ⟨R,A,v,_,_,hAt,hc,hp,hagree⟩ := backwards (M := edges m) (t := t) C.gates hmono {C.output}
    (∅ : Finset (Fin P)) (fun _ => false) (by simp)
  let live := Finset.univ.filter (fun i : Fin P => edges m+i.val ∈ R)
  let ban := A ∪ live
  have hban : ban.card ≤ P-edges w := by
    by_cases ht : A.card = t
    · have hl : live.card ≤ R.card := Finset.card_le_card_of_injOn (fun i : Fin P => edges m+i.val)
        (fun _ hi => (Finset.mem_filter.mp hi).2) (fun _ _ _ _ he => Fin.ext (Nat.add_left_cancel he))
      have hle := Finset.card_union_le A live
      simp only [Finset.card_singleton,Finset.card_empty,Nat.mul_zero,Nat.add_zero] at hc
      dsimp [ban]; omega
    · have hl : (live \ A).card ≤ 1 := by
        apply Finset.card_le_one_iff.mpr
        intro i j hi hj
        obtain ⟨hi,hni⟩ := Finset.mem_sdiff.mp hi
        obtain ⟨hj,hnj⟩ := Finset.mem_sdiff.mp hj
        have h1 := hp (by omega) i hni (Finset.mem_filter.mp hi).2
        have h2 := hp (by omega) j hnj (Finset.mem_filter.mp hj).2
        simp only [Finset.mem_singleton] at h1 h2
        exact Fin.ext (by omega)
      have heq : ban = A ∪ (live \ A) := by ext; simp [ban]
      rw [heq]
      have hle := Finset.card_union_le A (live \ A)
      dsimp [t] at *
      omega
  obtain ⟨T,hT,hTc⟩ := Finset.exists_subset_card_eq (s := Finset.univ \ ban) (n := edges w) (by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]; omega)
  have hdis : Disjoint A T := Finset.disjoint_left.mpr fun _ hi hj =>
    (Finset.mem_sdiff.mp (hT hj)).2 (Finset.mem_union_left _ hi)
  apply obstruction hk hm he heP floor' C hmono hcor hs A T v hAt hTc hdis
  intro x hx B U hU hv
  apply hagree _ _ (by simp [pad,hx]) (by simp [pad,hx]) _ _ _ C.output (by simp)
  · intro i hi
    rw [pad_at _ _ hx]
    simpa [show i ∉ U from fun hu => Finset.disjoint_left.mp hdis hi (hU hu)] using hv i hi
  · intro i hi
    rw [pad_at _ _ hx,hv i hi]
  · intro j hj
    apply pad_other B U x hx
    intro i hi heq
    exact (Finset.mem_sdiff.mp (hT (hU hi))).2 (Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,heq ▸ hj⟩ : i ∈ live))

end PEqualNP.Outside.L_meta_171422

theorem PEqualNP.Outside.L_meta_171422 : ∀ (m k P w₀ e S : ℕ),
  let M := m * (m - 1) / 2
  let c₀ := w₀ * (w₀ - 1) / 2
  let clqOn : ℕ → List Bool → Bool := fun w l =>
    decide (∃ K : Finset (Fin w), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) →
      l.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)
  let levelOK : PEqualNP.CircuitLowerBounds.Circuit → Prop := fun C =>
    PEqualNP.MetaComplexity.Monotone2 C ∧
      ∀ (x : Fin M → Bool) (y : Fin P → Bool), (List.ofFn x ++ List.ofFn y).count true = e →
        C.eval (List.ofFn x ++ List.ofFn y) = clqOn m (List.ofFn x)
  2 ≤ k → k ≤ w₀ → w₀ ≤ m → M ≤ P → c₀ ≤ e → e ≤ P →
  (∀ D : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 D →
    (∀ z : Fin c₀ → Bool, D.eval (List.ofFn z) = clqOn w₀ (List.ofFn z)) → S + 3 ≤ D.size) →
  (∀ C, levelOK C → C.size ≤ S →
    P - c₀ + 1 ≤ (Finset.univ.filter (fun i : Fin P =>
      C.output = M + (i : ℕ) ∨ ∃ g ∈ C.gates, M + (i : ℕ) ∈ g.inputs)).card) ∧
  (∀ C, levelOK C → min (S + 1) (P - c₀ + min (e - c₀) (P - e)) ≤ C.size) := by
  classical
  intro m k P w e S M c clqOn levelOK hk _ hm _ he heP hfloor
  have hf : L_meta_171422.floorAt w k S := by
    intro D hD hcor
    apply hfloor D hD
    intro z
    apply Bool.eq_iff_iff.mpr
    simpa [clqOn,L_meta_171422.cliqueP,L_meta_171422.edges] using hcor z
  have hc (C : CircuitLowerBounds.Circuit) (h : levelOK C) :
      L_meta_171422.correctAt (m := m) (k := k) (P := P) (e := e) C := by
    intro x hx B hct
    let z : Fin M → Bool := fun i => x[i.val]'(by rw [hx]; exact i.isLt)
    have hzx : List.ofFn z = x := by
      apply List.ext_getElem
      · simpa [M] using hx.symm
      · simp [z]
    have hh := h.2 z (fun i => decide (i ∈ B)) (by
      rw [hzx,List.count_append]
      exact (L_meta_171422.pad_count B) ▸ hct)
    rw [hzx] at hh
    change C.eval (x ++ List.ofFn _) = _ at hh
    change C.eval (x ++ List.ofFn _) = true ↔ _
    rw [hh]
    simp [clqOn,L_meta_171422.cliqueP,L_meta_171422.edges]
  exact ⟨fun C h hs => L_meta_171422.first hk hm he heP hf C h.1 (hc C h) hs,
    fun C h => L_meta_171422.second hk hm he heP hf C h.1 (hc C h)⟩
