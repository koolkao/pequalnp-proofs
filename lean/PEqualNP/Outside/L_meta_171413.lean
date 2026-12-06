import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171413

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def stepWire (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private lemma foldl_stepWire_length (gs : List Gate) (w : List Bool) :
    (gs.foldl stepWire w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih]
    simp [stepWire]
    omega

private lemma foldl_stepWire_getD_lt (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (gs.foldl stepWire w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    rw [List.foldl_cons]
    have hlt : i < (stepWire w g).length := by simp [stepWire]; omega
    rw [ih (stepWire w g) hlt]
    simp [stepWire, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma getD_ge_false (w : List Bool) (i : ℕ) (hi : w.length ≤ i) :
    w.getD i false = false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]

private lemma foldl_stepWire_getD_gate (gs : List Gate) (w : List Bool) (j : ℕ)
    (hj : j < gs.length) :
    (gs.foldl stepWire w).getD (w.length + j) false =
      (gs[j]).op.eval ((gs[j]).inputs.map fun i =>
        if i < w.length + j then (gs.foldl stepWire w).getD i false else false) := by
  induction gs generalizing w j with
  | nil => simp at hj
  | cons g gs ih =>
    rw [List.foldl_cons]
    cases j with
    | zero =>
      have h1 : w.length < (stepWire w g).length := by simp [stepWire]
      rw [Nat.add_zero, foldl_stepWire_getD_lt gs (stepWire w g) w.length h1]
      simp only [List.getElem_cons_zero]
      have h2 : (stepWire w g).getD w.length false =
          g.op.eval (g.inputs.map fun i => w.getD i false) := by
        simp [stepWire, List.getD_eq_getElem?_getD]
      rw [h2]
      congr 1
      apply List.map_congr_left
      intro i _
      by_cases hi : i < w.length
      · simp only [hi, ↓reduceIte]
        rw [foldl_stepWire_getD_lt gs (stepWire w g) i (by simp [stepWire]; omega)]
        simp [stepWire, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
      · simp only [hi, ↓reduceIte]
        exact getD_ge_false w i (by omega)
    | succ j =>
      have hj' : j < gs.length := by simpa using hj
      have key := ih (stepWire w g) j hj'
      have hl : (stepWire w g).length = w.length + 1 := by simp [stepWire]
      rw [hl] at key
      have e : w.length + (j + 1) = w.length + 1 + j := by omega
      simp only [List.getElem_cons_succ]
      rw [e]
      exact key

private def wireVal (n : ℕ) (C : Circuit) (x : Fin n → Bool) (u : ℕ) : Bool :=
  (C.wires (List.ofFn x)).getD u false

private lemma eval_eq_wireVal (n : ℕ) (C : Circuit) (x : Fin n → Bool) :
    C.eval (List.ofFn x) = wireVal n C x C.output := rfl

private lemma wires_eq_foldl (C : Circuit) (x : List Bool) :
    C.wires x = C.gates.foldl stepWire x := rfl

private lemma wireVal_input {n : ℕ} (C : Circuit) (x : Fin n → Bool) {u : ℕ} (hu : u < n) :
    wireVal n C x u = x ⟨u, hu⟩ := by
  unfold wireVal
  rw [wires_eq_foldl]
  have hlen : (List.ofFn x).length = n := List.length_ofFn
  rw [foldl_stepWire_getD_lt C.gates (List.ofFn x) u (by omega)]
  simp [List.getD_eq_getElem?_getD, hu]

private lemma wireVal_ge {n : ℕ} (C : Circuit) (x : Fin n → Bool) {u : ℕ}
    (hu : n + C.gates.length ≤ u) : wireVal n C x u = false := by
  unfold wireVal
  rw [wires_eq_foldl]
  apply getD_ge_false
  rw [foldl_stepWire_length, List.length_ofFn]
  exact hu

private lemma wireVal_gate {n : ℕ} (C : Circuit) (x : Fin n → Bool) (k : Fin C.gates.length) :
    wireVal n C x (n + k.val) =
      (C.gates[k.val]).op.eval ((C.gates[k.val]).inputs.map fun a =>
        if a < n + k.val then wireVal n C x a else false) := by
  unfold wireVal
  rw [wires_eq_foldl]
  have hlen : (List.ofFn x).length = n := List.length_ofFn
  have h := foldl_stepWire_getD_gate C.gates (List.ofFn x) k.val k.isLt
  rwa [hlen] at h

private abbrev Fn (n : ℕ) := (Fin n → Bool) → Bool
private def act {n} (p : Equiv.Perm (Fin n)) (f : Fn n) : Fn n := fun x => f (x ∘ p)
private def proj {n} (i : Fin n) : Fn n := fun x => x i
private def V {n} (gs : List Gate) (w : ℕ) : Fn n := fun x => wireVal n ⟨gs,0⟩ x w

private def Basis (o : GateOp) := o ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)
private def Normal (n : ℕ) (gs : List Gate) :=
  ∀ j : Fin gs.length, (∀ r ∈ gs[j.val].inputs, r < n+j.val) ∧ Basis gs[j.val].op ∧
    (gs[j.val].op = GateOp.not → gs[j.val].inputs.length = 1)

private def Lift {n} (gs : List Gate) (p : Equiv.Perm (Fin n)) (σ : ℕ → ℕ) :=
  (∀ i : Fin n, σ i = p i) ∧
  (∀ w < n+gs.length, σ w < n+gs.length) ∧
  (∀ a < n+gs.length, ∀ b < n+gs.length, σ a = σ b → a = b) ∧
  (∀ j : Fin gs.length, ∃ k : Fin gs.length, σ (n+j.val) = n+k.val ∧
    gs[k.val].op = gs[j.val].op ∧ gs[k.val].inputs.toFinset = gs[j.val].inputs.toFinset.image σ)

private def Built {n} (G : Set (Equiv.Perm (Fin n))) (b : ℕ) (A : Finset (Fn n)) :=
  ∃ (gs : List Gate) (code : Fn n → ℕ), gs.length ≤ b ∧ Normal n gs ∧
    (∀ f ∈ A, code f < n+gs.length ∧ V gs (code f) = f) ∧
    ∀ p ∈ G, ∃ σ, Lift gs p σ ∧ ∀ f ∈ A, act p f ∈ A ∧ σ (code f) = code (act p f)

private theorem V_keep {n} (gs more : List Gate) {w : ℕ} (hw : w < n+gs.length) :
    @V n (gs++more) w = V gs w := by
  funext x
  change ((gs++more).foldl stepWire (List.ofFn x)).getD w false = _
  rw [List.foldl_append, foldl_stepWire_getD_lt]
  · rfl
  · simpa only [foldl_stepWire_length,List.length_ofFn] using hw

private theorem singleRule {n} (gs : List Gate) (j : Fin gs.length)
    (h : ∀ r ∈ gs[j.val].inputs, r < n+j.val) (x : Fin n → Bool) :
    V gs (n+j.val) x = gs[j.val].op.eval (gs[j.val].inputs.map (fun a => V gs a x)) := by
  have e := wireVal_gate (C := ⟨gs,0⟩) x j
  refine e.trans (congrArg _ (List.map_congr_left ?_))
  exact fun a ha => ite_eq_left (h a ha)

private theorem act_inj {n} (p : Equiv.Perm (Fin n)) : Function.Injective (act p) := by
  intro f g e
  funext x
  have h := congrFun e (x ∘ p.symm)
  simpa [act,Function.comp_assoc] using h

private theorem base {n} (G : Set (Equiv.Perm (Fin n))) :
    Built G 0 (Finset.univ.image (@proj n)) := by
  classical
  let code (f : Fn n) := if h : ∃ i : Fin n, proj i = f then h.choose.val else 0
  have co (i : Fin n) : code (proj i) = i.val := by
    have h : ∃ j : Fin n, proj j = proj i := ⟨i,rfl⟩
    simp only [code, dite_eq_left h]
    have hh := congrFun h.choose_spec (fun j => decide (j = i))
    simpa [proj] using congrArg Fin.val (show h.choose = i by simpa [proj] using hh)
  refine ⟨[],code,by simp,fun j => Fin.elim0 j,?_,?_⟩
  · intro f hf
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf
    rw [co]
    exact ⟨by simp,funext (fun x => wireVal_input _ _ i.isLt)⟩
  · intro p _
    let σ (w : ℕ) := if h : w < n then (p ⟨w,h⟩).val else w
    have hσ (i : Fin n) : σ i.val = (p i).val := by simp [σ,i.isLt]
    refine ⟨σ,⟨hσ,?_,?_,fun j => Fin.elim0 j⟩,?_⟩
    · intro w hw
      simp [σ,show w<n by simpa using hw]
    · intro a ha b hb eqn
      simp only [List.length_nil,Nat.add_zero] at ha hb
      simp only [σ,ha,hb,↓reduceDIte] at eqn
      exact congrArg Fin.val (p.injective (Fin.ext eqn))
    · intro f hf
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf
      change proj (p i) ∈ _ ∧ _ = code (proj (p i))
      exact ⟨Finset.mem_image_of_mem _ (by simp),by rw [co,co,hσ]⟩

private theorem layer {n b} {G : Set (Equiv.Perm (Fin n))} {A T : Finset (Fn n)}
    (H : Built G b A) (o : GateOp) (ho : Basis o)
    (deps : Fn n → Finset (Fn n)) (hsub : ∀ f ∈ T, deps f ⊆ A)
    (hl : ∀ f ∈ T, o = GateOp.not → (deps f).card = 1)
    (he : ∀ f ∈ T, ∀ x, o.eval ((deps f).toList.map (fun g => g x)) = f x)
    (ht : ∀ p ∈ G, ∀ f ∈ T, act p f ∈ T)
    (hd : ∀ p ∈ G, ∀ f ∈ T, deps (act p f) = (deps f).image (act p)) :
    Built G (b+T.card) (A ∪ T) := by
  classical
  obtain ⟨gs,c,hb,hn,hv,hG⟩ := H
  let m := n+gs.length
  let idx := T.equivFin
  let gt (f : Fn n) : Gate := ⟨o,(deps f).toList.map c⟩
  let more := List.ofFn (fun j => gt (idx.symm j).val)
  have len : more.length = T.card := List.length_ofFn
  let ts := gs ++ more
  have lent : ts.length = gs.length + T.card := by simp [ts,len]
  let code (f : Fn n) := if h : f ∈ T then m + (idx ⟨f,h⟩).val else c f
  have cg {f : Fn n} (h : f ∈ T) : code f = m+(idx ⟨f,h⟩).val := by simp [code,h]
  have ent (j : Fin ts.length) (h : gs.length ≤ j.val) :
      ts[j.val] = gt (idx.symm ⟨j.val-gs.length,by have := j.isLt; omega⟩).val := by
    simp [ts, List.getElem_append_right h, more]
  have old (j : Fin ts.length) (h : j.val < gs.length) : ts[j.val] = gs[j.val] :=
    List.getElem_append_left h
  have bound {f} (hf : f ∈ T) {r} (hr : r ∈ (gt f).inputs) : r < m := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
    exact (hv a (hsub f hf (Finset.mem_toList.mp ha))).1
  have norm : Normal n ts := by
    intro j
    by_cases h : j.val < gs.length
    · rw [old j h]
      exact hn ⟨_,h⟩
    rw [ent j (by omega)]
    have hf := (idx.symm ⟨j.val-gs.length,by have := j.isLt; omega⟩).property
    refine ⟨fun r hr => (bound hf hr).trans_le (by dsimp [m]; omega), ho,?_⟩
    simpa [gt] using hl _ hf
  refine ⟨ts,code,by omega,norm,?_,?_⟩
  · intro f hf
    by_cases ht' : f ∈ T
    · rw [cg ht']
      let j := idx ⟨f,ht'⟩
      let k : Fin ts.length := ⟨gs.length+j.val,by have := j.isLt; omega⟩
      have hk : ts[k.val] = gt f := by
        rw [ent k (by dsimp [k]; omega)]
        simp [k,j]
      refine ⟨by have := j.isLt; change m+j.val < _; dsimp [m]; omega,?_⟩
      funext x
      change V ts (m+j.val) x = _
      rw [show m+j.val = n+k.val by dsimp [m,k]; omega,singleRule ts k (norm k).1,hk]
      apply Eq.trans _ (he f ht' x)
      apply congrArg o.eval
      simp only [gt,List.map_map]
      apply List.map_congr_left
      intro a ha
      obtain ⟨h₁,h₂⟩ := hv a (hsub f ht' (Finset.mem_toList.mp ha))
      exact congrFun ((V_keep gs more h₁).trans h₂) x
    · have ha := (Finset.mem_union.mp hf).resolve_right ht'
      obtain ⟨h₁,h₂⟩ := hv _ ha
      simp only [code, dite_eq_right ht']
      exact ⟨by omega,(V_keep gs more h₁).trans h₂⟩
  · intro p hp
    obtain ⟨σ,hs,hc⟩ := hG p hp
    have onto : T.image (act p) = T := Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.mpr (ht p hp)) (by rw [Finset.card_image_of_injective _ (act_inj _)])
    have iffT (f : Fn n) : act p f ∈ T ↔ f ∈ T := by
      constructor
      · intro hh
        rw [← onto] at hh
        obtain ⟨a,ha,eqn⟩ := Finset.mem_image.mp hh
        exact act_inj _ eqn ▸ ha
      · exact ht p hp f
    let perm (j : Fin T.card) := idx ⟨act p (idx.symm j).val, ht p hp _ (idx.symm j).property⟩
    have ip : Function.Injective perm := by
      intro i j e
      have hh := congrArg Subtype.val (idx.injective e)
      exact idx.symm.injective (Subtype.ext (act_inj _ hh))
    let τ (w : ℕ) := if h : w < m then σ w else if h' : w-m < T.card then
      m+(perm ⟨w-m,h'⟩).val else w
    have tOld {w} (h : w < m) : τ w = σ w := by simp [τ,h]
    have tNew (j : Fin T.card) : τ (m+j.val) = m+(perm j).val := by simp [τ,j.isLt]
    have bnd {w} (h : w < m) : σ w < m := hs.2.1 _ h
    have spl {w} (h : w < n+ts.length) (h' : ¬w<m) :
        ∃ j : Fin T.card, w = m+j.val := by
      dsimp [m] at *
      exact ⟨⟨w-(n+gs.length),by omega⟩,by simp; omega⟩
    refine ⟨τ,⟨fun i => (tOld (by dsimp [m]; omega)).trans (hs.1 i),?_,?_,?_⟩,?_⟩
    · intro w hw
      by_cases h : w<m
      · rw [tOld h]; have := bnd h; dsimp [m] at *; omega
      obtain ⟨j,rfl⟩ := spl hw h
      rw [tNew]; have := (perm j).isLt; dsimp [m]; omega
    · intro a ha b hb' e
      by_cases h₁ : a<m <;> by_cases h₂ : b<m
      · exact hs.2.2.1 _ h₁ _ h₂ (by simpa only [tOld h₁,tOld h₂] using e)
      · obtain ⟨j,rfl⟩ := spl hb' h₂
        rw [tOld h₁,tNew] at e
        have := bnd h₁; omega
      · obtain ⟨j,rfl⟩ := spl ha h₁
        rw [tOld h₂,tNew] at e
        have := bnd h₂; omega
      · obtain ⟨i,rfl⟩ := spl ha h₁
        obtain ⟨j,rfl⟩ := spl hb' h₂
        rw [tNew,tNew] at e
        have hh := ip (Fin.ext (Nat.add_left_cancel e))
        rw [hh]
    · intro j
      by_cases hj : j.val < gs.length
      · obtain ⟨k,heq,hop,hread⟩ := hs.2.2.2 ⟨_,hj⟩
        let l : Fin ts.length := ⟨k.val,by have := k.isLt; omega⟩
        refine ⟨l,(tOld (by dsimp [m]; omega)).trans heq,?_,?_⟩
        · rw [old j hj,old l k.isLt]; exact hop
        rw [old j hj,old l k.isLt,hread]
        apply Finset.image_congr
        intro r hr
        exact (tOld ((hn ⟨_,hj⟩).1 _ (List.mem_toFinset.mp hr) |>.trans_le (by dsimp [m]; omega))).symm
      · let i : Fin T.card := ⟨j.val-gs.length,by have := j.isLt; omega⟩
        let k : Fin ts.length := ⟨gs.length+(perm i).val,by have := (perm i).isLt; omega⟩
        have hi : n+j.val = m+i.val := by dsimp [m,i]; omega
        refine ⟨k,by rw [hi,tNew]; dsimp [m,k]; omega,?_,?_⟩
        · rw [ent j (by omega),ent k (by dsimp [k]; omega)]
        rw [ent j (by omega),ent k (by dsimp [k]; omega)]
        change ((deps _).toList.map c).toFinset = ((deps _).toList.map c).toFinset.image τ
        have mapSet (D : Finset (Fn n)) : (D.toList.map c).toFinset = D.image c := by
          ext w; simp
        simp only [mapSet, Finset.image_image]
        change (deps (idx.symm ⟨gs.length+(perm i).val-gs.length,_⟩).val).image c = _
        simp only [Nat.add_sub_cancel_left, Fin.eta, perm, Equiv.symm_apply_apply]
        rw [hd p hp _ (idx.symm i).property,Finset.image_image]
        apply Finset.image_congr
        intro a ha
        have hm := hsub _ (idx.symm i).property ha
        exact ((tOld (hv a hm).1).trans (hc a hm).2).symm
    · intro f hf
      by_cases h : f ∈ T
      · have ht' := ht p hp f h
        refine ⟨Finset.mem_union_right _ ht',?_⟩
        rw [cg h,cg ht',tNew]
        simp [perm]
      · obtain ⟨h₁,h₂⟩ := hc f ((Finset.mem_union.mp hf).resolve_right h)
        have hf' := (Finset.mem_union.mp hf).resolve_right h
        refine ⟨Finset.mem_union_left _ h₁,?_⟩
        simp only [code, dite_eq_right h,dite_eq_right (mt (iffT f).mp h), tOld (hv f hf').1, h₂]

private def Closed {n} (G : Set (Equiv.Perm (Fin n))) (T : Finset (Fn n)) :=
  ∀ p ∈ G, ∀ f ∈ T, act p f ∈ T

private theorem closed_built {n b G A} (H : @Built n G b A) : Closed G A := by
  obtain ⟨_,_,_,_,_,hg⟩ := H
  intro p hp f hf
  obtain ⟨_,_,ha⟩ := hg p hp
  exact (ha _ hf).1

private theorem image_closed {n G T} (h : @Closed n G T) {p} (hp : p ∈ G) :
    T.image (act p) = T := by
  classical
  exact Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr (h p hp))
    (by rw [Finset.card_image_of_injective _ (act_inj _)])

private def Covers {n} (d : Bool) (f a : Fn n) := ∀ x, a x = d → f x = d

private theorem covers_act {n} {d} (p : Equiv.Perm (Fin n)) (f a : Fn n) :
    Covers d (act p f) (act p a) ↔ Covers d f a := by
  constructor
  · intro h x hx
    have h' := h (x ∘ p.symm)
    exact (show a x = d → f x = d by simpa [act,Function.comp_assoc] using h') hx
  · exact fun h x => h (x ∘ p)

private theorem combine {n b G A T} (H : @Built n G b A) (d : Bool) (ht : Closed G T)
    (hx : ∀ f ∈ T, ∀ x, f x = d → ∃ a ∈ A, Covers d f a ∧ a x = d) :
    Built G (b+T.card) (A ∪ T) := by
  classical
  let deps (f : Fn n) := A.filter (Covers d f)
  let o := if d then GateOp.or else GateOp.and
  refine layer H o (by cases d <;> simp [o,Basis]) deps (fun _ _ => Finset.filter_subset _ _)
    (by cases d <;> simp [o]) ?_ ht ?_
  · intro f hf x
    have hh : f x = d ↔ ∃ a ∈ deps f, a x = d := by
      constructor
      · intro h
        obtain ⟨a,ha,hc,hd⟩ := hx f hf x h
        exact ⟨a,Finset.mem_filter.mpr ⟨ha,hc⟩,hd⟩
      · rintro ⟨a,ha,h⟩
        exact (Finset.mem_filter.mp ha).2 x h
    cases d
    · apply Bool.eq_iff_iff.mpr
      have h' := not_congr hh
      simpa [o,GateOp.eval,List.all_eq_true] using h'.symm
    · apply Bool.eq_iff_iff.mpr
      simpa [o,GateOp.eval,List.any_eq_true] using hh.symm
  · intro p hp f _
    ext a
    simp only [deps, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨ha,hc⟩
      rw [← image_closed (closed_built H) hp] at ha
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ha
      exact ⟨z,⟨hz,(covers_act p _ _).mp hc⟩,rfl⟩
    · rintro ⟨z,⟨hz,hc⟩,rfl⟩
      exact ⟨closed_built H _ hp _ hz,(covers_act p _ _).mpr hc⟩

private def negF {n} (f : Fn n) : Fn n := fun x => !f x

private theorem negatives {n b G A T} (H : @Built n G b A) (hs : T ⊆ A) (ht : Closed G T) :
    Built G (b+(T.image negF).card) (A ∪ T.image negF) := by
  classical
  have nn (f : Fn n) : negF (negF f) = f := by funext x; simp [negF]
  apply layer H GateOp.not (by simp [Basis]) (fun f => {negF f})
  · intro f hf
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hf
    simpa [nn] using hs ha
  · simp
  · intro f _ x
    simp [GateOp.eval,negF]
  · intro p hp f hf
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hf
    exact Finset.mem_image.mpr ⟨act p a,ht _ hp _ ha,rfl⟩
  · intro p _ f _; simp only [Finset.image_singleton]; rfl

private theorem weaken {n b b' G A} (H : @Built n G b A) (hle : b ≤ b') : Built G b' A := by
  obtain ⟨gs,c,hg,h⟩ := H
  exact ⟨gs,c,hg.trans hle,h⟩

private def family {n} {I : Type} [Fintype I] (f : I → Fn n) := Finset.univ.image f

private theorem inFamily {n} {I : Type} [Fintype I] (f : I → Fn n) (i : I) : f i ∈ family f :=
  Finset.mem_image_of_mem _ (Finset.mem_univ _)

private def Agrees {n} {I : Type} (G : Set (Equiv.Perm (Fin n))) (f : I → Fn n) :=
  ∀ p ∈ G, ∀ i, ∃ j, act p (f i) = f j

private theorem clFamily {n I G} [Fintype I] {f : I → Fn n} (hh : Agrees G f) :
    Closed G (family f) := by
  intro p hp g hg
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hg
  obtain ⟨j,he⟩ := hh _ hp i
  rw [he]; exact inFamily f j

private theorem batch {n b G A I} [Fintype I] (H : @Built n G b A) (d : Bool)
    (f : I → Fn n) (hc : Agrees G f) (D : I → Finset (Fn n))
    (ha : ∀ i, D i ⊆ A) (hf : ∀ i x, f i x = d ↔ ∃ a ∈ D i, a x = d) :
    ∃ B, Built G (b+Fintype.card I) B ∧ A ⊆ B ∧ ∀ i, f i ∈ B := by
  classical
  have hh := combine H d (clFamily hc) (by
    intro g hg x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨a,hh,he⟩ := (hf i x).mp hx
    exact ⟨a,ha i hh,fun y hy => (hf i y).mpr ⟨a,hh,hy⟩,he⟩)
  refine ⟨_,weaken hh (Nat.add_le_add_left ?_ _),Finset.subset_union_left,fun i =>
    Finset.mem_union_right _ (inFamily _ i)⟩
  exact Finset.card_image_le.trans (by simp)

private theorem batchNeg {n b G A I} [Fintype I] (H : @Built n G b A) (f : I → Fn n)
    (hc : Agrees G f) (ha : ∀ i, f i ∈ A) :
    ∃ B, Built G (b+Fintype.card I) B ∧ A ⊆ B ∧ ∀ i, negF (f i) ∈ B := by
  have hs : family f ⊆ A := Finset.image_subset_iff.mpr (fun i _ => ha i)
  have hh := negatives H hs (clFamily hc)
  refine ⟨_,weaken hh (Nat.add_le_add_left ?_ _),Finset.subset_union_left,fun i =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (inFamily _ i))⟩
  exact Finset.card_image_le.trans (Finset.card_image_le.trans (by simp))

private def conjF {n} (s : Finset (Fn n)) : Fn n := fun x => decide (∀ f ∈ s, f x = true)
private def disjF {n} (s : Finset (Fn n)) : Fn n := fun x => decide (∃ f ∈ s, f x = true)

private theorem andBatch {n b G A I} [Fintype I] (H : @Built n G b A)
    (D : I → Finset (Fn n)) (hc : Agrees G (fun i => conjF (D i))) (ha : ∀ i, D i ⊆ A) :
    ∃ B, Built G (b+Fintype.card I) B ∧ A ⊆ B ∧ ∀ i, conjF (D i) ∈ B :=
  batch H false _ hc D ha (by classical simp [conjF])

private theorem orBatch {n b G A I} [Fintype I] (H : @Built n G b A)
    (D : I → Finset (Fn n)) (hc : Agrees G (fun i => disjF (D i))) (ha : ∀ i, D i ⊆ A) :
    ∃ B, Built G (b+Fintype.card I) B ∧ A ⊆ B ∧ ∀ i, disjF (D i) ∈ B :=
  batch H true _ hc D ha (by simp [disjF])

private def Fixed {n} (G : Set (Equiv.Perm (Fin n))) (f : Fn n) := ∀ p ∈ G, act p f = f

private theorem singletonAgree {n G} {f : Fn n} (h : Fixed G f) : Agrees G (fun _ : Unit => f) :=
  fun p hp _ => ⟨(),h p hp⟩
private def maj (a b c : Bool) := (a && b) || (b && c) || (c && a)
private def median {I : Type} (a b c : I → Bool) := fun i => maj (a i) (b i) (c i)

private def Closed3 {I : Type} (R : (I → Bool) → Prop) :=
  ∀ a b c, R a → R b → R c → R (median a b c)

private def Fits {I : Type} (a : I → Bool) (l : I × Bool) := a l.1 = l.2
private def Proj2 {I : Type} (R : (I → Bool) → Prop) (l m : I × Bool) :=
  ∃ a, R a ∧ Fits a l ∧ Fits a m

private theorem glue {I : Type} {R : (I → Bool) → Prop} (hr : Closed3 R)
    (a b c : I × Bool) (h : ∀ i ∈ [a,b,c], ∀ j ∈ [a,b,c], Proj2 R i j) :
    ∃ x, R x ∧ Fits x a ∧ Fits x b ∧ Fits x c := by
  obtain ⟨x,hx,hxa,hxb⟩ := h a (by simp) b (by simp)
  obtain ⟨y,hy,hya,hyc⟩ := h a (by simp) c (by simp)
  obtain ⟨z,hz,hzb,hzc⟩ := h b (by simp) c (by simp)
  refine ⟨median x y z,hr _ _ _ hx hy hz,?_,?_,?_⟩
  · change maj (x a.1) (y a.1) _ = _
    rw [hxa,hya]; cases a.2 <;> simp [maj]
  · change maj (x b.1) _ (z b.1) = _
    rw [hxb,hzb]; cases b.2 <;> simp [maj]
  · change maj _ (y c.1) (z c.1) = _
    rw [hyc,hzc]; cases c.2 <;> simp [maj]

private theorem glue4 {I : Type} {R : (I → Bool) → Prop} (hr : Closed3 R)
    (a b c d : I × Bool) (h : ∀ i ∈ [a,b,c,d], ∀ j ∈ [a,b,c,d], Proj2 R i j) :
    ∃ x, R x ∧ Fits x a ∧ Fits x b ∧ Fits x c ∧ Fits x d := by
  have sub {l : List (I × Bool)} (hs : ∀ i ∈ l, i ∈ [a,b,c,d]) :
      ∀ i ∈ l, ∀ j ∈ l, Proj2 R i j := fun i hi j hj => h i (hs i hi) j (hs j hj)
  obtain ⟨x,hx,hxa,hxb,hxc⟩ := glue hr a b c (sub (by simp))
  obtain ⟨y,hy,hya,hyb,hyd⟩ := glue hr a b d (sub (by simp))
  obtain ⟨z,hz,hza,hzc,hzd⟩ := glue hr a c d (sub (by simp))
  refine ⟨median x y z,hr _ _ _ hx hy hz,?_,?_,?_,?_⟩
  · change maj (x a.1) (y a.1) _ = _
    rw [hxa,hya]; cases a.2 <;> simp [maj]
  · change maj (x b.1) (y b.1) _ = _
    rw [hxb,hyb]; cases b.2 <;> simp [maj]
  · change maj (x c.1) _ (z c.1) = _
    rw [hxc,hzc]; cases c.2 <;> simp [maj]
  · change maj _ (y d.1) (z d.1) = _
    rw [hyd,hzd]; cases d.2 <;> simp [maj]

private theorem maj_rel (r : Bool → Bool → Prop) {a b c d e f : Bool}
    (h₁ : r a b) (h₂ : r c d) (h₃ : r e f) : r (maj a c e) (maj b d f) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> assumption

private abbrev Choice := Bool × Bool
private abbrev Lit (I : Type) := I × Bool
private def shift {I : Type} (a r : I → Bool) := fun i => xor (r i) (a i)
private def tw {I : Type} (a : I → Bool) (l : Lit I) : Lit I := (l.1, xor l.2 (a l.1))
private def tc {I : Type} (a : I → Bool) (u v : I) (c : Choice) : Choice :=
  (xor c.1 (a u), xor c.2 (a v))

private theorem invShift {I : Type} (a r : I → Bool) : shift a (shift a r) = r := by
  funext i; simp [shift]
private theorem invTc {I : Type} (a : I → Bool) (u v : I) (c : Choice) :
    tc a u v (tc a u v c) = c := by simp [tc]
private theorem fitsTw {I : Type} (a r : I → Bool) (l : Lit I) :
    Fits (shift a r) (tw a l) ↔ Fits r l := by
  simp [Fits,shift,tw]

private noncomputable def matrix {n I} (R : (Fin n → Bool) → (I → Bool) → Prop) (l m : Lit I) : Fn n :=
  fun x => @decide _ (Classical.propDecidable (Proj2 (R x) l m))

private theorem matrixTrue {n I R l m x} : @matrix n I R l m x = true ↔ Proj2 (R x) l m := by
  classical exact decide_eq_true_iff

private def Cov {n I} (P : (I → Bool) → Equiv.Perm (Fin n))
    (R : (Fin n → Bool) → (I → Bool) → Prop) :=
  ∀ a x r, R (x ∘ P a) r ↔ R x (shift a r)

private theorem matTw {n I P R} (h : @Cov n I P R) (a : I → Bool) (i j : Lit I) (x) :
    matrix R i j (x ∘ P a) = matrix R (tw a i) (tw a j) x := by
  apply Bool.eq_iff_iff.mpr
  simp only [matrixTrue,Proj2]
  constructor
  · rintro ⟨r,hr,hi,hj⟩
    exact ⟨_,(h a x r).mp hr,(fitsTw a r i).mpr hi,(fitsTw a r j).mpr hj⟩
  · rintro ⟨r,hr,hi,hj⟩
    refine ⟨shift a r,(h _ _ _).mpr (by rwa [invShift]),?_,?_⟩
    · apply (fitsTw a _ _).mp; rwa [invShift]
    · apply (fitsTw a _ _).mp; rwa [invShift]

set_option maxHeartbeats 2500000 in
private theorem stage {n I b A} [Fintype I] [DecidableEq I]
    (P : (I → Bool) → Equiv.Perm (Fin n))
    {R : (Fin n → Bool) → (I → Bool) → Prop} (hR : Cov P R)
    (hmed : ∀ x, Closed3 (R x)) (hfeas : ∀ x, ∃ r, R x r)
    (H : Built (Set.range P) b A) (hmat : ∀ i j, matrix R i j ∈ A)
    (u v : I) (E : Choice → Fn n) (hE : ∀ c, E c ∈ A)
    (covE : ∀ a c x, E c (x ∘ P a) = E (tc a u v c) x) :
    ∃ (B : Finset (Fn n)) (bit : Fn n),
      Built (Set.range P) (b + 14 + 5*(2*Fintype.card I)^2) B ∧ A ⊆ B ∧ bit ∈ B ∧
      Fixed (Set.range P) bit ∧
      let R' := fun x r => R x r ∧ E (r u,r v) x = bit x
      Cov P R' ∧ (∀ x, Closed3 (R' x)) ∧ (∀ x, ∃ r, R' x r) ∧
      ∀ i j, matrix R' i j ∈ B := by
  classical
  let G := Set.range P
  have agr (f : Choice → Fn n) (h : ∀ a c x, f c (x ∘ P a) = f (tc a u v c) x) :
      Agrees G f := by rintro _ ⟨a,rfl⟩ c; exact ⟨_,funext (h a c)⟩
  obtain ⟨A₁,H₁,s₁,e₁⟩ := batchNeg H E (agr _ covE) hE
  let poss (c : Choice) := matrix R (u,c.1) (v,c.2)
  have pc (a c x) : poss c (x ∘ P a) = poss (tc a u v c) x := matTw hR _ _ _ _
  let term (c : Choice) := conjF {poss c,negF (E c)}
  have zv (c x) : term c x = true ↔ poss c x = true ∧ E c x = false := by
    simp [term,conjF,negF]
  have cv (a c x) : term c (x ∘ P a) = term (tc a u v c) x :=
    Bool.eq_iff_iff.mpr (by rw [zv,zv,pc,covE])
  obtain ⟨A₂,H₂,s₂,e₂⟩ := andBatch H₁ _ (agr term cv) (by
    intro c f hf
    rcases Finset.mem_insert.mp hf with rfl | hh
    · exact s₁ (hmat _ _)
    · simpa only [Finset.mem_singleton.mp hh] using e₁ c)
  let existsZero := disjF (family term)
  have zeroVal (x) : existsZero x = true ↔ ∃ c, term c x = true := by
    simp only [existsZero,disjF,family,decide_eq_true_eq,Finset.mem_image,Finset.mem_univ,true_and,exists_exists_eq_and]
  have fixZ : Fixed G existsZero := by
    rintro _ ⟨a,rfl⟩
    funext x
    apply Bool.eq_iff_iff.mpr
    change existsZero (x ∘ P a) = true ↔ _
    rw [zeroVal,zeroVal]
    constructor
    · rintro ⟨c,h⟩; exact ⟨_,cv a c x ▸ h⟩
    · rintro ⟨c,h⟩; exact ⟨tc a u v c,by rwa [cv,invTc]⟩
  obtain ⟨A₃,H₃,s₃,e₃⟩ := orBatch H₂ _ (singletonAgree fixZ)
    (fun _ => Finset.image_subset_iff.mpr (fun i _ => e₂ i))
  obtain ⟨A₄,H₄,s₄,e₄⟩ := batchNeg H₃ _ (singletonAgree fixZ) e₃
  let bit := negF existsZero
  have bitFix : Fixed G bit := fun p hp => congrArg negF (fixZ p hp)
  let ok (c : Choice) := disjF {negF (E c),bit}
  have okVal (c x) : ok c x = true ↔ E c x = false ∨ bit x = true := by simp [ok,disjF,negF]
  have cvbit (a x) : bit (x ∘ P a) = bit x := congrFun (bitFix _ ⟨a,rfl⟩) x
  have cvok (a c x) : ok c (x ∘ P a) = ok (tc a u v c) x :=
    Bool.eq_iff_iff.mpr (by rw [okVal,okVal,covE,cvbit])
  obtain ⟨A₅,H₅,s₅,e₅⟩ := orBatch H₄ _ (agr ok cvok) (by
    intro c f hf
    rcases Finset.mem_insert.mp hf with rfl | hh
    · exact s₄ (s₃ (s₂ (e₁ c)))
    · simpa only [Finset.mem_singleton.mp hh] using e₄ ())
  let R' := fun x r => R x r ∧ E (r u,r v) x = bit x
  have eqOk (x r) (hr : R x r) : E (r u,r v) x = bit x ↔ ok (r u,r v) x = true := by
    have hpos : poss (r u,r v) x = true := matrixTrue.mpr ⟨r,hr,rfl,rfl⟩
    have imp (hh : E (r u,r v) x = false) : bit x = false := by
      have hh' := (zeroVal x).mpr ⟨_,(zv _ _).mpr ⟨hpos,hh⟩⟩
      simp [bit,negF,hh']
    rw [okVal]
    cases h : E (r u,r v) x <;> cases h' : bit x <;> simp_all
  have feas (x) : ∃ r, R' x r := by
    by_cases hz : existsZero x = true
    · obtain ⟨c,hc⟩ := (zeroVal _).mp hz
      obtain ⟨hm,he⟩ := (zv _ _).mp hc
      obtain ⟨r,hr,hu,hv⟩ := matrixTrue.mp hm
      change r u = c.1 at hu
      change r v = c.2 at hv
      exact ⟨r,hr,by simp [hu,hv,bit,negF,hz,he]⟩
    · obtain ⟨r,hr⟩ := hfeas x
      exact ⟨r,hr,(eqOk x r hr).mpr ((okVal _ _).mpr (Or.inr (by simpa [bit,negF] using hz)))⟩
  let ls (i j : Lit I) (c : Choice) := [i,j,(u,c.1),(v,c.2)]
  let Q (i j : Lit I) (c : Choice) := (ls i j c).flatMap fun l => (ls i j c).map fun m => matrix R l m
  let extF (z : (Lit I × Lit I) × Choice) := conjF (insert (ok z.2) (Q z.1.1 z.1.2 z.2).toFinset)
  have extVal (i j c x) : extF ((i,j),c) x = true ↔ ok c x = true ∧
      ∃ r, R x r ∧ Fits r i ∧ Fits r j ∧ Fits r (u,c.1) ∧ Fits r (v,c.2) := by
    simp only [extF,conjF,decide_eq_true_eq,Finset.forall_mem_insert, List.mem_toFinset,Q,
      List.mem_flatMap,List.mem_map, forall_exists_index,and_imp]
    apply and_congr_right
    intro _
    constructor
    · intro h
      apply glue4 (hmed x) i j (u,c.1) (v,c.2)
      intro l hl m hm
      exact matrixTrue.mp (h _ _ hl _ hm rfl)
    · rintro ⟨r,hr,h₁,h₂,h₃,h₄⟩ f l hl m hm rfl
      have fits (z) (hz : z ∈ ls i j c) : Fits r z := by
        simp only [ls,List.mem_cons,List.not_mem_nil,or_false] at hz
        rcases hz with rfl | rfl | rfl | rfl <;> assumption
      exact matrixTrue.mpr ⟨r,hr,fits _ hl,fits _ hm⟩
  have extCov (a i j c x) : extF ((i,j),c) (x ∘ P a) = extF ((tw a i,tw a j),tc a u v c) x := by
    apply Bool.eq_iff_iff.mpr
    rw [extVal,extVal,cvok]
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨r,hr,hi,hj,hu,hv⟩
      exact ⟨_,(hR _ _ _).mp hr,(fitsTw _ _ _).mpr hi,(fitsTw _ _ _).mpr hj,
        (fitsTw a r (u,c.1)).mpr hu,(fitsTw a r (v,c.2)).mpr hv⟩
    · rintro ⟨r,hr,hi,hj,hu,hv⟩
      have back (l) (h : Fits r (tw a l)) : Fits (shift a r) l :=
        (fitsTw a _ _).mp (by rwa [invShift])
      exact ⟨_,(hR _ _ _).mpr (by rwa [invShift]),back _ hi,back _ hj,back _ hu,back _ hv⟩
  obtain ⟨A₆,H₆,s₆,e₆⟩ := andBatch H₅ _ (show Agrees G extF by
    rintro _ ⟨a,rfl⟩ ⟨⟨i,j⟩,c⟩; exact ⟨_,funext (extCov a i j c)⟩) (by
      rintro ⟨⟨i,j⟩,c⟩ f hf
      rcases Finset.mem_insert.mp hf with rfl | h
      · exact e₅ _
      obtain ⟨l,_,hl⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp h)
      obtain ⟨m,_,rfl⟩ := List.mem_map.mp hl
      exact s₅ (s₄ (s₃ (s₂ (s₁ (hmat l m)))))) 
  have cov' : Cov P R' := by
    intro a x r
    change (_ ∧ _ = _) ↔ (_ ∧ _ = _)
    rw [hR a x r,covE,cvbit]
    rfl
  let result (z : Lit I × Lit I) := matrix R' z.1 z.2
  have equivalent (i j x) : matrix R' i j x = true ↔ ∃ c, extF ((i,j),c) x = true := by
    rw [matrixTrue]
    constructor
    · rintro ⟨r,⟨hr,he⟩,hi,hj⟩
      exact ⟨_,(extVal _ _ _ _).mpr ⟨(eqOk x r hr).mp he,r,hr,hi,hj,rfl,rfl⟩⟩
    · rintro ⟨c,h⟩
      obtain ⟨hok,r,hr,hi,hj,hu,hv⟩ := (extVal _ _ _ _).mp h
      change r u = c.1 at hu
      change r v = c.2 at hv
      exact ⟨r,⟨hr,(eqOk x r hr).mpr (by simpa [hu,hv] using hok)⟩,hi,hj⟩
  obtain ⟨B,HB,sB,eB⟩ := batch H₆ true result (by
    rintro _ ⟨a,rfl⟩ ⟨i,j⟩; exact ⟨(tw a i,tw a j),funext (matTw cov' a i j)⟩)
    (fun z => family fun c => extF (z,c)) (fun _ => Finset.image_subset_iff.mpr (fun _ _ => e₆ _))
    (by rintro ⟨i,j⟩ x; simpa only [result,family,Finset.mem_image,Finset.mem_univ,true_and,exists_exists_eq_and] using equivalent i j x)
  refine ⟨B,bit,weaken HB ?_,fun _ ha => sB (s₆ (s₅ (s₄ (s₃ (s₂ (s₁ ha)))))),sB (s₆ (s₅ (e₄ ()))),bitFix,
    cov',?_,feas,fun i j => eB (i,j)⟩
  · simp only [Choice,Lit,Fintype.card_prod,Fintype.card_bool,Fintype.card_unit]
    apply le_of_eq; ring
  · rintro x r s t ⟨hr,hr'⟩ ⟨hs,hs'⟩ ⟨ht,ht'⟩
    exact ⟨hmed x _ _ _ hr hs ht,maj_rel (fun a b => E (a,b) x = bit x) hr' hs' ht'⟩



open UniformTemplate

private def tri (m : ℕ) := m * (m-1) / 2

private theorem tri_succ (m : ℕ) : tri (m+1) = tri m + m := by
  simp only [tri, ← Nat.choose_two_right, Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]

private theorem tri_mono {a b : ℕ} (h : a ≤ b) : tri a ≤ tri b := by
  simpa only [tri, ← Nat.choose_two_right] using Nat.choose_le_choose 2 h

private theorem pair_eq {i j : ℕ} (h : i ≤ j) : pairIdx i j = tri j + i := by
  simp [pairIdx, tri, min_eq_left h, max_eq_right h]

private theorem pair_sym (i j : ℕ) : pairIdx i j = pairIdx j i := by
  simp only [pairIdx, min_comm i j, max_comm i j]

private theorem pair_unique {i j a b : ℕ} (h : i < j) (h' : a < b)
    (he : pairIdx i j = pairIdx a b) : i = a ∧ j = b := by
  rw [pair_eq h.le, pair_eq h'.le] at he
  have aux {i j a b : ℕ} (h : i < j) (he : tri j + i = tri b + a) : b ≤ j := by
    by_contra! hn
    have hh := tri_mono hn
    rw [tri_succ] at hh
    omega
  have := aux h he
  have := aux h' he.symm
  obtain rfl : j = b := by omega
  omega

private theorem pair_cover {N u : ℕ} (h : u < tri N) :
    ∃ i j : Fin N, i < j ∧ pairIdx i j = u := by
  induction N with
  | zero => simp [tri] at h
  | succ N ih =>
    by_cases hl : u < tri N
    · obtain ⟨i,j,he,hu⟩ := ih hl
      exact ⟨i.castSucc,j.castSucc,he,hu⟩
    · rw [tri_succ] at h
      let i : Fin (N+1) := ⟨u-tri N, by omega⟩
      have hj : i < Fin.last N := by change u-tri N < N; omega
      refine ⟨i,Fin.last N,hj, ?_⟩
      rw [pair_eq (show i.val ≤ (Fin.last N).val from hj.le)]
      change tri N + (u-tri N) = u
      omega

private theorem pair_lt {N : ℕ} {i j : Fin N} (h : i < j) : pairIdx i j < tri N := by
  rw [pair_eq (show i.val ≤ j.val from h.le)]
  have hh := tri_mono j.isLt
  rw [tri_succ] at hh
  have : i.val < j.val := h
  omega

private theorem idx_lt {N} (i j : Fin N) (h : i ≠ j) : pairIdx i j < tri N := by
  rcases lt_or_gt_of_ne h with h | h
  · exact pair_lt h
  · rw [pair_sym]; exact pair_lt h

private def pack {N} (i j : Fin N) (h : i ≠ j) : Fin (tri N) := ⟨_,idx_lt i j h⟩
private noncomputable def leftV {N} (e : Fin (tri N)) : Fin N := (pair_cover e.isLt).choose
private noncomputable def rightV {N} (e : Fin (tri N)) : Fin N := (pair_cover e.isLt).choose_spec.choose
private theorem ends {N} (e : Fin (tri N)) :
    leftV e < rightV e ∧ pairIdx (leftV e) (rightV e) = e.val :=
  (pair_cover e.isLt).choose_spec.choose_spec

private noncomputable def permWire {N} (p : Equiv.Perm (Fin N)) (e : Fin (tri N)) :=
  pack (p (leftV e)) (p (rightV e)) (p.injective.ne (ends e).1.ne)

private theorem pwPack {N} (p : Equiv.Perm (Fin N)) {i j : Fin N} (h : i ≠ j) :
    permWire p (pack i j h) = pack (p i) (p j) (p.injective.ne h) := by
  have aux {u v : Fin N} (h' : u < v) : permWire p (pack u v h'.ne) =
      pack (p u) (p v) (p.injective.ne h'.ne) := by
    have he := ends (pack u v h'.ne)
    obtain ⟨ha,hb⟩ := pair_unique (show (leftV _).val < (rightV _).val from he.1)
      (show u.val < v.val from h') he.2
    unfold permWire
    simp only [Fin.ext ha,Fin.ext hb]
  rcases lt_or_gt_of_ne h with h' | h'
  · exact aux h'
  · have hs (a b : Fin N) (h : a ≠ b) : pack a b h = pack b a (Ne.symm h) := Fin.ext (pair_sym _ _)
    rw [hs i j,hs (p i) (p j)]
    exact aux h'

private noncomputable def edgePerm {N} (p : Equiv.Perm (Fin N)) : Equiv.Perm (Fin (tri N)) where
  toFun := permWire p
  invFun := permWire p.symm
  left_inv e := by rw [permWire.eq_def p e, pwPack]; simpa [pack,Fin.ext_iff] using (ends e).2
  right_inv e := by rw [permWire.eq_def p.symm e, pwPack]; simpa [pack,Fin.ext_iff] using (ends e).2

private def part {M : ℕ} (i : Fin (2*M)) : Fin M := ⟨i.val/2,by have := i.isLt; omega⟩
private def side {M : ℕ} (i : Fin (2*M)) := decide (i.val % 2 = 1)
private def vert {M} (i : Fin M) (b : Bool) : Fin (2*M) := ⟨2*i.val + b.toNat,by
  have := i.isLt; cases b <;> simp; omega⟩

private theorem vpart {M} (i : Fin M) (b) : part (vert i b) = i := by
  apply Fin.ext; change (2*i.val+b.toNat)/2 = _; cases b <;> simp; omega
private theorem vside {M} (i : Fin M) (b) : side (vert i b) = b := by
  cases b <;> simp [vert,side]
private theorem vrec {M} (i : Fin (2*M)) : vert (part i) (side i) = i := by
  apply Fin.ext
  simp only [vert,part,side]
  by_cases h : i.val % 2 = 1 <;> (simp [h]; omega)

private def swapV {M} (a : Fin M → Bool) (i : Fin (2*M)) :=
  vert (part i) (xor (side i) (a (part i)))

private theorem swapVert {M} (a : Fin M → Bool) (i b) :
    swapV a (vert i b) = vert i (xor b (a i)) := by simp [swapV,vpart,vside]

private def vp {M} (a : Fin M → Bool) : Equiv.Perm (Fin (2*M)) where
  toFun := swapV a
  invFun := swapV a
  left_inv i := by simp [swapV,vpart,vside,vrec]
  right_inv i := by simp [swapV,vpart,vside,vrec]

private theorem vp_all {M} (p : Equiv.Perm (Fin (2*M)))
    (h : ∀ i, (p i).val / 2 = i.val / 2) : ∃ a, p = vp a := by
  let a (i : Fin M) := side (p (vert i false))
  have hpart (i : Fin M) (b : Bool) : part (p (vert i b)) = i :=
    (Fin.ext (h _)).trans (vpart i b)
  have hh (i : Fin M) : side (p (vert i true)) ≠ a i := by
    intro he
    have e := calc
      p (vert i true) = _ := (vrec _).symm
      _ = vert (part (p (vert i false))) (side (p (vert i false))) := by rw [hpart,hpart,he]
      _ = _ := vrec _
    have e' := congrArg side (p.injective e)
    simp [vside] at e'
  refine ⟨a,Equiv.ext (fun i => ?_)⟩
  obtain ⟨j,b,he⟩ : ∃ j b, vert j b = i := ⟨_,_,vrec i⟩
  subst i
  change p (vert j b) = swapV a (vert j b)
  rw [swapVert,← vrec (p (vert j b)),hpart]
  congr 1
  cases b
  · simp [a]
  · have h' := hh j
    cases hs : side (p (vert j true)) <;> cases ht : a j <;> simp_all

private theorem constants {n} (G : Set (Equiv.Perm (Fin n))) :
    ∃ A, Built G 2 A ∧ (∀ i, proj i ∈ A) ∧ ∀ b : Bool, (fun _ => b) ∈ A := by
  classical
  have hf (b : Bool) : Fixed G (fun _ => b) := fun _ _ => rfl
  obtain ⟨A,H,hs,ha⟩ := batch (base G) false (fun _ : Unit => fun _ => true)
    (singletonAgree (hf _)) (fun _ => ∅) (by simp) (by simp)
  obtain ⟨B,K,ht,hb⟩ := batch H true (fun _ : Unit => fun _ => false)
    (singletonAgree (hf _)) (fun _ => ∅) (by simp) (by simp)
  exact ⟨B,by simpa using K,fun i => ht (hs (Finset.mem_image_of_mem _ (by simp))),
    fun b => by cases b; exact hb (); exact ht (ha ())⟩

private noncomputable def Pwire {M} (a : Fin M → Bool) := edgePerm (vp a)

private def raw {N} (i j : Fin N) : Fn (tri N) :=
  if h : i ≠ j then proj (pack i j h) else fun _ => false

private theorem rawMove {N} (p : Equiv.Perm (Fin N)) (i j : Fin N) (x) :
    raw i j (x ∘ edgePerm p) = raw (p i) (p j) x := by
  by_cases h : i = j
  · simp [h,raw]
  · simp only [raw,dite_eq_left h,dite_eq_left (p.injective.ne h)]
    exact congrArg x (pwPack p h)

private noncomputable def canonEdge {M} (e : Fin (tri (2*M))) (c : Choice) :=
  let i := leftV e
  let j := rightV e
  raw (vert (part i) (xor (side i) c.1)) (vert (part j) (xor (side j) c.2))

private theorem ceMove {M} (e : Fin (tri (2*M))) (a : Fin M → Bool) (c : Choice) (x) :
    canonEdge e c (x ∘ Pwire a) = canonEdge e (tc a (part (leftV e)) (part (rightV e)) c) x := by
  unfold canonEdge Pwire
  rw [rawMove]
  change raw (swapV a _) (swapV a _) x = _
  simp [swapVert,tc]

private theorem ceApply {M} (e : Fin (tri (2*M))) (r : Fin M → Bool) (x) :
    canonEdge e (r (part (leftV e)),r (part (rightV e))) x = x (Pwire r e) := by
  change raw (vp r (leftV e)) (vp r (rightV e)) x = _
  rw [raw,dite_eq_left ((vp r).injective.ne (ends e).1.ne)]
  rfl

private theorem canonical {M} (es : List (Fin (tri (2*M)))) :
    ∃ (A : Finset (Fn (tri (2*M)))) (bits : Fin (tri (2*M)) → Fn (tri (2*M)))
      (R : (Fin (tri (2*M)) → Bool) → (Fin M → Bool) → Prop),
      Built (Set.range (@Pwire M)) (2 + es.length*(14+5*(2*M)^2)) A ∧
      (∀ i, proj i ∈ A) ∧ (∀ b : Bool, (fun _ => b) ∈ A) ∧ Cov Pwire R ∧
      (∀ x, Closed3 (R x)) ∧ (∀ x, ∃ r, R x r) ∧ (∀ i j, matrix R i j ∈ A) ∧
      ∀ e ∈ es, bits e ∈ A ∧ Fixed (Set.range Pwire) (bits e) ∧
        ∀ x r, R x r → bits e x = x (Pwire r e) := by
  classical
  induction es with
  | nil =>
    obtain ⟨A,H,hp,hc⟩ := constants (Set.range (@Pwire M))
    refine ⟨A,fun _ _ => false,fun _ _ => True,by simpa using H,hp,hc,by intro; intros; rfl,
      fun _ _ _ _ _ _ _ => trivial,fun _ => ⟨fun _ => false,trivial⟩,?_,by simp⟩
    intro i j
    exact hc _
  | cons e es ih =>
    obtain ⟨A,bits,R,H,hp,hc,hR,hm,hf,mat,prior⟩ := ih
    have he (c : Choice) : canonEdge e c ∈ A := by
      simp only [canonEdge,raw]
      split
      · exact hp _
      · exact hc _
    obtain ⟨B,bit,HB,hs,hbit,hfix,hcov,hmed,hfeas,hmat⟩ :=
      stage Pwire hR hm hf H mat _ _ _ he (ceMove e)
    refine ⟨B,Function.update bits e bit,_,weaken HB ?_,fun i => hs (hp i),fun b => hs (hc b),
      hcov,hmed,hfeas,hmat,?_⟩
    · simp only [Fintype.card_fin,List.length_cons]; apply le_of_eq; ring
    · intro i hi
      by_cases hh : i = e
      · subst i
        simp only [Function.update_self]
        exact ⟨hbit,hfix,fun x r hr => hr.2.symm.trans (ceApply e r x)⟩
      · simp only [Function.update_of_ne hh]
        obtain ⟨h₁,h₂,h₃⟩ := prior i ((List.mem_cons.mp hi).resolve_left hh)
        exact ⟨hs h₁,h₂,fun x r hr => h₃ x r hr.1⟩

private def evalF {n} (o : GateOp) (fs : List (Fn n)) : Fn n := fun x => o.eval (fs.map (fun f => f x))

private theorem fixedGate {n b G A} (H : @Built n G b A) (o : GateOp) (ho : Basis o)
    (fs : List (Fn n)) (ha : ∀ f ∈ fs, f ∈ A) (hf : ∀ f ∈ fs, Fixed G f)
    (hc : (fun _ => false) ∈ A) :
    ∃ B, Built G (b+1) B ∧ A ⊆ B ∧ evalF o fs ∈ B ∧ Fixed G (evalF o fs) := by
  classical
  have fix : Fixed G (evalF o fs) := by
    intro p hp
    funext x
    apply congrArg o.eval
    apply List.map_congr_left
    exact fun f h => congrFun (hf f h p hp) x
  have ds : fs.toFinset ⊆ A := fun _ h => ha _ (List.mem_toFinset.mp h)
  rcases ho with ho | ho | ho
  · change o = GateOp.and at ho
    subst o
    obtain ⟨B,HB,hs,he⟩ := batch H false _ (singletonAgree fix) (fun _ => fs.toFinset)
      (fun _ => ds) (by simp [evalF,GateOp.eval,List.all_eq_false])
    exact ⟨B,by simpa using HB,hs,he (),fix⟩
  · change o = GateOp.or at ho
    subst o
    obtain ⟨B,HB,hs,he⟩ := batch H true _ (singletonAgree fix) (fun _ => fs.toFinset)
      (fun _ => ds) (by simp [evalF,GateOp.eval,List.any_eq_true])
    exact ⟨B,by simpa using HB,hs,he (),fix⟩
  · change o = GateOp.not at ho
    subst o
    let g := fs.headD (fun _ => false)
    have hg : Fixed G g ∧ g ∈ A := by
      cases fs with
      | nil => exact ⟨fun _ _ => rfl,hc⟩
      | cons f fs => exact ⟨hf f (by simp), ha f (by simp)⟩
    obtain ⟨B,HB,hs,he⟩ := batchNeg H _ (singletonAgree hg.1) (fun _ => hg.2)
    have eqn : evalF GateOp.not fs = negF g := by cases fs <;> rfl
    exact ⟨B,by simpa using HB,hs,eqn ▸ he (),fix⟩

private def stepF {n} (ws : List (Fn n)) (g : Gate) :=
  ws ++ [evalF g.op (g.inputs.map fun i => ws.getD i (fun _ => false))]

private theorem evalSteps {n} (gs : List Gate) (ws : List (Fn n)) (x : Fin n → Bool) :
    (gs.foldl stepF ws).map (fun f => f x) = gs.foldl stepWire (ws.map fun f => f x) := by
  induction gs generalizing ws with
  | nil => rfl
  | cons g gs ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    congr 1
    simp only [stepF,stepWire,List.map_append,List.map_singleton,evalF,List.map_map]
    congr 3
    apply List.map_congr_left
    intro i _
    simp only [List.getD_eq_getElem?_getD,List.getElem?_map,Function.comp_apply]
    cases ws[i]? <;> rfl

private theorem availD {F : Type} {ws : List F} {d : F} {P : F → Prop}
    (h : ∀ f ∈ ws, P f) (hd : P d) (i : ℕ) : P (ws.getD i d) := by
  by_cases hi : i < ws.length
  · rw [List.getD_eq_getElem _ _ hi]; exact h _ (List.getElem_mem _)
  · simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_gt hi),hd]

private theorem compileSteps {n b G A} (H : @Built n G b A) (ws : List (Fn n)) (gs : List Gate)
    (ho : ∀ g ∈ gs, Basis g.op) (hc : (fun _ => false) ∈ A)
    (hs : ∀ f ∈ ws, f ∈ A ∧ Fixed G f) :
    ∃ B, Built G (b+gs.length) B ∧ A ⊆ B ∧
      ∀ f ∈ gs.foldl stepF ws, f ∈ B ∧ Fixed G f := by
  induction gs generalizing b A ws with
  | nil => exact ⟨A,H,Finset.Subset.refl _,hs⟩
  | cons g gs ih =>
    let fs := g.inputs.map (fun i => ws.getD i (fun _ => false))
    have hh (f) (h : f ∈ fs) : f ∈ A ∧ Fixed G f := by
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      exact availD hs ⟨hc,fun _ _ => rfl⟩ i
    obtain ⟨B,HB,sub,he,fix⟩ := fixedGate H g.op (ho g (by simp)) fs
      (fun f h => (hh f h).1) (fun f h => (hh f h).2) hc
    obtain ⟨T,HT,sT,hT⟩ := ih HB (stepF ws g) (fun a h => ho a (List.mem_cons_of_mem _ h))
      (sub hc) (by
        intro f hf
        rcases List.mem_append.mp hf with h | h
        · exact ⟨sub (hs f h).1,(hs f h).2⟩
        · obtain rfl := List.mem_singleton.mp h; exact ⟨he,fix⟩)
    exact ⟨T,weaken HT (by simp; omega),sub.trans sT,hT⟩

private theorem compileOrig {n b G A} (H : @Built n G b A) (bits : Fin n → Fn n) (C : Circuit)
    (ho : ∀ g ∈ C.gates, Basis g.op) (hc : (fun _ => false) ∈ A)
    (hs : ∀ i, bits i ∈ A ∧ Fixed G (bits i))
    (f : Fn n) (he : ∀ x, C.eval (List.ofFn fun i => bits i x) = f x) :
    ∃ B, Built G (b+C.size) B ∧ f ∈ B ∧ Fixed G f := by
  let ws := List.ofFn bits
  obtain ⟨B,HB,sub,hh⟩ := compileSteps H ws C.gates ho hc (by
    intro g hg; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hg; exact hs _)
  let z := (C.gates.foldl stepF ws).getD C.output (fun _ => false)
  have hz : z ∈ B ∧ Fixed G z := availD hh ⟨sub hc,fun _ _ => rfl⟩ C.output
  have eqn : z = f := by
    funext x
    apply Eq.trans _ (he x)
    have hh' := congrArg (fun l : List Bool => l.getD C.output false) (evalSteps C.gates ws x)
    change z x = (C.gates.foldl stepWire (List.ofFn fun i => bits i x)).getD C.output false
    simp only [List.getD_eq_getElem?_getD,List.getElem?_map] at hh' ⊢
    simp only [ws,List.map_ofFn,Function.comp_def] at hh'
    rw [← hh']
    unfold z ws
    rw [List.getD_eq_getElem?_getD]
    cases (C.gates.foldl stepF (List.ofFn bits))[C.output]? <;> rfl
  exact ⟨B,HB,eqn ▸ hz⟩

private def opAt (n : ℕ) (C : Circuit) (w : ℕ) := (C.gates.map Gate.op).getD (w-n) GateOp.and
private def rdAt (n : ℕ) (C : Circuit) (w : ℕ) := (C.gates.map Gate.inputs).getD (w-n) []
private def Good {N} (C : Circuit) :=
  (∀ w, tri N ≤ w → w < tri N + C.gates.length → ∀ r ∈ rdAt (tri N) C w, r < w) ∧
  (∀ w, tri N ≤ w → w < tri N + C.gates.length → Basis (opAt (tri N) C w) ∧
    (opAt (tri N) C w = GateOp.not → (rdAt (tri N) C w).length = 1))

private def Symm {N} (C : Circuit) (p : Equiv.Perm (Fin N)) :=
  ∃ σ : ℕ → ℕ, (∀ i j : Fin N, i < j → σ (pairIdx i j) = pairIdx (p i) (p j)) ∧
    (∀ w, tri N ≤ w → w < tri N + C.gates.length →
      tri N ≤ σ w ∧ σ w < tri N + C.gates.length ∧ opAt (tri N) C (σ w) = opAt (tri N) C w ∧
      (rdAt (tri N) C (σ w)).toFinset = (rdAt (tri N) C w).toFinset.image σ) ∧
    (∀ w w', w < tri N + C.gates.length → w' < tri N + C.gates.length →
      σ w = σ w' → w = w') ∧ σ C.output = C.output

private theorem goodNorm {N} (C : Circuit) (hn : Normal (tri N) C.gates) : Good (N := N) C := by
  have both (w : ℕ) (h : tri N ≤ w) (h' : w < tri N + C.gates.length) :=
    hn (⟨w-tri N,by omega⟩ : Fin C.gates.length)
  constructor <;> intro w h h'
  · have hh := (both w h h').1
    simpa [rdAt,show w-tri N < C.gates.length by omega,Nat.add_sub_of_le h] using hh
  · have hh := (both w h h').2
    simpa [opAt,rdAt,show w-tri N < C.gates.length by omega] using hh

private theorem symmLift {N} (C : Circuit) (p : Equiv.Perm (Fin N)) {σ : ℕ → ℕ}
    (hl : Lift C.gates (edgePerm p) σ) (ho : σ C.output = C.output) : Symm C p := by
  refine ⟨σ,?_,?_,fun w w' h h' => hl.2.2.1 w h w' h',ho⟩
  · intro i j hij
    exact (hl.1 (pack i j hij.ne)).trans (congrArg Fin.val (pwPack p hij.ne))
  · intro w h h'
    let j : Fin C.gates.length := ⟨w-tri N,by omega⟩
    obtain ⟨k,hk,hop,hr⟩ := hl.2.2.2 j
    have hw : w = tri N + j.val := by dsimp [j]; omega
    rw [hw,hk]
    refine ⟨by omega,by have := k.isLt; omega,?_,?_⟩
    · simpa [opAt,j.isLt,k.isLt] using hop
    · simpa [rdAt,j.isLt,k.isLt] using hr

private theorem realize {N b G A} {f : Fn (tri N)} (H : Built G b A) (hf : f ∈ A)
    (fix : Fixed G f) :
    ∃ D : Circuit, Good (N := N) D ∧ (∀ p, edgePerm p ∈ G → Symm D p) ∧ D.size ≤ b ∧
      ∀ x, D.eval (List.ofFn x) = f x := by
  obtain ⟨gs,c,hb,hn,hv,hG⟩ := H
  let D : Circuit := ⟨gs,c f⟩
  refine ⟨D,goodNorm D hn,?_,hb,fun x => congrFun (hv f hf).2 x⟩
  intro p hp
  obtain ⟨σ,hσ,hc⟩ := hG _ hp
  exact symmLift D p hσ (by change σ (c f) = c f; rw [(hc f hf).2,fix _ hp])

private def edge {N} (x : Fin (tri N) → Bool) (i j : Fin N) :=
  (List.ofFn x).getD (pairIdx i j) false

private theorem edgeVal {N} (x : Fin (tri N) → Bool) {i j : Fin N} (h : i ≠ j) :
    edge x i j = x (pack i j h) := by
  simp [edge,List.getD_eq_getElem?_getD,idx_lt i j h,pack]

private theorem fixInput {N} {f : Fn (tri N)} {p : Equiv.Perm (Fin N)}
    (h : ∀ y z, (∀ i j, i ≠ j → edge z (p i) (p j) = edge y i j) → f z = f y) (x) :
    f (x ∘ edgePerm p) = f x := by
  apply Eq.symm
  apply h
  intro i j hij
  rw [edgeVal _ (p.injective.ne hij),edgeVal _ hij]
  exact congrArg x (pwPack p hij).symm

private theorem main413 {M S} (f : Fn (tri (2*M))) (C : Circuit)
    (inv : ∀ p : Equiv.Perm (Fin (2*M)), (∀ i, (p i).val /2 = i.val/2) →
      ∀ y z, (∀ i j, i ≠ j → edge z (p i) (p j) = edge y i j) → f z = f y)
    (basis : ∀ g ∈ C.gates, Basis g.op) (hs : C.size ≤ S)
    (eval : ∀ y, C.eval (List.ofFn y) = f y) :
    ∃ D : Circuit, Good (N := 2*M) D ∧
      (∀ p : Equiv.Perm (Fin (2*M)), (∀ i, (p i).val/2 = i.val/2) → Symm D p) ∧
      D.size ≤ S + tri (2*M)*(Nat.clog 2 (2*M-1)*((2*M)^3+(2*M)^2)+(2*M)^2+14) ∧
      ∀ x, D.eval (List.ofFn x) = f x := by
  classical
  let N := 2*M
  let n := tri N
  let G := Set.range (@Pwire M)
  have partFix (a : Fin M → Bool) (i : Fin N) : ((vp a i).val)/2=i.val/2 :=
    congrArg Fin.val (vpart (part i) _)
  have make (b : ℕ) (A : Finset (Fn n)) (bits : Fin n → Fn n)
      (HB : Built G b A) (hc : (fun _ => false) ∈ A) (hi : ∀ i, bits i ∈ A ∧ Fixed G (bits i))
      (hbits : ∀ x, ∃ r : Fin M → Bool, ∀ i, bits i x = x (Pwire r i))
      (budget : b ≤ n*(Nat.clog 2 (N-1)*(N^3+N^2)+N^2+14)) :
      ∃ D : Circuit, Good (N := N) D ∧
        (∀ p : Equiv.Perm (Fin N), (∀ i, (p i).val/2=i.val/2) → Symm D p) ∧
        D.size ≤ S+n*(Nat.clog 2 (N-1)*(N^3+N^2)+N^2+14) ∧ ∀ x, D.eval (List.ofFn x) = f x := by
    obtain ⟨B,H,hf,fix⟩ := compileOrig HB bits C basis hc hi f (by
      intro x; rw [eval]
      obtain ⟨r,hr⟩ := hbits x
      rw [show (fun i => bits i x) = x ∘ Pwire r from funext hr]
      exact fixInput (inv _ (partFix r)) x)
    obtain ⟨D,hd,hsy,hb,he⟩ := realize H hf fix
    refine ⟨D,hd,?_,by omega,he⟩
    intro p hp
    obtain ⟨a,rfl⟩ := vp_all p hp
    exact hsy _ ⟨a,rfl⟩
  by_cases hzero : M = 0
  · subst M
    let x₀ : Fin (tri (2*0)) → Bool := fun _ => false
    have const (x : Fin (tri (2*0)) → Bool) : x = x₀ := funext fun i => Fin.elim0 i
    have alloc : f x₀ = true → 1 ≤ S := by
      intro ht
      by_contra! hz
      have he : C.gates = [] := List.length_eq_zero_iff.mp (by change C.gates.length ≤ S at hs; omega)
      have hh := eval x₀
      simp [Circuit.eval,Circuit.wires,he,x₀,tri] at hh
      simp_all [x₀,tri]
    let gs : List Gate := if f x₀ then [⟨GateOp.and,[]⟩] else []
    let D : Circuit := ⟨gs,0⟩
    have norm : Normal 0 gs := by
      dsimp only [gs]
      split
      · intro j; simp [Basis]
      · exact fun j => Fin.elim0 j
    refine ⟨D,goodNorm D norm,?_,?_,?_⟩
    · intro p _
      refine ⟨id,?_,?_,fun _ _ _ _ h => h,rfl⟩
      · intro i; exact Fin.elim0 i
      · intro w hw hw'; exact ⟨hw,hw',rfl,by simp⟩
    · change gs.length ≤ _
      cases hh : f x₀
      · simp [gs,hh]
      · simpa [gs,hh,tri] using alloc hh
    · intro x
      rw [const x]
      have hl : List.ofFn x₀ = [] := rfl
      cases hh : f x₀ <;> simp [D,gs,hh,hl,Circuit.eval,Circuit.wires,GateOp.eval]
  by_cases hone : M = 1
  · subst M
    obtain ⟨A,H,ha,hc⟩ := constants G
    have hnum : n = 1 := by norm_num [n,N,tri]
    have uni : ∀ i j : Fin n, i=j := fun i j => Fin.ext (by have hi := i.isLt; have hj := j.isLt; omega)
    apply make 2 A proj H (hc _) (fun i => ⟨ha i,fun p _ => congrArg proj (uni (p i) i)⟩)
      (fun x => ⟨fun _ => false,fun i => congrArg x (uni _ _)⟩)
    decide
  let es := (Finset.univ : Finset (Fin n)).toList
  obtain ⟨A,bits,R,H,_,hc,_,_,feas,_,hb⟩ := canonical es
  have mem (i : Fin n) : i ∈ es := by simp [es]
  apply make _ A bits H (hc _) (fun i => ⟨(hb i (mem i)).1,(hb i (mem i)).2.1⟩)
    (fun x => by obtain ⟨r,hr⟩ := feas x; exact ⟨r,fun i => (hb i (mem i)).2.2 x r hr⟩)
  have hN : 4 ≤ N := by dsimp [N]; omega
  have hlog : 1 ≤ Nat.clog 2 (N-1) := by
    by_contra! hl
    have hh := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp (show Nat.clog 2 (N-1) ≤ 0 by omega)
    simp at hh
    omega
  have hpos : 1 ≤ n := by
    have := tri_mono hN
    change 6 ≤ n at this
    omega
  have hlen : es.length = n := by simp [es]
  rw [hlen]
  change 2+n*(14+5*N^2) ≤ _
  have hcoef : 14+5*N^2+2 ≤ Nat.clog 2 (N-1)*(N^3+N^2)+N^2+14 := by
    have hh := Nat.mul_le_mul_right (N^3+N^2) hlog
    have hg := Nat.mul_le_mul_right (N^2) hN
    nlinarith
  nlinarith [Nat.mul_le_mul_left n hcoef]

end PEqualNP.Outside.L_meta_171413

theorem PEqualNP.Outside.L_meta_171413 : ∀ (Mh S : ℕ),
  let N := 2 * Mh
  let n := N * (N - 1) / 2
  let op := fun (D : PEqualNP.CircuitLowerBounds.Circuit) (w : ℕ) => (D.gates.map PEqualNP.CircuitLowerBounds.Gate.op).getD (w - n) PEqualNP.CircuitLowerBounds.GateOp.and
  let rd := fun (D : PEqualNP.CircuitLowerBounds.Circuit) (w : ℕ) => (D.gates.map PEqualNP.CircuitLowerBounds.Gate.inputs).getD (w - n) []
  let Earlier := fun (D : PEqualNP.CircuitLowerBounds.Circuit) => ∀ w : ℕ, n ≤ w → w < n + D.gates.length → ∀ r ∈ rd D w, r < w
  let Plain := fun (D : PEqualNP.CircuitLowerBounds.Circuit) => ∀ w : ℕ, n ≤ w → w < n + D.gates.length → op D w ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and, PEqualNP.CircuitLowerBounds.GateOp.or, PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧ (op D w = PEqualNP.CircuitLowerBounds.GateOp.not → (rd D w).length = 1)
  let Sym := fun (D : PEqualNP.CircuitLowerBounds.Circuit) (π : Equiv.Perm (Fin N)) => ∃ σ : ℕ → ℕ,
    (∀ i j : Fin N, i < j → σ (PEqualNP.UniformTemplate.pairIdx (i : ℕ) (j : ℕ)) = PEqualNP.UniformTemplate.pairIdx ((π i : Fin N) : ℕ) ((π j : Fin N) : ℕ)) ∧
    (∀ w : ℕ, n ≤ w → w < n + D.gates.length → n ≤ σ w ∧ σ w < n + D.gates.length ∧ op D (σ w) = op D w ∧
      (rd D (σ w)).toFinset = (rd D w).toFinset.image σ) ∧
    (∀ w w' : ℕ, w < n + D.gates.length → w' < n + D.gates.length → σ w = σ w' → w = w') ∧
    σ D.output = D.output
  let edge := fun (y : Fin n → Bool) (i j : Fin N) => (List.ofFn y).getD (PEqualNP.UniformTemplate.pairIdx (i : ℕ) (j : ℕ)) false
  ∀ (f : (Fin n → Bool) → Bool) (C : PEqualNP.CircuitLowerBounds.Circuit),
  (∀ π : Equiv.Perm (Fin N), (∀ v : Fin N, (π v : ℕ) / 2 = (v : ℕ) / 2) →
    ∀ y z : Fin n → Bool, (∀ i j : Fin N, i ≠ j → edge z (π i) (π j) = edge y i j) → f z = f y) →
  (∀ g ∈ C.gates, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and, PEqualNP.CircuitLowerBounds.GateOp.or, PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp)) →
  C.size ≤ S → (∀ y : Fin n → Bool, C.eval (List.ofFn y) = f y) →
  ∃ D : PEqualNP.CircuitLowerBounds.Circuit, Earlier D ∧ Plain D ∧
    (∀ π : Equiv.Perm (Fin N), (∀ v : Fin N, (π v : ℕ) / 2 = (v : ℕ) / 2) → Sym D π) ∧
    D.size ≤ S + n * (Nat.clog 2 (N - 1) * (N ^ 3 + N ^ 2) + N ^ 2 + 14) ∧
    ∀ y : Fin n → Bool, D.eval (List.ofFn y) = f y := by
  intro M S N n op rd Earlier Plain Sym edge f C inv basis hs he
  obtain ⟨D,⟨h₁,h₂⟩,h₃,h₄,h₅⟩ := L_meta_171413.main413 f C inv basis hs he
  exact ⟨D,h₁,h₂,h₃,h₄,h₅⟩
