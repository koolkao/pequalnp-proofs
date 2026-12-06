import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_527
open CircuitLowerBounds

private def run (gs : List Gate) (w : List Bool) :=
  gs.foldl (fun s g => s ++ [g.op.eval (g.inputs.map (fun j => s.getD j false))]) w


private def legal (t : Bool) (op : GateOp) :=
  op = .and ∨ op = .or ∨ t = true ∧ op = .not
private def ok (t : Bool) (gs : List Gate) :=
  ∀ g ∈ gs, legal t g.op ∧ g.inputs.length ≤ 2
private lemma okAppend {t gs hs} (h : ok t gs) (h' : ok t hs) : ok t (gs++hs) := by
  intro g hg
  rcases List.mem_append.mp hg with hg|hg
  · exact h g hg
  · exact h' g hg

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

private def Grows (t : Bool) (c d : List Gate) (k : ℕ) :=
  ∃ r, d = c ++ r ∧ ok t r ∧ r.length ≤ k
private lemma idle {t : Bool} (c : List Gate) (k : ℕ) : Grows t c c k :=
  ⟨[], by simp, by simp [ok], by simp⟩
private lemma compose {t c d e k l m} (h : Grows t c d k) (h' : Grows t d e l)
    (hle : k+l ≤ m) : Grows t c e m := by
  obtain ⟨t,rfl,ht,hk⟩ := h
  obtain ⟨s,rfl,hs,hl⟩ := h'
  exact ⟨t++s, by simp, okAppend ht hs, by simp; omega⟩
private lemma batch {t : Bool} {α : Type} [DecidableEq α] (s : Finset α) (c : List Gate) (k : ℕ)
    (P : List Gate → α → Prop)
    (liftP : ∀ {a b l i}, P a i → Grows t a b l → P b i)
    (one : ∀ i ∈ s, ∀ d l, Grows t c d l → ∃ e, Grows t d e k ∧ P e i) :
    ∃ e, Grows t c e (s.card*k) ∧ ∀ i ∈ s, P e i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨c,idle c _,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨d,hd,hp⟩ := ih (fun i hi => one i (Finset.mem_insert_of_mem hi))
    obtain ⟨e,he,hq⟩ := one a (Finset.mem_insert_self ..) d _ hd
    refine ⟨e,compose hd he (by simp [ha,Nat.add_mul]),?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact hq
    · exact liftP (hp i hi) he
private lemma appRead {α} (s : List α) (d b : α) (j : ℕ) :
    (s++[b]).getD j d = if j=s.length then b else s.getD j d := by
  by_cases hj : j < s.length
  · rw [List.getD_append _ _ _ _ hj]; simp [Nat.ne_of_lt hj]
  · have h := Nat.le_of_not_gt hj
    by_cases h' : j = s.length
    · simp [h',List.getD_eq_getElem?_getD]
    · have hl : (s++[b]).length ≤ j := by simp; omega
      simp [h',List.getD_eq_getElem?_getD,List.getElem?_eq_none h,List.getElem?_eq_none hl]
private def Read {α : Type} {m : ℕ} (I : α → Fin m → Bool) (c : List Gate) (f : α → Bool) :=
  ∃ j, ∀ x, (run c (List.ofFn (I x))).getD j false = f x
private lemma Read.lift {α m t c d k} {I : α → Fin m → Bool} {f} (h : Read I c f)
    (hd : Grows t c d k) : Read I d f := by
  obtain ⟨j,hj⟩ := h
  obtain ⟨r,rfl,_,_⟩ := hd
  by_cases hlt : j < m+c.length
  · exact ⟨j,fun x => by rw [runAppend,runOld _ _ (by simpa [runLength] using hlt),hj]⟩
  · refine ⟨m+(c++r).length,fun x => ?_⟩
    rw [← hj,List.getD_eq_default _ _ (by simp [runLength]),
      List.getD_eq_default _ _ (by simp [runLength]; omega)]
private lemma zeroRead {α m} (I : α → Fin m → Bool) (c : List Gate) : Read I c (fun _ => false) :=
  ⟨m+c.length,fun x => List.getD_eq_default _ _ (by simp [runLength])⟩
private lemma inputRead {α m} (I : α → Fin m → Bool) (j : Fin m) :
    Read I [] (fun x => I x j) :=
  ⟨j, fun x => by simp [run,List.getD_eq_getElem?_getD]⟩
private lemma emit {α m t} (I : α → Fin m → Bool) (c : List Gate) (g : Gate)
    (hg : legal t g.op ∧ g.inputs.length ≤ 2) (f : α → Bool)
    (hf : ∀ x, g.op.eval (g.inputs.map fun j => (run c (List.ofFn (I x))).getD j false) = f x) :
    ∃ d, Grows t c d 1 ∧ Read I d f := by
  refine ⟨c++[g],⟨[g],rfl,by simpa [ok] using hg,by simp⟩,m+c.length,fun x => ?_⟩
  rw [runAppend]
  change ((_ ++ [_]) : List Bool).getD _ false = _
  rw [appRead]
  simpa [runLength] using hf x
private lemma applyGate {α m t c} {I : α → Fin m → Bool} (op : GateOp) (ho : legal t op)
    (fs : List (α → Bool)) (hl : fs.length ≤ 2) (hf : ∀ f ∈ fs, Read I c f) :
    ∃ d, Grows t c d 1 ∧ Read I d (fun x => op.eval (fs.map fun f => f x)) := by
  classical
  let idx (f : α → Bool) := if h : Read I c f then h.choose else 0
  apply emit I c ⟨op,fs.map idx⟩ ⟨ho,by simpa using hl⟩
  intro x
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro f h
  exact (by simpa [idx,hf f h] using (hf f h).choose_spec x)
private lemma trueGate {α m t} (I : α → Fin m → Bool) (c : List Gate) :
    ∃ d, Grows t c d 1 ∧ Read I d (fun _ => true) :=
  emit I c ⟨.and,[]⟩ ⟨Or.inl rfl,by simp⟩ _ (fun _ => rfl)
private lemma orGate {α m t c} {I : α → Fin m → Bool} {f g}
    (hf : Read I c f) (hg : Read I c g) :
    ∃ d, Grows t c d 1 ∧ Read I d (fun x => f x || g x) := by
  obtain ⟨j,hj⟩ := hf
  obtain ⟨k,hk⟩ := hg
  exact emit I c ⟨.or,[j,k]⟩ ⟨Or.inr (Or.inl rfl),by simp⟩ _ (fun x => by
    simp only [List.map_cons,List.map_nil,GateOp.eval,List.any_cons,id_eq,List.any_nil,Bool.or_false,hj,hk])
private lemma sim {α m t} (I : α → Fin m → Bool) (gs : List Gate) (hg : ok t gs)
    (c : List Gate) (w : α → List Bool) (l : ℕ) (hl : ∀ x, (w x).length=l)
    (hw : ∀ j, Read I c (fun x => (w x).getD j false)) :
    ∃ d, Grows t c d gs.length ∧ ∀ j, Read I d (fun x => (run gs (w x)).getD j false) := by
  induction gs generalizing c w l with
  | nil => exact ⟨c,idle c _,hw⟩
  | cons g gs ih =>
    let v := fun x => g.op.eval (g.inputs.map fun j => (w x).getD j false)
    have hg' := hg g (by simp)
    obtain ⟨e,he,hv⟩ := applyGate g.op hg'.1 (g.inputs.map fun j x => (w x).getD j false)
      (by simpa using hg'.2) (fun _ h => by obtain ⟨j,_,rfl⟩ := List.mem_map.mp h; exact hw j)
    have hr : Read I e v := by simpa [v,List.map_map,Function.comp_def] using hv
    obtain ⟨d,hd,h⟩ := ih (fun q hq => hg q (by simp [hq])) e (fun x => w x ++ [v x])
      (l+1) (by simp [hl]) (fun j => by
        by_cases hj : j=l
        · simpa only [appRead,hl,hj,ite_true] using hr
        · simpa only [appRead,hl,ite_eq_right_iff.mpr (fun h => (hj h).elim)] using (hw j).lift he)
    exact ⟨d,compose he hd (by simp; omega),h⟩
private lemma monoOk {N : Circuit} : ok false N.gates ↔ MetaComplexity.Monotone2 N := by
  simp [ok,legal,MetaComplexity.Monotone2]
private lemma ofFnReads {α m n c} {I : α → Fin m → Bool} (f : α → Fin n → Bool)
    (h : ∀ j, Read I c (fun x => f x j)) (k : ℕ) :
    Read I c (fun x => (List.ofFn (f x)).getD k false) := by
  by_cases hk : k<n
  · simpa [List.getD_eq_getElem?_getD,hk] using h ⟨k,hk⟩
  · simpa [List.getD_eq_getElem?_getD,hk] using zeroRead I c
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

private theorem evalMono (D : Circuit) (hm : PEqualNP.MetaComplexity.Monotone2 D)
    {x y : List Bool} (h : List.Forall₂ (· ≤ ·) x y) : D.eval x ≤ D.eval y := by
  apply lookup (gatesMono D.gates _ h)
  intro g hg
  simpa using (hm g hg).1

private abbrev X (n : ℕ) := Fin n → Bool
private def force {n} (S : Finset (Fin n)) (x : X n) : X n :=
  fun i => if i ∈ S then true else x i
private def wt {n} (x : X n) := (Finset.univ.filter (fun i => x i=true)).card
private lemma force_insert {n} (S : Finset (Fin n)) (j : Fin n) (x : X n) :
    force (insert j S) x = Function.update (force S x) j true := by
  funext i
  by_cases h : i=j <;> simp [force,h,Function.update_of_ne]
private lemma force_le {n} (S : Finset (Fin n)) (x : X n) : x ≤ force S x := by
  intro i
  by_cases h : i ∈ S <;> simp [force,h]
private lemma force_wt {n} (S : Finset (Fin n)) (x : X n) (h : ∀ i ∈ S, x i=false) :
    wt (force S x) = wt x + S.card := by
  unfold wt
  have eqn : Finset.univ.filter (fun i => force S x i=true) =
      Finset.univ.filter (fun i => x i=true) ∪ S := by
    ext j
    by_cases hj : j ∈ S <;> simp [force,hj]
  rw [eqn,Finset.card_union_of_disjoint]
  exact Finset.disjoint_left.mpr (fun i hi hS => by simp [h i hS] at hi)
private def atC {n} (C : Circuit) (x : X n) := C.eval (List.ofFn x)
private def window {n} (L H : Circuit) (x : X n) := atC L x=true ∧ atC H x=false
private def predBit {n} (H : Circuit) (R : Finset (Fin n) → X n → Bool)
    (S : Finset (Fin n)) (x : X n) (j : Fin n) :=
  if j ∈ S then false else atC H (force (insert j S) x) || R (insert j S) x
private def values {n} (H D : Circuit) : ℕ → Finset (Fin n) → X n → Bool
  | 0, _, _ => false
  | r+1,S,x => D.eval (List.ofFn (force S x) ++ List.ofFn (predBit H (values H D r) S x))
private lemma dualOrder {n} (D : Circuit) (hm : MetaComplexity.Monotone2 D) (x y z : X n)
    (h : y ≤ z) :
    D.eval (List.ofFn x ++ List.ofFn y) ≤ D.eval (List.ofFn x ++ List.ofFn z) :=
  evalMono D hm (List.rel_append (inputs (fun _ => le_rfl)) (inputs h))
private lemma update_le {n} (x : X n) (j : Fin n) : x ≤ Function.update x j true := by
  intro i
  by_cases h : i=j <;> simp [h,Function.update_of_ne]
private lemma sound {n} (L H D : Circuit) (f : X n → Bool)
    (hm : MetaComplexity.Monotone2 D)
    (hd : ∀ x, D.eval (List.ofFn x ++ List.ofFn (fun i => !(x i))) = f x)
    (r) (S : Finset (Fin n)) (x : X n) (hw : window L H (force S x))
    (hf : f (force S x) = false) : values H D r S x = false := by
  induction r generalizing S with
  | zero => rfl
  | succ r ih =>
    have hle : predBit H (values H D r) S x ≤ fun i => !(force S x i) := by
      intro i
      change predBit H (values H D r) S x i ≤ !(force S x i)
      by_cases hi : i ∈ S
      · simp [predBit,hi]
      · cases hx : force S x i with
        | false => simp
        | true =>
          have heq : force (insert i S) x = force S x := by
            rw [force_insert,← hx,Function.update_eq_self]
          have ih' := ih (insert i S) (heq ▸ hw) (heq ▸ hf)
          simp [predBit,hi,heq,hw.2,ih']
    have h := dualOrder D hm (force S x) _ _ hle
    rw [hd,hf] at h
    exact le_antisymm h (Bool.false_le _)
private lemma completeVal {n W} (L H D : Circuit) (f : X n → Bool)
    (hm : MetaComplexity.Monotone2 D) (hlo : MetaComplexity.Monotone2 L)
    (hd : ∀ x, D.eval (List.ofFn x ++ List.ofFn (fun i => !(x i))) = f x)
    (width : ∀ (x y : X n), x ≤ y → window L H x → window L H y → wt y + 1 ≤ wt x + W)
    (inc : ∀ x y, x ≤ y → window L H x → window L H y → f x=true → f y=true)
    (r) (S : Finset (Fin n)) (x : X n) (hx : window L H x) (hw : window L H (force S x))
    (hz : ∀ i ∈ S, x i=false) (hr : W ≤ S.card+r) (hf : f (force S x) = true) :
    values H D r S x = true := by
  induction r generalizing S with
  | zero =>
    have h := width x (force S x) (force_le S x) hx hw
    rw [force_wt S x hz] at h
    omega
  | succ r ih =>
    have hle : (fun i => !(force S x i)) ≤ predBit H (values H D r) S x := by
      intro i
      change (!(force S x i)) ≤ predBit H (values H D r) S x i
      cases hbit : force S x i with
      | true => simp
      | false =>
        have hi : i ∉ S := by intro hi; simp [force,hi] at hbit
        have hxi : x i=false := by simpa [force,hi] using hbit
        have hu : force S x ≤ force (insert i S) x := force_insert S i x ▸ update_le _ _
        cases hh : atC H (force (insert i S) x) with
        | true => simp [predBit,hi,hh]
        | false =>
          have hl := evalMono L hlo (inputs hu)
          change atC L (force S x) ≤ atC L (force (insert i S) x) at hl
          have hw' : window L H (force (insert i S) x) := ⟨Bool.le_iff_imp.mp hl hw.1,hh⟩
          have h' := ih (insert i S) hw' (fun j hj => by
            rcases Finset.mem_insert.mp hj with rfl|hj
            · exact hxi
            · exact hz _ hj) (by rw [Finset.card_insert_of_notMem hi]; omega)
            (inc _ _ hu hw hw' hf)
          simp [predBit,hi,hh,h']
    have h := dualOrder D hm (force S x) _ _ hle
    rw [hd,hf] at h
    exact le_antisymm (Bool.le_true _) h
private def ident (n : ℕ) (x : X n) := x
private lemma inWire {n} (c : List Gate) (i : Fin n) : Read (ident n) c (fun x => x i) := by
  refine ⟨i,fun x => ?_⟩
  rw [runOld _ _ (by simp)]
  simp [ident,List.getD_eq_getElem?_getD]
private lemma forceRead {n c} (h : Read (ident n) c (fun _ => true)) (S : Finset (Fin n))
    (j : Fin n) : Read (ident n) c (fun x => force S x j) := by
  by_cases hj : j ∈ S
  · simpa [force,hj] using h
  · simpa [force,hj] using inWire c j
private lemma concatReads {n c} (y z : X n → X n) (hy : ∀ j, Read (ident n) c (fun x => y x j))
    (hz : ∀ j, Read (ident n) c (fun x => z x j)) (k : ℕ) :
    Read (ident n) c (fun x => (List.ofFn (y x) ++ List.ofFn (z x)).getD k false) := by
  by_cases hk : k<n
  · simpa only [List.getD_eq_getElem?_getD,List.getElem?_append_left (by simpa using hk : k < (List.ofFn _).length)] using ofFnReads y hy k
  · convert ofFnReads z hz (k-n) using 1
    funext x
    rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by simp; omega)]
    simp [List.getD_eq_getElem?_getD]
private lemma block {n c r} (H D : Circuit) (hH : ok false H.gates) (hD : ok false D.gates)
    (S : Finset (Fin n))
    (prev : ∀ i ∉ S, Read (ident n) c (values H D r (insert i S))) :
    ∃ d, Grows false c d (D.size+n*(H.size+2)) ∧ Read (ident n) d (values H D (r+1) S) := by
  let I := ident n
  obtain ⟨b,hb,bits⟩ := batch (t := false) Finset.univ c (H.size+2) (fun d (i : Fin n) =>
      Read I d (fun x => force S x i) ∧ Read I d (fun x => predBit H (values H D r) S x i))
    (fun h hd => ⟨h.1.lift hd,h.2.lift hd⟩) (fun i _ d _ hd => by
      obtain ⟨a,ha,one⟩ := trueGate (t := false) I d
      have pos := forceRead one S i
      by_cases hi : i ∈ S
      · refine ⟨a,compose ha (idle a 0) (by omega),pos,?_⟩
        simpa [predBit,hi] using zeroRead I a
      · let y := force (insert i S)
        obtain ⟨e,he,outs⟩ := sim I H.gates hH a (fun x => List.ofFn (y x)) n (by simp)
          (ofFnReads y (forceRead one (insert i S)))
        have hw : Read I e (fun x => atC H (y x)) := outs H.output
        obtain ⟨q,hq,hh⟩ := orGate (t := false) hw ((((prev i hi).lift hd).lift ha).lift he)
        refine ⟨q,compose ha (compose he hq (le_refl _)) (by unfold Circuit.size; omega),
          (pos.lift he).lift hq,?_⟩
        simpa [predBit,hi,y] using hh)
  let y := force S
  let z := predBit H (values H D r) S
  obtain ⟨d,hd,hh⟩ := sim I D.gates hD b (fun x => List.ofFn (y x) ++ List.ofFn (z x)) (n+n)
    (by simp) (concatReads y z (fun j => (bits j (Finset.mem_univ _)).1)
      (fun j => (bits j (Finset.mem_univ _)).2))
  exact ⟨d,compose hb hd (by simp [Circuit.size,Nat.add_comm]),hh D.output⟩
private lemma layers {n} (H D : Circuit) (hH : ok false H.gates) (hD : ok false D.gates)
    (r k : ℕ) :
    ∃ c, Grows false [] c ((∑ h ∈ Finset.range r, n.choose (k+h)) * (D.size+n*(H.size+2))) ∧
      ∀ S : Finset (Fin n), S.card=k → Read (ident n) c (values H D r S) := by
  induction r generalizing k with
  | zero => exact ⟨[],idle [] _,fun _ _ => zeroRead _ _⟩
  | succ r ih =>
    obtain ⟨c,hc,hr⟩ := ih (k+1)
    let T := (Finset.univ : Finset (Fin n)).powersetCard k
    obtain ⟨d,hd,h⟩ := batch T c (D.size+n*(H.size+2))
      (fun e S => Read (ident n) e (values H D (r+1) S)) (fun h he => h.lift he)
      (fun S hS e _ he => block H D hH hD S (fun i hi =>
        (hr _ (by rw [Finset.card_insert_of_notMem hi,(Finset.mem_powersetCard.mp hS).2])).lift he))
    refine ⟨d,compose hc hd ?_,fun S hS => h S (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hS⟩)⟩
    rw [Finset.sum_range_succ',Nat.add_mul]
    simp [T,Nat.add_comm,Nat.add_left_comm]

end PEqualNP.Outside.L_clb_527

theorem PEqualNP.Outside.L_clb_527 : ∀ (n s a b W : ℕ) (glo ghi D : PEqualNP.CircuitLowerBounds.Circuit) (f : (Fin n → Bool) → Bool),
  1 ≤ W →
  PEqualNP.MetaComplexity.Monotone2 glo → glo.size ≤ a →
  PEqualNP.MetaComplexity.Monotone2 ghi → ghi.size ≤ b →
  (∀ x : Fin n → Bool, ghi.eval (List.ofFn x) = true → glo.eval (List.ofFn x) = true) →
  (∀ x y : Fin n → Bool, (∀ i : Fin n, x i = true → y i = true) →
    glo.eval (List.ofFn x) = true → ghi.eval (List.ofFn x) = false →
    glo.eval (List.ofFn y) = true → ghi.eval (List.ofFn y) = false →
    (Finset.univ.filter (fun i : Fin n => y i = true)).card + 1 ≤
      (Finset.univ.filter (fun i : Fin n => x i = true)).card + W) →
  (∀ x y : Fin n → Bool, (∀ i : Fin n, x i = true → y i = true) →
    glo.eval (List.ofFn x) = true → ghi.eval (List.ofFn x) = false →
    glo.eval (List.ofFn y) = true → ghi.eval (List.ofFn y) = false →
    f x = true → f y = true) →
  PEqualNP.MetaComplexity.Monotone2 D → D.size ≤ 2 * s →
  (∀ y : Fin n → Bool, D.eval (List.ofFn y ++ List.ofFn (fun i : Fin n => !y i)) = f y) →
  ∃ M : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 M ∧
    M.size ≤ (∑ d ∈ Finset.range W, n.choose d) * (2 * s + n * (a + b + 2)) ∧
    ∀ x : Fin n → Bool, glo.eval (List.ofFn x) = true → ghi.eval (List.ofFn x) = false →
      M.eval (List.ofFn x) = f x := by
  open L_clb_527 in
  intro n s a b W L H D f _ hL _ hH hb _ width inc hD hs hd
  obtain ⟨c,hc,hr⟩ := layers (n := n) H D (monoOk.mpr hH) (monoOk.mpr hD) W 0
  obtain ⟨j,hj⟩ := hr ∅ rfl
  obtain ⟨t,hct,hok,hlen⟩ := hc
  simp only [List.nil_append] at hct
  subst t
  refine ⟨⟨c,j⟩,monoOk.mp hok,?_,?_⟩
  · simp only [Nat.zero_add] at hlen
    apply hlen.trans
    apply Nat.mul_le_mul_left
    exact Nat.add_le_add hs (Nat.mul_le_mul_left n (by omega))
  · intro x hx hy
    change (run c (List.ofFn (ident n x))).getD j false = _
    rw [hj]
    have heq : force ∅ x = x := by funext i; simp [force]
    have hw : window L H x := ⟨hx,hy⟩
    cases hfx : f x with
    | false => exact sound L H D f hD hd W ∅ x (heq ▸ hw) (heq ▸ hfx)
    | true =>
      apply completeVal (W := W) L H D f hD hL hd _ _ W ∅ x hw (heq ▸ hw) (by simp) (by simp) (heq ▸ hfx)
      · intro u v huv hu hv
        exact width u v (fun i => Bool.le_iff_imp.mp (huv i)) hu.1 hu.2 hv.1 hv.2
      · intro u v huv hu hv
        exact inc u v (fun i => Bool.le_iff_imp.mp (huv i)) hu.1 hu.2 hv.1 hv.2
