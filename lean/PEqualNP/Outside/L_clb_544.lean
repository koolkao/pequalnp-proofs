import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_544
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
private lemma andGate {α m t c} {I : α → Fin m → Bool} {f g}
    (hf : Read I c f) (hg : Read I c g) :
    ∃ d, Grows t c d 1 ∧ Read I d (fun x => f x && g x) := by
  obtain ⟨j,hj⟩ := hf
  obtain ⟨k,hk⟩ := hg
  exact emit I c ⟨.and,[j,k]⟩ ⟨Or.inl rfl,by simp⟩ _ (fun x => by
    simp only [List.map_cons,List.map_nil,GateOp.eval,List.all_cons,id_eq,List.all_nil,Bool.and_true,hj,hk])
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
private def PairRead {α m} (I : α → Fin m → Bool) (c : List Gate) (f : α → Bool) :=
  Read I c f ∧ Read I c (fun x => !(f x))
private lemma PairRead.lift {α m c d k t} {I : α → Fin m → Bool} {f} (h : PairRead I c f)
    (he : Grows t c d k) : PairRead I d f := ⟨h.1.lift he,h.2.lift he⟩
private lemma PairRead.neg {α m c} {I : α → Fin m → Bool} {f} (h : PairRead I c f) :
    PairRead I c (fun x => !(f x)) := ⟨h.2,by simpa using h.1⟩
private lemma dualAnd {α m c} {I : α → Fin m → Bool} {f g} (h : PairRead I c f)
    (h' : PairRead I c g) :
    ∃ d, Grows false c d 2 ∧ PairRead I d (fun x => f x && g x) := by
  obtain ⟨e,he,hp⟩ := andGate (t := false) h.1 h'.1
  obtain ⟨d,hd,hq⟩ := orGate (t := false) (h.2.lift he) (h'.2.lift he)
  exact ⟨d,compose he hd (by decide),hp.lift hd,by simpa only [Bool.not_and] using hq⟩
private lemma dualOr {α m c} {I : α → Fin m → Bool} {f g} (h : PairRead I c f)
    (h' : PairRead I c g) :
    ∃ d, Grows false c d 2 ∧ PairRead I d (fun x => f x || g x) := by
  obtain ⟨e,he,hp⟩ := orGate (t := false) h.1 h'.1
  obtain ⟨d,hd,hq⟩ := andGate (t := false) (h.2.lift he) (h'.2.lift he)
  exact ⟨d,compose he hd (by decide),hp.lift hd,by simpa only [Bool.not_or] using hq⟩
private lemma dualGate {α m c} {I : α → Fin m → Bool} (g : Gate)
    (hg : legal true g.op ∧ g.inputs.length ≤ 2) (f : ℕ → α → Bool)
    (hb : PairRead I c (fun _ => false)) (hf : ∀ j, PairRead I c (f j)) :
    ∃ d, Grows false c d 2 ∧ PairRead I d (fun x => g.op.eval (g.inputs.map fun j => f j x)) := by
  obtain ⟨op,ins⟩ := g
  obtain ⟨ho,hl⟩ := hg
  change ins.length ≤ 2 at hl
  rcases ho with rfl|rfl|⟨_,rfl⟩ <;> cases ins with
  | nil => first | exact ⟨c,idle c _,hb⟩ | exact ⟨c,idle c _,hb.neg⟩
  | cons a ins =>
    cases ins with
    | nil =>
      first | simpa [GateOp.eval] using (show ∃ d, Grows false c d 2 ∧ PairRead I d (f a) from ⟨c,idle c _,hf a⟩)
            | exact ⟨c,idle c _,(hf a).neg⟩
    | cons b ins =>
      cases ins with
      | nil =>
        first | simpa [GateOp.eval] using dualAnd (hf a) (hf b)
              | simpa [GateOp.eval] using dualOr (hf a) (hf b)
              | exact ⟨c,idle c _,(hf a).neg⟩
      | cons k ks => simp at hl
private lemma dualSim {α m} (I : α → Fin m → Bool) (gs : List Gate) (hg : ok true gs)
    (c : List Gate) (w : α → List Bool) (l : ℕ) (hl : ∀ x, (w x).length=l)
    (hb : PairRead I c (fun _ => false))
    (hw : ∀ j, PairRead I c (fun x => (w x).getD j false)) :
    ∃ d, Grows false c d (2*gs.length) ∧ ∀ j, PairRead I d (fun x => (run gs (w x)).getD j false) := by
  induction gs generalizing c w l with
  | nil => exact ⟨c,idle c _,hw⟩
  | cons g gs ih =>
    let v := fun x => g.op.eval (g.inputs.map fun j => (w x).getD j false)
    obtain ⟨e,he,hv⟩ := dualGate g (hg g (by simp)) (fun j x => (w x).getD j false) hb hw
    obtain ⟨d,hd,h⟩ := ih (fun q hq => hg q (by simp [hq])) e (fun x => w x ++ [v x])
      (l+1) (by simp [hl]) (hb.lift he) (fun j => by
        by_cases hj : j=l
        · simpa only [appRead,hl,hj,ite_true] using hv
        · simpa only [appRead,hl,ite_eq_right_iff.mpr (fun h => (hj h).elim)] using (hw j).lift he)
    exact ⟨d,compose he hd (by simp; omega),h⟩
private lemma monoOk {N : Circuit} : ok false N.gates ↔ MetaComplexity.Monotone2 N := by
  simp [ok,legal,MetaComplexity.Monotone2]
private lemma fanOk {N : Circuit} : ok true N.gates ↔ MetaComplexity.FanInTwo N := by
  simp [ok,legal,MetaComplexity.FanInTwo]
private lemma ofFnReads {α m n c} {I : α → Fin m → Bool} (f : α → Fin n → Bool)
    (h : ∀ j, Read I c (fun x => f x j)) (k : ℕ) :
    Read I c (fun x => (List.ofFn (f x)).getD k false) := by
  by_cases hk : k<n
  · simpa [List.getD_eq_getElem?_getD,hk] using h ⟨k,hk⟩
  · simpa [List.getD_eq_getElem?_getD,hk] using zeroRead I c
private abbrev Bits (n : ℕ) := Fin n → Bool

private theorem lookup {xs ys : List Bool} (h : List.Forall₂ (· ≤ ·) xs ys) (i : ℕ) :
    xs.getD i false ≤ ys.getD i false := by
  induction h generalizing i with
  | nil => exact le_rfl
  | cons hab _ ih => cases i with
    | zero => exact hab
    | succ i => exact ih i

private theorem inputs {n : ℕ} {x y : Bits n} (h : ∀ i, x i ≤ y i) :
    List.Forall₂ (· ≤ ·) (List.ofFn x) (List.ofFn y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ]
    exact .cons (h 0) (ih (fun i => h i.succ))

private def usual (g : Gate) (l : List Bool) :=
  g.op.eval (g.inputs.map (fun i => l.getD i false))

private theorem usualMono {g : Gate} (hg : g.op = .and ∨ g.op = .or)
    {l r : List Bool} (h : List.Forall₂ (· ≤ ·) l r) : usual g l ≤ usual g r := by
  apply Bool.le_iff_imp.mpr
  rcases hg with ha | ho
  · simp [usual, ha, GateOp.eval, List.all_eq_true]
    intro hall i hi
    exact Bool.le_iff_imp.mp (lookup h i) (hall i hi)
  · simp [usual, ho, GateOp.eval, List.any_eq_true]
    intro i hi hv
    exact ⟨i, hi, Bool.le_iff_imp.mp (lookup h i) hv⟩

private lemma runMono (gs : List Gate) (hg : ok false gs) {w v : List Bool}
    (h : List.Forall₂ (· ≤ ·) w v) : List.Forall₂ (· ≤ ·) (run gs w) (run gs v) := by
  induction gs generalizing w v with
  | nil => exact h
  | cons g gs ih =>
    apply ih (fun q hq => hg q (by simp [hq]))
    apply List.rel_append h (.cons (usualMono ?_ h) .nil)
    simpa [legal] using (hg g (by simp)).1

private def rails {n} (x y : Bits n) : Bits (n+n) := Fin.addCases x y
private def canon {n} (x : Bits n) := rails x (fun i => !(x i))

private lemma dualize {n} (C : Circuit) (hc : MetaComplexity.FanInTwo C) :
    ∃ D : Circuit, ok false D.gates ∧ D.size ≤ 2*C.size+1 ∧
      ∀ x : Bits n, D.eval (List.ofFn (canon x)) = C.eval (List.ofFn x) := by
  let I := @canon n
  obtain ⟨a,ha,one⟩ := trueGate (t := false) I []
  have pos (j : Fin n) : Read I a (fun x => x j) := by
    simpa only [I,canon,rails,Fin.addCases_left,Fin.addCases_right] using (inputRead I (Fin.castAdd n j)).lift ha
  have neg (j : Fin n) : Read I a (fun x => !(x j)) := by
    simpa only [I,canon,rails,Fin.addCases_left,Fin.addCases_right] using (inputRead I (Fin.natAdd n j)).lift ha
  have pair (k) : PairRead I a (fun x => (List.ofFn x).getD k false) := by
    refine ⟨ofFnReads id pos k,?_⟩
    by_cases hk : k<n
    · simpa [List.getD_eq_getElem?_getD,hk] using neg ⟨k,hk⟩
    · simpa [List.getD_eq_getElem?_getD,hk] using one
  obtain ⟨d,hd,outs⟩ := dualSim I C.gates (fanOk.mpr hc) a List.ofFn n
    (by simp) ⟨zeroRead _ _,one⟩ pair
  obtain ⟨j,hj⟩ := (outs C.output).1
  obtain ⟨r,hr,hok,hlen⟩ := compose ha hd (m := 2*C.size+1) (by change 1+2*C.size ≤ _; omega)
  simp only [List.nil_append] at hr
  subst r
  exact ⟨⟨d,j⟩,hok,hlen,hj⟩

private def count {n} (S : Finset (Fin n)) (x : Bits n) :=
  (S.filter (fun i => x i = true)).card

private def thr {n} (S : Finset (Fin n)) (k : ℕ) (x : Bits n) := decide (k ≤ count S x)

private lemma thrStep {n} (S : Finset (Fin n)) (i : Fin n) (hi : i ∉ S) (j : ℕ) (x : Bits n) :
    thr (insert i S) (j+1) x = (thr S (j+1) x || (x i && thr S j x)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [thr,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  cases hx : x i <;> simp [count,Finset.filter_insert,hi,hx]; omega

private lemma thresholds {n} (S : Finset (Fin n)) (b : ℕ) (c : List Gate)
    (one : Read (@id (Bits n)) c (fun _ => true))
    (bits : ∀ i, Read (@id (Bits n)) c (fun x => x i)) :
    ∃ d, Grows false c d (S.card * (2*b)) ∧
      ∀ j ≤ b, Read (@id (Bits n)) d (thr S j) := by
  let I := @id (Bits n)
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨c,idle c _,?_⟩
    intro j _
    cases j with
    | zero => exact one
    | succ j => convert zeroRead I c using 1
                funext x
                simp [thr,count]
  | @insert i S hi ih =>
    obtain ⟨a,ha,prev⟩ := ih
    obtain ⟨d,hd,outs⟩ := batch (t := false) (Finset.range b) a 2
      (fun d j => Read I d (thr (insert i S) (j+1))) (fun h he => h.lift he)
      (fun j hj d _ hd => by
        have hj' := Finset.mem_range.mp hj
        obtain ⟨p,hp,hv⟩ := andGate (t := false) (((bits i).lift ha).lift hd)
          ((prev j (by omega)).lift hd)
        obtain ⟨q,hq,h⟩ := orGate (t := false) (((prev (j+1) (by omega)).lift hd).lift hp) hv
        exact ⟨q,compose hp hq (by decide),by convert h using 1; funext x; exact thrStep S i hi j x⟩)
    refine ⟨d,compose ha hd (by simp [hi,Nat.add_mul]; omega),?_⟩
    intro j hj
    cases j with
    | zero => exact (one.lift ha).lift hd
    | succ j => exact outs j (Finset.mem_range.mpr hj)

private lemma emptyCase (f : Bits 0 → Bool) :
    ∃ C : Circuit, MetaComplexity.Monotone2 C ∧ C.size ≤ 1 ∧
      ∀ x : Bits 0, C.eval (List.ofFn x) = f x := by
  let x₀ : Bits 0 := Fin.elim0
  cases h : f x₀ with
  | false =>
    refine ⟨⟨[],0⟩,by simp [MetaComplexity.Monotone2],by decide,?_⟩
    intro x
    rw [Subsingleton.elim x x₀,h]
    rfl
  | true =>
    refine ⟨⟨[⟨.and,[]⟩],0⟩,by simp [MetaComplexity.Monotone2],by decide,?_⟩
    intro x
    rw [Subsingleton.elim x x₀,h]
    rfl

private def negBit {n} (l : ℕ) (v : Fin n → Bits n → Bool) (x : Bits n) (i : Fin n) :=
  thr (Finset.univ.erase i) l x && v i x

private lemma railsMono {n} (x y z : Bits n) (h : ∀ i, y i ≤ z i) :
    ∀ j, rails x y j ≤ rails x z j := by
  apply Fin.addCases
  · intro j; simp only [rails,Fin.addCases_left,le_refl]
  · intro j; simpa only [rails,Fin.addCases_right] using h j

private lemma correct {n l top} (f : Bits n → Bool) (D : Circuit) (hd : ok false D.gates)
    (hdv : ∀ x, D.eval (List.ofFn (canon x)) = f x)
    (v : Fin n → Bits n → Bool) (m : Bits n → Bool)
    (hm : ∀ x, l+1 ≤ count Finset.univ x → count Finset.univ x ≤ top → m x = f x)
    (hp : ∀ i x, count Finset.univ x = l → f x = true → x i = false → v i x = true)
    (hq : ∀ i x, l+1 ≤ count Finset.univ x → count Finset.univ x ≤ top →
      f x = false → x i = true → v i x = false)
    (x : Bits n) (hl : l ≤ count Finset.univ x) (ht : count Finset.univ x ≤ top) :
    (D.eval (List.ofFn (rails x (negBit l v x))) || (thr Finset.univ (l+1) x && m x)) = f x := by
  have mono {y z : Bits n} (h : ∀ i, y i ≤ z i) :
      D.eval (List.ofFn (rails x y)) ≤ D.eval (List.ofFn (rails x z)) :=
    lookup (runMono _ hd (inputs (railsMono x y z h))) D.output
  cases hx : f x with
  | false =>
    have small (i) : negBit l v x i ≤ !(x i) := by
      cases hi : x i with
      | false => simp
      | true =>
        by_cases hl' : l+1 ≤ count Finset.univ x
        · simp [negBit,hq i x hl' ht hx hi]
        · have hm' : i ∈ Finset.univ.filter (fun j => x j = true) := by simp [hi]
          have hc : count (Finset.univ.erase i) x + 1 = count Finset.univ x := by
            simpa [count,Finset.filter_erase] using Finset.card_erase_add_one hm'
          have hh : ¬ l ≤ count (Finset.univ.erase i) x := by omega
          simp [negBit,thr,hh]
    have h := mono small
    change _ ≤ D.eval (List.ofFn (canon x)) at h
    rw [hdv,hx] at h
    have h' := le_antisymm h (Bool.false_le _)
    by_cases hu : l+1 ≤ count Finset.univ x
    · simp [hm x hu ht,hx, h']
    · simp [thr,hu,h']
  | true =>
    by_cases hu : l+1 ≤ count Finset.univ x
    · simp [thr,hu,hm x hu ht,hx]
    · have he : count Finset.univ x = l := by omega
      have large (i) : (!(x i)) ≤ negBit l v x i := by
        cases hi : x i with
        | true => simp
        | false =>
          have hc : count (Finset.univ.erase i) x = count Finset.univ x := by
            simp [count,Finset.filter_erase,Finset.erase_eq_of_notMem,hi]
          simp [negBit,thr,hc,hl,hp i x he hx hi]
      have h := mono large
      change D.eval (List.ofFn (canon x)) ≤ _ at h
      rw [hdv,hx] at h
      simp [Bool.le_iff_imp.mp h rfl]

private lemma assemble {n l} (M Fm D : Circuit) (o : Fin n → ℕ)
    (hM : MetaComplexity.Monotone2 M) (hF : MetaComplexity.Monotone2 Fm)
    (hd : ok false D.gates) (hn : 0<n) :
    ∃ C : Circuit, MetaComplexity.Monotone2 C ∧
      C.size ≤ M.size + Fm.size + D.size + (2*n*(n+1)*(l+1)+n+2) ∧
      ∀ x : Bits n, C.eval (List.ofFn x) =
        (D.eval (List.ofFn (rails x (negBit l (fun i z => (Fm.wires (List.ofFn z)).getD (o i) false) x))) ||
          (thr Finset.univ (l+1) x && M.eval (List.ofFn x))) := by
  let I := @id (Bits n)
  let S := (Finset.univ : Finset (Fin n))
  let v (i : Fin n) (x : Bits n) := (Fm.wires (List.ofFn x)).getD (o i) false
  have start : Grows false [] Fm.gates Fm.size := ⟨_,by simp,monoOk.mpr hF,le_rfl⟩
  have vread (i) : Read I Fm.gates (v i) := ⟨o i,fun _ => rfl⟩
  have bits (i) := (inputRead I i).lift start
  obtain ⟨a,ha,outs⟩ := sim I M.gates (monoOk.mpr hM) Fm.gates List.ofFn n (by simp)
    (ofFnReads I bits)
  have mread : Read I a (fun x => M.eval (List.ofFn x)) := outs M.output
  obtain ⟨b,hb,one⟩ := trueGate (t := false) I a
  obtain ⟨c,hc,levels⟩ := thresholds S (l+1) b one (fun i => ((bits i).lift ha).lift hb)
  obtain ⟨d,hdr,neg⟩ := batch (t := false) S c (n*(2*l)+1)
    (fun q i => Read I q (fun x => negBit l v x i)) (fun h he => h.lift he)
    (fun i _ q _ hq => by
      have pre := compose ha (compose hb (compose hc hq (le_refl _)) (le_refl _)) (le_refl _)
      obtain ⟨p,hp,lv⟩ := thresholds (S.erase i) l q ((one.lift hc).lift hq)
        (fun k => (bits k).lift pre)
      obtain ⟨u,hu,h⟩ := andGate (t := false) (lv l le_rfl) (((vread i).lift pre).lift hp)
      have hcard : (S.erase i).card ≤ n := (Finset.card_le_card (Finset.erase_subset ..)).trans_eq (by simp [S])
      exact ⟨u,compose hp hu (Nat.add_le_add_right (Nat.mul_le_mul_right _ hcard) _),h⟩)
  let z (x : Bits n) := rails x (negBit l v x)
  have through := compose ha (compose hb (compose hc hdr (le_refl _)) (le_refl _)) (le_refl _)
  have rz (k : Fin (n+n)) : Read I d (fun x => z x k) := by
    induction k using Fin.addCases with
    | left i => simpa only [z,rails,Fin.addCases_left,I,id_eq] using (bits i).lift through
    | right i => simpa only [z,rails,Fin.addCases_right] using neg i (Finset.mem_univ _)
  obtain ⟨p,hp,dual⟩ := sim I D.gates hd d (fun x => List.ofFn (z x)) (n+n)
    (by simp) (ofFnReads z rz)
  obtain ⟨q,hq,both⟩ := andGate (t := false) (((levels (l+1) le_rfl).lift hdr).lift hp)
    (((((mread.lift hb).lift hc).lift hdr).lift hp))
  obtain ⟨u,hu,j,hj⟩ := orGate (t := false) ((dual D.output).lift hq) both
  obtain ⟨r,hr,hok,hlen⟩ := compose start (compose through (compose hp (compose hq hu
    (le_refl _)) (le_refl _)) (le_refl _)) (le_refl _)
  simp only [List.nil_append] at hr
  subst r
  refine ⟨⟨u,j⟩,monoOk.mp hok,?_,hj⟩
  simp only [S,Finset.card_univ,Fintype.card_fin] at hlen
  change u.length ≤ M.gates.length + Fm.size + D.gates.length + _
  nlinarith [Nat.mul_le_mul hn hn]

private theorem extendBand : ∀ (n e top s : ℕ) (f : (Fin n → Bool) → Bool),
  e ≤ top → top ≤ n →
  (∀ x y : Fin n → Bool,
    e ≤ (Finset.univ.filter (fun i : Fin n => x i = true)).card →
    (Finset.univ.filter (fun i : Fin n => y i = true)).card ≤ top →
    (∀ i : Fin n, x i = true → y i = true) → f x = true → f y = true) →
  ∀ (l : ℕ) (M Fm : PEqualNP.CircuitLowerBounds.Circuit) (o : Fin n → ℕ),
  e ≤ l → l ≤ top → PEqualNP.MetaComplexity.HasCircuitSize n f s →
  PEqualNP.MetaComplexity.Monotone2 M → PEqualNP.MetaComplexity.Monotone2 Fm →
  (∀ x : Fin n → Bool,
    l + 1 ≤ (Finset.univ.filter (fun i : Fin n => x i = true)).card →
    (Finset.univ.filter (fun i : Fin n => x i = true)).card ≤ top →
    M.eval (List.ofFn x) = f x) →
  (∀ (i : Fin n) (x : Fin n → Bool),
    (Finset.univ.filter (fun p : Fin n => x p = true)).card = l → f x = true → x i = false →
    (Fm.wires (List.ofFn x)).getD (o i) false = true) →
  (∀ (i : Fin n) (y : Fin n → Bool),
    l + 1 ≤ (Finset.univ.filter (fun p : Fin n => y p = true)).card →
    (Finset.univ.filter (fun p : Fin n => y p = true)).card ≤ top → f y = false → y i = true →
    (Fm.wires (List.ofFn y)).getD (o i) false = false) →
  ∃ M' : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 M' ∧
    M'.size ≤ M.size + Fm.size + 2 * s + (2 * n * (n + 1) * (l + 1) + n + 3) ∧
    ∀ x : Fin n → Bool,
      l ≤ (Finset.univ.filter (fun i : Fin n => x i = true)).card →
      (Finset.univ.filter (fun i : Fin n => x i = true)).card ≤ top →
      M'.eval (List.ofFn x) = f x := by
  intro n e top s f _ _ _ l M Fm o _ _ hsize hM hF hm hp hq
  by_cases hn : n = 0
  · subst n
    obtain ⟨C,hC,hs,h⟩ := emptyCase f
    exact ⟨C,hC,by omega,fun x _ _ => h x⟩
  obtain ⟨G,hG,hs,hg⟩ := hsize
  obtain ⟨D,hd,hlen,hdv⟩ := dualize (n := n) G hG
  obtain ⟨C,hC,hc,hval⟩ := assemble (l := l) M Fm D o hM hF hd (by omega)
  refine ⟨C,hC,by omega,?_⟩
  intro x hl ht
  rw [hval]
  exact correct f D hd (fun z => (hdv z).trans (hg z)) _ _ hm hp hq x hl ht

private lemma costStep (n l : ℕ) (hn : 1 ≤ n) (hl : l ≤ n) :
    2*n*(n+1)*(l+1)+n+3 ≤ 2*(n+1)^3 := by
  have h := Nat.mul_le_mul_left (2*n*(n+1)) (Nat.add_le_add_right hl 1)
  nlinarith [Nat.zero_le (n*n)]

private lemma scaleStep {a b c j K : ℕ} (ha : c*a ≤ ((c+1)^j-1)*K)
    (hb : b ≤ (c+1)*a+K) : c*b ≤ ((c+1)^(j+1)-1)*K := by
  have hpos : 1 ≤ (c+1)^j := Nat.one_le_pow _ _ (by omega)
  have hsum := Nat.sub_add_cancel hpos
  have hid : (c+1)^(j+1)-1 = (c+1)*((c+1)^j-1)+c := by
    rw [pow_succ]
    have h := congrArg (fun t => t*(c+1)) hsum
    nlinarith [Nat.sub_add_cancel (show 1 ≤ (c+1)^j*(c+1) from Nat.mul_pos hpos (by omega))]
  rw [hid,Nat.add_mul]
  calc
    c*b ≤ c*((c+1)*a+K) := Nat.mul_le_mul_left _ hb
    _ = (c+1)*(c*a)+c*K := by ring
    _ ≤ _ := by rw [Nat.mul_assoc]; exact Nat.add_le_add_right (Nat.mul_le_mul_left _ ha) _

end PEqualNP.Outside.L_clb_544

theorem PEqualNP.Outside.L_clb_544 : ∀ (n e top s : ℕ) (f : (Fin n → Bool) → Bool),
  e ≤ top → top ≤ n →
  (∀ x y : Fin n → Bool,
    e ≤ (Finset.univ.filter (fun i : Fin n => x i = true)).card →
    (Finset.univ.filter (fun i : Fin n => y i = true)).card ≤ top →
    (∀ i : Fin n, x i = true → y i = true) → f x = true → f y = true) →
  ∀ c q : ℕ, 1 ≤ c → PEqualNP.MetaComplexity.HasCircuitSize n f s →
  (∀ (l : ℕ) (M : PEqualNP.CircuitLowerBounds.Circuit),
    e ≤ l → l ≤ top → PEqualNP.MetaComplexity.Monotone2 M →
    (∀ x : Fin n → Bool,
      l + 1 ≤ (Finset.univ.filter (fun i : Fin n => x i = true)).card →
      (Finset.univ.filter (fun i : Fin n => x i = true)).card ≤ top →
      M.eval (List.ofFn x) = f x) →
    ∃ (Fm : PEqualNP.CircuitLowerBounds.Circuit) (o : Fin n → ℕ),
      PEqualNP.MetaComplexity.Monotone2 Fm ∧ Fm.size ≤ c * M.size + q ∧
      (∀ (i : Fin n) (x : Fin n → Bool),
        (Finset.univ.filter (fun p : Fin n => x p = true)).card = l → f x = true → x i = false →
        (Fm.wires (List.ofFn x)).getD (o i) false = true) ∧
      (∀ (i : Fin n) (y : Fin n → Bool),
        l + 1 ≤ (Finset.univ.filter (fun p : Fin n => y p = true)).card →
        (Finset.univ.filter (fun p : Fin n => y p = true)).card ≤ top → f y = false → y i = true →
        (Fm.wires (List.ofFn y)).getD (o i) false = false)) →
  ∃ M' : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 M' ∧
    c * M'.size ≤ ((c + 1) ^ (top + 1 - e) - 1) * (q + 2 * s + 2 * (n + 1) ^ 3) ∧
    ∀ x : Fin n → Bool,
      e ≤ (Finset.univ.filter (fun i : Fin n => x i = true)).card →
      (Finset.univ.filter (fun i : Fin n => x i = true)).card ≤ top →
      M'.eval (List.ofFn x) = f x := by
  intro n e top s f het htn hmono c q _ hsize hF
  by_cases hn : n = 0
  · subst n
    have ht : top = 0 := by omega
    subst top
    have he : e = 0 := by omega
    subst e
    obtain ⟨C,hC,hs,h⟩ := L_clb_544.emptyCase f
    refine ⟨C,hC,?_,fun x _ _ => h x⟩
    simp only [Nat.zero_add,Nat.sub_zero,pow_one,Nat.add_sub_cancel,one_pow,Nat.mul_one]
    exact Nat.mul_le_mul_left _ (by omega)
  let K := q + 2*s + 2*(n+1)^3
  have step (j : ℕ) (hj : j ≤ top+1-e) :
      ∃ M : PEqualNP.CircuitLowerBounds.Circuit,
        PEqualNP.MetaComplexity.Monotone2 M ∧
        c*M.size ≤ ((c+1)^j-1)*K ∧
        ∀ x : Fin n → Bool,
          top+1-j ≤ L_clb_544.count Finset.univ x →
          L_clb_544.count Finset.univ x ≤ top → M.eval (List.ofFn x) = f x := by
    induction j with
    | zero =>
      refine ⟨⟨[],0⟩,by simp [PEqualNP.MetaComplexity.Monotone2],?_,fun _ h₁ h₂ => by omega⟩
      change c*0 ≤ _
      simp
    | succ j ih =>
      obtain ⟨M,hM,hs,hm⟩ := ih (by omega)
      let l := top-j
      have hel : e ≤ l := by dsimp [l]; omega
      have hlt : l ≤ top := Nat.sub_le ..
      have hl : top+1-j = l+1 := by dsimp [l]; omega
      rw [hl] at hm
      obtain ⟨F,o,hf,hfs,hp,hq⟩ := hF l M hel hlt hM hm
      obtain ⟨C,hC,hcs,hv⟩ := L_clb_544.extendBand n e top s f het htn hmono l M F o
        hel hlt hsize hM hf hm hp hq
      refine ⟨C,hC,L_clb_544.scaleStep hs ?_,?_⟩
      · have hcost := L_clb_544.costStep n l (by omega) (by omega)
        dsimp [K]
        nlinarith
      · have heq : top+1-(j+1) = l := by dsimp [l]; omega
        rw [heq]
        exact hv
  obtain ⟨C,hC,hs,hv⟩ := step (top+1-e) le_rfl
  have heq : top+1-(top+1-e) = e := by omega
  rw [heq] at hv
  exact ⟨C,hC,hs,hv⟩
