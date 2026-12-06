import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_540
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
private lemma Read.pull {α β m c} {I : α → Fin m → Bool} {f} (h : Read I c f) (p : β → α) :
    Read (fun x => I (p x)) c (fun x => f (p x)) := by
  obtain ⟨j,hj⟩ := h
  exact ⟨j,fun x => hj (p x)⟩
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
private lemma notGate {α m c} {I : α → Fin m → Bool} {f} (hf : Read I c f) :
    ∃ d, Grows true c d 1 ∧ Read I d (fun x => !(f x)) := by
  obtain ⟨j,hj⟩ := hf
  exact emit I c ⟨.not,[j]⟩ ⟨Or.inr (Or.inr ⟨rfl,rfl⟩),by simp⟩ _ (fun x => by
    change (!((run c (List.ofFn (I x))).getD j false)) = _; rw [hj])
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
private lemma manyOr {α m t} {I : α → Fin m → Bool} {β : Type} [DecidableEq β]
    (s : Finset β) (f : β → α → Bool) (c : List Gate) (hf : ∀ j ∈ s, Read I c (f j)) :
    ∃ d, Grows t c d s.card ∧ Read I d (fun x => decide (∃ j ∈ s, f j x = true)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨c,idle c _,by simpa using zeroRead I c⟩
  | @insert a s ha ih =>
    obtain ⟨d,hd,hh⟩ := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    obtain ⟨e,he,h⟩ := orGate (t := t) ((hf a (Finset.mem_insert_self ..)).lift hd) hh
    refine ⟨e,compose hd he (by simp [ha]),?_⟩
    convert h using 1
    funext x
    apply Bool.eq_iff_iff.mpr
    simp
private abbrev Samples (n : ℕ) := (Fin n → Bool) × Fin n
private def base {n} (x : Fin n → Bool) (p : Fin (2*n)) : Bool :=
  if (p : ℕ) < n then (List.ofFn x).getD p false else !((List.ofFn x).getD (p.val-n) false)
private def enc {n} (z : Samples n) (p : Fin (2*n)) : Bool :=
  if p.val=z.2.val then true else base z.1 p
private def lo {n} (j : Fin n) : Fin (2*n) := ⟨j.val,by omega⟩
private def hi {n} (j : Fin n) : Fin (2*n) := ⟨n+j.val,by omega⟩
private lemma baseLo {n} (x : Fin n → Bool) (j : Fin n) : base x (lo j) = x j := by
  simp [base,lo,j.isLt,List.getD_eq_getElem?_getD]
private lemma baseHi {n} (x : Fin n → Bool) (j : Fin n) : base x (hi j) = !(x j) := by
  simp [base,hi,List.getD_eq_getElem?_getD]
private lemma encLo {n} (z : Samples n) (j : Fin n) :
    enc z (lo j) = Function.update z.1 z.2 true j := by
  by_cases h : j=z.2
  · simp [enc,lo,h]
  · rw [enc,ite_eq_right (show (lo j).val≠z.2.val from fun he => h (Fin.ext he)),baseLo,Function.update_of_ne h]
private lemma encHi {n} (z : Samples n) (j : Fin n) : enc z (hi j) = !(z.1 j) := by
  rw [enc,ite_eq_right (by dsimp [hi]; omega),baseHi]
private def hit {n} (j : Fin n) (z : Samples n) : Bool := decide (j=z.2 ∧ z.1 z.2=false)
private lemma detect {n} (j : Fin n) (z : Samples n) : (enc z (lo j) && enc z (hi j)) = hit j z := by
  rw [encLo,encHi]
  by_cases h : j=z.2
  · subst j; cases hh : z.1 z.2 <;> simp [hit,hh]
  · simp [hit,h]
private lemma baseCount {n} (x : Fin n → Bool) :
    (Finset.univ.filter (fun p : Fin (2*n) => base x p=true)).card = n := by
  unfold base
  rw [two_mul,Finset.card_filter,Fin.sum_univ_add,← Finset.sum_add_distrib]
  calc
    _ = ∑ _j : Fin n, 1 := by
      apply Finset.sum_congr rfl
      intro j _
      simp [List.getD_eq_getElem?_getD,j.isLt]
      cases x j <;> decide
    _ = _ := by simp
private lemma monoOk {N : Circuit} : ok false N.gates ↔ MetaComplexity.Monotone2 N := by
  simp [ok,legal,MetaComplexity.Monotone2]
private lemma fanOk {N : Circuit} : ok true N.gates ↔ MetaComplexity.FanInTwo N := by
  simp [ok,legal,MetaComplexity.FanInTwo]
private lemma liftOk {gs : List Gate} (h : ok false gs) : ok true gs := by
  intro g hg
  obtain ⟨ho,hl⟩ := h g hg
  exact ⟨ho.elim Or.inl (fun hp => hp.elim (fun h' => Or.inr (Or.inl h'))
    (fun h' => by simp at h')),hl⟩
private lemma ofFnReads {α m n c} {I : α → Fin m → Bool} (f : α → Fin n → Bool)
    (h : ∀ j, Read I c (fun x => f x j)) (k : ℕ) :
    Read I c (fun x => (List.ofFn (f x)).getD k false) := by
  by_cases hk : k<n
  · simpa [List.getD_eq_getElem?_getD,hk] using h ⟨k,hk⟩
  · simpa [List.getD_eq_getElem?_getD,hk] using zeroRead I c
private lemma firstPart {n} (C : Circuit) (hc : ok true C.gates) :
    ∃ N : Circuit, MetaComplexity.Monotone2 N ∧ N.size ≤ 2*C.size + 4*n*(n+2)^2+2 ∧
      ∀ z : Samples n, N.eval (List.ofFn (enc z)) =
        if z.1 z.2 = true then false else C.eval (List.ofFn (Function.update z.1 z.2 true)) := by
  classical
  let I := @enc n
  let S := (Finset.univ : Finset (Fin n))
  obtain ⟨a,ha,hits⟩ := batch (t := false) S [] 1 (fun c j => Read I c (hit j))
    (fun h he => h.lift he) (fun j _ d _ hd => by
      obtain ⟨e,he,hh⟩ := andGate (t := false) ((inputRead I (lo j)).lift hd) ((inputRead I (hi j)).lift hd)
      exact ⟨e,he,by simpa only [I,detect] using hh⟩)
  obtain ⟨b,hb,mask'⟩ := manyOr (t := false) S hit a hits
  have mask : Read I b (fun z => !(z.1 z.2)) := by
    convert mask' using 1
    funext z
    simp [S,hit]
  let T := {z : Samples n // z.1 z.2 = false}
  let J := fun z : T => I z.val
  let F := fun (z : T) => Function.update z.val.1 z.val.2 true
  obtain ⟨b',hb',neg⟩ := batch (t := false) S b (n+1)
    (fun d j => Read J d (fun z => !(F z j))) (fun h he => h.lift he) (fun j _ d _ hd => by
      obtain ⟨e,he,others⟩ := manyOr (t := false) (S.erase j) hit d
        (fun k hk => ((hits k (Finset.mem_of_mem_erase hk)).lift hb).lift hd)
      have he' := compose ha (compose hb (compose hd he (le_refl _)) (le_refl _)) (le_refl _)
      obtain ⟨r,hr,rail⟩ := andGate (t := false)
        (((inputRead I (hi j)).lift he').pull (fun z : T => z.val))
        (others.pull (fun z : T => z.val))
      refine ⟨r,compose he hr (by have := Finset.card_le_card (Finset.erase_subset j S); change (S.erase j).card + 1 ≤ n+1; exact Nat.add_le_add_right (this.trans_eq (by simp [S])) 1),?_⟩
      convert rail using 1
      funext z
      have hz := z.property
      by_cases hj : j=z.val.2
      · subst j
        simp [I,encHi,S,hit,F]
      · simp [I,encHi,S,hit,F,hj,Ne.symm hj,hz])
  obtain ⟨b'',hb'',one⟩ := trueGate (t := false) J b'
  have toB := compose ha (compose hb (compose hb' hb'' (le_refl _)) (le_refl _)) (le_refl _)
  have pos (j : Fin n) : Read J b'' (fun z => F z j) := by
    simpa only [I,encLo] using (((inputRead I (lo j)).lift toB).pull (fun z : T => z.val))
  have pair (k) : PairRead J b'' (fun z => (List.ofFn (F z)).getD k false) := by
    refine ⟨ofFnReads F pos k,?_⟩
    by_cases hk : k<n
    · simpa [List.getD_eq_getElem?_getD,hk] using (neg ⟨k,hk⟩ (Finset.mem_univ _)).lift hb''
    · simpa [List.getD_eq_getElem?_getD,hk] using one
  obtain ⟨d,hd,outs⟩ := dualSim J C.gates hc b'' (fun z => List.ofFn (F z)) n
    (by simp) ⟨zeroRead _ _,one⟩ pair
  have toD := compose hb' (compose hb'' hd (le_refl _)) (le_refl _)
  obtain ⟨u,hu⟩ := mask.lift toD
  obtain ⟨v,hv⟩ := (outs C.output).1
  let result := fun z : Samples n => if z.1 z.2=true then false else C.eval (List.ofFn (Function.update z.1 z.2 true))
  obtain ⟨e,he,j,hj⟩ := emit (t := false) I d ⟨.and,[u,v]⟩ ⟨Or.inl rfl,by simp⟩ result
    (fun z => by
      simp only [List.map_cons,List.map_nil,GateOp.eval,List.all_cons,id_eq,List.all_nil,Bool.and_true,hu]
      cases hz : z.1 z.2 with
      | true => simp [result,hz]
      | false => simpa [result,hz,J,F,Circuit.eval,Circuit.wires,run] using hv (⟨z,hz⟩ : T))
  obtain ⟨r,her,hok,hlen⟩ := compose toB (compose hd he (le_refl _)) (le_refl _)
  simp only [List.nil_append] at her
  subst r
  refine ⟨⟨e,j⟩,monoOk.mp hok,?_,hj⟩
  simp only [S,Finset.card_univ,Fintype.card_fin,Nat.mul_one] at hlen
  change e.length ≤ 2*C.gates.length + 4*n*(n+2)^2+2
  nlinarith [Nat.zero_le (n^3)]
private lemma assemble {n} (C N R : Circuit) (hc : ok true C.gates) (hr : ok false R.gates)
    (o : Fin (2*n) → ℕ)
    (hm : ∀ (x : Fin n → Bool) (i : Fin n), (R.wires (List.ofFn (base x))).getD (o (lo i)) false =
      N.eval (List.ofFn (enc (x,i))))
    (hn : ∀ z : Samples n, N.eval (List.ofFn (enc z)) =
        if z.1 z.2=true then false else C.eval (List.ofFn (Function.update z.1 z.2 true))) :
    ∃ (G : Circuit) (p : Fin n → ℕ), MetaComplexity.FanInTwo G ∧
      G.size ≤ C.size+R.size+3*n ∧ ∀ i x, (G.wires (List.ofFn x)).getD (p i) false =
        C.eval (List.ofFn (Function.update x i true)) := by
  let I := fun x : Fin n → Bool => x
  have start : Grows true [] C.gates C.size := ⟨_,by simp,hc,le_refl _⟩
  have holds : Read I C.gates (fun x => C.eval (List.ofFn x)) := ⟨C.output,fun _ => rfl⟩
  obtain ⟨a,ha,hneg⟩ := batch (t := true) Finset.univ C.gates 1
    (fun d (j : Fin n) => Read I d (fun x => !(x j))) (fun h hd => h.lift hd)
    (fun j _ d _ hd => notGate (((inputRead I j).lift start).lift hd))
  have hbase (p : Fin (2*n)) : Read I a (fun x => base x p) := by
    by_cases hp : p.val<n
    · let j : Fin n := ⟨p.val,hp⟩
      have hh : p=lo j := Fin.ext rfl
      simpa only [hh,baseLo] using ((inputRead I j).lift start).lift ha
    · let j : Fin n := ⟨p.val-n,by omega⟩
      have hh : p=hi j := Fin.ext (by dsimp [hi,j]; omega)
      simpa only [hh,baseHi] using hneg j (Finset.mem_univ _)
  obtain ⟨b,hb,outs⟩ := sim I R.gates (liftOk hr) a (fun x => List.ofFn (base x)) (2*n)
    (by simp) (ofFnReads base hbase)
  have hres (i : Fin n) : Read I b (fun x => if x i=true then false else C.eval (List.ofFn (Function.update x i true))) := by
    obtain ⟨j,h⟩ := outs (o (lo i))
    exact ⟨j,fun x => (h x).trans ((hm x i).trans (hn (x,i)))⟩
  obtain ⟨e,he,hout⟩ := batch (t := true) Finset.univ b 2 (fun d (i : Fin n) =>
    Read I d (fun x => C.eval (List.ofFn (Function.update x i true)))) (fun h hd => h.lift hd)
    (fun i _ d _ hd => by
      obtain ⟨r,hr',hh⟩ := andGate (t := true) (((((inputRead I i).lift start).lift ha).lift hb).lift hd)
        (((holds.lift ha).lift hb).lift hd)
      obtain ⟨z,hz,h⟩ := orGate (t := true) hh (((hres i).lift hd).lift hr')
      refine ⟨z,compose hr' hz (by decide),?_⟩
      convert h using 1
      funext x
      by_cases hx : x i=true
      · have heq : Function.update x i true = x := hx ▸ Function.update_eq_self i x
        simp [I,hx,heq]
      · simp [I,hx])
  have hlen := compose start (compose ha (compose hb he (le_refl _)) (le_refl _)) (le_refl _)
  obtain ⟨r,heq,hok,hl⟩ := hlen
  simp only [List.nil_append] at heq
  subst r
  choose p hp using fun i => hout i (Finset.mem_univ _)
  refine ⟨⟨e,0⟩,p,fanOk.mp hok,?_,hp⟩
  simp only [Finset.card_univ,Fintype.card_fin,Nat.mul_one] at hl
  change e.length ≤ C.size+R.gates.length+3*n
  omega

end PEqualNP.Outside.L_clb_540

theorem PEqualNP.Outside.L_clb_540 : ∀ (n s c q : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit),
  PEqualNP.MetaComplexity.FanInTwo C → C.size ≤ s →
  (∃ N : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 N ∧ N.size ≤ 2 * s + 4 * n * (n + 2) ^ 2 + 2 ∧
    ∀ (x : Fin n → Bool) (i : Fin n),
      N.eval (List.ofFn (fun p : Fin (2 * n) =>
        if (p : ℕ) = (i : ℕ) then true
        else if (p : ℕ) < n then (List.ofFn x).getD (p : ℕ) false
        else !((List.ofFn x).getD ((p : ℕ) - n) false))) =
      (if x i = true then false else C.eval (List.ofFn (Function.update x i true)))) ∧
  ((∀ N : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 N →
      ∃ (R : PEqualNP.CircuitLowerBounds.Circuit) (o : Fin (2 * n) → ℕ),
        PEqualNP.MetaComplexity.Monotone2 R ∧ R.size ≤ c * N.size + q ∧
        ∀ z : Fin (2 * n) → Bool,
          n ≤ (Finset.univ.filter (fun p : Fin (2 * n) => z p = true)).card →
          (Finset.univ.filter (fun p : Fin (2 * n) => z p = true)).card ≤ n + 1 →
          ∀ p : Fin (2 * n), (R.wires (List.ofFn z)).getD (o p) false =
            N.eval (List.ofFn (fun p' : Fin (2 * n) => if p' = p then true else z p'))) →
    ∃ (G : PEqualNP.CircuitLowerBounds.Circuit) (o : Fin n → ℕ),
      PEqualNP.MetaComplexity.FanInTwo G ∧
      G.size ≤ (2 * c + 1) * s + c * (4 * n * (n + 2) ^ 2 + 2) + q + 3 * n ∧
      ∀ (i : Fin n) (x : Fin n → Bool),
        (G.wires (List.ofFn x)).getD (o i) false = C.eval (List.ofFn (Function.update x i true))) := by
  intro n s c q C hc hs
  obtain ⟨N,hn,hlen,hval⟩ := L_clb_540.firstPart (n := n) C (L_clb_540.fanOk.mpr hc)
  constructor
  · exact ⟨N,hn,by omega,fun x i => hval (x,i)⟩
  · intro H
    obtain ⟨R,o,hr,hrlen,hrval⟩ := H N hn
    have hmatch (x : Fin n → Bool) (i : Fin n) :=
      hrval (L_clb_540.base x) (by rw [L_clb_540.baseCount]) (by rw [L_clb_540.baseCount]; omega) (L_clb_540.lo i)
    have hm (x : Fin n → Bool) (i : Fin n) : (R.wires (List.ofFn (L_clb_540.base x))).getD (o (L_clb_540.lo i)) false =
        N.eval (List.ofFn (L_clb_540.enc (x,i))) := by
      rw [hmatch]
      congr 2
      funext p
      simp [L_clb_540.enc,Fin.ext_iff,L_clb_540.lo]
    obtain ⟨G,p,hg,hglen,hout⟩ := L_clb_540.assemble C N R (L_clb_540.fanOk.mpr hc) (L_clb_540.monoOk.mpr hr) o hm hval
    refine ⟨G,p,hg,?_,hout⟩
    have hb := Nat.mul_le_mul_left c hlen
    have hb' := Nat.mul_le_mul_left (2*c+1) hs
    nlinarith
