import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_603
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
private lemma emit {α m t} (I : α → Fin m → Bool) (c : List Gate) (g : Gate)
    (hg : legal t g.op ∧ g.inputs.length ≤ 2) (f : α → Bool)
    (hf : ∀ x, g.op.eval (g.inputs.map fun j => (run c (List.ofFn (I x))).getD j false) = f x) :
    ∃ d, Grows t c d 1 ∧ Read I d f := by
  refine ⟨c++[g],⟨[g],rfl,by simpa [ok] using hg,by simp⟩,m+c.length,fun x => ?_⟩
  rw [runAppend]
  change ((_ ++ [_]) : List Bool).getD _ false = _
  rw [appRead]
  simpa [runLength] using hf x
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
private lemma fanOk {N : Circuit} : ok true N.gates ↔ MetaComplexity.FanInTwo N := by
  simp [ok,legal,MetaComplexity.FanInTwo]

private theorem build (b : ℕ) :
    ∃ (C : Circuit) (out : Fin b → ℕ),
      MetaComplexity.FanInTwo C ∧ C.size ≤ 3 * b + 1 ∧
      ∀ (x : Fin (2*b+1) → Bool) (i : Fin b),
        (C.wires (List.ofFn x)).getD (out i) false =
          (if (List.ofFn x).getD (2*b) false then (List.ofFn x).getD i.val false
           else (List.ofFn x).getD (b+i.val) false) := by
  classical
  let I := id (α := Fin (2*b+1) → Bool)
  let bit := fun (j : ℕ) (x : Fin (2*b+1) → Bool) => (List.ofFn x).getD j false
  have inp (j : ℕ) : Read I [] (bit j) := ⟨j, fun _ => rfl⟩
  obtain ⟨c, hc, hn⟩ := emit (t := true) I [] ⟨.not,[2*b]⟩
    ⟨Or.inr (Or.inr ⟨rfl,rfl⟩),by simp⟩ (fun x => !(bit (2*b) x)) (fun _ => rfl)
  let val := fun (i : Fin b) (x : Fin (2*b+1) → Bool) =>
    if bit (2*b) x then bit i.val x else bit (b+i.val) x
  obtain ⟨d,hd,hr⟩ := batch (t := true) (Finset.univ : Finset (Fin b)) c 3
    (fun w i => Read I w (val i)) (fun h h' => h.lift h') (by
      intro i _ w l hw
      have h := compose hc hw (le_refl _)
      obtain ⟨p,hp,ha⟩ := andGate (t := true) ((inp (2*b)).lift h) ((inp i.val).lift h)
      obtain ⟨q,hq,hb⟩ := andGate (t := true) ((hn.lift hw).lift hp)
        (((inp (b+i.val)).lift h).lift hp)
      obtain ⟨r,hs,j,hj⟩ := orGate (t := true) (ha.lift hq) hb
      refine ⟨r, compose hp (compose hq hs (le_refl _)) (le_refl _), j, ?_⟩
      intro x
      rw [hj]
      cases he : bit (2*b) x <;> simp [val,he])
  have reads (i : Fin b) := hr i (Finset.mem_univ i)
  obtain ⟨r,he,hok,hlen⟩ := compose hc hd (le_refl _)
  simp only [List.nil_append] at he
  subst r
  refine ⟨⟨d,0⟩,fun i => (reads i).choose,fanOk.mp hok,?_,fun x i => (reads i).choose_spec x⟩
  change d.length ≤ _
  simpa [Nat.mul_comm,Nat.add_comm] using hlen

end PEqualNP.Outside.L_clb_603

theorem PEqualNP.Outside.L_clb_603 : ∀ b : ℕ, ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (out : Fin b → ℕ),
  PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 3 * b + 1 ∧
  ∀ (x : Fin (2 * b + 1) → Bool) (i : Fin b),
    (C.wires (List.ofFn x)).getD (out i) false =
      (if (List.ofFn x).getD (2 * b) false = true then (List.ofFn x).getD (i : ℕ) false
        else (List.ofFn x).getD (b + (i : ℕ)) false) := by
  exact L_clb_603.build
