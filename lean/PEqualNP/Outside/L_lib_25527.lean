import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25527

open PEqualNP.UniformTemplate

private abbrev code {n r : ℕ} (f : Fin r → Fin n) : Fin (n ^ r) :=
  finFunctionFinEquiv f

private theorem readCode {n r : ℕ} (f : Fin r → Fin n) (i : Fin r) :
    dig n (code f) (i.val + 1) = (f i).val := by
  exact congrArg (fun g : Fin r → Fin n => (g i).val)
    (finFunctionFinEquiv.symm_apply_apply f)

private theorem writeCode {n r : ℕ} (f : Fin r → Fin n) (i : Fin r) (v : Fin n) :
    setDig n (code f) (i.val + 1) v = code (Function.update f i v) := by
  rw [setDig, readCode]
  simp only [Nat.add_sub_cancel, code, finFunctionFinEquiv_apply]
  rw [← Finset.sum_erase_add Finset.univ (fun j : Fin r => (f j).val * n ^ j.val)
    (Finset.mem_univ i),
    ← Finset.sum_erase_add Finset.univ
      (fun j : Fin r => (Function.update f i v j).val * n ^ j.val) (Finset.mem_univ i)]
  simp only [Nat.add_sub_cancel, Function.update_self]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

private def move {n r : ℕ} (σ : Fin n ≃ Fin n) (i : ℕ) : ℕ :=
  if h : i < n ^ r then code (σ ∘ finFunctionFinEquiv.symm (⟨i, h⟩ : Fin (n ^ r))) else i

private theorem moveCode {n r : ℕ} (σ : Fin n ≃ Fin n) (f : Fin r → Fin n) :
    move (r := r) σ (code f) = code (σ ∘ f) := by
  unfold move
  rw [dite_eq_left (code f).isLt]
  change (code (σ ∘ finFunctionFinEquiv.symm (finFunctionFinEquiv f))).val = _
  rw [Equiv.symm_apply_apply]

private theorem moveSmall {n r : ℕ} (σ : Fin n ≃ Fin n) (i : ℕ) :
    move (r := r) σ i < n ^ r ↔ i < n ^ r := by
  by_cases h : i < n ^ r
  · rw [move, dite_eq_left h]
    exact iff_of_true
      (code (σ ∘ finFunctionFinEquiv.symm (⟨i, h⟩ : Fin (n ^ r)))).isLt h
  · simp [move, h]

private theorem moveOnto {n r : ℕ} (σ : Fin n ≃ Fin n) :
    Function.Surjective (move (r := r) σ) := by
  intro i
  by_cases hi : i < n ^ r
  · let f := finFunctionFinEquiv.symm (⟨i, hi⟩ : Fin (n ^ r))
    refine ⟨code (σ.symm ∘ f), ?_⟩
    rw [moveCode]
    have h : σ ∘ (σ.symm ∘ f) = f := by funext j; simp
    rw [h]
    exact congrArg Fin.val (finFunctionFinEquiv.apply_symm_apply _)
  · exact ⟨i, by simp [move, hi]⟩

private theorem bitMask (N : ℕ) (p : ℕ → Bool) (i : ℕ) :
    (maskOf N p).testBit i = (decide (i < N) && p i) := by
  induction N with
  | zero => simp [maskOf]
  | succ k ih =>
    simp only [maskOf, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at *
    split
    next h =>
      rw [Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases he : i = k
      · subst i
        simp [h]
      · have hlt : i < k + 1 ↔ i < k := by omega
        simp [hlt, Ne.symm he]
    next h =>
      rw [ih]
      by_cases he : i = k
      · subst i
        simp_all
      · have hlt : i < k + 1 ↔ i < k := by omega
        simp only [hlt]

private def Related {n : ℕ} (r : ℕ) (σ : Fin n ≃ Fin n) (x y : ℕ) : Prop :=
  ∀ i, x.testBit i = y.testBit (move (r := r) σ i)

private theorem maskRelated {n r : ℕ} {σ : Fin n ≃ Fin n} {p q : ℕ → Bool}
    (h : ∀ f : Fin r → Fin n, p (code f) = q (code (σ ∘ f))) :
    Related r σ (maskOf (n ^ r) p) (maskOf (n ^ r) q) := by
  intro i
  simp only [bitMask, moveSmall]
  by_cases hi : i < n ^ r
  · let f := finFunctionFinEquiv.symm (⟨i, hi⟩ : Fin (n ^ r))
    have hf : (code f).val = i := congrArg Fin.val (finFunctionFinEquiv.apply_symm_apply _)
    simp only [hi, decide_true, Bool.true_and]
    rw [← hf, moveCode]
    exact h f
  · simp [hi]

private theorem zeroRelated {n r : ℕ} (σ : Fin n ≃ Fin n) : Related r σ 0 0 := by
  intro i
  simp

private theorem getRelated {n r : ℕ} {σ : Fin n ≃ Fin n} {xs ys : List ℕ}
    (h : List.Forall₂ (Related r σ) xs ys) (i : ℕ) :
    Related r σ (getRel xs i) (getRel ys i) := by
  unfold getRel
  generalize i - 1 = j
  induction h generalizing j with
  | nil => simpa using zeroRelated (r := r) σ
  | cons h _ ih =>
    cases j with
    | zero => exact h
    | succ j => exact ih j

private def coord {r a : ℕ} (ha : 1 ≤ a ∧ a ≤ r) : Fin r :=
  ⟨a - 1, by omega⟩

private theorem coordVal {r a : ℕ} (ha : 1 ≤ a ∧ a ≤ r) :
    (coord ha).val + 1 = a := by unfold coord; simp; omega

private theorem readAt {r n a : ℕ} (f : Fin r → Fin n) (ha : 1 ≤ a ∧ a ≤ r) :
    dig n (code f) a = (f (coord ha)).val := by
  simpa only [coordVal] using readCode f (coord ha)

private theorem anyCode {r n a : ℕ} (f : Fin r → Fin n) (w : ℕ) (ha : 1 ≤ a ∧ a ≤ r) :
    ((List.range n).any fun v => w.testBit (setDig n (code f) a v)) = true ↔
    ∃ v : Fin n, w.testBit (code (Function.update f (coord ha) v)) = true := by
  have hw (v : Fin n) := writeCode f (coord ha) v
  simp only [coordVal] at hw
  rw [List.any_eq_true]
  constructor
  · rintro ⟨v, hv, h⟩
    let t : Fin n := ⟨v, List.mem_range.mp hv⟩
    exact ⟨t, (hw t) ▸ h⟩
  · rintro ⟨v, hv⟩
    exact ⟨v.val, List.mem_range.mpr v.isLt, (hw v).symm ▸ hv⟩

private theorem exRelated {r n a w z : ℕ} {σ : Fin n ≃ Fin n}
    (ha : 1 ≤ a ∧ a ≤ r) (h : Related r σ w z) :
    Related r σ
      (maskOf (n ^ r) fun t => (List.range n).any fun v => w.testBit (setDig n t a v))
      (maskOf (n ^ r) fun t => (List.range n).any fun v => z.testBit (setDig n t a v)) := by
  apply maskRelated
  intro f
  rw [Bool.eq_iff_iff, anyCode f w ha, anyCode (σ ∘ f) z ha]
  have transfer (v : Fin n) :
      w.testBit (code (Function.update f (coord ha) v)) =
      z.testBit (code (Function.update (σ ∘ f) (coord ha) (σ v))) := by
    rw [h, moveCode]
    have hh : σ ∘ Function.update f (coord ha) v = Function.update (σ ∘ f) (coord ha) (σ v) := by
      funext j
      by_cases hj : j = coord ha <;> simp [Function.comp_apply, Function.update, hj]
    rw [hh]
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨σ v, (transfer v).symm.trans hv⟩
  · rintro ⟨v, hv⟩
    exact ⟨σ.symm v, (transfer (σ.symm v)).trans (by simpa only [Equiv.apply_symm_apply] using hv)⟩

private theorem evalRelated {n r m m' d j : ℕ} {σ : Fin n ≃ Fin n}
    (hadj : ∀ u v : Fin n, adj m' u.val v.val = adj m (σ u).val (σ v).val)
    {ps qs xs ys : List ℕ} (hp : List.Forall₂ (Related r σ) ps qs)
    (hx : List.Forall₂ (Related r σ) xs ys) (rl : Rule) (hw : wfAux r d false j [rl] = true) :
    Related r σ (evalRule n r m' ps xs rl) (evalRule n r m qs ys rl) := by
  cases rl with
  | E a b =>
    simp [wfAux] at hw
    apply maskRelated
    intro f
    rw [readAt f hw.1, readAt f hw.2, readAt (σ ∘ f) hw.1, readAt (σ ∘ f) hw.2]
    exact hadj _ _
  | eq a b =>
    simp [wfAux] at hw
    apply maskRelated
    intro f
    rw [readAt f hw.1, readAt f hw.2, readAt (σ ∘ f) hw.1, readAt (σ ∘ f) hw.2]
    simp [Function.comp_apply, Fin.val_inj]
  | lt a b => simp [wfAux] at hw
  | and i k =>
    intro t
    simp only [evalRule, Nat.testBit_and, getRelated hx i t, getRelated hx k t]
  | or i k =>
    intro t
    simp only [evalRule, Nat.testBit_or, getRelated hx i t, getRelated hx k t]
  | not i =>
    intro t
    simp only [evalRule, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, moveSmall, getRelated hx i t]
  | ex a i =>
    simp [wfAux] at hw
    exact exRelated hw.1 (getRelated hx i)
  | prev i => exact getRelated hp i

private theorem foldRelated {n r m m' d : ℕ} {σ : Fin n ≃ Fin n}
    (hadj : ∀ u v : Fin n, adj m' u.val v.val = adj m (σ u).val (σ v).val)
    {ps qs : List ℕ} (hp : List.Forall₂ (Related r σ) ps qs)
    (T : List Rule) (j : ℕ) (hw : wfAux r d false j T = true)
    (xs ys : List ℕ) (hx : List.Forall₂ (Related r σ) xs ys) :
    List.Forall₂ (Related r σ)
      (T.foldl (fun cur rl => cur ++ [evalRule n r m' ps cur rl]) xs)
      (T.foldl (fun cur rl => cur ++ [evalRule n r m qs cur rl]) ys) := by
  induction T generalizing j xs ys with
  | nil => exact hx
  | cons rl rest ih =>
    simp only [wfAux, Bool.and_eq_true] at hw
    apply ih (j + 1) hw.2
    apply List.rel_append hx
    refine .cons (evalRelated hadj hp hx rl (d := d) (j := j) ?_) .nil
    simpa only [wfAux, Bool.and_true] using hw.1

private theorem iterRelated {n r m m' : ℕ} {σ : Fin n ≃ Fin n}
    (hadj : ∀ u v : Fin n, adj m' u.val v.val = adj m (σ u).val (σ v).val)
    {T : List Rule} (hw : WellFormed r false T = true)
    (k : ℕ) (xs ys : List ℕ) (hx : List.Forall₂ (Related r σ) xs ys) :
    List.Forall₂ (Related r σ) (iter n r m' T k xs) (iter n r m T k ys) := by
  induction k generalizing xs ys with
  | zero => exact hx
  | succ k ih =>
    apply ih
    simp only [WellFormed, Bool.and_eq_true] at hw
    exact foldRelated hadj hx T 0 hw.2 [] [] .nil

private theorem allRelated {n r x y : ℕ} {σ : Fin n ≃ Fin n}
    (h : Related r σ x y) :
    (x == 2 ^ (n ^ r) - 1) = (y == 2 ^ (n ^ r) - 1) := by
  have full : Related r σ (2 ^ (n ^ r) - 1) (2 ^ (n ^ r) - 1) := by
    intro i
    simp only [Nat.testBit_two_pow_sub_one, moveSmall]
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq]
  constructor
  · rintro rfl
    apply Nat.eq_of_testBit_eq
    intro j
    obtain ⟨i, rfl⟩ := moveOnto (r := r) σ j
    exact (h i).symm.trans (full i)
  · rintro rfl
    exact Nat.eq_of_testBit_eq fun i => (h i).trans (full i).symm

private theorem invariant {n r m m' : ℕ} {T : List Rule} {σ : Fin n ≃ Fin n}
    (hw : WellFormed r false T = true)
    (hadj : ∀ u v : Fin n, adj m' u.val v.val = adj m (σ u).val (σ v).val) :
    answer n r m' T = answer n r m T := by
  have zeros (l : List Rule) :
      List.Forall₂ (Related r σ) (l.map fun _ => 0) (l.map fun _ => 0) := by
    induction l with
    | nil => exact .nil
    | cons _ _ ih => exact .cons (zeroRelated σ) ih
  exact allRelated (getRelated (iterRelated hadj hw _ _ _ (zeros T)) T.length)

end PEqualNP.Outside.L_lib_25527

theorem PEqualNP.Outside.L_lib_25527 : ∀ (n r m m' : ℕ) (T : List PEqualNP.UniformTemplate.Rule) (σ : Fin n ≃ Fin n),
  PEqualNP.UniformTemplate.WellFormed r false T = true →
  (∀ u v : Fin n, PEqualNP.UniformTemplate.adj m' u.val v.val = PEqualNP.UniformTemplate.adj m (σ u).val (σ v).val) →
  PEqualNP.UniformTemplate.answer n r m' T = PEqualNP.UniformTemplate.answer n r m T := by
  intro n r m m' T σ hw hadj
  exact PEqualNP.Outside.L_lib_25527.invariant hw hadj
