import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_520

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

private theorem evalMono (D : Circuit) (hm : PEqualNP.MetaComplexity.Monotone2 D)
    {x y : List Bool} (h : List.Forall₂ (· ≤ ·) x y) : D.eval x ≤ D.eval y := by
  apply lookup (gatesMono D.gates _ h)
  intro g hg
  simpa using (hm g hg).1

end PEqualNP.Outside.L_clb_520

theorem PEqualNP.Outside.L_clb_520 : ∀ (n : ℕ) (f : (Fin n → Bool) → Bool),
  (∀ D : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 D →
    (∀ x : Fin n → Bool, D.eval (List.ofFn x ++ List.ofFn (fun i : Fin n => !x i)) = f x) →
    ∀ G : Fin n → (Fin n → Bool) → Bool,
      (∀ (i : Fin n) (x : Fin n → Bool),
        f (Function.update x i false) ≤ G i x ∧ G i x ≤ f (Function.update x i true)) →
      ∀ x : Fin n → Bool, D.eval (List.ofFn x ++ List.ofFn (fun i : Fin n => G i x)) = f x) ∧
  (∀ (i : Fin n) (G : (Fin n → Bool) → Bool),
    (∀ x y : Fin n → Bool, (∀ j : Fin n, x j ≤ y j) → G x ≤ G y) →
    (∀ x : Fin n → Bool, f x = true → !x i ≤ G x) →
    (∀ x : Fin n → Bool, f x = false → G x ≤ !x i) →
    ∀ x : Fin n → Bool, f (Function.update x i false) ≤ G x ∧ G x ≤ f (Function.update x i true)) := by
  open PEqualNP.Outside.L_clb_520 in
  intro n f
  constructor
  · intro D hm hd G hG x
    have same := inputs (x := x) (y := x) (fun i => le_rfl)
    cases hx : f x with
    | false =>
      apply le_antisymm _ (Bool.false_le _)
      rw [← hx, ← hd x]
      apply evalMono D hm (List.rel_append same (inputs _))
      intro i
      cases hi : x i with
      | false => exact Bool.le_true _
      | true =>
        have hu := Function.update_eq_self i x
        rw [hi] at hu
        simpa [hu, hx, hi] using (hG i x).2
    | true =>
      apply le_antisymm (Bool.le_true _) _
      rw [← hx, ← hd x]
      apply evalMono D hm (List.rel_append same (inputs _))
      intro i
      cases hi : x i with
      | true => exact Bool.false_le _
      | false =>
        have hu := Function.update_eq_self i x
        rw [hi] at hu
        simpa [hu, hx, hi] using (hG i x).1
  · intro i G hm hl hu x
    constructor
    · cases hf : f (Function.update x i false) with
      | false => exact Bool.false_le _
      | true =>
        apply le_trans _ (hm (Function.update x i false) x ?_)
        · simpa using hl _ hf
        · intro j
          by_cases h : j = i
          · subst j
            simp
          · simp [Function.update_of_ne h]
    · cases hf : f (Function.update x i true) with
      | true => exact Bool.le_true _
      | false =>
        apply le_trans (hm x (Function.update x i true) ?_) _
        · intro j
          by_cases h : j = i
          · subst j
            simp
          · simp [Function.update_of_ne h]
        · simpa using hu _ hf
