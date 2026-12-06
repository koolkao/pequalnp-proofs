import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25793

end PEqualNP.Outside.L_lib_25793

theorem PEqualNP.Outside.L_lib_25793 : ∀ (R C : ℕ) (X : List (List ℕ)) (T1 : ℕ) (S0 : List ℕ) (S1 : List (List ℕ)),
  let D : ℕ → ℕ → ℕ := fun i j => (X.getD i []).getD j 0
  let al : ℕ → ℕ → ℕ → ℕ → Bool := fun T i j t => T.testBit (3 * (i * C + j) + t)
  let one : (ℕ → ℕ → ℕ → Bool) → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool := fun a i0 j0 t0 i j t => if i = i0 ∧ j = j0 then decide (t = t0) else a i j t
  let solok : (ℕ → ℕ → ℕ → Bool) → ℕ → ℕ → Prop := fun a M A =>
    (∀ i : ℕ, i < R → ∀ j : ℕ, j < C → i + 1 < R → j + 1 < C →
       (D i j = 1 → M.testBit (i * C + j) = true ∧ A.testBit (i * C + j) = false) ∧
       (D i j = 2 → M.testBit (i * C + j) = false ∧ A.testBit (i * C + j) = true) ∧
       (D i j = 0 →
          (a i j 0 = true ∧ M.testBit (i * C + j) = true ∧ A.testBit (i * C + j) = false) ∨
          (a i j 1 = true ∧ M.testBit (i * C + j) = false ∧ A.testBit (i * C + j) = true) ∨
          (a i j 2 = true ∧ M.testBit (i * C + j) = true ∧ A.testBit (i * C + j) = true) ∨
          (a i j 0 = true ∧ a i j 1 = true ∧ a i j 2 = true ∧ M.testBit (i * C + j) = false ∧ A.testBit (i * C + j) = false))) ∧
    (∀ i : ℕ, i < R → ∀ j : ℕ, j < C → i + 2 < R → j + 2 < C →
       (M.testBit (i * C + j) != M.testBit ((i + 1) * C + (j + 1))) = (A.testBit (i * C + (j + 1)) != A.testBit ((i + 1) * C + j)))
  let l1ok : (ℕ → ℕ → ℕ → Bool) → ℕ → List ℕ → List (List ℕ) → Prop := fun a0 T S0 S =>
    (∀ i : ℕ, i < R → ∀ j : ℕ, j < C → i + 1 < R → j + 1 < C → D i j = 0 →
       (al T i j 0 = true ∨ al T i j 1 = true ∨ al T i j 2 = true) ∧
       (∀ t : ℕ, t < 3 → al T i j t = true →
          a0 i j t = true ∧
          solok (one (al T) i j t) ((S.getD (3 * (i * C + j) + t) []).getD 0 0) ((S.getD (3 * (i * C + j) + t) []).getD 1 0))) ∧
    solok (al T) (S0.getD 0 0) (S0.getD 1 0)
  (l1ok (fun _ _ _ => true) T1 S0 S1) →
  let sol : (ℕ → ℕ → ℕ → Bool) → Prop := fun T =>
    ∃ m a : ℕ → ℕ → Bool,
      (∀ i j : ℕ, i + 1 < R → j + 1 < C →
         (D i j = 1 → m i j = true ∧ a i j = false) ∧
         (D i j = 2 → m i j = false ∧ a i j = true) ∧
         (D i j = 0 →
            (T i j 0 = true ∧ m i j = true ∧ a i j = false) ∨
            (T i j 1 = true ∧ m i j = false ∧ a i j = true) ∨
            (T i j 2 = true ∧ m i j = true ∧ a i j = true) ∨
            (T i j 0 = true ∧ T i j 1 = true ∧ T i j 2 = true ∧ m i j = false ∧ a i j = false))) ∧
      (∀ i j : ℕ, i + 2 < R → j + 2 < C → (m i j != m (i + 1) (j + 1)) = (a i (j + 1) != a (i + 1) j))
  ∀ L : ℕ → (ℕ → ℕ → ℕ → Bool) → Prop,
    (∀ T : ℕ → ℕ → ℕ → Bool, ((L 0 T) ↔ (sol T))) →
    (∀ (k : ℕ) (T : ℕ → ℕ → ℕ → Bool), ((L (k + 1) T) ↔
       (∃ T' : ℕ → ℕ → ℕ → Bool,
          (∀ i j t : ℕ, T' i j t = true → T i j t = true) ∧
          (∀ i j : ℕ, i + 1 < R → j + 1 < C → D i j = 0 → (T' i j 0 = true ∨ T' i j 1 = true ∨ T' i j 2 = true)) ∧
          sol T' ∧
          (∀ i j t : ℕ, i + 1 < R → j + 1 < C → t < 3 → D i j = 0 → T' i j t = true →
             L k (fun i' j' t' => if i' = i ∧ j' = j then decide (t' = t) else T' i' j' t'))))) →
    L 1 (fun _ _ _ => true) := by
  intro R C X T1 S0 S1 D al one solok l1ok cert sol L base step
  have decode (T : ℕ → ℕ → ℕ → Bool) (M A : ℕ) (h : solok T M A) : sol T := by
    refine ⟨fun i j => M.testBit (i * C + j), fun i j => A.testBit (i * C + j), ?_, ?_⟩
    · intro i j hi hj
      exact h.1 i (by omega) j (by omega) hi hj
    · intro i j hi hj
      exact h.2 i (by omega) j (by omega) hi hj
  apply (step 0 _).2
  refine ⟨al T1, fun _ _ _ _ => rfl, ?_, decode _ _ _ cert.2, ?_⟩
  · intro i j hi hj hD
    exact (cert.1 i (by omega) j (by omega) hi hj hD).1
  · intro i j t hi hj ht hD hbit
    apply (base _).2
    exact decode _ _ _ (((cert.1 i (by omega) j (by omega) hi hj hD).2 t ht hbit).2)
