import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25921 : ∀ (Cl : List (List ℕ)),
  Cl = [[0, 8, 16], [0, 10, 14], [2, 6, 16], [2, 8, 14], [2, 10, 12], [4, 6, 14], [4, 8, 12], [4, 10, 16], [6, 8, 10], [12, 14, 16]] →
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  ∃ A : ℕ → Bool, ∀ c : ℕ, c < Cl.length → naeL Cl A c := by
  intro Cl hCl
  subst hCl
  exact ⟨fun v => [true, true, true, true, false, false, true, false, false].getD v false, by decide⟩
