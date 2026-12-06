import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26151

private theorem clash : ∀ a b c d : Fin 3,
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → False := by
  intro a b c d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide

end PEqualNP.Outside.L_lib_26151

theorem PEqualNP.Outside.L_lib_26151 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  rintro E rfl ⟨col, h⟩
  exact PEqualNP.Outside.L_lib_26151.clash (col 0) (col 1) (col 2) (col 3)
    (h (0, 1) (by decide)) (h (0, 2) (by decide)) (h (0, 3) (by decide))
    (h (1, 2) (by decide)) (h (1, 3) (by decide)) (h (2, 3) (by decide))
