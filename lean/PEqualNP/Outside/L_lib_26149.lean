import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26149

def colour (n : ℕ) : Fin 3 :=
  if n = 0 then 0 else if n = 2 then 2 else 1

end PEqualNP.Outside.L_lib_26149

theorem PEqualNP.Outside.L_lib_26149 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 1), (0, 2), (0, 3), (1, 2), (2, 3)] →
  ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  rintro E rfl
  refine ⟨PEqualNP.Outside.L_lib_26149.colour, ?_⟩
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl <;> decide
