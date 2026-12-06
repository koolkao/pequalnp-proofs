import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26266

theorem aux : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : Fin 3, (c0 != c2 && c0 != c3 && c0 != c6 && c1 != c7 && c1 != c8 && c1 != c9 && c2 != c4 && c2 != c5 && c2 != c6 && c2 != c7 && c3 != c8 && c3 != c9 && c4 != c6 && c4 != c7 && c5 != c6 && c5 != c9 && c6 != c9 && c8 != c9) = false := by
  decide +kernel

end PEqualNP.Outside.L_lib_26266

theorem PEqualNP.Outside.L_lib_26266 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 2), (0, 3), (0, 6), (1, 7), (1, 8), (1, 9), (2, 4), (2, 5), (2, 6), (2, 7), (3, 8), (3, 9), (4, 6), (4, 7), (5, 6), (5, 9), (6, 9), (8, 9)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst hE
  intro ⟨col, h⟩
  have e := PEqualNP.Outside.L_lib_26266.aux (col 0) (col 1) (col 2) (col 3) (col 4) (col 5) (col 6) (col 7) (col 8) (col 9)
  have h0 : col 0 ≠ col 2 := h (0, 2) (by decide)
  have h1 : col 0 ≠ col 3 := h (0, 3) (by decide)
  have h2 : col 0 ≠ col 6 := h (0, 6) (by decide)
  have h3 : col 1 ≠ col 7 := h (1, 7) (by decide)
  have h4 : col 1 ≠ col 8 := h (1, 8) (by decide)
  have h5 : col 1 ≠ col 9 := h (1, 9) (by decide)
  have h6 : col 2 ≠ col 4 := h (2, 4) (by decide)
  have h7 : col 2 ≠ col 5 := h (2, 5) (by decide)
  have h8 : col 2 ≠ col 6 := h (2, 6) (by decide)
  have h9 : col 2 ≠ col 7 := h (2, 7) (by decide)
  have h10 : col 3 ≠ col 8 := h (3, 8) (by decide)
  have h11 : col 3 ≠ col 9 := h (3, 9) (by decide)
  have h12 : col 4 ≠ col 6 := h (4, 6) (by decide)
  have h13 : col 4 ≠ col 7 := h (4, 7) (by decide)
  have h14 : col 5 ≠ col 6 := h (5, 6) (by decide)
  have h15 : col 5 ≠ col 9 := h (5, 9) (by decide)
  have h16 : col 6 ≠ col 9 := h (6, 9) (by decide)
  have h17 : col 8 ≠ col 9 := h (8, 9) (by decide)
  simp [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17] at e
