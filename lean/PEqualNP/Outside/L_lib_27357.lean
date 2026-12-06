import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27357

def allk (p : Fin 3 → Bool) : Bool :=
  p ⟨0, by decide⟩ && (p ⟨1, by decide⟩ && (p ⟨2, by decide⟩))

theorem all_spec (p : Fin 3 → Bool) (h0 : allk p = true) (c : Fin 3) : p c = true := by
  have h := h0
  unfold allk at h
  simp only [Bool.and_eq_true] at h
  exact match c with
    | ⟨0, _⟩ => h.1
    | ⟨1, _⟩ => h.2.1
    | ⟨2, _⟩ => h.2.2
    | ⟨n + 3, hn⟩ => absurd hn (by omega)

theorem or_step {a b : Fin 3} {r : Bool} (e : ((a == b) || r) = true) (hne : a ≠ b) : r = true := by
  simp only [Bool.or_eq_true, beq_iff_eq] at e
  exact e.resolve_left hne

set_option maxRecDepth 100000 in
theorem aux :
  (allk (fun c20 => allk (fun c2 => ((c2 == c20) || allk (fun c13 => ((c2 == c13) || allk (fun c7 => ((c7 ==
    c13) || allk (fun c17 => ((c7 == c17) || ((c13 == c17) || allk (fun c28 => ((c7 == c28) || ((c17 == c28)
    || allk (fun c21 => ((c2 == c21) || ((c17 == c21) || ((c21 == c28) || allk (fun c3 => ((c3 == c7) || ((c3
    == c28) || allk (fun c18 => ((c3 == c18) || ((c18 == c21) || allk (fun c5 => ((c3 == c5) || ((c5 == c13)
    || allk (fun c12 => ((c2 == c12) || ((c5 == c12) || allk (fun c27 => ((c5 == c27) || ((c18 == c27) || allk
    (fun c16 => ((c12 == c16) || ((c16 == c27) || allk (fun c19 => ((c19 == c20) || ((c19 == c27) || allk (fun
    c22 => ((c12 == c22) || ((c20 == c22) || allk (fun c4 => ((c4 == c16) || ((c4 == c19) || ((c4 == c22) ||
    allk (fun c9 => ((c9 == c20) || allk (fun c24 => ((c9 == c24) || allk (fun c26 => ((c18 == c26) || ((c24
    == c26) || allk (fun c8 => ((c8 == c9) || allk (fun c11 => ((c8 == c11) || ((c11 == c24) || allk (fun c23
    => ((c11 == c23) || ((c20 == c23) || allk (fun c29 => ((c23 == c29) || ((c24 == c29) || allk (fun c6 =>
    ((c6 == c26) || ((c6 == c29) || allk (fun c1 => ((c1 == c20) || ((c1 == c29) || allk (fun c10 => ((c1 ==
    c10) || ((c6 == c10) || allk (fun c15 => ((c8 == c15) || ((c10 == c15) || ((c15 == c20) || allk (fun c0 =>
    ((c0 == c8) || ((c0 == c10) || allk (fun c14 => ((c0 == c14) || ((c6 == c14) || ((c14 == c20) || allk (fun
    c25 => ((c0 == c25) || ((c11 == c25) || ((c20 == c25) ||
    false)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_27357

theorem PEqualNP.Outside.L_lib_27357 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 8), (0, 10), (0, 14), (0, 25), (1, 10), (1, 20), (1, 29), (2, 12), (2, 13), (2, 20), (2, 21), (3, 5), (3, 7), (3, 18), (3, 28), (4, 16), (4, 19), (4, 22), (5, 12), (5, 13), (5, 27), (6, 10), (6, 14), (6, 26), (6, 29), (7, 13), (7, 17), (7, 28), (8, 9), (8, 11), (8, 15), (9, 20), (9, 24), (10, 15), (11, 23), (11, 24), (11, 25), (12, 16), (12, 22), (13, 17), (14, 20), (15, 20), (16, 27), (17, 21), (17, 28), (18, 21), (18, 26), (18, 27), (19, 20), (19, 27), (20, 22), (20, 23), (20, 25), (21, 28), (23, 29), (24, 26), (24, 29)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst hE
  intro ⟨col, h⟩
  have e0 := PEqualNP.Outside.L_lib_27357.all_spec _ PEqualNP.Outside.L_lib_27357.aux (col 20)
  have e1 := PEqualNP.Outside.L_lib_27357.all_spec _ e0 (col 2)
  have e2 := PEqualNP.Outside.L_lib_27357.or_step e1 (h (2, 20) (by decide))
  have e3 := PEqualNP.Outside.L_lib_27357.all_spec _ e2 (col 13)
  have e4 := PEqualNP.Outside.L_lib_27357.or_step e3 (h (2, 13) (by decide))
  have e5 := PEqualNP.Outside.L_lib_27357.all_spec _ e4 (col 7)
  have e6 := PEqualNP.Outside.L_lib_27357.or_step e5 (h (7, 13) (by decide))
  have e7 := PEqualNP.Outside.L_lib_27357.all_spec _ e6 (col 17)
  have e8 := PEqualNP.Outside.L_lib_27357.or_step e7 (h (7, 17) (by decide))
  have e9 := PEqualNP.Outside.L_lib_27357.or_step e8 (h (13, 17) (by decide))
  have e10 := PEqualNP.Outside.L_lib_27357.all_spec _ e9 (col 28)
  have e11 := PEqualNP.Outside.L_lib_27357.or_step e10 (h (7, 28) (by decide))
  have e12 := PEqualNP.Outside.L_lib_27357.or_step e11 (h (17, 28) (by decide))
  have e13 := PEqualNP.Outside.L_lib_27357.all_spec _ e12 (col 21)
  have e14 := PEqualNP.Outside.L_lib_27357.or_step e13 (h (2, 21) (by decide))
  have e15 := PEqualNP.Outside.L_lib_27357.or_step e14 (h (17, 21) (by decide))
  have e16 := PEqualNP.Outside.L_lib_27357.or_step e15 (h (21, 28) (by decide))
  have e17 := PEqualNP.Outside.L_lib_27357.all_spec _ e16 (col 3)
  have e18 := PEqualNP.Outside.L_lib_27357.or_step e17 (h (3, 7) (by decide))
  have e19 := PEqualNP.Outside.L_lib_27357.or_step e18 (h (3, 28) (by decide))
  have e20 := PEqualNP.Outside.L_lib_27357.all_spec _ e19 (col 18)
  have e21 := PEqualNP.Outside.L_lib_27357.or_step e20 (h (3, 18) (by decide))
  have e22 := PEqualNP.Outside.L_lib_27357.or_step e21 (h (18, 21) (by decide))
  have e23 := PEqualNP.Outside.L_lib_27357.all_spec _ e22 (col 5)
  have e24 := PEqualNP.Outside.L_lib_27357.or_step e23 (h (3, 5) (by decide))
  have e25 := PEqualNP.Outside.L_lib_27357.or_step e24 (h (5, 13) (by decide))
  have e26 := PEqualNP.Outside.L_lib_27357.all_spec _ e25 (col 12)
  have e27 := PEqualNP.Outside.L_lib_27357.or_step e26 (h (2, 12) (by decide))
  have e28 := PEqualNP.Outside.L_lib_27357.or_step e27 (h (5, 12) (by decide))
  have e29 := PEqualNP.Outside.L_lib_27357.all_spec _ e28 (col 27)
  have e30 := PEqualNP.Outside.L_lib_27357.or_step e29 (h (5, 27) (by decide))
  have e31 := PEqualNP.Outside.L_lib_27357.or_step e30 (h (18, 27) (by decide))
  have e32 := PEqualNP.Outside.L_lib_27357.all_spec _ e31 (col 16)
  have e33 := PEqualNP.Outside.L_lib_27357.or_step e32 (h (12, 16) (by decide))
  have e34 := PEqualNP.Outside.L_lib_27357.or_step e33 (h (16, 27) (by decide))
  have e35 := PEqualNP.Outside.L_lib_27357.all_spec _ e34 (col 19)
  have e36 := PEqualNP.Outside.L_lib_27357.or_step e35 (h (19, 20) (by decide))
  have e37 := PEqualNP.Outside.L_lib_27357.or_step e36 (h (19, 27) (by decide))
  have e38 := PEqualNP.Outside.L_lib_27357.all_spec _ e37 (col 22)
  have e39 := PEqualNP.Outside.L_lib_27357.or_step e38 (h (12, 22) (by decide))
  have e40 := PEqualNP.Outside.L_lib_27357.or_step e39 (h (20, 22) (by decide))
  have e41 := PEqualNP.Outside.L_lib_27357.all_spec _ e40 (col 4)
  have e42 := PEqualNP.Outside.L_lib_27357.or_step e41 (h (4, 16) (by decide))
  have e43 := PEqualNP.Outside.L_lib_27357.or_step e42 (h (4, 19) (by decide))
  have e44 := PEqualNP.Outside.L_lib_27357.or_step e43 (h (4, 22) (by decide))
  have e45 := PEqualNP.Outside.L_lib_27357.all_spec _ e44 (col 9)
  have e46 := PEqualNP.Outside.L_lib_27357.or_step e45 (h (9, 20) (by decide))
  have e47 := PEqualNP.Outside.L_lib_27357.all_spec _ e46 (col 24)
  have e48 := PEqualNP.Outside.L_lib_27357.or_step e47 (h (9, 24) (by decide))
  have e49 := PEqualNP.Outside.L_lib_27357.all_spec _ e48 (col 26)
  have e50 := PEqualNP.Outside.L_lib_27357.or_step e49 (h (18, 26) (by decide))
  have e51 := PEqualNP.Outside.L_lib_27357.or_step e50 (h (24, 26) (by decide))
  have e52 := PEqualNP.Outside.L_lib_27357.all_spec _ e51 (col 8)
  have e53 := PEqualNP.Outside.L_lib_27357.or_step e52 (h (8, 9) (by decide))
  have e54 := PEqualNP.Outside.L_lib_27357.all_spec _ e53 (col 11)
  have e55 := PEqualNP.Outside.L_lib_27357.or_step e54 (h (8, 11) (by decide))
  have e56 := PEqualNP.Outside.L_lib_27357.or_step e55 (h (11, 24) (by decide))
  have e57 := PEqualNP.Outside.L_lib_27357.all_spec _ e56 (col 23)
  have e58 := PEqualNP.Outside.L_lib_27357.or_step e57 (h (11, 23) (by decide))
  have e59 := PEqualNP.Outside.L_lib_27357.or_step e58 (h (20, 23) (by decide))
  have e60 := PEqualNP.Outside.L_lib_27357.all_spec _ e59 (col 29)
  have e61 := PEqualNP.Outside.L_lib_27357.or_step e60 (h (23, 29) (by decide))
  have e62 := PEqualNP.Outside.L_lib_27357.or_step e61 (h (24, 29) (by decide))
  have e63 := PEqualNP.Outside.L_lib_27357.all_spec _ e62 (col 6)
  have e64 := PEqualNP.Outside.L_lib_27357.or_step e63 (h (6, 26) (by decide))
  have e65 := PEqualNP.Outside.L_lib_27357.or_step e64 (h (6, 29) (by decide))
  have e66 := PEqualNP.Outside.L_lib_27357.all_spec _ e65 (col 1)
  have e67 := PEqualNP.Outside.L_lib_27357.or_step e66 (h (1, 20) (by decide))
  have e68 := PEqualNP.Outside.L_lib_27357.or_step e67 (h (1, 29) (by decide))
  have e69 := PEqualNP.Outside.L_lib_27357.all_spec _ e68 (col 10)
  have e70 := PEqualNP.Outside.L_lib_27357.or_step e69 (h (1, 10) (by decide))
  have e71 := PEqualNP.Outside.L_lib_27357.or_step e70 (h (6, 10) (by decide))
  have e72 := PEqualNP.Outside.L_lib_27357.all_spec _ e71 (col 15)
  have e73 := PEqualNP.Outside.L_lib_27357.or_step e72 (h (8, 15) (by decide))
  have e74 := PEqualNP.Outside.L_lib_27357.or_step e73 (h (10, 15) (by decide))
  have e75 := PEqualNP.Outside.L_lib_27357.or_step e74 (h (15, 20) (by decide))
  have e76 := PEqualNP.Outside.L_lib_27357.all_spec _ e75 (col 0)
  have e77 := PEqualNP.Outside.L_lib_27357.or_step e76 (h (0, 8) (by decide))
  have e78 := PEqualNP.Outside.L_lib_27357.or_step e77 (h (0, 10) (by decide))
  have e79 := PEqualNP.Outside.L_lib_27357.all_spec _ e78 (col 14)
  have e80 := PEqualNP.Outside.L_lib_27357.or_step e79 (h (0, 14) (by decide))
  have e81 := PEqualNP.Outside.L_lib_27357.or_step e80 (h (6, 14) (by decide))
  have e82 := PEqualNP.Outside.L_lib_27357.or_step e81 (h (14, 20) (by decide))
  have e83 := PEqualNP.Outside.L_lib_27357.all_spec _ e82 (col 25)
  have e84 := PEqualNP.Outside.L_lib_27357.or_step e83 (h (0, 25) (by decide))
  have e85 := PEqualNP.Outside.L_lib_27357.or_step e84 (h (11, 25) (by decide))
  have e86 := PEqualNP.Outside.L_lib_27357.or_step e85 (h (20, 25) (by decide))
  exact absurd e86 (by decide)
