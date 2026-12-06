import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27483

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
  (allk (fun c7 => allk (fun c0 => ((c0 == c7) || allk (fun c1 => ((c0 == c1) || allk (fun c34 => ((c1 == c34)
    || ((c7 == c34) || allk (fun c20 => ((c20 == c34) || allk (fun c18 => ((c1 == c18) || ((c18 == c20) ||
    allk (fun c8 => ((c7 == c8) || ((c8 == c18) || allk (fun c14 => ((c7 == c14) || ((c14 == c18) || allk (fun
    c35 => ((c14 == c35) || ((c20 == c35) || allk (fun c9 => ((c7 == c9) || ((c9 == c35) || allk (fun c12 =>
    ((c7 == c12) || ((c12 == c20) || allk (fun c39 => ((c12 == c39) || ((c35 == c39) || allk (fun c11 => ((c9
    == c11) || ((c11 == c39) || allk (fun c4 => ((c4 == c7) || ((c4 == c39) || allk (fun c5 => ((c4 == c5) ||
    ((c5 == c11) || allk (fun c25 => ((c5 == c25) || ((c7 == c25) || allk (fun c38 => ((c7 == c38) || ((c11 ==
    c38) || allk (fun c17 => ((c5 == c17) || ((c17 == c38) || allk (fun c19 => ((c17 == c19) || ((c19 == c25)
    || allk (fun c21 => ((c7 == c21) || ((c19 == c21) || allk (fun c3 => ((c3 == c7) || ((c3 == c17) || allk
    (fun c2 => ((c2 == c3) || ((c2 == c19) || allk (fun c28 => ((c2 == c28) || ((c21 == c28) || allk (fun c32
    => ((c2 == c32) || ((c7 == c32) || allk (fun c37 => ((c28 == c37) || ((c32 == c37) || allk (fun c16 =>
    ((c7 == c16) || ((c16 == c28) || allk (fun c36 => ((c16 == c36) || ((c36 == c37) || allk (fun c31 => ((c0
    == c31) || ((c31 == c36) || allk (fun c6 => ((c6 == c7) || ((c6 == c31) || ((c6 == c37) || allk (fun c26
    => ((c8 == c26) || ((c26 == c31) || allk (fun c27 => ((c7 == c27) || ((c26 == c27) || ((c27 == c36) ||
    allk (fun c33 => ((c26 == c33) || allk (fun c30 => ((c30 == c33) || allk (fun c24 => ((c24 == c30) ||
    ((c24 == c33) || allk (fun c15 => ((c15 == c24) || ((c15 == c30) || allk (fun c13 => ((c13 == c15) ||
    ((c13 == c30) || allk (fun c23 => ((c1 == c23) || ((c13 == c23) || ((c15 == c23) || allk (fun c10 => ((c10
    == c13) || ((c10 == c30) || allk (fun c29 => ((c1 == c29) || ((c10 == c29) || allk (fun c22 => ((c13 ==
    c22) || ((c15 == c22) || ((c22 == c29) ||
    false)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_27483

theorem PEqualNP.Outside.L_lib_27483 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 1), (0, 7), (0, 31), (1, 18), (1, 23), (1, 29), (1, 34), (2, 3), (2, 19), (2, 28), (2, 32), (3, 7), (3, 17), (4, 5), (4, 7), (4, 39), (5, 11), (5, 17), (5, 25), (6, 7), (6, 31), (6, 37), (7, 8), (7, 9), (7, 12), (7, 14), (7, 16), (7, 21), (7, 25), (7, 27), (7, 32), (7, 34), (7, 38), (8, 18), (8, 26), (9, 11), (9, 35), (10, 13), (10, 29), (10, 30), (11, 38), (11, 39), (12, 20), (12, 39), (13, 15), (13, 22), (13, 23), (13, 30), (14, 18), (14, 35), (15, 22), (15, 23), (15, 24), (15, 30), (16, 28), (16, 36), (17, 19), (17, 38), (18, 20), (19, 21), (19, 25), (20, 34), (20, 35), (21, 28), (22, 29), (24, 30), (24, 33), (26, 27), (26, 31), (26, 33), (27, 36), (28, 37), (30, 33), (31, 36), (32, 37), (35, 39), (36, 37)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst hE
  intro ⟨col, h⟩
  have e0 := PEqualNP.Outside.L_lib_27483.all_spec _ PEqualNP.Outside.L_lib_27483.aux (col 7)
  have e1 := PEqualNP.Outside.L_lib_27483.all_spec _ e0 (col 0)
  have e2 := PEqualNP.Outside.L_lib_27483.or_step e1 (h (0, 7) (by decide))
  have e3 := PEqualNP.Outside.L_lib_27483.all_spec _ e2 (col 1)
  have e4 := PEqualNP.Outside.L_lib_27483.or_step e3 (h (0, 1) (by decide))
  have e5 := PEqualNP.Outside.L_lib_27483.all_spec _ e4 (col 34)
  have e6 := PEqualNP.Outside.L_lib_27483.or_step e5 (h (1, 34) (by decide))
  have e7 := PEqualNP.Outside.L_lib_27483.or_step e6 (h (7, 34) (by decide))
  have e8 := PEqualNP.Outside.L_lib_27483.all_spec _ e7 (col 20)
  have e9 := PEqualNP.Outside.L_lib_27483.or_step e8 (h (20, 34) (by decide))
  have e10 := PEqualNP.Outside.L_lib_27483.all_spec _ e9 (col 18)
  have e11 := PEqualNP.Outside.L_lib_27483.or_step e10 (h (1, 18) (by decide))
  have e12 := PEqualNP.Outside.L_lib_27483.or_step e11 (h (18, 20) (by decide))
  have e13 := PEqualNP.Outside.L_lib_27483.all_spec _ e12 (col 8)
  have e14 := PEqualNP.Outside.L_lib_27483.or_step e13 (h (7, 8) (by decide))
  have e15 := PEqualNP.Outside.L_lib_27483.or_step e14 (h (8, 18) (by decide))
  have e16 := PEqualNP.Outside.L_lib_27483.all_spec _ e15 (col 14)
  have e17 := PEqualNP.Outside.L_lib_27483.or_step e16 (h (7, 14) (by decide))
  have e18 := PEqualNP.Outside.L_lib_27483.or_step e17 (h (14, 18) (by decide))
  have e19 := PEqualNP.Outside.L_lib_27483.all_spec _ e18 (col 35)
  have e20 := PEqualNP.Outside.L_lib_27483.or_step e19 (h (14, 35) (by decide))
  have e21 := PEqualNP.Outside.L_lib_27483.or_step e20 (h (20, 35) (by decide))
  have e22 := PEqualNP.Outside.L_lib_27483.all_spec _ e21 (col 9)
  have e23 := PEqualNP.Outside.L_lib_27483.or_step e22 (h (7, 9) (by decide))
  have e24 := PEqualNP.Outside.L_lib_27483.or_step e23 (h (9, 35) (by decide))
  have e25 := PEqualNP.Outside.L_lib_27483.all_spec _ e24 (col 12)
  have e26 := PEqualNP.Outside.L_lib_27483.or_step e25 (h (7, 12) (by decide))
  have e27 := PEqualNP.Outside.L_lib_27483.or_step e26 (h (12, 20) (by decide))
  have e28 := PEqualNP.Outside.L_lib_27483.all_spec _ e27 (col 39)
  have e29 := PEqualNP.Outside.L_lib_27483.or_step e28 (h (12, 39) (by decide))
  have e30 := PEqualNP.Outside.L_lib_27483.or_step e29 (h (35, 39) (by decide))
  have e31 := PEqualNP.Outside.L_lib_27483.all_spec _ e30 (col 11)
  have e32 := PEqualNP.Outside.L_lib_27483.or_step e31 (h (9, 11) (by decide))
  have e33 := PEqualNP.Outside.L_lib_27483.or_step e32 (h (11, 39) (by decide))
  have e34 := PEqualNP.Outside.L_lib_27483.all_spec _ e33 (col 4)
  have e35 := PEqualNP.Outside.L_lib_27483.or_step e34 (h (4, 7) (by decide))
  have e36 := PEqualNP.Outside.L_lib_27483.or_step e35 (h (4, 39) (by decide))
  have e37 := PEqualNP.Outside.L_lib_27483.all_spec _ e36 (col 5)
  have e38 := PEqualNP.Outside.L_lib_27483.or_step e37 (h (4, 5) (by decide))
  have e39 := PEqualNP.Outside.L_lib_27483.or_step e38 (h (5, 11) (by decide))
  have e40 := PEqualNP.Outside.L_lib_27483.all_spec _ e39 (col 25)
  have e41 := PEqualNP.Outside.L_lib_27483.or_step e40 (h (5, 25) (by decide))
  have e42 := PEqualNP.Outside.L_lib_27483.or_step e41 (h (7, 25) (by decide))
  have e43 := PEqualNP.Outside.L_lib_27483.all_spec _ e42 (col 38)
  have e44 := PEqualNP.Outside.L_lib_27483.or_step e43 (h (7, 38) (by decide))
  have e45 := PEqualNP.Outside.L_lib_27483.or_step e44 (h (11, 38) (by decide))
  have e46 := PEqualNP.Outside.L_lib_27483.all_spec _ e45 (col 17)
  have e47 := PEqualNP.Outside.L_lib_27483.or_step e46 (h (5, 17) (by decide))
  have e48 := PEqualNP.Outside.L_lib_27483.or_step e47 (h (17, 38) (by decide))
  have e49 := PEqualNP.Outside.L_lib_27483.all_spec _ e48 (col 19)
  have e50 := PEqualNP.Outside.L_lib_27483.or_step e49 (h (17, 19) (by decide))
  have e51 := PEqualNP.Outside.L_lib_27483.or_step e50 (h (19, 25) (by decide))
  have e52 := PEqualNP.Outside.L_lib_27483.all_spec _ e51 (col 21)
  have e53 := PEqualNP.Outside.L_lib_27483.or_step e52 (h (7, 21) (by decide))
  have e54 := PEqualNP.Outside.L_lib_27483.or_step e53 (h (19, 21) (by decide))
  have e55 := PEqualNP.Outside.L_lib_27483.all_spec _ e54 (col 3)
  have e56 := PEqualNP.Outside.L_lib_27483.or_step e55 (h (3, 7) (by decide))
  have e57 := PEqualNP.Outside.L_lib_27483.or_step e56 (h (3, 17) (by decide))
  have e58 := PEqualNP.Outside.L_lib_27483.all_spec _ e57 (col 2)
  have e59 := PEqualNP.Outside.L_lib_27483.or_step e58 (h (2, 3) (by decide))
  have e60 := PEqualNP.Outside.L_lib_27483.or_step e59 (h (2, 19) (by decide))
  have e61 := PEqualNP.Outside.L_lib_27483.all_spec _ e60 (col 28)
  have e62 := PEqualNP.Outside.L_lib_27483.or_step e61 (h (2, 28) (by decide))
  have e63 := PEqualNP.Outside.L_lib_27483.or_step e62 (h (21, 28) (by decide))
  have e64 := PEqualNP.Outside.L_lib_27483.all_spec _ e63 (col 32)
  have e65 := PEqualNP.Outside.L_lib_27483.or_step e64 (h (2, 32) (by decide))
  have e66 := PEqualNP.Outside.L_lib_27483.or_step e65 (h (7, 32) (by decide))
  have e67 := PEqualNP.Outside.L_lib_27483.all_spec _ e66 (col 37)
  have e68 := PEqualNP.Outside.L_lib_27483.or_step e67 (h (28, 37) (by decide))
  have e69 := PEqualNP.Outside.L_lib_27483.or_step e68 (h (32, 37) (by decide))
  have e70 := PEqualNP.Outside.L_lib_27483.all_spec _ e69 (col 16)
  have e71 := PEqualNP.Outside.L_lib_27483.or_step e70 (h (7, 16) (by decide))
  have e72 := PEqualNP.Outside.L_lib_27483.or_step e71 (h (16, 28) (by decide))
  have e73 := PEqualNP.Outside.L_lib_27483.all_spec _ e72 (col 36)
  have e74 := PEqualNP.Outside.L_lib_27483.or_step e73 (h (16, 36) (by decide))
  have e75 := PEqualNP.Outside.L_lib_27483.or_step e74 (h (36, 37) (by decide))
  have e76 := PEqualNP.Outside.L_lib_27483.all_spec _ e75 (col 31)
  have e77 := PEqualNP.Outside.L_lib_27483.or_step e76 (h (0, 31) (by decide))
  have e78 := PEqualNP.Outside.L_lib_27483.or_step e77 (h (31, 36) (by decide))
  have e79 := PEqualNP.Outside.L_lib_27483.all_spec _ e78 (col 6)
  have e80 := PEqualNP.Outside.L_lib_27483.or_step e79 (h (6, 7) (by decide))
  have e81 := PEqualNP.Outside.L_lib_27483.or_step e80 (h (6, 31) (by decide))
  have e82 := PEqualNP.Outside.L_lib_27483.or_step e81 (h (6, 37) (by decide))
  have e83 := PEqualNP.Outside.L_lib_27483.all_spec _ e82 (col 26)
  have e84 := PEqualNP.Outside.L_lib_27483.or_step e83 (h (8, 26) (by decide))
  have e85 := PEqualNP.Outside.L_lib_27483.or_step e84 (h (26, 31) (by decide))
  have e86 := PEqualNP.Outside.L_lib_27483.all_spec _ e85 (col 27)
  have e87 := PEqualNP.Outside.L_lib_27483.or_step e86 (h (7, 27) (by decide))
  have e88 := PEqualNP.Outside.L_lib_27483.or_step e87 (h (26, 27) (by decide))
  have e89 := PEqualNP.Outside.L_lib_27483.or_step e88 (h (27, 36) (by decide))
  have e90 := PEqualNP.Outside.L_lib_27483.all_spec _ e89 (col 33)
  have e91 := PEqualNP.Outside.L_lib_27483.or_step e90 (h (26, 33) (by decide))
  have e92 := PEqualNP.Outside.L_lib_27483.all_spec _ e91 (col 30)
  have e93 := PEqualNP.Outside.L_lib_27483.or_step e92 (h (30, 33) (by decide))
  have e94 := PEqualNP.Outside.L_lib_27483.all_spec _ e93 (col 24)
  have e95 := PEqualNP.Outside.L_lib_27483.or_step e94 (h (24, 30) (by decide))
  have e96 := PEqualNP.Outside.L_lib_27483.or_step e95 (h (24, 33) (by decide))
  have e97 := PEqualNP.Outside.L_lib_27483.all_spec _ e96 (col 15)
  have e98 := PEqualNP.Outside.L_lib_27483.or_step e97 (h (15, 24) (by decide))
  have e99 := PEqualNP.Outside.L_lib_27483.or_step e98 (h (15, 30) (by decide))
  have e100 := PEqualNP.Outside.L_lib_27483.all_spec _ e99 (col 13)
  have e101 := PEqualNP.Outside.L_lib_27483.or_step e100 (h (13, 15) (by decide))
  have e102 := PEqualNP.Outside.L_lib_27483.or_step e101 (h (13, 30) (by decide))
  have e103 := PEqualNP.Outside.L_lib_27483.all_spec _ e102 (col 23)
  have e104 := PEqualNP.Outside.L_lib_27483.or_step e103 (h (1, 23) (by decide))
  have e105 := PEqualNP.Outside.L_lib_27483.or_step e104 (h (13, 23) (by decide))
  have e106 := PEqualNP.Outside.L_lib_27483.or_step e105 (h (15, 23) (by decide))
  have e107 := PEqualNP.Outside.L_lib_27483.all_spec _ e106 (col 10)
  have e108 := PEqualNP.Outside.L_lib_27483.or_step e107 (h (10, 13) (by decide))
  have e109 := PEqualNP.Outside.L_lib_27483.or_step e108 (h (10, 30) (by decide))
  have e110 := PEqualNP.Outside.L_lib_27483.all_spec _ e109 (col 29)
  have e111 := PEqualNP.Outside.L_lib_27483.or_step e110 (h (1, 29) (by decide))
  have e112 := PEqualNP.Outside.L_lib_27483.or_step e111 (h (10, 29) (by decide))
  have e113 := PEqualNP.Outside.L_lib_27483.all_spec _ e112 (col 22)
  have e114 := PEqualNP.Outside.L_lib_27483.or_step e113 (h (13, 22) (by decide))
  have e115 := PEqualNP.Outside.L_lib_27483.or_step e114 (h (15, 22) (by decide))
  have e116 := PEqualNP.Outside.L_lib_27483.or_step e115 (h (22, 29) (by decide))
  exact absurd e116 (by decide)
