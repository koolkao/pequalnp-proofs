import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27486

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
  (allk (fun c11 => allk (fun c29 => ((c11 == c29) || allk (fun c30 => ((c11 == c30) || allk (fun c1 => ((c1 ==
    c11) || ((c1 == c30) || allk (fun c23 => ((c11 == c23) || ((c23 == c30) || allk (fun c21 => ((c21 == c29)
    || allk (fun c24 => ((c1 == c24) || allk (fun c7 => ((c7 == c24) || ((c7 == c30) || allk (fun c25 => ((c21
    == c25) || ((c24 == c25) || allk (fun c9 => ((c7 == c9) || ((c9 == c25) || allk (fun c38 => ((c9 == c38)
    || ((c21 == c38) || allk (fun c26 => ((c26 == c29) || ((c26 == c38) || allk (fun c5 => ((c5 == c11) ||
    ((c5 == c24) || allk (fun c6 => ((c5 == c6) || ((c6 == c25) || allk (fun c13 => ((c6 == c13) || ((c13 ==
    c21) || allk (fun c27 => ((c13 == c27) || ((c27 == c29) || allk (fun c16 => ((c6 == c16) || ((c11 == c16)
    || allk (fun c39 => ((c13 == c39) || ((c16 == c39) || allk (fun c4 => ((c4 == c27) || ((c4 == c39) || allk
    (fun c36 => ((c11 == c36) || ((c36 == c39) || allk (fun c14 => ((c14 == c26) || ((c14 == c36) || allk (fun
    c10 => ((c10 == c11) || ((c10 == c14) || allk (fun c15 => ((c10 == c15) || ((c15 == c27) || allk (fun c12
    => ((c12 == c14) || ((c12 == c15) || ((c12 == c29) || allk (fun c0 => ((c0 == c12) || ((c0 == c23) || allk
    (fun c32 => ((c0 == c32) || ((c15 == c32) || ((c30 == c32) || allk (fun c2 => ((c0 == c2) || ((c2 == c11)
    || ((c2 == c14) || allk (fun c18 => ((c10 == c18) || ((c18 == c26) || allk (fun c17 => ((c4 == c17) ||
    ((c15 == c17) || allk (fun c3 => ((c3 == c7) || ((c3 == c17) || ((c3 == c32) || allk (fun c22 => ((c3 ==
    c22) || ((c9 == c22) || allk (fun c33 => ((c18 == c33) || ((c22 == c33) || ((c33 == c38) || allk (fun c37
    => ((c4 == c37) || ((c36 == c37) || allk (fun c31 => ((c17 == c31) || ((c22 == c31) || ((c31 == c37) ||
    allk (fun c8 => ((c8 == c31) || ((c8 == c33) || allk (fun c20 => ((c8 == c20) || ((c11 == c20) || ((c18 ==
    c20) || allk (fun c35 => ((c8 == c35) || ((c11 == c35) || ((c35 == c37) ||
    false)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_27486

theorem PEqualNP.Outside.L_lib_27486 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 2), (0, 12), (0, 23), (0, 32), (1, 11), (1, 24), (1, 30), (2, 11), (2, 14), (2, 28), (3, 7), (3, 17), (3, 19), (3, 22), (3, 32), (3, 34), (4, 17), (4, 27), (4, 37), (4, 39), (5, 6), (5, 11), (5, 24), (6, 13), (6, 16), (6, 25), (7, 9), (7, 24), (7, 30), (8, 20), (8, 31), (8, 33), (8, 34), (8, 35), (9, 22), (9, 25), (9, 38), (10, 11), (10, 14), (10, 15), (10, 18), (11, 16), (11, 20), (11, 23), (11, 29), (11, 30), (11, 35), (11, 36), (12, 14), (12, 15), (12, 29), (13, 21), (13, 27), (13, 39), (14, 26), (14, 36), (15, 17), (15, 27), (15, 32), (16, 39), (17, 31), (18, 20), (18, 26), (18, 33), (19, 22), (19, 29), (19, 38), (21, 25), (21, 29), (21, 38), (22, 31), (22, 33), (23, 30), (24, 25), (26, 28), (26, 29), (26, 38), (27, 29), (30, 32), (31, 37), (33, 38), (35, 37), (36, 37), (36, 39)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst hE
  intro ⟨col, h⟩
  have e0 := PEqualNP.Outside.L_lib_27486.all_spec _ PEqualNP.Outside.L_lib_27486.aux (col 11)
  have e1 := PEqualNP.Outside.L_lib_27486.all_spec _ e0 (col 29)
  have e2 := PEqualNP.Outside.L_lib_27486.or_step e1 (h (11, 29) (by decide))
  have e3 := PEqualNP.Outside.L_lib_27486.all_spec _ e2 (col 30)
  have e4 := PEqualNP.Outside.L_lib_27486.or_step e3 (h (11, 30) (by decide))
  have e5 := PEqualNP.Outside.L_lib_27486.all_spec _ e4 (col 1)
  have e6 := PEqualNP.Outside.L_lib_27486.or_step e5 (h (1, 11) (by decide))
  have e7 := PEqualNP.Outside.L_lib_27486.or_step e6 (h (1, 30) (by decide))
  have e8 := PEqualNP.Outside.L_lib_27486.all_spec _ e7 (col 23)
  have e9 := PEqualNP.Outside.L_lib_27486.or_step e8 (h (11, 23) (by decide))
  have e10 := PEqualNP.Outside.L_lib_27486.or_step e9 (h (23, 30) (by decide))
  have e11 := PEqualNP.Outside.L_lib_27486.all_spec _ e10 (col 21)
  have e12 := PEqualNP.Outside.L_lib_27486.or_step e11 (h (21, 29) (by decide))
  have e13 := PEqualNP.Outside.L_lib_27486.all_spec _ e12 (col 24)
  have e14 := PEqualNP.Outside.L_lib_27486.or_step e13 (h (1, 24) (by decide))
  have e15 := PEqualNP.Outside.L_lib_27486.all_spec _ e14 (col 7)
  have e16 := PEqualNP.Outside.L_lib_27486.or_step e15 (h (7, 24) (by decide))
  have e17 := PEqualNP.Outside.L_lib_27486.or_step e16 (h (7, 30) (by decide))
  have e18 := PEqualNP.Outside.L_lib_27486.all_spec _ e17 (col 25)
  have e19 := PEqualNP.Outside.L_lib_27486.or_step e18 (h (21, 25) (by decide))
  have e20 := PEqualNP.Outside.L_lib_27486.or_step e19 (h (24, 25) (by decide))
  have e21 := PEqualNP.Outside.L_lib_27486.all_spec _ e20 (col 9)
  have e22 := PEqualNP.Outside.L_lib_27486.or_step e21 (h (7, 9) (by decide))
  have e23 := PEqualNP.Outside.L_lib_27486.or_step e22 (h (9, 25) (by decide))
  have e24 := PEqualNP.Outside.L_lib_27486.all_spec _ e23 (col 38)
  have e25 := PEqualNP.Outside.L_lib_27486.or_step e24 (h (9, 38) (by decide))
  have e26 := PEqualNP.Outside.L_lib_27486.or_step e25 (h (21, 38) (by decide))
  have e27 := PEqualNP.Outside.L_lib_27486.all_spec _ e26 (col 26)
  have e28 := PEqualNP.Outside.L_lib_27486.or_step e27 (h (26, 29) (by decide))
  have e29 := PEqualNP.Outside.L_lib_27486.or_step e28 (h (26, 38) (by decide))
  have e30 := PEqualNP.Outside.L_lib_27486.all_spec _ e29 (col 5)
  have e31 := PEqualNP.Outside.L_lib_27486.or_step e30 (h (5, 11) (by decide))
  have e32 := PEqualNP.Outside.L_lib_27486.or_step e31 (h (5, 24) (by decide))
  have e33 := PEqualNP.Outside.L_lib_27486.all_spec _ e32 (col 6)
  have e34 := PEqualNP.Outside.L_lib_27486.or_step e33 (h (5, 6) (by decide))
  have e35 := PEqualNP.Outside.L_lib_27486.or_step e34 (h (6, 25) (by decide))
  have e36 := PEqualNP.Outside.L_lib_27486.all_spec _ e35 (col 13)
  have e37 := PEqualNP.Outside.L_lib_27486.or_step e36 (h (6, 13) (by decide))
  have e38 := PEqualNP.Outside.L_lib_27486.or_step e37 (h (13, 21) (by decide))
  have e39 := PEqualNP.Outside.L_lib_27486.all_spec _ e38 (col 27)
  have e40 := PEqualNP.Outside.L_lib_27486.or_step e39 (h (13, 27) (by decide))
  have e41 := PEqualNP.Outside.L_lib_27486.or_step e40 (h (27, 29) (by decide))
  have e42 := PEqualNP.Outside.L_lib_27486.all_spec _ e41 (col 16)
  have e43 := PEqualNP.Outside.L_lib_27486.or_step e42 (h (6, 16) (by decide))
  have e44 := PEqualNP.Outside.L_lib_27486.or_step e43 (h (11, 16) (by decide))
  have e45 := PEqualNP.Outside.L_lib_27486.all_spec _ e44 (col 39)
  have e46 := PEqualNP.Outside.L_lib_27486.or_step e45 (h (13, 39) (by decide))
  have e47 := PEqualNP.Outside.L_lib_27486.or_step e46 (h (16, 39) (by decide))
  have e48 := PEqualNP.Outside.L_lib_27486.all_spec _ e47 (col 4)
  have e49 := PEqualNP.Outside.L_lib_27486.or_step e48 (h (4, 27) (by decide))
  have e50 := PEqualNP.Outside.L_lib_27486.or_step e49 (h (4, 39) (by decide))
  have e51 := PEqualNP.Outside.L_lib_27486.all_spec _ e50 (col 36)
  have e52 := PEqualNP.Outside.L_lib_27486.or_step e51 (h (11, 36) (by decide))
  have e53 := PEqualNP.Outside.L_lib_27486.or_step e52 (h (36, 39) (by decide))
  have e54 := PEqualNP.Outside.L_lib_27486.all_spec _ e53 (col 14)
  have e55 := PEqualNP.Outside.L_lib_27486.or_step e54 (h (14, 26) (by decide))
  have e56 := PEqualNP.Outside.L_lib_27486.or_step e55 (h (14, 36) (by decide))
  have e57 := PEqualNP.Outside.L_lib_27486.all_spec _ e56 (col 10)
  have e58 := PEqualNP.Outside.L_lib_27486.or_step e57 (h (10, 11) (by decide))
  have e59 := PEqualNP.Outside.L_lib_27486.or_step e58 (h (10, 14) (by decide))
  have e60 := PEqualNP.Outside.L_lib_27486.all_spec _ e59 (col 15)
  have e61 := PEqualNP.Outside.L_lib_27486.or_step e60 (h (10, 15) (by decide))
  have e62 := PEqualNP.Outside.L_lib_27486.or_step e61 (h (15, 27) (by decide))
  have e63 := PEqualNP.Outside.L_lib_27486.all_spec _ e62 (col 12)
  have e64 := PEqualNP.Outside.L_lib_27486.or_step e63 (h (12, 14) (by decide))
  have e65 := PEqualNP.Outside.L_lib_27486.or_step e64 (h (12, 15) (by decide))
  have e66 := PEqualNP.Outside.L_lib_27486.or_step e65 (h (12, 29) (by decide))
  have e67 := PEqualNP.Outside.L_lib_27486.all_spec _ e66 (col 0)
  have e68 := PEqualNP.Outside.L_lib_27486.or_step e67 (h (0, 12) (by decide))
  have e69 := PEqualNP.Outside.L_lib_27486.or_step e68 (h (0, 23) (by decide))
  have e70 := PEqualNP.Outside.L_lib_27486.all_spec _ e69 (col 32)
  have e71 := PEqualNP.Outside.L_lib_27486.or_step e70 (h (0, 32) (by decide))
  have e72 := PEqualNP.Outside.L_lib_27486.or_step e71 (h (15, 32) (by decide))
  have e73 := PEqualNP.Outside.L_lib_27486.or_step e72 (h (30, 32) (by decide))
  have e74 := PEqualNP.Outside.L_lib_27486.all_spec _ e73 (col 2)
  have e75 := PEqualNP.Outside.L_lib_27486.or_step e74 (h (0, 2) (by decide))
  have e76 := PEqualNP.Outside.L_lib_27486.or_step e75 (h (2, 11) (by decide))
  have e77 := PEqualNP.Outside.L_lib_27486.or_step e76 (h (2, 14) (by decide))
  have e78 := PEqualNP.Outside.L_lib_27486.all_spec _ e77 (col 18)
  have e79 := PEqualNP.Outside.L_lib_27486.or_step e78 (h (10, 18) (by decide))
  have e80 := PEqualNP.Outside.L_lib_27486.or_step e79 (h (18, 26) (by decide))
  have e81 := PEqualNP.Outside.L_lib_27486.all_spec _ e80 (col 17)
  have e82 := PEqualNP.Outside.L_lib_27486.or_step e81 (h (4, 17) (by decide))
  have e83 := PEqualNP.Outside.L_lib_27486.or_step e82 (h (15, 17) (by decide))
  have e84 := PEqualNP.Outside.L_lib_27486.all_spec _ e83 (col 3)
  have e85 := PEqualNP.Outside.L_lib_27486.or_step e84 (h (3, 7) (by decide))
  have e86 := PEqualNP.Outside.L_lib_27486.or_step e85 (h (3, 17) (by decide))
  have e87 := PEqualNP.Outside.L_lib_27486.or_step e86 (h (3, 32) (by decide))
  have e88 := PEqualNP.Outside.L_lib_27486.all_spec _ e87 (col 22)
  have e89 := PEqualNP.Outside.L_lib_27486.or_step e88 (h (3, 22) (by decide))
  have e90 := PEqualNP.Outside.L_lib_27486.or_step e89 (h (9, 22) (by decide))
  have e91 := PEqualNP.Outside.L_lib_27486.all_spec _ e90 (col 33)
  have e92 := PEqualNP.Outside.L_lib_27486.or_step e91 (h (18, 33) (by decide))
  have e93 := PEqualNP.Outside.L_lib_27486.or_step e92 (h (22, 33) (by decide))
  have e94 := PEqualNP.Outside.L_lib_27486.or_step e93 (h (33, 38) (by decide))
  have e95 := PEqualNP.Outside.L_lib_27486.all_spec _ e94 (col 37)
  have e96 := PEqualNP.Outside.L_lib_27486.or_step e95 (h (4, 37) (by decide))
  have e97 := PEqualNP.Outside.L_lib_27486.or_step e96 (h (36, 37) (by decide))
  have e98 := PEqualNP.Outside.L_lib_27486.all_spec _ e97 (col 31)
  have e99 := PEqualNP.Outside.L_lib_27486.or_step e98 (h (17, 31) (by decide))
  have e100 := PEqualNP.Outside.L_lib_27486.or_step e99 (h (22, 31) (by decide))
  have e101 := PEqualNP.Outside.L_lib_27486.or_step e100 (h (31, 37) (by decide))
  have e102 := PEqualNP.Outside.L_lib_27486.all_spec _ e101 (col 8)
  have e103 := PEqualNP.Outside.L_lib_27486.or_step e102 (h (8, 31) (by decide))
  have e104 := PEqualNP.Outside.L_lib_27486.or_step e103 (h (8, 33) (by decide))
  have e105 := PEqualNP.Outside.L_lib_27486.all_spec _ e104 (col 20)
  have e106 := PEqualNP.Outside.L_lib_27486.or_step e105 (h (8, 20) (by decide))
  have e107 := PEqualNP.Outside.L_lib_27486.or_step e106 (h (11, 20) (by decide))
  have e108 := PEqualNP.Outside.L_lib_27486.or_step e107 (h (18, 20) (by decide))
  have e109 := PEqualNP.Outside.L_lib_27486.all_spec _ e108 (col 35)
  have e110 := PEqualNP.Outside.L_lib_27486.or_step e109 (h (8, 35) (by decide))
  have e111 := PEqualNP.Outside.L_lib_27486.or_step e110 (h (11, 35) (by decide))
  have e112 := PEqualNP.Outside.L_lib_27486.or_step e111 (h (35, 37) (by decide))
  exact absurd e112 (by decide)
