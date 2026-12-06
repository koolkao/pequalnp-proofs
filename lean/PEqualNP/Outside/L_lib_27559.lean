import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27559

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
  (allk (fun c31 => allk (fun c32 => ((c31 == c32) || allk (fun c29 => ((c29 == c31) || allk (fun c22 => ((c22
    == c29) || ((c22 == c32) || allk (fun c45 => ((c31 == c45) || allk (fun c8 => ((c8 == c31) || ((c8 == c45)
    || allk (fun c33 => ((c32 == c33) || allk (fun c25 => ((c22 == c25) || ((c25 == c33) || allk (fun c35 =>
    ((c29 == c35) || ((c33 == c35) || allk (fun c24 => ((c24 == c29) || ((c24 == c33) || allk (fun c18 =>
    ((c18 == c24) || ((c18 == c45) || allk (fun c5 => ((c5 == c22) || ((c5 == c35) || allk (fun c16 => ((c5 ==
    c16) || ((c16 == c32) || allk (fun c26 => ((c18 == c26) || ((c26 == c45) || allk (fun c0 => ((c0 == c25)
    || ((c0 == c29) || allk (fun c40 => ((c16 == c40) || ((c31 == c40) || allk (fun c23 => ((c0 == c23) ||
    ((c23 == c24) || allk (fun c4 => ((c4 == c25) || ((c4 == c35) || allk (fun c43 => ((c32 == c43) || ((c40
    == c43) || allk (fun c27 => ((c23 == c27) || ((c27 == c31) || ((c27 == c43) || allk (fun c34 => ((c0 ==
    c34) || ((c4 == c34) || allk (fun c13 => ((c13 == c34) || ((c13 == c45) || allk (fun c11 => ((c4 == c11)
    || ((c5 == c11) || ((c11 == c13) || allk (fun c39 => ((c11 == c39) || ((c16 == c39) || allk (fun c17 =>
    ((c17 == c18) || ((c17 == c27) || allk (fun c2 => ((c2 == c17) || ((c2 == c23) || ((c2 == c34) || allk
    (fun c19 => ((c17 == c19) || ((c19 == c43) || allk (fun c1 => ((c1 == c2) || ((c1 == c13) || ((c1 == c19)
    || allk (fun c41 => ((c13 == c41) || ((c19 == c41) || ((c39 == c41) || allk (fun c37 => ((c19 == c37) ||
    ((c37 == c39) || ((c37 == c40) || allk (fun c14 => ((c14 == c18) || ((c14 == c31) || allk (fun c3 => ((c3
    == c14) || ((c3 == c26) || allk (fun c20 => ((c3 == c20) || ((c20 == c33) || allk (fun c30 => ((c8 == c30)
    || ((c14 == c30) || ((c20 == c30) || allk (fun c42 => ((c20 == c42) || ((c25 == c42) || allk (fun c12 =>
    ((c1 == c12) || ((c3 == c12) || ((c12 == c42) || allk (fun c36 => ((c8 == c36) || ((c12 == c36) || ((c26
    == c36) || allk (fun c44 => ((c32 == c44) || ((c42 == c44) || allk (fun c38 => ((c8 == c38) || ((c20 ==
    c38) || ((c38 == c44) ||
    false)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_27559

theorem PEqualNP.Outside.L_lib_27559 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 23), (0, 25), (0, 29), (0, 34), (1, 2), (1, 12), (1, 13), (1, 19), (2, 17), (2, 23), (2, 34), (3, 12), (3, 14), (3, 20), (3, 26), (4, 11), (4, 25), (4, 34), (4, 35), (5, 11), (5, 16), (5, 22), (5, 35), (6, 17), (6, 24), (6, 26), (6, 30), (6, 42), (6, 43), (7, 9), (7, 12), (7, 21), (7, 22), (7, 28), (8, 30), (8, 31), (8, 36), (8, 38), (8, 45), (9, 30), (9, 36), (9, 38), (10, 21), (10, 28), (10, 35), (10, 44), (11, 13), (11, 39), (12, 36), (12, 42), (13, 34), (13, 41), (13, 45), (14, 18), (14, 30), (14, 31), (15, 18), (15, 26), (16, 32), (16, 39), (16, 40), (17, 18), (17, 19), (17, 27), (18, 24), (18, 26), (18, 45), (19, 37), (19, 41), (19, 43), (20, 30), (20, 33), (20, 38), (20, 42), (21, 42), (22, 25), (22, 29), (22, 32), (23, 24), (23, 27), (24, 29), (24, 33), (25, 33), (25, 42), (26, 36), (26, 45), (27, 31), (27, 43), (28, 38), (29, 31), (29, 35), (31, 32), (31, 40), (31, 45), (32, 33), (32, 43), (32, 44), (33, 35), (37, 39), (37, 40), (38, 44), (39, 41), (40, 43), (42, 44)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst hE
  intro ⟨col, h⟩
  have e0 := PEqualNP.Outside.L_lib_27559.all_spec _ PEqualNP.Outside.L_lib_27559.aux (col 31)
  have e1 := PEqualNP.Outside.L_lib_27559.all_spec _ e0 (col 32)
  have e2 := PEqualNP.Outside.L_lib_27559.or_step e1 (h (31, 32) (by decide))
  have e3 := PEqualNP.Outside.L_lib_27559.all_spec _ e2 (col 29)
  have e4 := PEqualNP.Outside.L_lib_27559.or_step e3 (h (29, 31) (by decide))
  have e5 := PEqualNP.Outside.L_lib_27559.all_spec _ e4 (col 22)
  have e6 := PEqualNP.Outside.L_lib_27559.or_step e5 (h (22, 29) (by decide))
  have e7 := PEqualNP.Outside.L_lib_27559.or_step e6 (h (22, 32) (by decide))
  have e8 := PEqualNP.Outside.L_lib_27559.all_spec _ e7 (col 45)
  have e9 := PEqualNP.Outside.L_lib_27559.or_step e8 (h (31, 45) (by decide))
  have e10 := PEqualNP.Outside.L_lib_27559.all_spec _ e9 (col 8)
  have e11 := PEqualNP.Outside.L_lib_27559.or_step e10 (h (8, 31) (by decide))
  have e12 := PEqualNP.Outside.L_lib_27559.or_step e11 (h (8, 45) (by decide))
  have e13 := PEqualNP.Outside.L_lib_27559.all_spec _ e12 (col 33)
  have e14 := PEqualNP.Outside.L_lib_27559.or_step e13 (h (32, 33) (by decide))
  have e15 := PEqualNP.Outside.L_lib_27559.all_spec _ e14 (col 25)
  have e16 := PEqualNP.Outside.L_lib_27559.or_step e15 (h (22, 25) (by decide))
  have e17 := PEqualNP.Outside.L_lib_27559.or_step e16 (h (25, 33) (by decide))
  have e18 := PEqualNP.Outside.L_lib_27559.all_spec _ e17 (col 35)
  have e19 := PEqualNP.Outside.L_lib_27559.or_step e18 (h (29, 35) (by decide))
  have e20 := PEqualNP.Outside.L_lib_27559.or_step e19 (h (33, 35) (by decide))
  have e21 := PEqualNP.Outside.L_lib_27559.all_spec _ e20 (col 24)
  have e22 := PEqualNP.Outside.L_lib_27559.or_step e21 (h (24, 29) (by decide))
  have e23 := PEqualNP.Outside.L_lib_27559.or_step e22 (h (24, 33) (by decide))
  have e24 := PEqualNP.Outside.L_lib_27559.all_spec _ e23 (col 18)
  have e25 := PEqualNP.Outside.L_lib_27559.or_step e24 (h (18, 24) (by decide))
  have e26 := PEqualNP.Outside.L_lib_27559.or_step e25 (h (18, 45) (by decide))
  have e27 := PEqualNP.Outside.L_lib_27559.all_spec _ e26 (col 5)
  have e28 := PEqualNP.Outside.L_lib_27559.or_step e27 (h (5, 22) (by decide))
  have e29 := PEqualNP.Outside.L_lib_27559.or_step e28 (h (5, 35) (by decide))
  have e30 := PEqualNP.Outside.L_lib_27559.all_spec _ e29 (col 16)
  have e31 := PEqualNP.Outside.L_lib_27559.or_step e30 (h (5, 16) (by decide))
  have e32 := PEqualNP.Outside.L_lib_27559.or_step e31 (h (16, 32) (by decide))
  have e33 := PEqualNP.Outside.L_lib_27559.all_spec _ e32 (col 26)
  have e34 := PEqualNP.Outside.L_lib_27559.or_step e33 (h (18, 26) (by decide))
  have e35 := PEqualNP.Outside.L_lib_27559.or_step e34 (h (26, 45) (by decide))
  have e36 := PEqualNP.Outside.L_lib_27559.all_spec _ e35 (col 0)
  have e37 := PEqualNP.Outside.L_lib_27559.or_step e36 (h (0, 25) (by decide))
  have e38 := PEqualNP.Outside.L_lib_27559.or_step e37 (h (0, 29) (by decide))
  have e39 := PEqualNP.Outside.L_lib_27559.all_spec _ e38 (col 40)
  have e40 := PEqualNP.Outside.L_lib_27559.or_step e39 (h (16, 40) (by decide))
  have e41 := PEqualNP.Outside.L_lib_27559.or_step e40 (h (31, 40) (by decide))
  have e42 := PEqualNP.Outside.L_lib_27559.all_spec _ e41 (col 23)
  have e43 := PEqualNP.Outside.L_lib_27559.or_step e42 (h (0, 23) (by decide))
  have e44 := PEqualNP.Outside.L_lib_27559.or_step e43 (h (23, 24) (by decide))
  have e45 := PEqualNP.Outside.L_lib_27559.all_spec _ e44 (col 4)
  have e46 := PEqualNP.Outside.L_lib_27559.or_step e45 (h (4, 25) (by decide))
  have e47 := PEqualNP.Outside.L_lib_27559.or_step e46 (h (4, 35) (by decide))
  have e48 := PEqualNP.Outside.L_lib_27559.all_spec _ e47 (col 43)
  have e49 := PEqualNP.Outside.L_lib_27559.or_step e48 (h (32, 43) (by decide))
  have e50 := PEqualNP.Outside.L_lib_27559.or_step e49 (h (40, 43) (by decide))
  have e51 := PEqualNP.Outside.L_lib_27559.all_spec _ e50 (col 27)
  have e52 := PEqualNP.Outside.L_lib_27559.or_step e51 (h (23, 27) (by decide))
  have e53 := PEqualNP.Outside.L_lib_27559.or_step e52 (h (27, 31) (by decide))
  have e54 := PEqualNP.Outside.L_lib_27559.or_step e53 (h (27, 43) (by decide))
  have e55 := PEqualNP.Outside.L_lib_27559.all_spec _ e54 (col 34)
  have e56 := PEqualNP.Outside.L_lib_27559.or_step e55 (h (0, 34) (by decide))
  have e57 := PEqualNP.Outside.L_lib_27559.or_step e56 (h (4, 34) (by decide))
  have e58 := PEqualNP.Outside.L_lib_27559.all_spec _ e57 (col 13)
  have e59 := PEqualNP.Outside.L_lib_27559.or_step e58 (h (13, 34) (by decide))
  have e60 := PEqualNP.Outside.L_lib_27559.or_step e59 (h (13, 45) (by decide))
  have e61 := PEqualNP.Outside.L_lib_27559.all_spec _ e60 (col 11)
  have e62 := PEqualNP.Outside.L_lib_27559.or_step e61 (h (4, 11) (by decide))
  have e63 := PEqualNP.Outside.L_lib_27559.or_step e62 (h (5, 11) (by decide))
  have e64 := PEqualNP.Outside.L_lib_27559.or_step e63 (h (11, 13) (by decide))
  have e65 := PEqualNP.Outside.L_lib_27559.all_spec _ e64 (col 39)
  have e66 := PEqualNP.Outside.L_lib_27559.or_step e65 (h (11, 39) (by decide))
  have e67 := PEqualNP.Outside.L_lib_27559.or_step e66 (h (16, 39) (by decide))
  have e68 := PEqualNP.Outside.L_lib_27559.all_spec _ e67 (col 17)
  have e69 := PEqualNP.Outside.L_lib_27559.or_step e68 (h (17, 18) (by decide))
  have e70 := PEqualNP.Outside.L_lib_27559.or_step e69 (h (17, 27) (by decide))
  have e71 := PEqualNP.Outside.L_lib_27559.all_spec _ e70 (col 2)
  have e72 := PEqualNP.Outside.L_lib_27559.or_step e71 (h (2, 17) (by decide))
  have e73 := PEqualNP.Outside.L_lib_27559.or_step e72 (h (2, 23) (by decide))
  have e74 := PEqualNP.Outside.L_lib_27559.or_step e73 (h (2, 34) (by decide))
  have e75 := PEqualNP.Outside.L_lib_27559.all_spec _ e74 (col 19)
  have e76 := PEqualNP.Outside.L_lib_27559.or_step e75 (h (17, 19) (by decide))
  have e77 := PEqualNP.Outside.L_lib_27559.or_step e76 (h (19, 43) (by decide))
  have e78 := PEqualNP.Outside.L_lib_27559.all_spec _ e77 (col 1)
  have e79 := PEqualNP.Outside.L_lib_27559.or_step e78 (h (1, 2) (by decide))
  have e80 := PEqualNP.Outside.L_lib_27559.or_step e79 (h (1, 13) (by decide))
  have e81 := PEqualNP.Outside.L_lib_27559.or_step e80 (h (1, 19) (by decide))
  have e82 := PEqualNP.Outside.L_lib_27559.all_spec _ e81 (col 41)
  have e83 := PEqualNP.Outside.L_lib_27559.or_step e82 (h (13, 41) (by decide))
  have e84 := PEqualNP.Outside.L_lib_27559.or_step e83 (h (19, 41) (by decide))
  have e85 := PEqualNP.Outside.L_lib_27559.or_step e84 (h (39, 41) (by decide))
  have e86 := PEqualNP.Outside.L_lib_27559.all_spec _ e85 (col 37)
  have e87 := PEqualNP.Outside.L_lib_27559.or_step e86 (h (19, 37) (by decide))
  have e88 := PEqualNP.Outside.L_lib_27559.or_step e87 (h (37, 39) (by decide))
  have e89 := PEqualNP.Outside.L_lib_27559.or_step e88 (h (37, 40) (by decide))
  have e90 := PEqualNP.Outside.L_lib_27559.all_spec _ e89 (col 14)
  have e91 := PEqualNP.Outside.L_lib_27559.or_step e90 (h (14, 18) (by decide))
  have e92 := PEqualNP.Outside.L_lib_27559.or_step e91 (h (14, 31) (by decide))
  have e93 := PEqualNP.Outside.L_lib_27559.all_spec _ e92 (col 3)
  have e94 := PEqualNP.Outside.L_lib_27559.or_step e93 (h (3, 14) (by decide))
  have e95 := PEqualNP.Outside.L_lib_27559.or_step e94 (h (3, 26) (by decide))
  have e96 := PEqualNP.Outside.L_lib_27559.all_spec _ e95 (col 20)
  have e97 := PEqualNP.Outside.L_lib_27559.or_step e96 (h (3, 20) (by decide))
  have e98 := PEqualNP.Outside.L_lib_27559.or_step e97 (h (20, 33) (by decide))
  have e99 := PEqualNP.Outside.L_lib_27559.all_spec _ e98 (col 30)
  have e100 := PEqualNP.Outside.L_lib_27559.or_step e99 (h (8, 30) (by decide))
  have e101 := PEqualNP.Outside.L_lib_27559.or_step e100 (h (14, 30) (by decide))
  have e102 := PEqualNP.Outside.L_lib_27559.or_step e101 (h (20, 30) (by decide))
  have e103 := PEqualNP.Outside.L_lib_27559.all_spec _ e102 (col 42)
  have e104 := PEqualNP.Outside.L_lib_27559.or_step e103 (h (20, 42) (by decide))
  have e105 := PEqualNP.Outside.L_lib_27559.or_step e104 (h (25, 42) (by decide))
  have e106 := PEqualNP.Outside.L_lib_27559.all_spec _ e105 (col 12)
  have e107 := PEqualNP.Outside.L_lib_27559.or_step e106 (h (1, 12) (by decide))
  have e108 := PEqualNP.Outside.L_lib_27559.or_step e107 (h (3, 12) (by decide))
  have e109 := PEqualNP.Outside.L_lib_27559.or_step e108 (h (12, 42) (by decide))
  have e110 := PEqualNP.Outside.L_lib_27559.all_spec _ e109 (col 36)
  have e111 := PEqualNP.Outside.L_lib_27559.or_step e110 (h (8, 36) (by decide))
  have e112 := PEqualNP.Outside.L_lib_27559.or_step e111 (h (12, 36) (by decide))
  have e113 := PEqualNP.Outside.L_lib_27559.or_step e112 (h (26, 36) (by decide))
  have e114 := PEqualNP.Outside.L_lib_27559.all_spec _ e113 (col 44)
  have e115 := PEqualNP.Outside.L_lib_27559.or_step e114 (h (32, 44) (by decide))
  have e116 := PEqualNP.Outside.L_lib_27559.or_step e115 (h (42, 44) (by decide))
  have e117 := PEqualNP.Outside.L_lib_27559.all_spec _ e116 (col 38)
  have e118 := PEqualNP.Outside.L_lib_27559.or_step e117 (h (8, 38) (by decide))
  have e119 := PEqualNP.Outside.L_lib_27559.or_step e118 (h (20, 38) (by decide))
  have e120 := PEqualNP.Outside.L_lib_27559.or_step e119 (h (38, 44) (by decide))
  exact absurd e120 (by decide)
