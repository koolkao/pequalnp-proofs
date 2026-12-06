import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27481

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
  (allk (fun c20 => allk (fun c4 => ((c4 == c20) || allk (fun c14 => ((c4 == c14) || allk (fun c16 => ((c14 ==
    c16) || ((c16 == c20) || allk (fun c13 => ((c13 == c14) || allk (fun c9 => ((c9 == c13) || ((c9 == c14) ||
    allk (fun c35 => ((c13 == c35) || ((c14 == c35) || allk (fun c3 => ((c3 == c13) || ((c3 == c35) || allk
    (fun c15 => ((c3 == c15) || ((c15 == c35) || allk (fun c27 => ((c9 == c27) || ((c15 == c27) || allk (fun
    c31 => ((c3 == c31) || ((c9 == c31) || allk (fun c12 => ((c12 == c13) || ((c12 == c27) || allk (fun c6 =>
    ((c6 == c12) || ((c6 == c31) || allk (fun c2 => ((c2 == c6) || allk (fun c25 => ((c2 == c25) || ((c20 ==
    c25) || allk (fun c7 => ((c7 == c14) || ((c7 == c25) || allk (fun c34 => ((c7 == c34) || ((c16 == c34) ||
    allk (fun c8 => ((c8 == c20) || ((c8 == c34) || allk (fun c19 => ((c2 == c19) || ((c19 == c20) || allk
    (fun c5 => ((c5 == c7) || ((c5 == c20) || allk (fun c39 => ((c5 == c39) || ((c34 == c39) || allk (fun c23
    => ((c8 == c23) || ((c23 == c39) || allk (fun c18 => ((c18 == c20) || ((c18 == c39) || allk (fun c24 =>
    ((c18 == c24) || ((c23 == c24) || allk (fun c38 => ((c19 == c38) || ((c24 == c38) || allk (fun c0 => ((c0
    == c20) || ((c0 == c23) || ((c0 == c38) || allk (fun c30 => ((c4 == c30) || ((c30 == c38) || allk (fun c26
    => ((c20 == c26) || ((c24 == c26) || ((c26 == c30) || allk (fun c17 => ((c2 == c17) || allk (fun c1 =>
    ((c1 == c17) || allk (fun c10 => ((c1 == c10) || ((c10 == c30) || allk (fun c32 => ((c17 == c32) || allk
    (fun c11 => ((c1 == c11) || ((c11 == c32) || allk (fun c33 => ((c2 == c33) || ((c32 == c33) || allk (fun
    c37 => ((c10 == c37) || ((c33 == c37) || allk (fun c22 => ((c22 == c32) || ((c22 == c37) || allk (fun c28
    => ((c11 == c28) || ((c22 == c28) || allk (fun c21 => ((c21 == c22) || ((c21 == c28) || allk (fun c36 =>
    ((c11 == c36) || ((c21 == c36) || ((c28 == c36) || allk (fun c29 => ((c1 == c29) || ((c21 == c29) || ((c29
    == c36) || ((c29 == c37) ||
    false))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_27481

theorem PEqualNP.Outside.L_lib_27481 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 20), (0, 23), (0, 38), (1, 10), (1, 11), (1, 17), (1, 29), (2, 6), (2, 17), (2, 19), (2, 25), (2, 33), (3, 13), (3, 15), (3, 31), (3, 35), (4, 14), (4, 20), (4, 30), (5, 7), (5, 20), (5, 39), (6, 12), (6, 31), (7, 14), (7, 25), (7, 34), (8, 20), (8, 23), (8, 34), (9, 13), (9, 14), (9, 27), (9, 31), (10, 30), (10, 37), (11, 28), (11, 32), (11, 36), (12, 13), (12, 27), (13, 14), (13, 35), (14, 16), (14, 35), (15, 27), (15, 35), (16, 20), (16, 34), (17, 32), (18, 20), (18, 24), (18, 39), (19, 20), (19, 38), (20, 25), (20, 26), (21, 22), (21, 28), (21, 29), (21, 36), (22, 28), (22, 32), (22, 37), (23, 24), (23, 39), (24, 26), (24, 38), (26, 30), (28, 36), (29, 36), (29, 37), (30, 38), (32, 33), (33, 37), (34, 39)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst hE
  intro ⟨col, h⟩
  have e0 := PEqualNP.Outside.L_lib_27481.all_spec _ PEqualNP.Outside.L_lib_27481.aux (col 20)
  have e1 := PEqualNP.Outside.L_lib_27481.all_spec _ e0 (col 4)
  have e2 := PEqualNP.Outside.L_lib_27481.or_step e1 (h (4, 20) (by decide))
  have e3 := PEqualNP.Outside.L_lib_27481.all_spec _ e2 (col 14)
  have e4 := PEqualNP.Outside.L_lib_27481.or_step e3 (h (4, 14) (by decide))
  have e5 := PEqualNP.Outside.L_lib_27481.all_spec _ e4 (col 16)
  have e6 := PEqualNP.Outside.L_lib_27481.or_step e5 (h (14, 16) (by decide))
  have e7 := PEqualNP.Outside.L_lib_27481.or_step e6 (h (16, 20) (by decide))
  have e8 := PEqualNP.Outside.L_lib_27481.all_spec _ e7 (col 13)
  have e9 := PEqualNP.Outside.L_lib_27481.or_step e8 (h (13, 14) (by decide))
  have e10 := PEqualNP.Outside.L_lib_27481.all_spec _ e9 (col 9)
  have e11 := PEqualNP.Outside.L_lib_27481.or_step e10 (h (9, 13) (by decide))
  have e12 := PEqualNP.Outside.L_lib_27481.or_step e11 (h (9, 14) (by decide))
  have e13 := PEqualNP.Outside.L_lib_27481.all_spec _ e12 (col 35)
  have e14 := PEqualNP.Outside.L_lib_27481.or_step e13 (h (13, 35) (by decide))
  have e15 := PEqualNP.Outside.L_lib_27481.or_step e14 (h (14, 35) (by decide))
  have e16 := PEqualNP.Outside.L_lib_27481.all_spec _ e15 (col 3)
  have e17 := PEqualNP.Outside.L_lib_27481.or_step e16 (h (3, 13) (by decide))
  have e18 := PEqualNP.Outside.L_lib_27481.or_step e17 (h (3, 35) (by decide))
  have e19 := PEqualNP.Outside.L_lib_27481.all_spec _ e18 (col 15)
  have e20 := PEqualNP.Outside.L_lib_27481.or_step e19 (h (3, 15) (by decide))
  have e21 := PEqualNP.Outside.L_lib_27481.or_step e20 (h (15, 35) (by decide))
  have e22 := PEqualNP.Outside.L_lib_27481.all_spec _ e21 (col 27)
  have e23 := PEqualNP.Outside.L_lib_27481.or_step e22 (h (9, 27) (by decide))
  have e24 := PEqualNP.Outside.L_lib_27481.or_step e23 (h (15, 27) (by decide))
  have e25 := PEqualNP.Outside.L_lib_27481.all_spec _ e24 (col 31)
  have e26 := PEqualNP.Outside.L_lib_27481.or_step e25 (h (3, 31) (by decide))
  have e27 := PEqualNP.Outside.L_lib_27481.or_step e26 (h (9, 31) (by decide))
  have e28 := PEqualNP.Outside.L_lib_27481.all_spec _ e27 (col 12)
  have e29 := PEqualNP.Outside.L_lib_27481.or_step e28 (h (12, 13) (by decide))
  have e30 := PEqualNP.Outside.L_lib_27481.or_step e29 (h (12, 27) (by decide))
  have e31 := PEqualNP.Outside.L_lib_27481.all_spec _ e30 (col 6)
  have e32 := PEqualNP.Outside.L_lib_27481.or_step e31 (h (6, 12) (by decide))
  have e33 := PEqualNP.Outside.L_lib_27481.or_step e32 (h (6, 31) (by decide))
  have e34 := PEqualNP.Outside.L_lib_27481.all_spec _ e33 (col 2)
  have e35 := PEqualNP.Outside.L_lib_27481.or_step e34 (h (2, 6) (by decide))
  have e36 := PEqualNP.Outside.L_lib_27481.all_spec _ e35 (col 25)
  have e37 := PEqualNP.Outside.L_lib_27481.or_step e36 (h (2, 25) (by decide))
  have e38 := PEqualNP.Outside.L_lib_27481.or_step e37 (h (20, 25) (by decide))
  have e39 := PEqualNP.Outside.L_lib_27481.all_spec _ e38 (col 7)
  have e40 := PEqualNP.Outside.L_lib_27481.or_step e39 (h (7, 14) (by decide))
  have e41 := PEqualNP.Outside.L_lib_27481.or_step e40 (h (7, 25) (by decide))
  have e42 := PEqualNP.Outside.L_lib_27481.all_spec _ e41 (col 34)
  have e43 := PEqualNP.Outside.L_lib_27481.or_step e42 (h (7, 34) (by decide))
  have e44 := PEqualNP.Outside.L_lib_27481.or_step e43 (h (16, 34) (by decide))
  have e45 := PEqualNP.Outside.L_lib_27481.all_spec _ e44 (col 8)
  have e46 := PEqualNP.Outside.L_lib_27481.or_step e45 (h (8, 20) (by decide))
  have e47 := PEqualNP.Outside.L_lib_27481.or_step e46 (h (8, 34) (by decide))
  have e48 := PEqualNP.Outside.L_lib_27481.all_spec _ e47 (col 19)
  have e49 := PEqualNP.Outside.L_lib_27481.or_step e48 (h (2, 19) (by decide))
  have e50 := PEqualNP.Outside.L_lib_27481.or_step e49 (h (19, 20) (by decide))
  have e51 := PEqualNP.Outside.L_lib_27481.all_spec _ e50 (col 5)
  have e52 := PEqualNP.Outside.L_lib_27481.or_step e51 (h (5, 7) (by decide))
  have e53 := PEqualNP.Outside.L_lib_27481.or_step e52 (h (5, 20) (by decide))
  have e54 := PEqualNP.Outside.L_lib_27481.all_spec _ e53 (col 39)
  have e55 := PEqualNP.Outside.L_lib_27481.or_step e54 (h (5, 39) (by decide))
  have e56 := PEqualNP.Outside.L_lib_27481.or_step e55 (h (34, 39) (by decide))
  have e57 := PEqualNP.Outside.L_lib_27481.all_spec _ e56 (col 23)
  have e58 := PEqualNP.Outside.L_lib_27481.or_step e57 (h (8, 23) (by decide))
  have e59 := PEqualNP.Outside.L_lib_27481.or_step e58 (h (23, 39) (by decide))
  have e60 := PEqualNP.Outside.L_lib_27481.all_spec _ e59 (col 18)
  have e61 := PEqualNP.Outside.L_lib_27481.or_step e60 (h (18, 20) (by decide))
  have e62 := PEqualNP.Outside.L_lib_27481.or_step e61 (h (18, 39) (by decide))
  have e63 := PEqualNP.Outside.L_lib_27481.all_spec _ e62 (col 24)
  have e64 := PEqualNP.Outside.L_lib_27481.or_step e63 (h (18, 24) (by decide))
  have e65 := PEqualNP.Outside.L_lib_27481.or_step e64 (h (23, 24) (by decide))
  have e66 := PEqualNP.Outside.L_lib_27481.all_spec _ e65 (col 38)
  have e67 := PEqualNP.Outside.L_lib_27481.or_step e66 (h (19, 38) (by decide))
  have e68 := PEqualNP.Outside.L_lib_27481.or_step e67 (h (24, 38) (by decide))
  have e69 := PEqualNP.Outside.L_lib_27481.all_spec _ e68 (col 0)
  have e70 := PEqualNP.Outside.L_lib_27481.or_step e69 (h (0, 20) (by decide))
  have e71 := PEqualNP.Outside.L_lib_27481.or_step e70 (h (0, 23) (by decide))
  have e72 := PEqualNP.Outside.L_lib_27481.or_step e71 (h (0, 38) (by decide))
  have e73 := PEqualNP.Outside.L_lib_27481.all_spec _ e72 (col 30)
  have e74 := PEqualNP.Outside.L_lib_27481.or_step e73 (h (4, 30) (by decide))
  have e75 := PEqualNP.Outside.L_lib_27481.or_step e74 (h (30, 38) (by decide))
  have e76 := PEqualNP.Outside.L_lib_27481.all_spec _ e75 (col 26)
  have e77 := PEqualNP.Outside.L_lib_27481.or_step e76 (h (20, 26) (by decide))
  have e78 := PEqualNP.Outside.L_lib_27481.or_step e77 (h (24, 26) (by decide))
  have e79 := PEqualNP.Outside.L_lib_27481.or_step e78 (h (26, 30) (by decide))
  have e80 := PEqualNP.Outside.L_lib_27481.all_spec _ e79 (col 17)
  have e81 := PEqualNP.Outside.L_lib_27481.or_step e80 (h (2, 17) (by decide))
  have e82 := PEqualNP.Outside.L_lib_27481.all_spec _ e81 (col 1)
  have e83 := PEqualNP.Outside.L_lib_27481.or_step e82 (h (1, 17) (by decide))
  have e84 := PEqualNP.Outside.L_lib_27481.all_spec _ e83 (col 10)
  have e85 := PEqualNP.Outside.L_lib_27481.or_step e84 (h (1, 10) (by decide))
  have e86 := PEqualNP.Outside.L_lib_27481.or_step e85 (h (10, 30) (by decide))
  have e87 := PEqualNP.Outside.L_lib_27481.all_spec _ e86 (col 32)
  have e88 := PEqualNP.Outside.L_lib_27481.or_step e87 (h (17, 32) (by decide))
  have e89 := PEqualNP.Outside.L_lib_27481.all_spec _ e88 (col 11)
  have e90 := PEqualNP.Outside.L_lib_27481.or_step e89 (h (1, 11) (by decide))
  have e91 := PEqualNP.Outside.L_lib_27481.or_step e90 (h (11, 32) (by decide))
  have e92 := PEqualNP.Outside.L_lib_27481.all_spec _ e91 (col 33)
  have e93 := PEqualNP.Outside.L_lib_27481.or_step e92 (h (2, 33) (by decide))
  have e94 := PEqualNP.Outside.L_lib_27481.or_step e93 (h (32, 33) (by decide))
  have e95 := PEqualNP.Outside.L_lib_27481.all_spec _ e94 (col 37)
  have e96 := PEqualNP.Outside.L_lib_27481.or_step e95 (h (10, 37) (by decide))
  have e97 := PEqualNP.Outside.L_lib_27481.or_step e96 (h (33, 37) (by decide))
  have e98 := PEqualNP.Outside.L_lib_27481.all_spec _ e97 (col 22)
  have e99 := PEqualNP.Outside.L_lib_27481.or_step e98 (h (22, 32) (by decide))
  have e100 := PEqualNP.Outside.L_lib_27481.or_step e99 (h (22, 37) (by decide))
  have e101 := PEqualNP.Outside.L_lib_27481.all_spec _ e100 (col 28)
  have e102 := PEqualNP.Outside.L_lib_27481.or_step e101 (h (11, 28) (by decide))
  have e103 := PEqualNP.Outside.L_lib_27481.or_step e102 (h (22, 28) (by decide))
  have e104 := PEqualNP.Outside.L_lib_27481.all_spec _ e103 (col 21)
  have e105 := PEqualNP.Outside.L_lib_27481.or_step e104 (h (21, 22) (by decide))
  have e106 := PEqualNP.Outside.L_lib_27481.or_step e105 (h (21, 28) (by decide))
  have e107 := PEqualNP.Outside.L_lib_27481.all_spec _ e106 (col 36)
  have e108 := PEqualNP.Outside.L_lib_27481.or_step e107 (h (11, 36) (by decide))
  have e109 := PEqualNP.Outside.L_lib_27481.or_step e108 (h (21, 36) (by decide))
  have e110 := PEqualNP.Outside.L_lib_27481.or_step e109 (h (28, 36) (by decide))
  have e111 := PEqualNP.Outside.L_lib_27481.all_spec _ e110 (col 29)
  have e112 := PEqualNP.Outside.L_lib_27481.or_step e111 (h (1, 29) (by decide))
  have e113 := PEqualNP.Outside.L_lib_27481.or_step e112 (h (21, 29) (by decide))
  have e114 := PEqualNP.Outside.L_lib_27481.or_step e113 (h (29, 36) (by decide))
  have e115 := PEqualNP.Outside.L_lib_27481.or_step e114 (h (29, 37) (by decide))
  exact absurd e115 (by decide)
