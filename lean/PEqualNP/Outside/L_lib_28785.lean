import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28785

inductive Cert where
  | leaf (A B nxt : List ℕ) : Cert
  | dead (v : ℕ) : Cert
  | split (v w : ℕ) (yes no : Cert) : Cert

def hasArc (n : ℕ) (N : List (List ℕ)) (K : List (ℕ × ℕ)) (u w : ℕ) : Bool :=
  decide (u < n) && ((N.getD u []).any (fun x => x == w) || K.any (fun e => e.1 == u && e.2 == w))

def closedOK (n : ℕ) (N : List (List ℕ)) (K : List (ℕ × ℕ)) (nxt A : List ℕ) : Bool :=
  A.all (fun v => A.any (fun x => x == nxt.getD v 0) && hasArc n N K v (nxt.getD v 0))

def chk (n : ℕ) (N : List (List ℕ)) (a b : ℕ) : Cert → List (ℕ × ℕ) → List (ℕ × ℕ) → Bool
  | .leaf A B nxt, K, _ =>
      A.any (fun x => x == a) && B.any (fun x => x == b) && closedOK n N K nxt A && closedOK n N K nxt B
        && A.all (fun v => B.all (fun x => !(x == v)))
  | .dead v, _, X =>
      decide (v < n) && decide ((N.getD v []).length ≤ 2)
        && (List.range n).all (fun w => w == v || (N.getD v []).any (fun x => x == w) || X.any (fun e => e.1 == v && e.2 == w))
  | .split v w y no, K, X => chk n N a b y ((v, w) :: K) X && chk n N a b no K ((v, w) :: X)

theorem sound (n : ℕ) (N : List (List ℕ)) (a b : ℕ) (c : Cert) (h : chk n N a b c [] [] = true) :
    ∀ M : List (List ℕ), M.length = n →
      (∀ v : ℕ, v < n → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < n ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = a ∧ q 0 = b ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  intro M _ hM
  let P := ∃ p q : ℕ → ℕ, p 0 = a ∧ q 0 = b ∧
    (∀ i : ℕ, p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) []) ∧
    (∀ i j : ℕ, p i ≠ q j)
  suffices aux : ∀ (d : Cert) (K X : List (ℕ × ℕ)),
      (∀ e ∈ K, e.2 ∈ M.getD e.1 []) →
      (∀ e ∈ X, e.2 ∉ M.getD e.1 []) →
      chk n N a b d K X = true → P by
    exact aux c [] [] (by simp) (by simp) h
  intro d
  induction d with
  | leaf A B nxt =>
    intro K X hK _ hc
    simp only [chk, Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
      beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at hc
    obtain ⟨⟨⟨⟨ha, hb⟩, hA⟩, hB⟩, hd⟩ := hc
    let f := fun v : ℕ => nxt.getD v 0
    have step (S : List ℕ) (hs : closedOK n N K nxt S = true)
        (u : ℕ) (hu : u ∈ S) : f u ∈ S ∧ f u ∈ M.getD u [] := by
      simp only [closedOK, List.all_eq_true, Bool.and_eq_true, hasArc,
        decide_eq_true_eq, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hs
      obtain ⟨⟨_, hx, rfl⟩, hlt, harc⟩ := hs u hu
      refine ⟨hx, ?_⟩
      rcases harc with ⟨_, hm, rfl⟩ | ⟨⟨v, w⟩, he, hv, hw⟩
      · exact (hM u hlt).1 _ hm
      · change v = u at hv
        change w = f u at hw
        subst v
        subst w
        exact hK _ he
    have stays (S : List ℕ) (hs : closedOK n N K nxt S = true)
        (z : ℕ) (hz : z ∈ S) (i : ℕ) : f^[i] z ∈ S := by
      induction i with
      | zero => exact hz
      | succ i ih =>
        rw [Function.iterate_succ_apply']
        exact (step S hs _ ih).1
    have pa := stays A hA a (by simpa using ha)
    have qb := stays B hB b (by simpa using hb)
    refine ⟨fun i => f^[i] a, fun i => f^[i] b, rfl, rfl, ?_, ?_⟩
    · intro i
      simp only [Function.iterate_succ_apply']
      exact ⟨(step A hA _ (pa i)).2, (step B hB _ (qb i)).2⟩
    · intro i j he
      exact hd _ (pa i) _ (qb j) he.symm
  | dead v =>
    intro K X _ hX hc
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨hv, hlen⟩, cover⟩ := hc
    obtain ⟨_, hvalid, hcard⟩ := hM v hv
    have sub : (M.getD v []).toFinset ⊆ (N.getD v []).toFinset := by
      intro w hw
      have hm := List.mem_toFinset.mp hw
      obtain ⟨hlt, hne⟩ := hvalid w hm
      rcases cover w hlt with (he | ⟨_, hn, rfl⟩) | ⟨⟨x, y⟩, hx, hxv, hyw⟩
      · exact (hne he).elim
      · exact List.mem_toFinset.mpr hn
      · change x = v at hxv
        change y = w at hyw
        subst x
        subst y
        exact (hX _ hx hm).elim
    have hle := Finset.card_le_card sub
    have hbound := (N.getD v []).toFinset_card_le
    omega
  | split v w y no iy ino =>
    intro K X hK hX hc
    simp only [chk, Bool.and_eq_true] at hc
    obtain ⟨hy, hn⟩ := hc
    by_cases hm : w ∈ M.getD v []
    · apply iy ((v, w) :: K) X _ hX hy
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact hm
      · exact hK e he
    · apply ino K ((v, w) :: X) hK _ hn
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact hm
      · exact hX e he

def NN : List (List ℕ) := [[2, 5], [3, 9], [1, 7], [4, 10], [0, 2], [2, 6], [1, 2], [1, 8], [1, 3], [3, 4], [4, 11], [0, 4]]

def c0 : Cert :=
  .leaf [0,2,7,8] [1,3,10,11,5,6] [2,3,7,10,0,6,1,8,0,0,11,5]

def c1 : Cert :=
  .leaf [0,2,7,8] [1,3,10,11,5,6] [2,3,7,10,0,6,1,8,2,0,11,5]

def c2 : Cert :=
  .leaf [0,2,7,8,4] [1,3,10,11,5,6] [2,3,7,10,0,6,1,8,4,0,11,5]

def c3 : Cert :=
  .leaf [0,2,7,8,3,10,11] [1,9,4] [2,9,7,10,1,0,0,8,3,4,11]

def c4 : Cert :=
  .leaf [0,2,7,8,5] [1,3,4] [2,3,7,4,3,2,0,8,5]

def c5 : Cert :=
  .leaf [0,2,7,8,3,10,11] [1,9,4,5,6] [2,9,7,10,5,6,1,8,3,4,11]

def c6 : Cert :=
  .leaf [0,2,7,8,3,10,11] [1,9,4,6] [2,9,7,10,6,0,1,8,3,4,11]

def c7 : Cert :=
  .leaf [0,2] [1,3,4,7] [2,3,0,4,7,0,0,1]

def c8 : Cert :=
  .leaf [0,2,3,10,11] [1,9,4,7] [2,9,3,10,7,0,0,1,0,4,11]

def c9 : Cert :=
  .leaf [0,2,4] [1,3,10,11,5,6] [2,3,4,10,0,6,1,0,0,0,11,5]

def c10 : Cert :=
  .leaf [0,2,5] [1,3,4,7] [2,3,5,4,7,2,0,1]

def c11 : Cert :=
  .leaf [0,2,6] [1,3,4,7] [2,3,6,4,7,0,2,1]

def c12 : Cert :=
  .leaf [0,2,8,3,10,11] [1,9,4,7] [2,9,8,10,7,0,0,1,3,4,11]

def c13 : Cert :=
  .leaf [0,2,9] [1,3,4,7] [2,3,9,4,7,0,0,1]

def c14 : Cert :=
  .leaf [0,2,10,11] [1,3,4,7] [2,3,10,4,7,0,0,1,0,0,11]

def c15 : Cert :=
  .leaf [0,2,11] [1,3,4,7] [2,3,11,4,7,0,0,1]

def c16 : Cert :=
  .split 2 0 c7 (.split 2 3 c8 (.split 2 4 c9 (.split 2 5 c10 (.split 2 6 c11 (.split 2 8 c12 (.split 2 9 c13 (.split 2 10 c14 (.split 2 11 c15 (.dead 2)))))))))

def c17 : Cert :=
  .leaf [0,2,7] [1,3,4,8] [2,3,7,4,8,0,0,0,1]

def c18 : Cert :=
  .leaf [0,2,7] [1,3,4,8] [2,3,7,4,8,0,0,2,1]

def c19 : Cert :=
  .leaf [0,2,7,3,10,11] [1,9,4,8] [2,9,7,10,8,0,0,3,1,4,11]

def c20 : Cert :=
  .leaf [0,2,7,4] [1,3,10,11,5,6] [2,3,7,10,0,6,1,4,0,0,11,5]

def c21 : Cert :=
  .leaf [0,2,7,5] [1,3,4,8] [2,3,7,4,8,2,0,5,1]

def c22 : Cert :=
  .leaf [0,2,7,6] [1,3,4,8] [2,3,7,4,8,0,2,6,1]

def c23 : Cert :=
  .leaf [0,2,7,9] [1,3,4,8] [2,3,7,4,8,0,0,9,1]

def c24 : Cert :=
  .leaf [0,2,7,10,11] [1,3,4,8] [2,3,7,4,8,0,0,10,1,0,11]

def c25 : Cert :=
  .leaf [0,2,7,11] [1,3,4,8] [2,3,7,4,8,0,0,11,1]

def c26 : Cert :=
  .split 7 0 c17 (.split 7 2 c18 (.split 7 3 c19 (.split 7 4 c20 (.split 7 5 c21 (.split 7 6 c22 (.split 7 9 c23 (.split 7 10 c24 (.split 7 11 c25 (.dead 7)))))))))

def c27 : Cert :=
  .leaf [0,2,7,8,3,10,11] [1,9,4] [2,9,7,10,9,0,0,8,3,4,11]

def c28 : Cert :=
  .leaf [0,2,7,8,5] [1,3,4,10] [2,3,7,4,10,2,0,8,5,0,4]

def c29 : Cert :=
  .leaf [0,2,7,8,5] [1,3,4,11] [2,3,7,4,11,2,0,8,5,0,0,4]

def c30 : Cert :=
  .leaf [0,2,7,8,6] [1,3,4] [2,3,7,4,3,0,2,8,6]

def c31 : Cert :=
  .leaf [0,2,7,8,6] [1,3,4,10] [2,3,7,4,10,0,2,8,6,0,4]

def c32 : Cert :=
  .leaf [0,2,7,8,6] [1,3,4,11] [2,3,7,4,11,0,2,8,6,0,0,4]

def c33 : Cert :=
  .leaf [0,2,7,8] [1,3,10,11,5,6] [2,3,7,10,0,6,1,8,7,0,11,5]

def c34 : Cert :=
  .leaf [0,2,7,8,9,4] [1,3,10,11,5,6] [2,3,7,10,0,6,1,8,9,4,11,5]

def c35 : Cert :=
  .leaf [0,2,7,8,10,11] [1,3,4] [2,3,7,4,3,0,0,8,10,0,11]

def c36 : Cert :=
  .leaf [0,2,7,8,3] [1,9,4,10] [2,9,7,0,10,0,0,8,3,4,4]

def c37 : Cert :=
  .leaf [0,2,7,8,3] [1,9,4,11] [2,9,7,0,11,0,0,8,3,4,0,4]

def c38 : Cert :=
  .leaf [0,2,7,8,10,4] [1,3] [2,3,7,1,0,0,0,8,10,0,4]

def c39 : Cert :=
  .leaf [0,5,6,4] [1,3,2] [5,3,1,2,0,6,4]

def c40 : Cert :=
  .leaf [0,2,7,8,10,4] [1,3,5,6] [2,3,7,5,0,6,1,8,10,0,4]

def c41 : Cert :=
  .leaf [0,2,7,8,10,4] [1,3,6] [2,3,7,6,0,0,1,8,10,0,4]

def c42 : Cert :=
  .leaf [0,5,6,4] [1,3,7] [5,3,0,7,0,6,4,1]

def c43 : Cert :=
  .leaf [0,5,6,4] [1,3,8] [5,3,0,8,0,6,4,0,1]

def c44 : Cert :=
  .leaf [0,2,7,8,10,4] [1,3,9] [2,3,7,9,0,0,0,8,10,3,4]

def c45 : Cert :=
  .leaf [0,2,7,8,10,4] [1,3,11,5,6] [2,3,7,11,0,6,1,8,10,0,4,5]

def c46 : Cert :=
  .leaf [0,2,7,8,11] [1,3,4] [2,3,7,4,3,0,0,8,11]

def c47 : Cert :=
  .leaf [0,2,7,8,11] [1,3,4,10] [2,3,7,4,10,0,0,8,11,0,4]

def c48 : Cert :=
  .split 10 0 (.leaf [0,2,7,8,3,10] [1,9,4,11] [2,9,7,10,11,0,0,8,3,4,0,4]) (.split 10 1 (.leaf [0,2,7,8,11] [1,3,10] [2,3,7,10,0,0,0,8,11,0,1]) (.split 10 2 (.leaf [0,2,7,8,3,10] [1,9,4,11] [2,9,7,10,11,0,0,8,3,4,2,4]) (.split 10 3 (.leaf [0,2,7,8,3,10] [1,9,4,11] [2,9,7,10,11,0,0,8,3,4,3,4]) (.split 10 5 (.leaf [0,2,7,8,3,10,5] [1,9,4,11] [2,9,7,10,11,2,0,8,3,4,5,4]) (.split 10 6 (.leaf [0,2,7,8,3,10,6] [1,9,4,11] [2,9,7,10,11,0,2,8,3,4,6,4]) (.split 10 7 (.leaf [0,2,7,8,3,10] [1,9,4,11] [2,9,7,10,11,0,0,8,3,4,7,4]) (.split 10 8 (.leaf [0,2,7,8,3,10] [1,9,4,11] [2,9,7,10,11,0,0,8,3,4,8,4]) (.split 10 9 (.leaf [0,2,7,8,11] [1,3,10,9] [2,3,7,10,0,0,0,8,11,3,9]) (.dead 10)))))))))

def c49 : Cert :=
  .leaf [0,2,7,8,3,4] [1,9] [2,9,7,4,0,0,0,8,3,1]

def c50 : Cert :=
  .leaf [0,5,6,4] [1,9,2] [5,9,1,0,0,6,4,0,0,2]

def c51 : Cert :=
  .leaf [0,2,7,8,3,4] [1,9,5,6] [2,9,7,4,0,6,1,8,3,5]

def c52 : Cert :=
  .leaf [0,2,7,8,3,4] [1,9,6] [2,9,7,4,0,0,1,8,3,6]

def c53 : Cert :=
  .leaf [0,5,6,4] [1,9,7] [5,9,0,0,0,6,4,1,0,7]

def c54 : Cert :=
  .leaf [0,5,6,4] [1,9,8] [5,9,0,0,0,6,4,0,1,8]

def c55 : Cert :=
  .leaf [0,2,7,8] [1,3,10,11,6] [2,3,7,10,0,0,1,8,0,0,11,6]

def c56 : Cert :=
  .leaf [0,2,7,8] [1,3,10,11,6] [2,3,7,10,0,0,1,8,2,0,11,6]

def c57 : Cert :=
  .leaf [0,2,7,8,4] [1,3,10,11,6] [2,3,7,10,0,0,1,8,4,0,11,6]

def c58 : Cert :=
  .leaf [0,2,7,8,5] [1,3,10,11,6] [2,3,7,10,0,2,1,8,5,0,11,6]

def c59 : Cert :=
  .leaf [0,2,4] [1,3,10,11,6] [2,3,4,10,0,0,1,0,0,0,11,6]

def c60 : Cert :=
  .split 2 0 c7 (.split 2 3 c8 (.split 2 4 c59 (.split 2 5 c10 (.split 2 6 c11 (.split 2 8 c12 (.split 2 9 c13 (.split 2 10 c14 (.split 2 11 c15 (.dead 2)))))))))

def c61 : Cert :=
  .leaf [0,2,7,4] [1,3,10,11,6] [2,3,7,10,0,0,1,4,0,0,11,6]

def c62 : Cert :=
  .split 7 0 c17 (.split 7 2 c18 (.split 7 3 c19 (.split 7 4 c61 (.split 7 5 c21 (.split 7 6 c22 (.split 7 9 c23 (.split 7 10 c24 (.split 7 11 c25 (.dead 7)))))))))

def c63 : Cert :=
  .leaf [0,2,7,8] [1,3,10,11,6] [2,3,7,10,0,0,1,8,7,0,11,6]

def c64 : Cert :=
  .leaf [0,2,7,8,9,4] [1,3,10,11,6] [2,3,7,10,0,0,1,8,9,4,11,6]

def c65 : Cert :=
  .leaf [0,2,7,8,10,4] [1,3,11,6] [2,3,7,11,0,0,1,8,10,0,4,6]

def c66 : Cert :=
  .leaf [0,5,6,9] [1,3,4,2] [5,3,1,4,2,6,9]

def c67 : Cert :=
  .leaf [0,5,6,9,4] [1,3,10,11] [5,3,0,10,0,6,9,0,0,4,11,1]

def c68 : Cert :=
  .leaf [0,5,6,9,4] [1,3,10,11,2] [5,3,1,10,0,6,9,0,0,4,11,2]

def c69 : Cert :=
  .leaf [0,5,6,9,4] [1,3,10,11] [5,3,0,10,0,6,9,0,0,4,11,3]

def c70 : Cert :=
  .leaf [0,2,9] [1,3,4,7] [2,3,9,4,7,0,0,1,0,2]

def c71 : Cert :=
  .split 2 0 c7 (.split 2 3 c8 (.split 2 4 c9 (.split 2 5 c10 (.split 2 6 c11 (.split 2 8 c12 (.split 2 9 c70 (.split 2 10 c14 (.split 2 11 c15 (.dead 2)))))))))

def c72 : Cert :=
  .leaf [0,2,7,9] [1,3,4,8] [2,3,7,4,8,0,0,9,1,2]

def c73 : Cert :=
  .split 7 0 c17 (.split 7 2 c18 (.split 7 3 c19 (.split 7 4 c20 (.split 7 5 c21 (.split 7 6 c22 (.split 7 9 c72 (.split 7 10 c24 (.split 7 11 c25 (.dead 7)))))))))

def c74 : Cert :=
  .split 4 1 c3 (.split 4 3 c4 (.split 4 5 c5 (.split 4 6 c6 (.split 4 7 c71 (.split 4 8 c73 (.split 4 9 c27 (.split 4 10 c28 (.split 4 11 c29 (.dead 4)))))))))

def c75 : Cert :=
  .leaf [0,5,6,9,4] [1,3,2] [5,3,1,2,0,6,9,0,0,4]

def c76 : Cert :=
  .leaf [0,5,6,9,4] [1,3,7] [5,3,0,7,0,6,9,1,0,4]

def c77 : Cert :=
  .leaf [0,5,6,9,4] [1,3,8] [5,3,0,8,0,6,9,0,1,4]

def c78 : Cert :=
  .split 3 0 (.split 4 1 c3 (.split 4 3 c35 (.split 4 5 c5 (.split 4 6 c6 (.split 4 7 c71 (.split 4 8 c73 (.split 4 9 c27 (.split 4 10 c36 (.split 4 11 c37 (.dead 4)))))))))) (.split 3 1 c38 (.split 3 2 c75 (.split 3 5 c40 (.split 3 6 c41 (.split 3 7 c76 (.split 3 8 c77 (.split 3 9 c44 (.split 3 11 c45 (.dead 3)))))))))

def c79 : Cert :=
  .split 4 1 c3 (.split 4 3 c46 (.split 4 5 c5 (.split 4 6 c6 (.split 4 7 c71 (.split 4 8 c73 (.split 4 9 c27 (.split 4 10 c47 (.split 4 11 c48 (.dead 4)))))))))

def c80 : Cert :=
  .split 2 0 c7 (.split 2 3 c8 (.split 2 4 c59 (.split 2 5 c10 (.split 2 6 c11 (.split 2 8 c12 (.split 2 9 c70 (.split 2 10 c14 (.split 2 11 c15 (.dead 2)))))))))

def c81 : Cert :=
  .split 7 0 c17 (.split 7 2 c18 (.split 7 3 c19 (.split 7 4 c61 (.split 7 5 c21 (.split 7 6 c22 (.split 7 9 c72 (.split 7 10 c24 (.split 7 11 c25 (.dead 7)))))))))

def c82 : Cert :=
  .split 8 0 c55 (.split 8 2 c56 (.split 8 4 c57 (.split 8 5 c58 (.split 8 6 (.split 4 1 c3 (.split 4 3 c30 (.split 4 5 c5 (.split 4 6 c6 (.split 4 7 c80 (.split 4 8 c81 (.split 4 9 c27 (.split 4 10 c31 (.split 4 11 c32 (.dead 4)))))))))) (.split 8 7 c63 (.split 8 9 c64 (.split 8 10 (.split 3 0 (.split 4 1 c3 (.split 4 3 c35 (.split 4 5 c5 (.split 4 6 c6 (.split 4 7 c80 (.split 4 8 c81 (.split 4 9 c27 (.split 4 10 c36 (.split 4 11 c37 (.dead 4)))))))))) (.split 3 1 c38 (.split 3 2 c75 (.split 3 5 c40 (.split 3 6 c41 (.split 3 7 c76 (.split 3 8 c77 (.split 3 9 c44 (.split 3 11 c65 (.dead 3)))))))))) (.split 8 11 (.split 4 1 c3 (.split 4 3 c46 (.split 4 5 c5 (.split 4 6 c6 (.split 4 7 c80 (.split 4 8 c81 (.split 4 9 c27 (.split 4 10 c47 (.split 4 11 c48 (.dead 4)))))))))) (.dead 8)))))))))

def c83 : Cert :=
  .leaf [0,5,6,9,4] [1,3,10,11,7] [5,3,0,10,0,6,9,1,0,4,11,7]

def c84 : Cert :=
  .leaf [0,5,6,9,4] [1,3,10,11,8] [5,3,0,10,0,6,9,0,1,4,11,8]

def c85 : Cert :=
  .leaf [0,2,7,8] [1,3,10,11,9] [2,3,7,10,0,0,0,8,0,3,11,9]

def c86 : Cert :=
  .leaf [0,2,7,8] [1,3,10,11,9] [2,3,7,10,0,0,0,8,2,3,11,9]

def c87 : Cert :=
  .leaf [0,2,7,8,4] [1,3,10,11,9] [2,3,7,10,0,0,0,8,4,3,11,9]

def c88 : Cert :=
  .leaf [0,2,7,8,5] [1,3,10,11,9] [2,3,7,10,0,2,0,8,5,3,11,9]

def c89 : Cert :=
  .leaf [0,2,7,8,6] [1,3,10,11,9] [2,3,7,10,0,0,2,8,6,3,11,9]

def c90 : Cert :=
  .leaf [0,2,7,8] [1,3,10,11,9] [2,3,7,10,0,0,0,8,7,3,11,9]

def c91 : Cert :=
  .split 2 0 c7 (.split 2 3 c8 (.split 2 4 (.leaf [0,2,4] [1,3,10,11,9] [2,3,4,10,0,0,0,0,0,3,11,9]) (.split 2 5 c10 (.split 2 6 c11 (.split 2 8 c12 (.split 2 9 c70 (.split 2 10 c14 (.split 2 11 c15 (.dead 2)))))))))

def c92 : Cert :=
  .split 7 0 c17 (.split 7 2 c18 (.split 7 3 c19 (.split 7 4 (.leaf [0,2,7,4] [1,3,10,11,9] [2,3,7,10,0,0,0,4,0,3,11,9]) (.split 7 5 c21 (.split 7 6 c22 (.split 7 9 c72 (.split 7 10 c24 (.split 7 11 c25 (.dead 7)))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c93 : Cert :=
  .split 8 0 c85 (.split 8 2 c86 (.split 8 4 c87 (.split 8 5 c88 (.split 8 6 c89 (.split 8 7 c90 (.split 8 9 (.split 4 1 c3 (.split 4 3 (.leaf [0,2,7,8,9] [1,3,4] [2,3,7,4,3,0,0,8,9,2]) (.split 4 5 c5 (.split 4 6 c6 (.split 4 7 c91 (.split 4 8 c92 (.split 4 9 c27 (.split 4 10 (.leaf [0,2,7,8,9] [1,3,4,10] [2,3,7,4,10,0,0,8,9,2,4]) (.split 4 11 (.leaf [0,2,7,8,9] [1,3,4,11] [2,3,7,4,11,0,0,8,9,2,0,4]) (.dead 4)))))))))) (.split 8 10 (.split 3 0 (.split 4 1 c3 (.split 4 3 c35 (.split 4 5 c5 (.split 4 6 c6 (.split 4 7 c91 (.split 4 8 c92 (.split 4 9 c27 (.split 4 10 c36 (.split 4 11 c37 (.dead 4)))))))))) (.split 3 1 c38 (.split 3 2 c75 (.split 3 5 c40 (.split 3 6 c41 (.split 3 7 c76 (.split 3 8 c77 (.split 3 9 c44 (.split 3 11 (.leaf [0,2,7,8,10,4] [1,3,11,9] [2,3,7,11,0,0,0,8,10,3,4,9]) (.dead 3)))))))))) (.split 8 11 (.split 4 1 c3 (.split 4 3 c46 (.split 4 5 c5 (.split 4 6 c6 (.split 4 7 c91 (.split 4 8 c92 (.split 4 9 c27 (.split 4 10 c47 (.split 4 11 c48 (.dead 4)))))))))) (.dead 8)))))))))

def c94 : Cert :=
  .leaf [0,5,6,9,4] [1,3,10,11] [5,3,0,10,0,6,9,0,0,4,11,10]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c95 : Cert :=
  .split 2 0 (.leaf [0,2] [1,9,7] [2,9,0,0,0,0,0,1,0,7]) (.split 2 3 (.leaf [0,2,3,4] [1,9,7] [2,9,3,4,0,0,0,1,0,7]) (.split 2 4 (.leaf [0,2,4] [1,9,7] [2,9,4,0,0,0,0,1,0,7]) (.split 2 5 (.leaf [0,2,5] [1,9,7] [2,9,5,0,0,2,0,1,0,7]) (.split 2 6 (.leaf [0,2,6] [1,9,7] [2,9,6,0,0,0,2,1,0,7]) (.split 2 8 (.leaf [0,2,8,3,4] [1,9,7] [2,9,8,4,0,0,0,1,3,7]) (.split 2 9 (.split 11 1 c67 (.split 11 2 c68 (.split 11 3 c69 (.split 11 5 (.leaf [0,2,9,4] [1,3,10,11,5,6] [2,3,9,10,0,6,1,0,0,4,11,5]) (.split 11 6 (.leaf [0,2,9,4] [1,3,10,11,6] [2,3,9,10,0,0,1,0,0,4,11,6]) (.split 11 7 c83 (.split 11 8 c84 (.split 11 9 (.split 8 0 c85 (.split 8 2 c86 (.split 8 4 c87 (.split 8 5 c88 (.split 8 6 c89 (.split 8 7 c90 (.split 8 9 (.leaf [0,5,6,9,7,8] [1,3,4,2] [5,3,1,4,2,6,9,8,9,7]) (.split 8 10 (.leaf [0,5,6,9,7,8,10,11] [1,3,4,2] [5,3,1,4,2,6,9,8,10,7,11]) (.split 8 11 (.leaf [0,5,6,9,7,8,11] [1,3,4,2] [5,3,1,4,2,6,9,8,11,7]) (.dead 8)))))))))) (.split 11 10 c94 (.dead 11)))))))))) (.split 2 10 (.leaf [0,2,10,4] [1,9,7] [2,9,10,0,0,0,0,1,0,7,4]) (.split 2 11 (.leaf [0,2,11] [1,9,7] [2,9,11,0,0,0,0,1,0,7]) (.dead 2)))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c96 : Cert :=
  .split 7 0 (.leaf [0,2,7] [1,9,8] [2,9,7,0,0,0,0,0,1,8]) (.split 7 2 (.leaf [0,2,7] [1,9,8] [2,9,7,0,0,0,0,2,1,8]) (.split 7 3 (.leaf [0,2,7,3,4] [1,9,8] [2,9,7,4,0,0,0,3,1,8]) (.split 7 4 (.leaf [0,2,7,4] [1,9,8] [2,9,7,0,0,0,0,4,1,8]) (.split 7 5 (.leaf [0,2,7,5] [1,9,8] [2,9,7,0,0,2,0,5,1,8]) (.split 7 6 (.leaf [0,2,7,6] [1,9,8] [2,9,7,0,0,0,2,6,1,8]) (.split 7 9 (.split 11 1 c67 (.split 11 2 c68 (.split 11 3 c69 (.split 11 5 (.leaf [0,2,7,9,4] [1,3,10,11,5,6] [2,3,7,10,0,6,1,9,0,4,11,5]) (.split 11 6 (.leaf [0,2,7,9,4] [1,3,10,11,6] [2,3,7,10,0,0,1,9,0,4,11,6]) (.split 11 7 c83 (.split 11 8 c84 (.split 11 9 (.split 8 0 c85 (.split 8 2 c86 (.split 8 4 c87 (.split 8 5 c88 (.split 8 6 c89 (.split 8 7 c90 (.split 8 9 (.leaf [0,5,6,9,8] [1,3,4,2] [5,3,1,4,2,6,9,0,9,8]) (.split 8 10 (.leaf [0,5,6,9,8,10,11] [1,3,4,2] [5,3,1,4,2,6,9,0,10,8,11]) (.split 8 11 (.leaf [0,5,6,9,8,11] [1,3,4,2] [5,3,1,4,2,6,9,0,11,8]) (.dead 8)))))))))) (.split 11 10 c94 (.dead 11)))))))))) (.split 7 10 (.leaf [0,2,7,10,4] [1,9,8] [2,9,7,0,0,0,0,10,1,8,4]) (.split 7 11 (.leaf [0,2,7,11] [1,9,8] [2,9,7,0,0,0,0,11,1,8]) (.dead 7)))))))))

def c97 : Cert :=
  .leaf [0,5,6,9,10,11] [1,3,4,2] [5,3,1,4,2,6,9,0,0,10,11]

def c98 : Cert :=
  .leaf [0,5,6,9,11] [1,3,4,2] [5,3,1,4,2,6,9,0,0,11]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c99 : Cert :=
  .split 6 4 (.split 11 1 (.leaf [0,5,6,4] [1,3,10,11] [5,3,0,10,0,6,4,0,0,0,11,1]) (.split 11 2 (.leaf [0,5,6,4] [1,3,10,11,2] [5,3,1,10,0,6,4,0,0,0,11,2]) (.split 11 3 (.leaf [0,5,6,4] [1,3,10,11] [5,3,0,10,0,6,4,0,0,0,11,3]) (.split 11 5 (.split 9 0 (.split 8 0 c0 (.split 8 2 c1 (.split 8 4 c2 (.split 8 5 (.split 4 1 c3 (.split 4 3 c4 (.split 4 5 c5 (.split 4 6 c6 (.split 4 7 c16 (.split 4 8 c26 (.split 4 9 c27 (.split 4 10 c28 (.split 4 11 c29 (.dead 4)))))))))) (.split 8 6 (.split 4 1 c3 (.split 4 3 c30 (.split 4 5 c5 (.split 4 6 c6 (.split 4 7 c16 (.split 4 8 c26 (.split 4 9 c27 (.split 4 10 c31 (.split 4 11 c32 (.dead 4)))))))))) (.split 8 7 c33 (.split 8 9 c34 (.split 8 10 (.split 3 0 (.split 4 1 c3 (.split 4 3 c35 (.split 4 5 c5 (.split 4 6 c6 (.split 4 7 c16 (.split 4 8 c26 (.split 4 9 c27 (.split 4 10 c36 (.split 4 11 c37 (.dead 4)))))))))) (.split 3 1 c38 (.split 3 2 c39 (.split 3 5 c40 (.split 3 6 c41 (.split 3 7 c42 (.split 3 8 c43 (.split 3 9 c44 (.split 3 11 c45 (.dead 3)))))))))) (.split 8 11 (.split 4 1 c3 (.split 4 3 c46 (.split 4 5 c5 (.split 4 6 c6 (.split 4 7 c16 (.split 4 8 c26 (.split 4 9 c27 (.split 4 10 c47 (.split 4 11 c48 (.dead 4)))))))))) (.dead 8)))))))))) (.split 9 1 c49 (.split 9 2 c50 (.split 9 5 c51 (.split 9 6 c52 (.split 9 7 c53 (.split 9 8 c54 (.split 9 10 (.leaf [0,2,7,8,3,4] [1,9,10,11,5,6] [2,9,7,4,0,6,1,8,3,10,11,5]) (.split 9 11 (.leaf [0,2,7,8,3,4] [1,9,11,5,6] [2,9,7,4,0,6,1,8,3,11,0,5]) (.dead 9)))))))))) (.split 11 6 (.split 9 0 (.split 8 0 c55 (.split 8 2 c56 (.split 8 4 c57 (.split 8 5 c58 (.split 8 6 (.split 4 1 c3 (.split 4 3 c30 (.split 4 5 c5 (.split 4 6 c6 (.split 4 7 c60 (.split 4 8 c62 (.split 4 9 c27 (.split 4 10 c31 (.split 4 11 c32 (.dead 4)))))))))) (.split 8 7 c63 (.split 8 9 c64 (.split 8 10 (.split 3 0 (.split 4 1 c3 (.split 4 3 c35 (.split 4 5 c5 (.split 4 6 c6 (.split 4 7 c60 (.split 4 8 c62 (.split 4 9 c27 (.split 4 10 c36 (.split 4 11 c37 (.dead 4)))))))))) (.split 3 1 c38 (.split 3 2 c39 (.split 3 5 c40 (.split 3 6 c41 (.split 3 7 c42 (.split 3 8 c43 (.split 3 9 c44 (.split 3 11 c65 (.dead 3)))))))))) (.split 8 11 (.split 4 1 c3 (.split 4 3 c46 (.split 4 5 c5 (.split 4 6 c6 (.split 4 7 c60 (.split 4 8 c62 (.split 4 9 c27 (.split 4 10 c47 (.split 4 11 c48 (.dead 4)))))))))) (.dead 8)))))))))) (.split 9 1 c49 (.split 9 2 c50 (.split 9 5 c51 (.split 9 6 c52 (.split 9 7 c53 (.split 9 8 c54 (.split 9 10 (.leaf [0,2,7,8,3,4] [1,9,10,11,6] [2,9,7,4,0,0,1,8,3,10,11,6]) (.split 9 11 (.leaf [0,2,7,8,3,4] [1,9,11,6] [2,9,7,4,0,0,1,8,3,11,0,6]) (.dead 9)))))))))) (.split 11 7 (.leaf [0,5,6,4] [1,3,10,11,7] [5,3,0,10,0,6,4,1,0,0,11,7]) (.split 11 8 (.leaf [0,5,6,4] [1,3,10,11,8] [5,3,0,10,0,6,4,0,1,0,11,8]) (.split 11 9 (.leaf [0,5,6,4] [1,3,10,11,9] [5,3,0,10,0,6,4,0,0,3,11,9]) (.split 11 10 (.leaf [0,5,6,4] [1,3,10,11] [5,3,0,10,0,6,4,0,0,0,11,10]) (.dead 11)))))))))) (.split 6 5 (.leaf [0,5,6] [1,3,4,2] [5,3,1,4,2,6,5]) (.split 6 7 (.leaf [0,5,6,7,8,3,10,11] [1,9,4,2] [5,9,1,10,2,6,7,8,3,4,11]) (.split 6 8 (.leaf [0,5,6,8,3,10,11] [1,9,4,2] [5,9,1,10,2,6,8,0,3,4,11]) (.split 6 9 (.split 5 0 (.leaf [0,5] [1,3,4,2] [5,3,1,4,2]) (.split 5 1 (.split 9 0 c66 (.split 9 1 c49 (.split 9 2 (.split 11 1 c67 (.split 11 2 c68 (.split 11 3 c69 (.split 11 5 (.split 8 0 c0 (.split 8 2 c1 (.split 8 4 c2 (.split 8 5 c74 (.split 8 6 (.leaf [0,2,7,8,6] [1,3,10,11,5] [2,3,7,10,0,1,2,8,6,0,11,5]) (.split 8 7 c33 (.split 8 9 c34 (.split 8 10 c78 (.split 8 11 c79 (.dead 8)))))))))) (.split 11 6 c82 (.split 11 7 c83 (.split 11 8 c84 (.split 11 9 c93 (.split 11 10 c94 (.dead 11)))))))))) (.split 9 5 c51 (.split 9 6 c52 (.split 9 7 c95 (.split 9 8 c96 (.split 9 10 c97 (.split 9 11 c98 (.dead 9)))))))))) (.split 5 3 (.leaf [0,5,3,10,11] [1,9,4,2] [5,9,1,10,2,3,0,0,0,4,11]) (.split 5 4 (.split 9 0 c66 (.split 9 1 c49 (.split 9 2 (.leaf [0,5,4] [1,9,2] [5,9,1,0,0,4,0,0,0,2]) (.split 9 5 c51 (.split 9 6 c52 (.split 9 7 c95 (.split 9 8 c96 (.split 9 10 c97 (.split 9 11 c98 (.dead 9)))))))))) (.split 5 7 (.leaf [0,5,7,8,3,10,11] [1,9,4,2] [5,9,1,10,2,7,0,8,3,4,11]) (.split 5 8 (.leaf [0,5,8,3,10,11] [1,9,4,2] [5,9,1,10,2,8,0,0,3,4,11]) (.split 5 9 (.split 9 0 c66 (.split 9 1 c49 (.split 9 2 (.split 11 1 c67 (.split 11 2 c68 (.split 11 3 c69 (.split 11 5 (.split 8 0 c0 (.split 8 2 c1 (.split 8 4 c2 (.split 8 5 c74 (.split 8 6 (.leaf [0,2,7,8,6] [1,3,10,11,5,9] [2,3,7,10,0,9,2,8,6,3,11,5]) (.split 8 7 c33 (.split 8 9 c34 (.split 8 10 c78 (.split 8 11 c79 (.dead 8)))))))))) (.split 11 6 c82 (.split 11 7 c83 (.split 11 8 c84 (.split 11 9 c93 (.split 11 10 c94 (.dead 11)))))))))) (.split 9 5 c51 (.split 9 6 c52 (.split 9 7 c95 (.split 9 8 c96 (.split 9 10 c97 (.split 9 11 c98 (.dead 9)))))))))) (.split 5 10 (.leaf [0,5,10,11] [1,3,4,2] [5,3,1,4,2,10,0,0,0,0,11]) (.split 5 11 (.leaf [0,5,11] [1,3,4,2] [5,3,1,4,2,11]) (.dead 5)))))))))) (.split 6 10 (.leaf [0,5,6,10,11] [1,3,4,2] [5,3,1,4,2,6,10,0,0,0,11]) (.split 6 11 (.leaf [0,5,6,11] [1,3,4,2] [5,3,1,4,2,6,11]) (.dead 6)))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c100 : Cert :=
  .split 11 1 (.leaf [0,5,6,4] [1,3,10,11] [5,3,0,10,0,6,4,0,0,0,11,1]) (.split 11 2 (.leaf [0,5,6,4] [1,3,10,11,2] [5,3,1,10,0,6,4,0,0,0,11,2]) (.split 11 3 (.leaf [0,5,6,4] [1,3,10,11] [5,3,0,10,0,6,4,0,0,0,11,3]) (.split 11 5 (.split 9 0 (.split 8 0 c0 (.split 8 2 c1 (.split 8 4 c2 (.split 8 5 (.split 4 1 c3 (.split 4 3 c4 (.split 4 5 c5 (.split 4 6 c6 (.split 4 7 c16 (.split 4 8 c26 (.split 4 9 c27 (.split 4 10 c28 (.split 4 11 c29 (.dead 4)))))))))) (.split 8 6 (.split 4 1 c3 (.split 4 3 c30 (.split 4 5 c5 (.split 4 6 c6 (.split 4 7 c16 (.split 4 8 c26 (.split 4 9 c27 (.split 4 10 c31 (.split 4 11 c32 (.dead 4)))))))))) (.split 8 7 c33 (.split 8 9 c34 (.split 8 10 (.split 3 0 (.split 4 1 c3 (.split 4 3 c35 (.split 4 5 c5 (.split 4 6 c6 (.split 4 7 c16 (.split 4 8 c26 (.split 4 9 c27 (.split 4 10 c36 (.split 4 11 c37 (.dead 4)))))))))) (.split 3 1 c38 (.split 3 2 c39 (.split 3 5 c40 (.split 3 6 c41 (.split 3 7 c42 (.split 3 8 c43 (.split 3 9 c44 (.split 3 11 c45 (.dead 3)))))))))) (.split 8 11 (.split 4 1 c3 (.split 4 3 c46 (.split 4 5 c5 (.split 4 6 c6 (.split 4 7 c16 (.split 4 8 c26 (.split 4 9 c27 (.split 4 10 c47 (.split 4 11 c48 (.dead 4)))))))))) (.dead 8)))))))))) (.split 9 1 c49 (.split 9 2 c50 (.split 9 5 c51 (.split 9 6 c52 (.split 9 7 c53 (.split 9 8 c54 (.split 9 10 (.leaf [0,2,7,8,3,4] [1,9,10,11,5,6] [2,9,7,4,0,6,1,8,3,10,11,5]) (.split 9 11 (.leaf [0,2,7,8,3,4] [1,9,11,5,6] [2,9,7,4,0,6,1,8,3,11,0,5]) (.dead 9)))))))))) (.split 11 6 (.split 9 0 (.split 8 0 c55 (.split 8 2 c56 (.split 8 4 c57 (.split 8 5 c58 (.split 8 6 (.split 4 1 c3 (.split 4 3 c30 (.split 4 5 c5 (.split 4 6 c6 (.split 4 7 c60 (.split 4 8 c62 (.split 4 9 c27 (.split 4 10 c31 (.split 4 11 c32 (.dead 4)))))))))) (.split 8 7 c63 (.split 8 9 c64 (.split 8 10 (.split 3 0 (.split 4 1 c3 (.split 4 3 c35 (.split 4 5 c5 (.split 4 6 c6 (.split 4 7 c60 (.split 4 8 c62 (.split 4 9 c27 (.split 4 10 c36 (.split 4 11 c37 (.dead 4)))))))))) (.split 3 1 c38 (.split 3 2 c39 (.split 3 5 c40 (.split 3 6 c41 (.split 3 7 c42 (.split 3 8 c43 (.split 3 9 c44 (.split 3 11 c65 (.dead 3)))))))))) (.split 8 11 (.split 4 1 c3 (.split 4 3 c46 (.split 4 5 c5 (.split 4 6 c6 (.split 4 7 c60 (.split 4 8 c62 (.split 4 9 c27 (.split 4 10 c47 (.split 4 11 c48 (.dead 4)))))))))) (.dead 8)))))))))) (.split 9 1 c49 (.split 9 2 c50 (.split 9 5 c51 (.split 9 6 c52 (.split 9 7 c53 (.split 9 8 c54 (.split 9 10 (.leaf [0,2,7,8,3,4] [1,9,10,11,6] [2,9,7,4,0,0,1,8,3,10,11,6]) (.split 9 11 (.leaf [0,2,7,8,3,4] [1,9,11,6] [2,9,7,4,0,0,1,8,3,11,0,6]) (.dead 9)))))))))) (.split 11 7 (.leaf [0,5,6,4] [1,3,10,11,7] [5,3,0,10,0,6,4,1,0,0,11,7]) (.split 11 8 (.leaf [0,5,6,4] [1,3,10,11,8] [5,3,0,10,0,6,4,0,1,0,11,8]) (.split 11 9 (.leaf [0,5,6,4] [1,3,10,11,9] [5,3,0,10,0,6,4,0,0,3,11,9]) (.split 11 10 (.leaf [0,5,6,4] [1,3,10,11] [5,3,0,10,0,6,4,0,0,0,11,10]) (.dead 11)))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c101 : Cert :=
  .split 6 5 (.leaf [0,5,6] [1,3,4,2] [5,3,1,4,2,6,5]) (.split 6 7 (.leaf [0,5,6,7,8,3,10,11] [1,9,4,2] [5,9,1,10,2,6,7,8,3,4,11]) (.split 6 8 (.leaf [0,5,6,8,3,10,11] [1,9,4,2] [5,9,1,10,2,6,8,0,3,4,11]) (.split 6 9 (.split 5 0 (.leaf [0,5] [1,3,4,2] [5,3,1,4,2]) (.split 5 1 (.split 9 0 c66 (.split 9 1 c49 (.split 9 2 (.split 11 1 c67 (.split 11 2 c68 (.split 11 3 c69 (.split 11 5 (.split 8 0 c0 (.split 8 2 c1 (.split 8 4 c2 (.split 8 5 c74 (.split 8 6 (.leaf [0,2,7,8,6] [1,3,10,11,5] [2,3,7,10,0,1,2,8,6,0,11,5]) (.split 8 7 c33 (.split 8 9 c34 (.split 8 10 c78 (.split 8 11 c79 (.dead 8)))))))))) (.split 11 6 c82 (.split 11 7 c83 (.split 11 8 c84 (.split 11 9 c93 (.split 11 10 c94 (.dead 11)))))))))) (.split 9 5 c51 (.split 9 6 c52 (.split 9 7 c95 (.split 9 8 c96 (.split 9 10 c97 (.split 9 11 c98 (.dead 9)))))))))) (.split 5 3 (.leaf [0,5,3,10,11] [1,9,4,2] [5,9,1,10,2,3,0,0,0,4,11]) (.split 5 4 (.split 9 0 c66 (.split 9 1 c49 (.split 9 2 (.leaf [0,5,4] [1,9,2] [5,9,1,0,0,4,0,0,0,2]) (.split 9 5 c51 (.split 9 6 c52 (.split 9 7 c95 (.split 9 8 c96 (.split 9 10 c97 (.split 9 11 c98 (.dead 9)))))))))) (.split 5 7 (.leaf [0,5,7,8,3,10,11] [1,9,4,2] [5,9,1,10,2,7,0,8,3,4,11]) (.split 5 8 (.leaf [0,5,8,3,10,11] [1,9,4,2] [5,9,1,10,2,8,0,0,3,4,11]) (.split 5 9 (.split 9 0 c66 (.split 9 1 c49 (.split 9 2 (.split 11 1 c67 (.split 11 2 c68 (.split 11 3 c69 (.split 11 5 (.split 8 0 c0 (.split 8 2 c1 (.split 8 4 c2 (.split 8 5 c74 (.split 8 6 (.leaf [0,2,7,8,6] [1,3,10,11,5,9] [2,3,7,10,0,9,2,8,6,3,11,5]) (.split 8 7 c33 (.split 8 9 c34 (.split 8 10 c78 (.split 8 11 c79 (.dead 8)))))))))) (.split 11 6 c82 (.split 11 7 c83 (.split 11 8 c84 (.split 11 9 c93 (.split 11 10 c94 (.dead 11)))))))))) (.split 9 5 c51 (.split 9 6 c52 (.split 9 7 c95 (.split 9 8 c96 (.split 9 10 c97 (.split 9 11 c98 (.dead 9)))))))))) (.split 5 10 (.leaf [0,5,10,11] [1,3,4,2] [5,3,1,4,2,10,0,0,0,0,11]) (.split 5 11 (.leaf [0,5,11] [1,3,4,2] [5,3,1,4,2,11]) (.dead 5)))))))))) (.split 6 10 (.leaf [0,5,6,10,11] [1,3,4,2] [5,3,1,4,2,6,10,0,0,0,11]) (.split 6 11 (.leaf [0,5,6,11] [1,3,4,2] [5,3,1,4,2,6,11]) (.dead 6))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c102 : Cert :=
  .split 6 7 (.leaf [0,5,6,7,8,3,10,11] [1,9,4,2] [5,9,1,10,2,6,7,8,3,4,11]) (.split 6 8 (.leaf [0,5,6,8,3,10,11] [1,9,4,2] [5,9,1,10,2,6,8,0,3,4,11]) (.split 6 9 (.split 5 0 (.leaf [0,5] [1,3,4,2] [5,3,1,4,2]) (.split 5 1 (.split 9 0 c66 (.split 9 1 c49 (.split 9 2 (.split 11 1 c67 (.split 11 2 c68 (.split 11 3 c69 (.split 11 5 (.split 8 0 c0 (.split 8 2 c1 (.split 8 4 c2 (.split 8 5 c74 (.split 8 6 (.leaf [0,2,7,8,6] [1,3,10,11,5] [2,3,7,10,0,1,2,8,6,0,11,5]) (.split 8 7 c33 (.split 8 9 c34 (.split 8 10 c78 (.split 8 11 c79 (.dead 8)))))))))) (.split 11 6 c82 (.split 11 7 c83 (.split 11 8 c84 (.split 11 9 c93 (.split 11 10 c94 (.dead 11)))))))))) (.split 9 5 c51 (.split 9 6 c52 (.split 9 7 c95 (.split 9 8 c96 (.split 9 10 c97 (.split 9 11 c98 (.dead 9)))))))))) (.split 5 3 (.leaf [0,5,3,10,11] [1,9,4,2] [5,9,1,10,2,3,0,0,0,4,11]) (.split 5 4 (.split 9 0 c66 (.split 9 1 c49 (.split 9 2 (.leaf [0,5,4] [1,9,2] [5,9,1,0,0,4,0,0,0,2]) (.split 9 5 c51 (.split 9 6 c52 (.split 9 7 c95 (.split 9 8 c96 (.split 9 10 c97 (.split 9 11 c98 (.dead 9)))))))))) (.split 5 7 (.leaf [0,5,7,8,3,10,11] [1,9,4,2] [5,9,1,10,2,7,0,8,3,4,11]) (.split 5 8 (.leaf [0,5,8,3,10,11] [1,9,4,2] [5,9,1,10,2,8,0,0,3,4,11]) (.split 5 9 (.split 9 0 c66 (.split 9 1 c49 (.split 9 2 (.split 11 1 c67 (.split 11 2 c68 (.split 11 3 c69 (.split 11 5 (.split 8 0 c0 (.split 8 2 c1 (.split 8 4 c2 (.split 8 5 c74 (.split 8 6 (.leaf [0,2,7,8,6] [1,3,10,11,5,9] [2,3,7,10,0,9,2,8,6,3,11,5]) (.split 8 7 c33 (.split 8 9 c34 (.split 8 10 c78 (.split 8 11 c79 (.dead 8)))))))))) (.split 11 6 c82 (.split 11 7 c83 (.split 11 8 c84 (.split 11 9 c93 (.split 11 10 c94 (.dead 11)))))))))) (.split 9 5 c51 (.split 9 6 c52 (.split 9 7 c95 (.split 9 8 c96 (.split 9 10 c97 (.split 9 11 c98 (.dead 9)))))))))) (.split 5 10 (.leaf [0,5,10,11] [1,3,4,2] [5,3,1,4,2,10,0,0,0,0,11]) (.split 5 11 (.leaf [0,5,11] [1,3,4,2] [5,3,1,4,2,11]) (.dead 5)))))))))) (.split 6 10 (.leaf [0,5,6,10,11] [1,3,4,2] [5,3,1,4,2,6,10,0,0,0,11]) (.split 6 11 (.leaf [0,5,6,11] [1,3,4,2] [5,3,1,4,2,6,11]) (.dead 6)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c103 : Cert :=
  .split 6 8 (.leaf [0,5,6,8,3,10,11] [1,9,4,2] [5,9,1,10,2,6,8,0,3,4,11]) (.split 6 9 (.split 5 0 (.leaf [0,5] [1,3,4,2] [5,3,1,4,2]) (.split 5 1 (.split 9 0 c66 (.split 9 1 c49 (.split 9 2 (.split 11 1 c67 (.split 11 2 c68 (.split 11 3 c69 (.split 11 5 (.split 8 0 c0 (.split 8 2 c1 (.split 8 4 c2 (.split 8 5 c74 (.split 8 6 (.leaf [0,2,7,8,6] [1,3,10,11,5] [2,3,7,10,0,1,2,8,6,0,11,5]) (.split 8 7 c33 (.split 8 9 c34 (.split 8 10 c78 (.split 8 11 c79 (.dead 8)))))))))) (.split 11 6 c82 (.split 11 7 c83 (.split 11 8 c84 (.split 11 9 c93 (.split 11 10 c94 (.dead 11)))))))))) (.split 9 5 c51 (.split 9 6 c52 (.split 9 7 c95 (.split 9 8 c96 (.split 9 10 c97 (.split 9 11 c98 (.dead 9)))))))))) (.split 5 3 (.leaf [0,5,3,10,11] [1,9,4,2] [5,9,1,10,2,3,0,0,0,4,11]) (.split 5 4 (.split 9 0 c66 (.split 9 1 c49 (.split 9 2 (.leaf [0,5,4] [1,9,2] [5,9,1,0,0,4,0,0,0,2]) (.split 9 5 c51 (.split 9 6 c52 (.split 9 7 c95 (.split 9 8 c96 (.split 9 10 c97 (.split 9 11 c98 (.dead 9)))))))))) (.split 5 7 (.leaf [0,5,7,8,3,10,11] [1,9,4,2] [5,9,1,10,2,7,0,8,3,4,11]) (.split 5 8 (.leaf [0,5,8,3,10,11] [1,9,4,2] [5,9,1,10,2,8,0,0,3,4,11]) (.split 5 9 (.split 9 0 c66 (.split 9 1 c49 (.split 9 2 (.split 11 1 c67 (.split 11 2 c68 (.split 11 3 c69 (.split 11 5 (.split 8 0 c0 (.split 8 2 c1 (.split 8 4 c2 (.split 8 5 c74 (.split 8 6 (.leaf [0,2,7,8,6] [1,3,10,11,5,9] [2,3,7,10,0,9,2,8,6,3,11,5]) (.split 8 7 c33 (.split 8 9 c34 (.split 8 10 c78 (.split 8 11 c79 (.dead 8)))))))))) (.split 11 6 c82 (.split 11 7 c83 (.split 11 8 c84 (.split 11 9 c93 (.split 11 10 c94 (.dead 11)))))))))) (.split 9 5 c51 (.split 9 6 c52 (.split 9 7 c95 (.split 9 8 c96 (.split 9 10 c97 (.split 9 11 c98 (.dead 9)))))))))) (.split 5 10 (.leaf [0,5,10,11] [1,3,4,2] [5,3,1,4,2,10,0,0,0,0,11]) (.split 5 11 (.leaf [0,5,11] [1,3,4,2] [5,3,1,4,2,11]) (.dead 5)))))))))) (.split 6 10 (.leaf [0,5,6,10,11] [1,3,4,2] [5,3,1,4,2,6,10,0,0,0,11]) (.split 6 11 (.leaf [0,5,6,11] [1,3,4,2] [5,3,1,4,2,6,11]) (.dead 6))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c104 : Cert :=
  .split 6 9 (.split 5 0 (.leaf [0,5] [1,3,4,2] [5,3,1,4,2]) (.split 5 1 (.split 9 0 c66 (.split 9 1 c49 (.split 9 2 (.split 11 1 c67 (.split 11 2 c68 (.split 11 3 c69 (.split 11 5 (.split 8 0 c0 (.split 8 2 c1 (.split 8 4 c2 (.split 8 5 c74 (.split 8 6 (.leaf [0,2,7,8,6] [1,3,10,11,5] [2,3,7,10,0,1,2,8,6,0,11,5]) (.split 8 7 c33 (.split 8 9 c34 (.split 8 10 c78 (.split 8 11 c79 (.dead 8)))))))))) (.split 11 6 c82 (.split 11 7 c83 (.split 11 8 c84 (.split 11 9 c93 (.split 11 10 c94 (.dead 11)))))))))) (.split 9 5 c51 (.split 9 6 c52 (.split 9 7 c95 (.split 9 8 c96 (.split 9 10 c97 (.split 9 11 c98 (.dead 9)))))))))) (.split 5 3 (.leaf [0,5,3,10,11] [1,9,4,2] [5,9,1,10,2,3,0,0,0,4,11]) (.split 5 4 (.split 9 0 c66 (.split 9 1 c49 (.split 9 2 (.leaf [0,5,4] [1,9,2] [5,9,1,0,0,4,0,0,0,2]) (.split 9 5 c51 (.split 9 6 c52 (.split 9 7 c95 (.split 9 8 c96 (.split 9 10 c97 (.split 9 11 c98 (.dead 9)))))))))) (.split 5 7 (.leaf [0,5,7,8,3,10,11] [1,9,4,2] [5,9,1,10,2,7,0,8,3,4,11]) (.split 5 8 (.leaf [0,5,8,3,10,11] [1,9,4,2] [5,9,1,10,2,8,0,0,3,4,11]) (.split 5 9 (.split 9 0 c66 (.split 9 1 c49 (.split 9 2 (.split 11 1 c67 (.split 11 2 c68 (.split 11 3 c69 (.split 11 5 (.split 8 0 c0 (.split 8 2 c1 (.split 8 4 c2 (.split 8 5 c74 (.split 8 6 (.leaf [0,2,7,8,6] [1,3,10,11,5,9] [2,3,7,10,0,9,2,8,6,3,11,5]) (.split 8 7 c33 (.split 8 9 c34 (.split 8 10 c78 (.split 8 11 c79 (.dead 8)))))))))) (.split 11 6 c82 (.split 11 7 c83 (.split 11 8 c84 (.split 11 9 c93 (.split 11 10 c94 (.dead 11)))))))))) (.split 9 5 c51 (.split 9 6 c52 (.split 9 7 c95 (.split 9 8 c96 (.split 9 10 c97 (.split 9 11 c98 (.dead 9)))))))))) (.split 5 10 (.leaf [0,5,10,11] [1,3,4,2] [5,3,1,4,2,10,0,0,0,0,11]) (.split 5 11 (.leaf [0,5,11] [1,3,4,2] [5,3,1,4,2,11]) (.dead 5)))))))))) (.split 6 10 (.leaf [0,5,6,10,11] [1,3,4,2] [5,3,1,4,2,6,10,0,0,0,11]) (.split 6 11 (.leaf [0,5,6,11] [1,3,4,2] [5,3,1,4,2,6,11]) (.dead 6)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c105 : Cert :=
  .split 5 0 (.leaf [0,5] [1,3,4,2] [5,3,1,4,2]) (.split 5 1 (.split 9 0 c66 (.split 9 1 c49 (.split 9 2 (.split 11 1 c67 (.split 11 2 c68 (.split 11 3 c69 (.split 11 5 (.split 8 0 c0 (.split 8 2 c1 (.split 8 4 c2 (.split 8 5 c74 (.split 8 6 (.leaf [0,2,7,8,6] [1,3,10,11,5] [2,3,7,10,0,1,2,8,6,0,11,5]) (.split 8 7 c33 (.split 8 9 c34 (.split 8 10 c78 (.split 8 11 c79 (.dead 8)))))))))) (.split 11 6 c82 (.split 11 7 c83 (.split 11 8 c84 (.split 11 9 c93 (.split 11 10 c94 (.dead 11)))))))))) (.split 9 5 c51 (.split 9 6 c52 (.split 9 7 c95 (.split 9 8 c96 (.split 9 10 c97 (.split 9 11 c98 (.dead 9)))))))))) (.split 5 3 (.leaf [0,5,3,10,11] [1,9,4,2] [5,9,1,10,2,3,0,0,0,4,11]) (.split 5 4 (.split 9 0 c66 (.split 9 1 c49 (.split 9 2 (.leaf [0,5,4] [1,9,2] [5,9,1,0,0,4,0,0,0,2]) (.split 9 5 c51 (.split 9 6 c52 (.split 9 7 c95 (.split 9 8 c96 (.split 9 10 c97 (.split 9 11 c98 (.dead 9)))))))))) (.split 5 7 (.leaf [0,5,7,8,3,10,11] [1,9,4,2] [5,9,1,10,2,7,0,8,3,4,11]) (.split 5 8 (.leaf [0,5,8,3,10,11] [1,9,4,2] [5,9,1,10,2,8,0,0,3,4,11]) (.split 5 9 (.split 9 0 c66 (.split 9 1 c49 (.split 9 2 (.split 11 1 c67 (.split 11 2 c68 (.split 11 3 c69 (.split 11 5 (.split 8 0 c0 (.split 8 2 c1 (.split 8 4 c2 (.split 8 5 c74 (.split 8 6 (.leaf [0,2,7,8,6] [1,3,10,11,5,9] [2,3,7,10,0,9,2,8,6,3,11,5]) (.split 8 7 c33 (.split 8 9 c34 (.split 8 10 c78 (.split 8 11 c79 (.dead 8)))))))))) (.split 11 6 c82 (.split 11 7 c83 (.split 11 8 c84 (.split 11 9 c93 (.split 11 10 c94 (.dead 11)))))))))) (.split 9 5 c51 (.split 9 6 c52 (.split 9 7 c95 (.split 9 8 c96 (.split 9 10 c97 (.split 9 11 c98 (.dead 9)))))))))) (.split 5 10 (.leaf [0,5,10,11] [1,3,4,2] [5,3,1,4,2,10,0,0,0,0,11]) (.split 5 11 (.leaf [0,5,11] [1,3,4,2] [5,3,1,4,2,11]) (.dead 5)))))))))

def c106 : Cert :=
  .split 6 10 (.leaf [0,5,6,10,11] [1,3,4,2] [5,3,1,4,2,6,10,0,0,0,11]) (.split 6 11 (.leaf [0,5,6,11] [1,3,4,2] [5,3,1,4,2,6,11]) (.dead 6))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c107 : Cert :=
  .split 5 1 (.split 9 0 c66 (.split 9 1 c49 (.split 9 2 (.split 11 1 c67 (.split 11 2 c68 (.split 11 3 c69 (.split 11 5 (.split 8 0 c0 (.split 8 2 c1 (.split 8 4 c2 (.split 8 5 c74 (.split 8 6 (.leaf [0,2,7,8,6] [1,3,10,11,5] [2,3,7,10,0,1,2,8,6,0,11,5]) (.split 8 7 c33 (.split 8 9 c34 (.split 8 10 c78 (.split 8 11 c79 (.dead 8)))))))))) (.split 11 6 c82 (.split 11 7 c83 (.split 11 8 c84 (.split 11 9 c93 (.split 11 10 c94 (.dead 11)))))))))) (.split 9 5 c51 (.split 9 6 c52 (.split 9 7 c95 (.split 9 8 c96 (.split 9 10 c97 (.split 9 11 c98 (.dead 9)))))))))) (.split 5 3 (.leaf [0,5,3,10,11] [1,9,4,2] [5,9,1,10,2,3,0,0,0,4,11]) (.split 5 4 (.split 9 0 c66 (.split 9 1 c49 (.split 9 2 (.leaf [0,5,4] [1,9,2] [5,9,1,0,0,4,0,0,0,2]) (.split 9 5 c51 (.split 9 6 c52 (.split 9 7 c95 (.split 9 8 c96 (.split 9 10 c97 (.split 9 11 c98 (.dead 9)))))))))) (.split 5 7 (.leaf [0,5,7,8,3,10,11] [1,9,4,2] [5,9,1,10,2,7,0,8,3,4,11]) (.split 5 8 (.leaf [0,5,8,3,10,11] [1,9,4,2] [5,9,1,10,2,8,0,0,3,4,11]) (.split 5 9 (.split 9 0 c66 (.split 9 1 c49 (.split 9 2 (.split 11 1 c67 (.split 11 2 c68 (.split 11 3 c69 (.split 11 5 (.split 8 0 c0 (.split 8 2 c1 (.split 8 4 c2 (.split 8 5 c74 (.split 8 6 (.leaf [0,2,7,8,6] [1,3,10,11,5,9] [2,3,7,10,0,9,2,8,6,3,11,5]) (.split 8 7 c33 (.split 8 9 c34 (.split 8 10 c78 (.split 8 11 c79 (.dead 8)))))))))) (.split 11 6 c82 (.split 11 7 c83 (.split 11 8 c84 (.split 11 9 c93 (.split 11 10 c94 (.dead 11)))))))))) (.split 9 5 c51 (.split 9 6 c52 (.split 9 7 c95 (.split 9 8 c96 (.split 9 10 c97 (.split 9 11 c98 (.dead 9)))))))))) (.split 5 10 (.leaf [0,5,10,11] [1,3,4,2] [5,3,1,4,2,10,0,0,0,0,11]) (.split 5 11 (.leaf [0,5,11] [1,3,4,2] [5,3,1,4,2,11]) (.dead 5))))))))

def c108 : Cert :=
  .split 9 0 c66 (.split 9 1 c49 (.split 9 2 (.split 11 1 c67 (.split 11 2 c68 (.split 11 3 c69 (.split 11 5 (.split 8 0 c0 (.split 8 2 c1 (.split 8 4 c2 (.split 8 5 c74 (.split 8 6 (.leaf [0,2,7,8,6] [1,3,10,11,5] [2,3,7,10,0,1,2,8,6,0,11,5]) (.split 8 7 c33 (.split 8 9 c34 (.split 8 10 c78 (.split 8 11 c79 (.dead 8)))))))))) (.split 11 6 c82 (.split 11 7 c83 (.split 11 8 c84 (.split 11 9 c93 (.split 11 10 c94 (.dead 11)))))))))) (.split 9 5 c51 (.split 9 6 c52 (.split 9 7 c95 (.split 9 8 c96 (.split 9 10 c97 (.split 9 11 c98 (.dead 9)))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c109 : Cert :=
  .split 5 3 (.leaf [0,5,3,10,11] [1,9,4,2] [5,9,1,10,2,3,0,0,0,4,11]) (.split 5 4 (.split 9 0 c66 (.split 9 1 c49 (.split 9 2 (.leaf [0,5,4] [1,9,2] [5,9,1,0,0,4,0,0,0,2]) (.split 9 5 c51 (.split 9 6 c52 (.split 9 7 c95 (.split 9 8 c96 (.split 9 10 c97 (.split 9 11 c98 (.dead 9)))))))))) (.split 5 7 (.leaf [0,5,7,8,3,10,11] [1,9,4,2] [5,9,1,10,2,7,0,8,3,4,11]) (.split 5 8 (.leaf [0,5,8,3,10,11] [1,9,4,2] [5,9,1,10,2,8,0,0,3,4,11]) (.split 5 9 (.split 9 0 c66 (.split 9 1 c49 (.split 9 2 (.split 11 1 c67 (.split 11 2 c68 (.split 11 3 c69 (.split 11 5 (.split 8 0 c0 (.split 8 2 c1 (.split 8 4 c2 (.split 8 5 c74 (.split 8 6 (.leaf [0,2,7,8,6] [1,3,10,11,5,9] [2,3,7,10,0,9,2,8,6,3,11,5]) (.split 8 7 c33 (.split 8 9 c34 (.split 8 10 c78 (.split 8 11 c79 (.dead 8)))))))))) (.split 11 6 c82 (.split 11 7 c83 (.split 11 8 c84 (.split 11 9 c93 (.split 11 10 c94 (.dead 11)))))))))) (.split 9 5 c51 (.split 9 6 c52 (.split 9 7 c95 (.split 9 8 c96 (.split 9 10 c97 (.split 9 11 c98 (.dead 9)))))))))) (.split 5 10 (.leaf [0,5,10,11] [1,3,4,2] [5,3,1,4,2,10,0,0,0,0,11]) (.split 5 11 (.leaf [0,5,11] [1,3,4,2] [5,3,1,4,2,11]) (.dead 5)))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert : Cert :=
  .split 6 0 (.leaf [0,5,6] [1,3,4,2] [5,3,1,4,2,6]) (.split 6 3 (.leaf [0,5,6,3,10,11] [1,9,4,2] [5,9,1,10,2,6,3,0,0,4,11]) c99)

theorem chkSplit (n : ℕ) (N : List (List ℕ)) (a b v w : ℕ) (y no : Cert) (K X : List (ℕ × ℕ)) :
    chk n N a b (.split v w y no) K X = (chk n N a b y ((v, w) :: K) X && chk n N a b no K ((v, w) :: X)) := rfl

theorem andI {x y : Bool} (hx : x = true) (hy : y = true) : (x && y) = true := by
  subst hx
  subst hy
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p18 : chk 12 NN 0 1 c106 [] [(6, 9), (6, 8), (6, 7), (6, 5), (6, 4), (6, 3), (6, 0)] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p17 : chk 12 NN 0 1 c109 [(6, 9)] [(5, 1), (5, 0), (6, 8), (6, 7), (6, 5), (6, 4), (6, 3), (6, 0)] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p16 : chk 12 NN 0 1 c108 [(5, 1), (6, 9)] [(5, 0), (6, 8), (6, 7), (6, 5), (6, 4), (6, 3), (6, 0)] = true := by decide +kernel

theorem p15 : chk 12 NN 0 1 (.split 5 1 c108 c109) [(6, 9)] [(5, 0), (6, 8), (6, 7), (6, 5), (6, 4), (6, 3), (6, 0)] = true :=
  (chkSplit 12 NN 0 1 5 1 c108 c109 [(6, 9)] [(5, 0), (6, 8), (6, 7), (6, 5), (6, 4), (6, 3), (6, 0)]).trans (andI p16 p17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14 : chk 12 NN 0 1 (.leaf [0,5] [1,3,4,2] [5,3,1,4,2]) [(5, 0), (6, 9)] [(6, 8), (6, 7), (6, 5), (6, 4), (6, 3), (6, 0)] = true := by decide +kernel

theorem p13 : chk 12 NN 0 1 (.split 5 0 (.leaf [0,5] [1,3,4,2] [5,3,1,4,2]) c107) [(6, 9)] [(6, 8), (6, 7), (6, 5), (6, 4), (6, 3), (6, 0)] = true :=
  (chkSplit 12 NN 0 1 5 0 (.leaf [0,5] [1,3,4,2] [5,3,1,4,2]) c107 [(6, 9)] [(6, 8), (6, 7), (6, 5), (6, 4), (6, 3), (6, 0)]).trans (andI p14 p15)

theorem p12 : chk 12 NN 0 1 (.split 6 9 c105 c106) [] [(6, 8), (6, 7), (6, 5), (6, 4), (6, 3), (6, 0)] = true :=
  (chkSplit 12 NN 0 1 6 9 c105 c106 [] [(6, 8), (6, 7), (6, 5), (6, 4), (6, 3), (6, 0)]).trans (andI p13 p18)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11 : chk 12 NN 0 1 (.leaf [0,5,6,8,3,10,11] [1,9,4,2] [5,9,1,10,2,6,8,0,3,4,11]) [(6, 8)] [(6, 7), (6, 5), (6, 4), (6, 3), (6, 0)] = true := by decide +kernel

theorem p10 : chk 12 NN 0 1 (.split 6 8 (.leaf [0,5,6,8,3,10,11] [1,9,4,2] [5,9,1,10,2,6,8,0,3,4,11]) c104) [] [(6, 7), (6, 5), (6, 4), (6, 3), (6, 0)] = true :=
  (chkSplit 12 NN 0 1 6 8 (.leaf [0,5,6,8,3,10,11] [1,9,4,2] [5,9,1,10,2,6,8,0,3,4,11]) c104 [] [(6, 7), (6, 5), (6, 4), (6, 3), (6, 0)]).trans (andI p11 p12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p9 : chk 12 NN 0 1 (.leaf [0,5,6,7,8,3,10,11] [1,9,4,2] [5,9,1,10,2,6,7,8,3,4,11]) [(6, 7)] [(6, 5), (6, 4), (6, 3), (6, 0)] = true := by decide +kernel

theorem p8 : chk 12 NN 0 1 (.split 6 7 (.leaf [0,5,6,7,8,3,10,11] [1,9,4,2] [5,9,1,10,2,6,7,8,3,4,11]) c103) [] [(6, 5), (6, 4), (6, 3), (6, 0)] = true :=
  (chkSplit 12 NN 0 1 6 7 (.leaf [0,5,6,7,8,3,10,11] [1,9,4,2] [5,9,1,10,2,6,7,8,3,4,11]) c103 [] [(6, 5), (6, 4), (6, 3), (6, 0)]).trans (andI p9 p10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7 : chk 12 NN 0 1 (.leaf [0,5,6] [1,3,4,2] [5,3,1,4,2,6,5]) [(6, 5)] [(6, 4), (6, 3), (6, 0)] = true := by decide +kernel

theorem p6 : chk 12 NN 0 1 (.split 6 5 (.leaf [0,5,6] [1,3,4,2] [5,3,1,4,2,6,5]) c102) [] [(6, 4), (6, 3), (6, 0)] = true :=
  (chkSplit 12 NN 0 1 6 5 (.leaf [0,5,6] [1,3,4,2] [5,3,1,4,2,6,5]) c102 [] [(6, 4), (6, 3), (6, 0)]).trans (andI p7 p8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5 : chk 12 NN 0 1 c100 [(6, 4)] [(6, 3), (6, 0)] = true := by decide +kernel

theorem p4 : chk 12 NN 0 1 (.split 6 4 c100 c101) [] [(6, 3), (6, 0)] = true :=
  (chkSplit 12 NN 0 1 6 4 c100 c101 [] [(6, 3), (6, 0)]).trans (andI p5 p6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3 : chk 12 NN 0 1 (.leaf [0,5,6,3,10,11] [1,9,4,2] [5,9,1,10,2,6,3,0,0,4,11]) [(6, 3)] [(6, 0)] = true := by decide +kernel

theorem p2 : chk 12 NN 0 1 (.split 6 3 (.leaf [0,5,6,3,10,11] [1,9,4,2] [5,9,1,10,2,6,3,0,0,4,11]) c99) [] [(6, 0)] = true :=
  (chkSplit 12 NN 0 1 6 3 (.leaf [0,5,6,3,10,11] [1,9,4,2] [5,9,1,10,2,6,3,0,0,4,11]) c99 [] [(6, 0)]).trans (andI p3 p4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1 : chk 12 NN 0 1 (.leaf [0,5,6] [1,3,4,2] [5,3,1,4,2,6]) [(6, 0)] [] = true := by decide +kernel

theorem p0 : chk 12 NN 0 1 (.split 6 0 (.leaf [0,5,6] [1,3,4,2] [5,3,1,4,2,6]) (.split 6 3 (.leaf [0,5,6,3,10,11] [1,9,4,2] [5,9,1,10,2,6,3,0,0,4,11]) c99)) [] [] = true :=
  (chkSplit 12 NN 0 1 6 0 (.leaf [0,5,6] [1,3,4,2] [5,3,1,4,2,6]) (.split 6 3 (.leaf [0,5,6,3,10,11] [1,9,4,2] [5,9,1,10,2,6,3,0,0,4,11]) c99) [] []).trans (andI p1 p2)

theorem ok : chk 12 NN 0 1 cert [] [] = true := p0

end PEqualNP.Outside.L_lib_28785

theorem PEqualNP.Outside.L_lib_28785 : let N : List (List ℕ) := [[2, 5], [3, 9], [1, 7], [4, 10], [0, 2], [2, 6], [1, 2], [1, 8], [1, 3], [3, 4], [4, 11], [0, 4]]
∀ M : List (List ℕ), M.length = 12 →
  (∀ v : ℕ, v < 12 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 12 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  exact PEqualNP.Outside.L_lib_28785.sound 12 PEqualNP.Outside.L_lib_28785.NN 0 1 PEqualNP.Outside.L_lib_28785.cert PEqualNP.Outside.L_lib_28785.ok
