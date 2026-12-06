import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29811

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

def NN : List (List ℕ) := [[1, 7], [2, 3], [3, 4], [4, 10], [5, 6], [6, 12], [0, 13], [1, 8], [2, 9], [1, 2], [4, 11], [4, 5], [0, 6], [0, 1]]

def c0 : Cert :=
  .leaf [3,10,11,5,12,1] [6,0,7,8,2,4] [7,3,4,10,6,12,0,8,2,0,11,5,1]

def c1 : Cert :=
  .leaf [3,10,11,5,12] [6,0,1,2,4] [1,2,4,10,6,12,0,0,0,0,11,5,3]

def c2 : Cert :=
  .leaf [3,10,11,5,12,0,7] [6,13,1,2,4] [7,2,4,10,6,12,13,0,0,0,11,5,0,1]

def c3 : Cert :=
  .leaf [3,4,5,12] [6,0,1] [1,0,0,4,5,12,0,0,0,0,0,0,4]

def c4 : Cert :=
  .leaf [3,10,11,5,12,0,7,8,2] [6,13,1,4] [7,4,3,10,6,12,13,8,2,0,11,5,0,1]

def c5 : Cert :=
  .leaf [3,10,11,0,7,8,2] [6,13,1,5] [7,5,3,10,0,6,13,8,2,0,11,0,0,1]

def c6 : Cert :=
  .leaf [3,10,11,1] [6,0,7,8,2,4] [7,3,4,10,6,0,0,8,2,0,11,1]

def c7 : Cert :=
  .leaf [3,10,11,2] [6,0,1,5] [1,5,3,10,0,6,0,0,0,0,11,2]

def c8 : Cert :=
  .leaf [3,10,11] [6,0,1,2,4] [1,2,4,10,6,0,0,0,0,0,11,3]

def c9 : Cert :=
  .leaf [3,4,5,12] [6,0,1,2] [1,2,0,4,5,12,0,0,0,0,0,0,4]

def c10 : Cert :=
  .leaf [3,4,5,12,0,7,8,9] [6,13,1,2] [7,2,1,4,5,12,13,8,9,4,0,0,0,1]

def c11 : Cert :=
  .leaf [3,4,0,7,8,2] [6,13,1,5] [7,5,3,4,0,6,13,8,2,0,0,0,0,1]

def c12 : Cert :=
  .leaf [3,4,1] [6,0,7,8,2,5] [7,3,5,4,1,6,0,8,2]

def c13 : Cert :=
  .leaf [3,4,2] [6,0,1,5] [1,5,3,4,2,6]

def c14 : Cert :=
  .leaf [3,4] [6,0,1,2,5] [1,2,5,4,3,6]

def c15 : Cert :=
  .leaf [3,4,7,8,2] [6,0,1,5] [1,5,3,4,7,6,0,8,2]

def c16 : Cert :=
  .leaf [3,4,9,1] [6,0,7,8,2,5] [7,3,5,4,9,6,0,8,2,1]

def c17 : Cert :=
  .leaf [3,4,10] [6,0,1,2,5] [1,2,5,4,10,6,0,0,0,0,4]

def c18 : Cert :=
  .leaf [3,4,11] [6,0,1,2,5] [1,2,5,4,11,6,0,0,0,0,0,4]

def c19 : Cert :=
  .leaf [3,4,12,0,7,8,2] [6,13,1,5] [7,5,3,4,12,6,13,8,2,0,0,0,0,1]

def c20 : Cert :=
  .leaf [3,4,13,1] [6,0,7,8,2,5] [7,3,5,4,13,6,0,8,2,0,0,0,0,1]

def c21 : Cert :=
  .split 4 0 c11 (.split 4 1 c12 (.split 4 2 c13 (.split 4 3 c14 (.split 4 7 c15 (.split 4 8 (.leaf [3,4,8,9,1] [6,0,7,2,5] [7,3,5,4,8,6,0,2,9,1]) (.split 4 9 c16 (.split 4 10 c17 (.split 4 11 c18 (.split 4 12 c19 (.split 4 13 c20 (.dead 4)))))))))))

def c22 : Cert :=
  .leaf [3,4,5,12,0,7,8,9] [6,13,1,2] [7,2,6,4,5,12,13,8,9,4,0,0,0,1]

def c23 : Cert :=
  .leaf [3,4,5,12] [6,0,1,2,7] [1,2,7,4,5,12,0,1,0,0,0,0,4]

def c24 : Cert :=
  .leaf [3,4,5,12] [6,0,1,2,8] [1,2,8,4,5,12,0,0,2,0,0,0,4]

def c25 : Cert :=
  .leaf [3,4,5,12] [6,0,1,2,9] [1,2,9,4,5,12,0,0,0,1,0,0,4]

def c26 : Cert :=
  .leaf [3,4,5,12,0,7,8,9] [6,13,1,2,10,11] [7,2,10,4,5,12,13,8,9,4,11,6,0,1]

def c27 : Cert :=
  .leaf [3,4,5,12,0,7,8,9] [6,13,1,2,11] [7,2,11,4,5,12,13,8,9,4,0,6,0,1]

def c28 : Cert :=
  .leaf [3,4,5,0,7,8,9] [6,13,1,2,12] [7,2,12,4,5,0,13,8,9,4,0,0,6,1]

def c29 : Cert :=
  .leaf [3,4,5,12,0,7,8,9] [6,13,1,2] [7,2,13,4,5,12,13,8,9,4,0,0,0,1]

def c30 : Cert :=
  .leaf [3,10,11,7,8,2] [6,0,1,5] [1,5,3,10,0,6,0,8,2,0,11,7]

def c31 : Cert :=
  .leaf [3,10,11,8,9,1] [6,0,7,2,4] [7,3,4,10,6,0,0,2,9,1,11,8]

def c32 : Cert :=
  .leaf [3,10,11,9,1] [6,0,7,8,2,4] [7,3,4,10,6,0,0,8,2,1,11,9]

def c33 : Cert :=
  .leaf [3,10,11] [6,0,1,2,4] [1,2,4,10,6,0,0,0,0,0,11,10]

def c34 : Cert :=
  .leaf [3,10,11,12,0,7,8,2] [6,13,1,5] [7,5,3,10,0,6,13,8,2,0,11,12,0,1]

def c35 : Cert :=
  .leaf [3,10,11,13,1] [6,0,7,8,2,4] [7,3,4,10,6,0,0,8,2,0,11,13,0,1]

def c36 : Cert :=
  .leaf [3,4,5,12,0,7,8,2] [6,13,1] [7,6,3,4,5,12,13,8,2,0,0,0,0,1]

def c37 : Cert :=
  .leaf [3,4,5,12] [6,0,1,7] [1,7,0,4,5,12,0,1,0,0,0,0,4]

def c38 : Cert :=
  .leaf [3,4,5,12,0,7,2] [6,13,1,8,9] [7,8,3,4,5,12,13,2,9,1,0,0,0,1]

def c39 : Cert :=
  .leaf [3,4,5,12,0,7,8,2] [6,13,1,9] [7,9,3,4,5,12,13,8,2,1,0,0,0,1]

def c40 : Cert :=
  .leaf [3,4,5,12] [6,0,1,10,11] [1,10,0,4,5,12,0,0,0,0,11,0,4]

def c41 : Cert :=
  .leaf [3,10,11,2] [6,0,7,8,9,4] [7,0,3,10,6,0,0,8,9,4,11,2]

def c42 : Cert :=
  .leaf [3,4,5,12,0,7,8,2] [6,13,1,10,11] [7,10,3,4,5,12,13,8,2,0,11,6,0,1]

def c43 : Cert :=
  .leaf [3,4,5,12] [6,0,1,10,11,7] [1,10,0,4,5,12,0,1,0,0,11,7,4]

def c44 : Cert :=
  .leaf [3,4,5,0,7,8,2] [6,13,1,10,11,12] [7,10,3,4,5,0,13,8,2,0,11,12,6,1]

def c45 : Cert :=
  .leaf [3,4,5,12] [6,0,1,11] [1,11,0,4,5,12,0,0,0,0,0,0,4]

def c46 : Cert :=
  .leaf [3,4,5,12,0,7,8,2] [6,13,1,11] [7,11,3,4,5,12,13,8,2,0,0,6,0,1]

def c47 : Cert :=
  .leaf [3,4,5,12] [6,0,1,11,7] [1,11,0,4,5,12,0,1,0,0,0,7,4]

def c48 : Cert :=
  .leaf [3,4,5,0,7,8,2] [6,13,1,11,12] [7,11,3,4,5,0,13,8,2,0,0,12,6,1]

def c49 : Cert :=
  .leaf [3,4,5,0,7,8,2] [6,13,1,12] [7,12,3,4,5,0,13,8,2,0,0,0,6,1]

def c50 : Cert :=
  .leaf [3,4,5,12,0,7,8,2] [6,13,1] [7,13,3,4,5,12,13,8,2,0,0,0,0,1]

def c51 : Cert :=
  .leaf [3,10,11,5,1] [6,0,7,8,2,4] [7,3,4,10,6,1,0,8,2,0,11,5]

def c52 : Cert :=
  .leaf [3,10,11,5,2] [6,0,7,8,9,4] [7,0,3,10,6,2,0,8,9,4,11,5]

def c53 : Cert :=
  .leaf [3,10,11,5] [6,0,1,2,4] [1,2,4,10,6,3,0,0,0,0,11,5]

def c54 : Cert :=
  .leaf [3,4,5] [6,0,1,2,12] [1,2,12,4,5,4]

def c55 : Cert :=
  .leaf [3,4,5] [6,0,1,10,11,12] [1,10,0,4,5,4,0,0,0,0,11,12]

def c56 : Cert :=
  .leaf [3,4,5] [6,0,1,11,12] [1,11,0,4,5,4,0,0,0,0,0,12]

def c57 : Cert :=
  .leaf [3,4,5] [6,0,1,12] [1,12,0,4,5,4]

def c58 : Cert :=
  .leaf [3,10,11,5,12,0] [6,13,1,2,4] [3,2,4,10,6,12,13,0,0,0,11,5,0,1]

def c59 : Cert :=
  .leaf [3,10,11,5,12,0] [6,13,1,2,4] [5,2,4,10,6,12,13,0,0,0,11,5,0,1]

def c60 : Cert :=
  .leaf [3,10,11,5,12,0] [6,13,1,2,4] [10,2,4,10,6,12,13,0,0,0,11,5,0,1]

def c61 : Cert :=
  .leaf [3,10,11,5,12,0] [6,13,1,2,4] [11,2,4,10,6,12,13,0,0,0,11,5,0,1]

def c62 : Cert :=
  .leaf [3,10,11,5,12,0] [6,13,1,2,4] [12,2,4,10,6,12,13,0,0,0,11,5,0,1]

def c63 : Cert :=
  .split 0 2 (.leaf [3,10,11,5,7,1] [6,0,2,4] [2,3,4,10,6,7,0,1,0,0,11,5]) (.split 0 3 c58 (.split 0 4 (.leaf [3,10,11,5,7,1,2] [6,0,4] [4,2,3,10,6,7,0,1,0,0,11,5]) (.split 0 5 c59 (.split 0 6 (.leaf [3,4,5,7,1,2] [6,0] [6,2,3,4,5,7,0,1]) (.split 0 8 (.leaf [3,10,11,5,7,1] [6,0,8,2,4] [8,3,4,10,6,7,0,1,2,0,11,5]) (.split 0 9 (.leaf [3,10,11,5,7,1] [6,0,9,2,4] [9,3,4,10,6,7,0,1,0,2,11,5]) (.split 0 10 c60 (.split 0 11 c61 (.split 0 12 c62 (.split 0 13 (.leaf [3,4,5,7,1,2] [6,0,13] [13,2,3,4,5,7,0,1]) (.dead 0)))))))))))

def c64 : Cert :=
  .leaf [3,10,11,5,9,1] [6,0,7,8,2,4] [7,3,4,10,6,9,0,8,2,1,11,5]

def c65 : Cert :=
  .leaf [3,10,11,5] [6,0,1,2,4] [1,2,4,10,6,10,0,0,0,0,11,5]

def c66 : Cert :=
  .leaf [3,10,11,5] [6,0,1,2,4] [1,2,4,10,6,11,0,0,0,0,11,5]

def c67 : Cert :=
  .leaf [3,10,11,5,13,1] [6,0,7,8,2,4] [7,3,4,10,6,13,0,8,2,0,11,5,0,1]

def c68 : Cert :=
  .leaf [3,10,11,5,12,0,7] [6,13,1,2,4] [7,2,4,10,6,12,13,3,0,0,11,5,0,1]

def c69 : Cert :=
  .split 4 0 c11 (.split 4 1 c12 (.split 4 2 c13 (.split 4 3 c14 (.split 4 7 c15 (.split 4 8 (.leaf [3,4,8,2] [6,0,1,5] [1,5,3,4,8,6,0,0,2]) (.split 4 9 c16 (.split 4 10 c17 (.split 4 11 c18 (.split 4 12 c19 (.split 4 13 c20 (.dead 4)))))))))))

def c70 : Cert :=
  .split 2 0 c9 (.split 2 1 c10 (.split 2 5 c69 (.split 2 6 c22 (.split 2 7 c23 (.split 2 8 c24 (.split 2 9 c25 (.split 2 10 c26 (.split 2 11 c27 (.split 2 12 c28 (.split 2 13 c29 (.dead 2)))))))))))

def c71 : Cert :=
  .leaf [3,10,11,8,2] [6,0,7,4] [7,0,3,10,6,0,0,4,2,0,11,8]

def c72 : Cert :=
  .leaf [3,4,5,12,0,7] [6,13,1,8,9] [7,8,0,4,5,12,13,4,9,1,0,0,0,1]

def c73 : Cert :=
  .split 2 0 c9 (.split 2 1 c10 (.split 2 5 c69 (.split 2 6 c22 (.split 2 7 c23 (.split 2 8 c24 (.split 2 9 c25 (.split 2 10 c26 (.split 2 11 c27 (.split 2 12 c54 (.split 2 13 c29 (.dead 2)))))))))))

def c74 : Cert :=
  .leaf [3,10,11,5,12,0,7] [6,13,1,2,4] [7,2,4,10,6,12,13,5,0,0,11,5,0,1]

def c75 : Cert :=
  .leaf [3,10,11,8,2] [6,0,7,9,4] [7,0,3,10,6,0,0,9,2,4,11,8]

def c76 : Cert :=
  .leaf [3,4,5,12] [6,0,1,8,9] [1,8,0,4,5,12,0,0,9,1,0,0,4]

def c77 : Cert :=
  .leaf [3,10,11,5,12,0,7] [6,13,1,2,4] [7,2,4,10,6,12,13,10,0,0,11,5,0,1]

def c78 : Cert :=
  .leaf [3,10,11,5,12,0,7] [6,13,1,2,4] [7,2,4,10,6,12,13,11,0,0,11,5,0,1]

def c79 : Cert :=
  .leaf [3,10,11,5,12,0,7] [6,13,1,2,4] [7,2,4,10,6,12,13,12,0,0,11,5,0,1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c80 : Cert :=
  .split 7 4 (.split 5 0 (.split 1 0 c3 (.split 1 4 c4 (.split 1 5 (.split 11 0 c5 (.split 11 1 c6 (.split 11 2 c7 (.split 11 3 c8 (.split 11 6 c70 (.split 11 7 c30 (.split 11 8 c71 (.split 11 9 c32 (.split 11 10 c33 (.split 11 12 c34 (.split 11 13 c35 (.dead 11)))))))))))) (.split 1 6 c36 (.split 1 7 c37 (.split 1 8 c72 (.split 1 9 c39 (.split 1 10 (.split 11 0 c40 (.split 11 1 c6 (.split 11 2 c41 (.split 11 3 c8 (.split 11 6 c42 (.split 11 7 c43 (.split 11 8 c71 (.split 11 9 c32 (.split 11 10 c33 (.split 11 12 c44 (.split 11 13 c35 (.dead 11)))))))))))) (.split 1 11 (.split 11 0 c45 (.split 11 1 c6 (.split 11 2 c41 (.split 11 3 c8 (.split 11 6 c46 (.split 11 7 c47 (.split 11 8 c71 (.split 11 9 c32 (.split 11 10 c33 (.split 11 12 c48 (.split 11 13 c35 (.dead 11)))))))))))) (.split 1 12 c49 (.split 1 13 c50 (.dead 1)))))))))))) (.split 5 1 c51 (.split 5 2 c52 (.split 5 3 c53 (.split 5 4 (.split 1 0 c3 (.split 1 4 c4 (.split 1 5 (.split 11 0 c5 (.split 11 1 c6 (.split 11 2 c7 (.split 11 3 c8 (.split 11 6 c73 (.split 11 7 c30 (.split 11 8 c71 (.split 11 9 c32 (.split 11 10 c33 (.split 11 12 c34 (.split 11 13 c35 (.dead 11)))))))))))) (.split 1 6 c36 (.split 1 7 c37 (.split 1 8 c72 (.split 1 9 c39 (.split 1 10 (.split 11 0 c40 (.split 11 1 c6 (.split 11 2 c41 (.split 11 3 c8 (.split 11 6 c42 (.split 11 7 c43 (.split 11 8 c71 (.split 11 9 c32 (.split 11 10 c33 (.split 11 12 c55 (.split 11 13 c35 (.dead 11)))))))))))) (.split 1 11 (.split 11 0 c45 (.split 11 1 c6 (.split 11 2 c41 (.split 11 3 c8 (.split 11 6 c46 (.split 11 7 c47 (.split 11 8 c71 (.split 11 9 c32 (.split 11 10 c33 (.split 11 12 c56 (.split 11 13 c35 (.dead 11)))))))))))) (.split 1 12 c57 (.split 1 13 c50 (.dead 1)))))))))))) (.split 5 7 c63 (.split 5 8 (.leaf [3,10,11,5,8,2] [6,0,7,4] [7,0,3,10,6,8,0,4,2,0,11,5]) (.split 5 9 c64 (.split 5 10 c65 (.split 5 11 c66 (.split 5 13 c67 (.dead 5)))))))))))) (.split 7 5 c74 (.split 7 6 (.leaf [3,4,5,12] [6,0,7] [7,0,0,4,5,12,0,6,0,0,0,0,4]) (.split 7 9 (.split 5 0 (.split 1 0 c3 (.split 1 4 c4 (.split 1 5 (.split 11 0 c5 (.split 11 1 c6 (.split 11 2 c7 (.split 11 3 c8 (.split 11 6 c70 (.split 11 7 c30 (.split 11 8 c75 (.split 11 9 c32 (.split 11 10 c33 (.split 11 12 c34 (.split 11 13 c35 (.dead 11)))))))))))) (.split 1 6 c36 (.split 1 7 c37 (.split 1 8 c76 (.split 1 9 c39 (.split 1 10 (.split 11 0 c40 (.split 11 1 c6 (.split 11 2 c41 (.split 11 3 c8 (.split 11 6 c42 (.split 11 7 c43 (.split 11 8 c75 (.split 11 9 c32 (.split 11 10 c33 (.split 11 12 c44 (.split 11 13 c35 (.dead 11)))))))))))) (.split 1 11 (.split 11 0 c45 (.split 11 1 c6 (.split 11 2 c41 (.split 11 3 c8 (.split 11 6 c46 (.split 11 7 c47 (.split 11 8 c75 (.split 11 9 c32 (.split 11 10 c33 (.split 11 12 c48 (.split 11 13 c35 (.dead 11)))))))))))) (.split 1 12 c49 (.split 1 13 c50 (.dead 1)))))))))))) (.split 5 1 c51 (.split 5 2 c52 (.split 5 3 c53 (.split 5 4 (.split 1 0 c3 (.split 1 4 c4 (.split 1 5 (.split 11 0 c5 (.split 11 1 c6 (.split 11 2 c7 (.split 11 3 c8 (.split 11 6 c73 (.split 11 7 c30 (.split 11 8 c75 (.split 11 9 c32 (.split 11 10 c33 (.split 11 12 c34 (.split 11 13 c35 (.dead 11)))))))))))) (.split 1 6 c36 (.split 1 7 c37 (.split 1 8 c76 (.split 1 9 c39 (.split 1 10 (.split 11 0 c40 (.split 11 1 c6 (.split 11 2 c41 (.split 11 3 c8 (.split 11 6 c42 (.split 11 7 c43 (.split 11 8 c75 (.split 11 9 c32 (.split 11 10 c33 (.split 11 12 c55 (.split 11 13 c35 (.dead 11)))))))))))) (.split 1 11 (.split 11 0 c45 (.split 11 1 c6 (.split 11 2 c41 (.split 11 3 c8 (.split 11 6 c46 (.split 11 7 c47 (.split 11 8 c75 (.split 11 9 c32 (.split 11 10 c33 (.split 11 12 c56 (.split 11 13 c35 (.dead 11)))))))))))) (.split 1 12 c57 (.split 1 13 c50 (.dead 1)))))))))))) (.split 5 7 c63 (.split 5 8 (.leaf [3,10,11,5,8,2] [6,0,7,9,4] [7,0,3,10,6,8,0,9,2,4,11,5]) (.split 5 9 c64 (.split 5 10 c65 (.split 5 11 c66 (.split 5 13 c67 (.dead 5)))))))))))) (.split 7 10 c77 (.split 7 11 c78 (.split 7 12 c79 (.split 7 13 (.leaf [3,4,5,12] [6,0,7,13] [7,0,0,4,5,12,0,13,0,0,0,0,4]) (.dead 7))))))))

def c81 : Cert :=
  .leaf [3,10,11,5,12] [6,0,1,2,4] [1,2,4,10,6,12,0,0,0,0,11,5,5]

def c82 : Cert :=
  .split 0 2 (.leaf [3,10,11,5,12,7,1] [6,0,2,4] [2,3,4,10,6,12,0,1,0,0,11,5,7]) (.split 0 3 c58 (.split 0 4 (.leaf [3,10,11,5,12,7,1,2] [6,0,4] [4,2,3,10,6,12,0,1,0,0,11,5,7]) (.split 0 5 c59 (.split 0 6 (.leaf [3,4,5,12,7,1,2] [6,0] [6,2,3,4,5,12,0,1,0,0,0,0,7]) (.split 0 8 (.leaf [3,10,11,5,12,7,1] [6,0,8,2,4] [8,3,4,10,6,12,0,1,2,0,11,5,7]) (.split 0 9 (.leaf [3,10,11,5,12,7,1] [6,0,9,2,4] [9,3,4,10,6,12,0,1,0,2,11,5,7]) (.split 0 10 c60 (.split 0 11 c61 (.split 0 12 c62 (.split 0 13 (.leaf [3,4,5,12,7,1,2] [6,0,13] [13,2,3,4,5,12,0,1,0,0,0,0,7]) (.dead 0)))))))))))

def c83 : Cert :=
  .leaf [3,10,11,5,12,8,9,1] [6,0,7,2,4] [7,3,4,10,6,12,0,2,9,1,11,5,8]

def c84 : Cert :=
  .leaf [3,10,11,5,12,8,2] [6,0,7,4] [7,0,3,10,6,12,0,4,2,0,11,5,8]

def c85 : Cert :=
  .leaf [3,4,5,12,8,2] [6,0,7] [7,0,3,4,5,12,0,6,2,0,0,0,8]

def c86 : Cert :=
  .leaf [3,4,5,12,8,2] [6,0,7,13] [7,0,3,4,5,12,0,13,2,0,0,0,8]

def c87 : Cert :=
  .leaf [3,10,11,5,12,9,1] [6,0,7,8,2,4] [7,3,4,10,6,12,0,8,2,1,11,5,9]

def c88 : Cert :=
  .leaf [3,10,11,5,12] [6,0,1,2,4] [1,2,4,10,6,12,0,0,0,0,11,5,10]

def c89 : Cert :=
  .leaf [3,10,11,5,12] [6,0,1,2,4] [1,2,4,10,6,12,0,0,0,0,11,5,11]

def c90 : Cert :=
  .leaf [3,10,11,5,12,13,1] [6,0,7,8,2,4] [7,3,4,10,6,12,0,8,2,0,11,5,13,1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c91 : Cert :=
  .split 9 4 (.split 12 1 c0 (.split 12 2 (.leaf [3,10,11,5,12,2] [6,0,7,8,9,4] [7,0,3,10,6,12,0,8,9,4,11,5,2]) (.split 12 3 c1 (.split 12 4 (.split 7 0 c2 (.split 7 2 (.split 5 0 (.split 1 0 c3 (.split 1 4 c4 (.split 1 5 (.split 11 0 c5 (.split 11 1 c6 (.split 11 2 c7 (.split 11 3 c8 (.split 11 6 (.split 2 0 c9 (.split 2 1 c10 (.split 2 5 c21 (.split 2 6 c22 (.split 2 7 c23 (.split 2 8 c24 (.split 2 9 c25 (.split 2 10 c26 (.split 2 11 c27 (.split 2 12 c28 (.split 2 13 c29 (.dead 2)))))))))))) (.split 11 7 c30 (.split 11 8 c31 (.split 11 9 c32 (.split 11 10 c33 (.split 11 12 c34 (.split 11 13 c35 (.dead 11)))))))))))) (.split 1 6 c36 (.split 1 7 c37 (.split 1 8 c38 (.split 1 9 c39 (.split 1 10 (.split 11 0 c40 (.split 11 1 c6 (.split 11 2 c41 (.split 11 3 c8 (.split 11 6 c42 (.split 11 7 c43 (.split 11 8 c31 (.split 11 9 c32 (.split 11 10 c33 (.split 11 12 c44 (.split 11 13 c35 (.dead 11)))))))))))) (.split 1 11 (.split 11 0 c45 (.split 11 1 c6 (.split 11 2 c41 (.split 11 3 c8 (.split 11 6 c46 (.split 11 7 c47 (.split 11 8 c31 (.split 11 9 c32 (.split 11 10 c33 (.split 11 12 c48 (.split 11 13 c35 (.dead 11)))))))))))) (.split 1 12 c49 (.split 1 13 c50 (.dead 1)))))))))))) (.split 5 1 c51 (.split 5 2 c52 (.split 5 3 c53 (.split 5 4 (.split 1 0 c3 (.split 1 4 c4 (.split 1 5 (.split 11 0 c5 (.split 11 1 c6 (.split 11 2 c7 (.split 11 3 c8 (.split 11 6 (.split 2 0 c9 (.split 2 1 c10 (.split 2 5 c21 (.split 2 6 c22 (.split 2 7 c23 (.split 2 8 c24 (.split 2 9 c25 (.split 2 10 c26 (.split 2 11 c27 (.split 2 12 c54 (.split 2 13 c29 (.dead 2)))))))))))) (.split 11 7 c30 (.split 11 8 c31 (.split 11 9 c32 (.split 11 10 c33 (.split 11 12 c34 (.split 11 13 c35 (.dead 11)))))))))))) (.split 1 6 c36 (.split 1 7 c37 (.split 1 8 c38 (.split 1 9 c39 (.split 1 10 (.split 11 0 c40 (.split 11 1 c6 (.split 11 2 c41 (.split 11 3 c8 (.split 11 6 c42 (.split 11 7 c43 (.split 11 8 c31 (.split 11 9 c32 (.split 11 10 c33 (.split 11 12 c55 (.split 11 13 c35 (.dead 11)))))))))))) (.split 1 11 (.split 11 0 c45 (.split 11 1 c6 (.split 11 2 c41 (.split 11 3 c8 (.split 11 6 c46 (.split 11 7 c47 (.split 11 8 c31 (.split 11 9 c32 (.split 11 10 c33 (.split 11 12 c56 (.split 11 13 c35 (.dead 11)))))))))))) (.split 1 12 c57 (.split 1 13 c50 (.dead 1)))))))))))) (.split 5 7 c63 (.split 5 8 (.leaf [3,10,11,5,8,9,1] [6,0,7,2,4] [7,3,4,10,6,8,0,2,9,1,11,5]) (.split 5 9 c64 (.split 5 10 c65 (.split 5 11 c66 (.split 5 13 c67 (.dead 5)))))))))))) (.split 7 3 c68 c80))) (.split 12 5 c81 (.split 12 7 c82 (.split 12 8 (.split 7 0 c2 (.split 7 2 c83 (.split 7 3 c68 (.split 7 4 c84 (.split 7 5 c74 (.split 7 6 c85 (.split 7 9 (.leaf [3,10,11,5,12,8,2] [6,0,7,9,4] [7,0,3,10,6,12,0,9,2,4,11,5,8]) (.split 7 10 c77 (.split 7 11 c78 (.split 7 12 c79 (.split 7 13 c86 (.dead 7)))))))))))) (.split 12 9 c87 (.split 12 10 c88 (.split 12 11 c89 (.split 12 13 c90 (.dead 12)))))))))))) (.split 9 5 (.leaf [3,10,11,5,12,0,7,8,9] [6,13,1,2,4] [7,2,4,10,6,12,13,8,9,5,11,5,0,1]) (.split 9 6 (.split 12 1 c0 (.split 12 2 (.leaf [3,4,5,12,2] [6,0,7,8,9] [7,0,3,4,5,12,0,8,9,6,0,0,2]) (.split 12 3 c1 (.split 12 4 (.leaf [3,4,5,12] [6,0,7,8,9] [7,0,0,4,5,12,0,8,9,6,0,0,4]) (.split 12 5 c81 (.split 12 7 c82 (.split 12 8 (.split 7 0 c2 (.split 7 2 c83 (.split 7 3 c68 (.split 7 4 c84 (.split 7 5 c74 (.split 7 6 c85 (.split 7 9 (.leaf [3,4,5,12,8,2] [6,0,7,9] [7,0,3,4,5,12,0,9,2,6,0,0,8]) (.split 7 10 c77 (.split 7 11 c78 (.split 7 12 c79 (.split 7 13 c86 (.dead 7)))))))))))) (.split 12 9 c87 (.split 12 10 c88 (.split 12 11 c89 (.split 12 13 c90 (.dead 12)))))))))))) (.split 9 7 (.leaf [3,10,11,5,12,0,7,8,9] [6,13,1,2,4] [7,2,4,10,6,12,13,8,9,7,11,5,0,1]) (.split 9 8 (.leaf [3,10,11,5,12,0,7,8,9] [6,13,1,2,4] [7,2,4,10,6,12,13,8,9,8,11,5,0,1]) (.split 9 10 (.leaf [3,10,11,5,12,0,7,8,9] [6,13,1,2,4] [7,2,4,10,6,12,13,8,9,10,11,5,0,1]) (.split 9 11 (.leaf [3,10,11,5,12,0,7,8,9] [6,13,1,2,4] [7,2,4,10,6,12,13,8,9,11,11,5,0,1]) (.split 9 12 (.leaf [3,10,11,5,12,0,7,8,9] [6,13,1,2,4] [7,2,4,10,6,12,13,8,9,12,11,5,0,1]) (.split 9 13 (.split 12 1 c0 (.split 12 2 (.leaf [3,4,5,12,2] [6,0,7,8,9,13] [7,0,3,4,5,12,0,8,9,13,0,0,2]) (.split 12 3 c1 (.split 12 4 (.leaf [3,4,5,12] [6,0,7,8,9,13] [7,0,0,4,5,12,0,8,9,13,0,0,4]) (.split 12 5 c81 (.split 12 7 c82 (.split 12 8 (.split 7 0 c2 (.split 7 2 c83 (.split 7 3 c68 (.split 7 4 c84 (.split 7 5 c74 (.split 7 6 c85 (.split 7 9 (.leaf [3,4,5,12,8,2] [6,0,7,9,13] [7,0,3,4,5,12,0,9,2,13,0,0,8]) (.split 7 10 c77 (.split 7 11 c78 (.split 7 12 c79 (.split 7 13 c86 (.dead 7)))))))))))) (.split 12 9 c87 (.split 12 10 c88 (.split 12 11 c89 (.split 12 13 c90 (.dead 12)))))))))))) (.dead 9)))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert : Cert :=
  .split 9 0 (.leaf [3,10,11,5,12,0,7,8,9] [6,13,1,2,4] [7,2,4,10,6,12,13,8,9,0,11,5,0,1]) (.split 9 3 (.leaf [3,10,11,5,12,0,7,8,9] [6,13,1,2,4] [7,2,4,10,6,12,13,8,9,3,11,5,0,1]) c91)

theorem chkSplit (n : ℕ) (N : List (List ℕ)) (a b v w : ℕ) (y no : Cert) (K X : List (ℕ × ℕ)) :
    chk n N a b (.split v w y no) K X = (chk n N a b y ((v, w) :: K) X && chk n N a b no K ((v, w) :: X)) := rfl

theorem andI {x y : Bool} (hx : x = true) (hy : y = true) : (x && y) = true := by
  subst hx
  subst hy
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0 : chk 14 NN 3 6 cert [] [] = true := by decide +kernel

theorem ok : chk 14 NN 3 6 cert [] [] = true := p0

end PEqualNP.Outside.L_lib_29811

theorem PEqualNP.Outside.L_lib_29811 : let N : List (List ℕ) := [[1, 7], [2, 3], [3, 4], [4, 10], [5, 6], [6, 12], [0, 13], [1, 8], [2, 9], [1, 2], [4, 11], [4, 5], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 6 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  exact PEqualNP.Outside.L_lib_29811.sound 14 PEqualNP.Outside.L_lib_29811.NN 3 6 PEqualNP.Outside.L_lib_29811.cert PEqualNP.Outside.L_lib_29811.ok
