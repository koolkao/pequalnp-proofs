import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29197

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

def NN : List (List ℕ) := [[1, 7], [2, 9], [3, 10], [4, 11], [5, 6], [6, 12], [0, 1], [1, 8], [1, 2], [2, 3], [3, 4], [4, 5], [0, 6]]

def c0 : Cert :=
  .leaf [0,7,8,2] [10,3,4,5,6,1,9] [7,9,0,4,5,6,1,8,2,3,3]

def c1 : Cert :=
  .leaf [0,1,2,4,5,6] [10,3,11] [1,2,4,11,5,6,0,0,0,0,3,10]

def c2 : Cert :=
  .leaf [0,7,8,2,4,6] [10,3,11,5,1,9] [7,9,4,11,6,1,0,8,2,3,3,5]

def c3 : Cert :=
  .leaf [0,1,2,4,6] [10,3,11,5] [1,2,4,11,6,3,0,0,0,0,3,5]

def c4 : Cert :=
  .leaf [0,1,9,3,11,12] [10,4,5,7,8,2] [1,9,10,11,5,7,0,8,2,3,4,12]

def c5 : Cert :=
  .leaf [0,1,9,3,11,12] [10,4,5,8,2] [1,9,10,11,5,8,0,0,2,3,4,12]

def c6 : Cert :=
  .leaf [0,1,2,4,6] [10,3,11,5,9] [1,2,4,11,6,9,0,0,0,3,3,5]

def c7 : Cert :=
  .leaf [0,1,2,4,6] [10,3,11,5] [1,2,4,11,6,11,0,0,0,0,3,5]

def c8 : Cert :=
  .split 5 0 (.leaf [0,7,8,2,4,5] [10,3,11,12,6,1,9] [7,9,4,11,5,0,1,8,2,3,3,12,6]) (.split 5 1 c2 (.split 5 2 (.leaf [0,1,9,3,11,12] [10,4,5,2] [1,9,10,11,5,2,0,0,0,3,4,12]) (.split 5 3 c3 (.split 5 4 (.leaf [0,1,2,3,11,12] [10,4,5] [1,2,3,11,5,4,0,0,0,0,4,12]) (.split 5 7 c4 (.split 5 8 c5 (.split 5 9 c6 (.split 5 10 (.leaf [0,1,2,3,11,12] [10,4,5] [1,2,3,11,5,10,0,0,0,0,4,12]) (.split 5 11 c7 (.dead 5))))))))))

def c9 : Cert :=
  .split 11 0 (.leaf [0,1,2,3,11] [10,4,5,12] [1,2,3,11,5,12,0,0,0,0,4,0,4]) (.split 11 1 (.leaf [0,1,2,3,11] [10,4,5,12] [1,2,3,11,5,12,0,0,0,0,4,1,4]) (.split 11 2 (.leaf [0,1,2,3,11] [10,4,5,12] [1,2,3,11,5,12,0,0,0,0,4,2,4]) (.split 11 3 (.leaf [0,1,2,3,11] [10,4,5,12] [1,2,3,11,5,12,0,0,0,0,4,3,4]) (.split 11 6 (.leaf [0,1,2,3,11,6] [10,4,5,12] [1,2,3,11,5,12,0,0,0,0,4,6,4]) (.split 11 7 (.leaf [0,1,2,3,11,7] [10,4,5,12] [1,2,3,11,5,12,0,1,0,0,4,7,4]) (.split 11 8 (.leaf [0,1,2,3,11,8] [10,4,5,12] [1,2,3,11,5,12,0,0,1,0,4,8,4]) (.split 11 9 (.leaf [0,1,2,3,11,9] [10,4,5,12] [1,2,3,11,5,12,0,0,0,2,4,9,4]) (.split 11 10 c1 (.split 11 12 c8 (.dead 11))))))))))

def c10 : Cert :=
  .leaf [0,7,8,2,5,12] [10,3,4,6,1,9] [7,9,5,4,6,12,1,8,2,3,3]

def c11 : Cert :=
  .leaf [0,1,2,6] [10,3,4,5,12] [1,2,6,4,5,12,0,0,0,0,3,0,4]

def c12 : Cert :=
  .leaf [0,7,8,2] [10,3,4,5,6,1,9] [7,9,7,4,5,6,1,8,2,3,3]

def c13 : Cert :=
  .leaf [0,7,8,2] [10,3,4,5,6,1,9] [7,9,8,4,5,6,1,8,2,3,3]

def c14 : Cert :=
  .leaf [0,7,8,2,11,5,12] [10,3,4,6,1,9] [7,9,11,4,6,12,1,8,2,3,3,5]

def c15 : Cert :=
  .leaf [0,7,8,2,12] [10,3,4,5,6,1,9] [7,9,12,4,5,6,1,8,2,3,3]

def c16 : Cert :=
  .split 2 0 c0 (.split 2 1 (.leaf [0,1,2] [10,3,4,5,12] [1,2,1,4,5,12,0,0,0,0,3,0,4]) (.split 2 4 c9 (.split 2 5 c10 (.split 2 6 c11 (.split 2 7 c12 (.split 2 8 c13 (.split 2 9 (.leaf [0,1,2,9] [10,3,4,5,12] [1,2,9,4,5,12,0,0,0,2,3,0,4]) (.split 2 11 c14 (.split 2 12 c15 (.dead 2))))))))))

def c17 : Cert :=
  .leaf [0,1,9,3,11] [10,4,5,12,7,8,2] [1,9,10,11,5,12,0,8,2,3,4,0,7]

def c18 : Cert :=
  .leaf [0,1,9,3,11] [10,4,5,12,7,8,2] [1,9,10,11,5,12,0,8,2,3,4,1,7]

def c19 : Cert :=
  .leaf [0,7,8,4,5,6] [10,3,11,2] [7,0,3,11,5,6,0,8,4,0,3,2]

def c20 : Cert :=
  .leaf [0,1,9,3,11] [10,4,5,12,7,8,2] [1,9,10,11,5,12,0,8,2,3,4,3,7]

def c21 : Cert :=
  .leaf [0,1,9,3,11,6] [10,4,5,12,7,8,2] [1,9,10,11,5,12,0,8,2,3,4,6,7]

def c22 : Cert :=
  .leaf [0,1,9,3] [10,4,5,12,7,8,2] [1,9,10,0,5,12,0,8,2,3,4,0,7]

def c23 : Cert :=
  .leaf [0,1,9,3] [10,4,5,12,7,8,2] [1,9,10,1,5,12,0,8,2,3,4,0,7]

def c24 : Cert :=
  .leaf [0,7,8,4,5,6] [10,3,2] [7,0,3,2,5,6,0,8,4,0,3]

def c25 : Cert :=
  .leaf [0,1,9,3,11,5,12] [10,4,6,2] [1,9,10,11,6,12,2,0,0,3,4,5]

def c26 : Cert :=
  .leaf [0,1,9] [10,3,4,5,6] [1,9,0,4,5,6,3,0,0,0,3]

def c27 : Cert :=
  .leaf [0,7,8,2,3,11,5,12] [10,4,6,1,9] [7,9,3,11,6,12,1,8,2,1,4,5]

def c28 : Cert :=
  .leaf [0,7,8,2,3,11,5,12] [10,4,6,1,9] [7,9,3,11,6,12,1,8,2,4,4,5]

def c29 : Cert :=
  .leaf [0,1,9,5,12] [10,3,4,6] [1,9,0,4,6,12,3,0,0,5,3]

def c30 : Cert :=
  .leaf [0,7,8,2,3,11,5,12] [10,4,6,1,9] [7,9,3,11,6,12,1,8,2,6,4,5]

def c31 : Cert :=
  .leaf [0,1,9,7] [10,3,4,5,6] [1,9,0,4,5,6,3,1,0,7,3]

def c32 : Cert :=
  .leaf [0,1,9,8] [10,3,4,5,6] [1,9,0,4,5,6,3,0,1,8,3]

def c33 : Cert :=
  .leaf [0,7,8,2,3,11,5,12] [10,4,6,1,9] [7,9,3,11,6,12,1,8,2,10,4,5]

def c34 : Cert :=
  .leaf [0,7,8,2,3,5,12] [10,4,6,1,9,11] [7,9,3,5,6,12,1,8,2,11,4,4]

def c35 : Cert :=
  .leaf [0,1,9,12] [10,3,4,5,6] [1,9,0,4,5,6,3,0,0,12,3]

def c36 : Cert :=
  .split 9 0 c26 (.split 9 1 c27 (.split 9 4 c28 (.split 9 5 c29 (.split 9 6 c30 (.split 9 7 c31 (.split 9 8 c32 (.split 9 10 c33 (.split 9 11 c34 (.split 9 12 c35 (.dead 9))))))))))

def c37 : Cert :=
  .leaf [0,1,2,3,11,5,12] [10,4,6] [1,2,3,11,6,12,4,0,0,0,4,5]

def c38 : Cert :=
  .leaf [0,1,2,3,11,7] [10,4,5,6] [1,2,3,11,5,6,5,1,0,0,4,7]

def c39 : Cert :=
  .leaf [0,1,9,3,11,5,12] [10,4,6,7,8,2] [1,9,10,11,6,12,7,8,2,3,4,5]

def c40 : Cert :=
  .leaf [0,1,9,3,11,5,12] [10,4,6,8,2] [1,9,10,11,6,12,8,0,2,3,4,5]

def c41 : Cert :=
  .leaf [0,1] [10,3,4,5,6,9] [1,0,0,4,5,6,9,0,0,3,3]

def c42 : Cert :=
  .leaf [0,1,3,11,5,12] [10,4,6,9,2] [1,3,10,11,6,12,9,0,0,2,4,5]

def c43 : Cert :=
  .leaf [0,7,8,2,3,11,5,12] [10,4,6,1] [7,4,3,11,6,12,1,8,2,0,4,5]

def c44 : Cert :=
  .leaf [0,1,5,12] [10,3,4,6,9] [1,5,0,4,6,12,9,0,0,3,3]

def c45 : Cert :=
  .leaf [0,7,8,2,3,11,5,12] [10,4,6,1] [7,6,3,11,6,12,1,8,2,0,4,5]

def c46 : Cert :=
  .leaf [0,1,7] [10,3,4,5,6,9] [1,7,0,4,5,6,9,1,0,3,3]

def c47 : Cert :=
  .leaf [0,1,8] [10,3,4,5,6,9] [1,8,0,4,5,6,9,0,1,3,3]

def c48 : Cert :=
  .leaf [0,7,8,2,3,11,5,12] [10,4,6,1] [7,10,3,11,6,12,1,8,2,0,4,5]

def c49 : Cert :=
  .leaf [0,1,12] [10,3,4,5,6,9] [1,12,0,4,5,6,9,0,0,3,3]

def c50 : Cert :=
  .split 1 0 c41 (.split 1 3 c42 (.split 1 4 c43 (.split 1 5 c44 (.split 1 6 c45 (.split 1 7 c46 (.split 1 8 c47 (.split 1 10 c48 (.split 1 11 (.leaf [0,7,8,2,3,5,12] [10,4,6,1,11] [7,11,3,5,6,12,1,8,2,0,4,4]) (.split 1 12 c49 (.dead 1))))))))))

def c51 : Cert :=
  .leaf [0,1,2,3,11,5,12] [10,4,6] [1,2,3,11,6,12,10,0,0,0,4,5]

def c52 : Cert :=
  .leaf [0,1,2,3,5,12] [10,4,6,11] [1,2,3,5,6,12,11,0,0,0,4,4]

def c53 : Cert :=
  .leaf [0,1,2,3,11,5] [10,4,6,12] [1,2,3,11,6,0,12,0,0,0,4,5,6]

def c54 : Cert :=
  .split 6 2 c25 (.split 6 3 c36 (.split 6 4 c37 (.split 6 5 c38 (.split 6 7 c39 (.split 6 8 c40 (.split 6 9 c50 (.split 6 10 c51 (.split 6 11 c52 (.split 6 12 c53 (.dead 6))))))))))

def c55 : Cert :=
  .leaf [0,1,9,3,6] [10,4,5,12,7,8,2] [1,9,10,6,5,12,0,8,2,3,4,0,7]

def c56 : Cert :=
  .leaf [0,1,9,11,4,5,6] [10,3,7,8,2] [1,9,3,7,5,6,0,8,2,11,3,4]

def c57 : Cert :=
  .split 9 0 c26 (.split 9 1 c27 (.split 9 4 c28 (.split 9 5 c29 (.split 9 6 c30 (.split 9 7 c31 (.split 9 8 c32 (.split 9 10 c33 (.split 9 11 c56 (.split 9 12 c35 (.dead 9))))))))))

def c58 : Cert :=
  .split 1 0 c41 (.split 1 3 c42 (.split 1 4 c43 (.split 1 5 c44 (.split 1 6 c45 (.split 1 7 c46 (.split 1 8 c47 (.split 1 10 c48 (.split 1 11 (.leaf [0,1,11,4,5,6] [10,3,7,8,2] [1,11,3,7,5,6,0,8,2,0,3,4]) (.split 1 12 c49 (.dead 1))))))))))

def c59 : Cert :=
  .leaf [0,1,2,3,7] [10,4,5,6,11] [1,2,3,7,5,6,11,1,0,0,4,4]

def c60 : Cert :=
  .split 6 2 c25 (.split 6 3 c57 (.split 6 4 c37 (.split 6 5 c38 (.split 6 7 c39 (.split 6 8 c40 (.split 6 9 c58 (.split 6 10 c51 (.split 6 11 c59 (.split 6 12 c53 (.dead 6))))))))))

def c61 : Cert :=
  .leaf [0,7] [10,3,4,5,6,1,2] [7,2,3,4,5,6,1,0,0,0,3]

def c62 : Cert :=
  .leaf [0,1,9,3,8] [10,4,5,12,7,2] [1,9,10,8,5,12,0,2,1,3,4,0,7]

def c63 : Cert :=
  .leaf [0,7,3,11,5,12] [10,4,6,1,2] [7,2,10,11,6,12,1,3,0,0,4,5]

def c64 : Cert :=
  .leaf [0,7,5,12] [10,3,4,6,1,2] [7,2,3,4,6,12,1,5,0,0,3]

def c65 : Cert :=
  .leaf [0,7,6] [10,3,8,1,2] [7,2,3,8,0,0,0,6,1,0,3]

def c66 : Cert :=
  .leaf [0,7,9,3,11,5,12] [10,4,6,1,2] [7,2,10,11,6,12,1,9,0,3,4,5]

def c67 : Cert :=
  .leaf [0,7,11,5,12] [10,3,4,6,1,2] [7,2,3,4,6,12,1,11,0,0,3,5]

def c68 : Cert :=
  .leaf [0,7,12] [10,3,4,5,6,1,2] [7,2,3,4,5,6,1,12,0,0,3]

def c69 : Cert :=
  .split 7 0 c61 (.split 7 2 c62 (.split 7 3 c63 (.split 7 4 (.leaf [0,7,4,5,6] [10,3,8,1,2] [7,2,3,8,5,6,0,4,1,0,3]) (.split 7 5 c64 (.split 7 6 c65 (.split 7 9 c66 (.split 7 10 (.leaf [0,1,2,3,8] [10,4,5,12,7] [1,2,3,8,5,12,0,10,1,0,4,0,7]) (.split 7 11 c67 (.split 7 12 c68 (.dead 7))))))))))

def c70 : Cert :=
  .leaf [0,1,9,3] [10,4,5,12,7,8,2] [1,9,10,9,5,12,0,8,2,3,4,0,7]

def c71 : Cert :=
  .leaf [0,1,2,4,5,6] [10,3] [1,2,4,10,5,6,0,0,0,0,3]

def c72 : Cert :=
  .leaf [0,7,8,2,4,5] [10,3,12,6,1,9] [7,9,4,12,5,0,1,8,2,3,3,0,6]

def c73 : Cert :=
  .leaf [0,1,2,3,11,5,7] [10,4,6,12] [1,2,3,11,6,7,12,1,0,0,4,5,6]

def c74 : Cert :=
  .split 6 2 c25 (.split 6 3 c36 (.split 6 4 c37 (.split 6 5 c38 (.split 6 7 c39 (.split 6 8 c40 (.split 6 9 c50 (.split 6 10 c51 (.split 6 11 c52 (.split 6 12 c73 (.dead 6))))))))))

def c75 : Cert :=
  .split 6 2 c25 (.split 6 3 c57 (.split 6 4 c37 (.split 6 5 c38 (.split 6 7 c39 (.split 6 8 c40 (.split 6 9 c58 (.split 6 10 c51 (.split 6 11 c59 (.split 6 12 c73 (.dead 6))))))))))

def c76 : Cert :=
  .leaf [0,1,9,3,12] [10,4,5,7,8,2] [1,9,10,12,5,7,0,8,2,3,4]

def c77 : Cert :=
  .leaf [0,1,9,3,11,7] [10,4,5,8,2] [1,9,10,11,5,8,0,1,2,3,4,7]

def c78 : Cert :=
  .leaf [0,1,9,3,11,8] [10,4,5,12,7,2] [1,9,10,11,5,12,0,2,1,3,4,8,7]

def c79 : Cert :=
  .leaf [0,7,6] [10,3,11,8,1,2] [7,2,3,11,0,0,0,6,1,0,3,8]

def c80 : Cert :=
  .leaf [0,1,9,3,11] [10,4,5,12,7,8,2] [1,9,10,11,5,12,0,8,2,3,4,9,7]

def c81 : Cert :=
  .leaf [0,7,4,6] [10,3,11,5,12,8,1,2] [7,2,3,11,6,12,0,4,1,0,3,5,8]

def c82 : Cert :=
  .leaf [0,7,6] [10,3,4,5,12,8,1,2] [7,2,3,4,5,12,0,6,1,0,3,0,8]

def c83 : Cert :=
  .leaf [0,1,9,3,11] [10,4,5,12,8,2] [1,9,10,11,5,12,0,0,2,3,4,0,8]

def c84 : Cert :=
  .leaf [0,1,9,3,11] [10,4,5,12,8,2] [1,9,10,11,5,12,0,0,2,3,4,1,8]

def c85 : Cert :=
  .leaf [0,1,9,3,11] [10,4,5,12,8,2] [1,9,10,11,5,12,0,0,2,3,4,3,8]

def c86 : Cert :=
  .leaf [0,1,9,3,11,6] [10,4,5,12,8,2] [1,9,10,11,5,12,0,0,2,3,4,6,8]

def c87 : Cert :=
  .leaf [0,1,9,3,11,7] [10,4,5,12,8,2] [1,9,10,11,5,12,0,1,2,3,4,7,8]

def c88 : Cert :=
  .leaf [0,1,9,3] [10,4,5,12,8,2] [1,9,10,0,5,12,0,0,2,3,4,0,8]

def c89 : Cert :=
  .leaf [0,1,9,3] [10,4,5,12,8,2] [1,9,10,1,5,12,0,0,2,3,4,0,8]

def c90 : Cert :=
  .leaf [0,1,2,3,11,8] [10,4,5,6] [1,2,3,11,5,6,5,0,1,0,4,8]

def c91 : Cert :=
  .split 6 2 c25 (.split 6 3 c36 (.split 6 4 c37 (.split 6 5 c90 (.split 6 7 c39 (.split 6 8 c40 (.split 6 9 c50 (.split 6 10 c51 (.split 6 11 c52 (.split 6 12 c53 (.dead 6))))))))))

def c92 : Cert :=
  .leaf [0,1,9,3,6] [10,4,5,12,8,2] [1,9,10,6,5,12,0,0,2,3,4,0,8]

def c93 : Cert :=
  .leaf [0,1,9,3,7] [10,4,5,12,8,2] [1,9,10,7,5,12,0,1,2,3,4,0,8]

def c94 : Cert :=
  .leaf [0,1,9] [10,3,4,5,12,8,2] [1,9,3,4,5,12,0,0,2,0,3,0,8]

def c95 : Cert :=
  .leaf [0,1,9,5,6] [10,3,8,2] [1,9,3,8,0,6,0,0,2,5,3]

def c96 : Cert :=
  .leaf [0,1,9,7] [10,3,4,5,12,8,2] [1,9,3,4,5,12,0,1,2,7,3,0,8]

def c97 : Cert :=
  .leaf [0,1,2,3,11,5,12] [10,4,6,9,8] [1,2,3,11,6,12,9,0,4,8,4,5]

def c98 : Cert :=
  .leaf [0,1,2,3,8] [10,4,5,6,11] [1,2,3,8,5,6,11,0,1,0,4,4]

def c99 : Cert :=
  .leaf [0,1,9,11,4,5,6] [10,3,8,2] [1,9,3,8,5,6,0,0,2,11,3,4]

def c100 : Cert :=
  .leaf [0,1,9,12] [10,3,8,2] [1,9,3,8,0,0,0,0,2,12,3]

def c101 : Cert :=
  .leaf [0,1,9,3] [10,4,5,12,8,2] [1,9,10,9,5,12,0,0,2,3,4,0,8]

def c102 : Cert :=
  .leaf [0,1,2,3,11,5,8] [10,4,6,12] [1,2,3,11,6,8,12,0,1,0,4,5,6]

def c103 : Cert :=
  .split 6 2 c25 (.split 6 3 c36 (.split 6 4 c37 (.split 6 5 c90 (.split 6 7 c39 (.split 6 8 c40 (.split 6 9 c50 (.split 6 10 c51 (.split 6 11 c52 (.split 6 12 c102 (.dead 6))))))))))

def c104 : Cert :=
  .leaf [0,1,9,3,12] [10,4,5,8,2] [1,9,10,12,5,8,0,0,2,3,4]

def c105 : Cert :=
  .leaf [0,1,9,3,11] [10,4,5,12,8,2] [1,9,10,11,5,12,0,0,2,3,4,9,8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c106 : Cert :=
  .split 12 7 (.split 2 0 c0 (.split 2 1 (.leaf [0,1,2] [10,3,4,5,12,7,8] [1,2,1,4,5,12,0,8,4,0,3,0,7]) (.split 2 4 (.split 11 0 c17 (.split 11 1 c18 (.split 11 2 c19 (.split 11 3 c20 (.split 11 6 c21 (.split 11 7 (.split 5 0 (.split 3 0 c22 (.split 3 1 c23 (.split 3 2 c24 (.split 3 5 c54 (.split 3 6 c55 (.split 3 7 c60 (.split 3 8 c69 (.split 3 9 c70 (.split 3 10 c71 (.split 3 12 c72 (.dead 3))))))))))) (.split 5 1 c2 (.split 5 2 (.leaf [0,1,9,3,11,7] [10,4,5,2] [1,9,10,11,5,2,0,1,0,3,4,7]) (.split 5 3 c3 (.split 5 4 (.leaf [0,1,2,3,11,7] [10,4,5] [1,2,3,11,5,4,0,1,0,0,4,7]) (.split 5 7 (.split 3 0 c22 (.split 3 1 c23 (.split 3 2 c24 (.split 3 5 c74 (.split 3 6 c55 (.split 3 7 c75 (.split 3 8 c69 (.split 3 9 c70 (.split 3 10 c71 (.split 3 12 c76 (.dead 3))))))))))) (.split 5 8 c77 (.split 5 9 c6 (.split 5 10 (.leaf [0,1,2,3,11,7] [10,4,5] [1,2,3,11,5,10,0,1,0,0,4,7]) (.split 5 11 c7 (.dead 5))))))))))) (.split 11 8 (.split 7 0 c61 (.split 7 2 c78 (.split 7 3 c63 (.split 7 4 (.leaf [0,7,4,5,6] [10,3,11,8,1,2] [7,2,3,11,5,6,0,4,1,0,3,8]) (.split 7 5 c64 (.split 7 6 c79 (.split 7 9 c66 (.split 7 10 (.leaf [0,1,2,3,11,8] [10,4,5,12,7] [1,2,3,11,5,12,0,10,1,0,4,8,7]) (.split 7 11 c67 (.split 7 12 c68 (.dead 7))))))))))) (.split 11 9 c80 (.split 11 10 c1 (.split 11 12 c8 (.dead 11))))))))))) (.split 2 5 c10 (.split 2 6 (.leaf [0,1,2,6] [10,3,4,5,12,7,8] [1,2,6,4,5,12,0,8,4,0,3,0,7]) (.split 2 7 c12 (.split 2 8 c13 (.split 2 9 (.leaf [0,1,2,9] [10,3,4,5,12,7,8] [1,2,9,4,5,12,0,8,4,2,3,0,7]) (.split 2 11 c14 (.split 2 12 c15 (.dead 2))))))))))) (.split 12 8 (.split 2 0 c0 (.split 2 1 (.leaf [0,1,2] [10,3,4,5,12,8] [1,2,1,4,5,12,0,0,4,0,3,0,8]) (.split 2 4 (.split 7 0 c61 (.split 7 2 (.leaf [0,7,2,4,6] [10,3,11,5,12,8,1,9] [7,9,4,11,6,12,0,2,1,3,3,5,8]) (.split 7 3 c63 (.split 7 4 c81 (.split 7 5 c64 (.split 7 6 c82 (.split 7 9 c66 (.split 7 10 (.split 11 0 c83 (.split 11 1 c84 (.split 11 2 c19 (.split 11 3 c85 (.split 11 6 c86 (.split 11 7 c87 (.split 11 8 (.split 5 0 (.split 3 0 c88 (.split 3 1 c89 (.split 3 2 c24 (.split 3 5 c91 (.split 3 6 c92 (.split 3 7 c93 (.split 3 8 (.split 9 0 c94 (.split 9 1 c27 (.split 9 4 c28 (.split 9 5 c95 (.split 9 6 c30 (.split 9 7 c96 (.split 9 8 (.split 6 2 c25 (.split 6 3 c32 (.split 6 4 c37 (.split 6 5 c90 (.split 6 7 c39 (.split 6 8 c40 (.split 6 9 c97 (.split 6 10 c51 (.split 6 11 c98 (.split 6 12 c53 (.dead 6))))))))))) (.split 9 10 c33 (.split 9 11 c99 (.split 9 12 c100 (.dead 9))))))))))) (.split 3 9 c101 (.split 3 10 c71 (.split 3 12 c72 (.dead 3))))))))))) (.split 5 1 c2 (.split 5 2 (.leaf [0,1,9,3,11,8] [10,4,5,2] [1,9,10,11,5,2,0,0,1,3,4,8]) (.split 5 3 c3 (.split 5 4 (.leaf [0,1,2,3,11,8] [10,4,5] [1,2,3,11,5,4,0,0,1,0,4,8]) (.split 5 7 (.leaf [0,1,2,3,11,8] [10,4,5,7] [1,2,3,11,5,7,0,10,1,0,4,8]) (.split 5 8 (.split 3 0 c88 (.split 3 1 c89 (.split 3 2 c24 (.split 3 5 c103 (.split 3 6 c92 (.split 3 7 c93 (.split 3 8 (.split 9 0 c94 (.split 9 1 c27 (.split 9 4 c28 (.split 9 5 c95 (.split 9 6 c30 (.split 9 7 c96 (.split 9 8 (.split 6 2 c25 (.split 6 3 c32 (.split 6 4 c37 (.split 6 5 c90 (.split 6 7 c39 (.split 6 8 c40 (.split 6 9 c97 (.split 6 10 c51 (.split 6 11 c98 (.split 6 12 c102 (.dead 6))))))))))) (.split 9 10 c33 (.split 9 11 c99 (.split 9 12 c100 (.dead 9))))))))))) (.split 3 9 c101 (.split 3 10 c71 (.split 3 12 c104 (.dead 3))))))))))) (.split 5 9 c6 (.split 5 10 (.leaf [0,1,2,3,11,8] [10,4,5] [1,2,3,11,5,10,0,0,1,0,4,8]) (.split 5 11 c7 (.dead 5))))))))))) (.split 11 9 c105 (.split 11 10 c1 (.split 11 12 c8 (.dead 11))))))))))) (.split 7 11 c67 (.split 7 12 c68 (.dead 7))))))))))) (.split 2 5 c10 (.split 2 6 (.leaf [0,1,2,6] [10,3,4,5,12,8] [1,2,6,4,5,12,0,0,4,0,3,0,8]) (.split 2 7 c12 (.split 2 8 c13 (.split 2 9 (.leaf [0,1,2,9] [10,3,4,5,12,8] [1,2,9,4,5,12,0,0,4,2,3,0,8]) (.split 2 11 c14 (.split 2 12 c15 (.dead 2))))))))))) (.split 12 9 (.leaf [0,7,8,4,6] [10,3,11,5,12,9] [7,0,0,11,6,12,0,8,4,3,3,5,9]) (.split 12 10 (.leaf [0,7,8,4,6] [10,3,11,5,12] [7,0,0,11,6,12,0,8,4,0,3,5,10]) (.split 12 11 (.leaf [0,7,8,4,6] [10,3,11,5,12] [7,0,0,11,6,12,0,8,4,0,3,5,11]) (.dead 12)))))

def c107 : Cert :=
  .leaf [0,7,8,6] [10,3,4,5,12,1,2] [7,2,3,4,5,12,0,8,6,0,3,0,1]

def c108 : Cert :=
  .leaf [0,7,8,6] [10,3,4,5,12,2] [7,0,3,4,5,12,0,8,6,0,3,0,2]

def c109 : Cert :=
  .leaf [0,7,8,6] [10,3,4,5,12] [7,0,0,4,5,12,0,8,6,0,3,0,3]

def c110 : Cert :=
  .leaf [0,7,8,6] [10,3,4,5,12] [7,0,0,4,5,12,0,8,6,0,3,0,5]

def c111 : Cert :=
  .split 6 2 c25 (.split 6 3 (.leaf [0,1,2] [10,3,4,5,6] [1,2,1,4,5,6,3,0,0,0,3]) (.split 6 4 c37 (.split 6 5 (.leaf [0,1,2] [10,3,4,5,6] [1,2,1,4,5,6,5,0,0,0,3]) (.split 6 7 c39 (.split 6 8 c40 (.split 6 9 (.leaf [0,1,2] [10,3,4,5,6,9] [1,2,1,4,5,6,9,0,0,3,3]) (.split 6 10 c51 (.split 6 11 (.leaf [0,1,2] [10,3,4,5,6,11] [1,2,1,4,5,6,11,0,0,0,3,4]) (.split 6 12 (.leaf [0,1,2] [10,3,4,5,6,12] [1,2,1,4,5,6,12,0,0,0,3,0,6]) (.dead 6))))))))))

def c112 : Cert :=
  .leaf [0,7,8,2,4] [10,3,11,5,6,1,9] [7,9,4,11,0,6,1,8,2,3,3,5]

def c113 : Cert :=
  .leaf [0,7,8,6] [10,3,11,2] [7,0,3,11,0,0,0,8,6,0,3,2]

def c114 : Cert :=
  .leaf [0,7,8,6] [10,3,2] [7,0,3,2,0,0,0,8,6,0,3]

def c115 : Cert :=
  .leaf [0,1,2,6] [10,3] [1,2,6,10,0,0,0,0,0,0,3]

def c116 : Cert :=
  .leaf [0,1,9] [10,3,4,5,12,7,8,2] [1,9,3,4,5,12,0,8,2,0,3,0,7]

def c117 : Cert :=
  .leaf [0,1,9,5,6] [10,3,11,7,8,2] [1,9,3,11,0,6,0,8,2,5,3,7]

def c118 : Cert :=
  .leaf [0,1,2,3,11,5,12] [10,4,6,9,7,8] [1,2,3,11,6,12,9,8,6,7,4,5]

def c119 : Cert :=
  .leaf [0,1,2,3,12] [10,4,5,6,11] [1,2,3,12,5,6,11,0,0,0,4,4]

def c120 : Cert :=
  .split 6 2 c25 (.split 6 3 c31 (.split 6 4 c37 (.split 6 5 c38 (.split 6 7 c39 (.split 6 8 c40 (.split 6 9 c118 (.split 6 10 c51 (.split 6 11 c119 (.split 6 12 c53 (.dead 6))))))))))

def c121 : Cert :=
  .leaf [0,7,2,3,11,5,12] [10,4,6,1,9,8] [7,9,3,11,6,12,1,2,1,8,4,5]

def c122 : Cert :=
  .leaf [0,7,8,2,3,12] [10,4,5,6,1,9,11] [7,9,3,12,5,6,1,8,2,11,4,4]

def c123 : Cert :=
  .leaf [0,1,9,12] [10,3,11,7,8,2] [1,9,3,11,0,0,0,8,2,12,3,7]

def c124 : Cert :=
  .leaf [0,1,2,6] [10,3,11] [1,2,6,11,0,0,0,0,0,0,3,10]

def c125 : Cert :=
  .leaf [0,7,8,2,3,11,12] [10,4,5,6,1,9] [7,9,3,11,5,6,1,8,2,5,4,12]

def c126 : Cert :=
  .leaf [0,1,2,3,11,12] [10,4,5,6] [1,2,3,11,5,6,5,0,0,0,4,12]

def c127 : Cert :=
  .split 6 2 c25 (.split 6 3 c31 (.split 6 4 c37 (.split 6 5 c126 (.split 6 7 c39 (.split 6 8 c40 (.split 6 9 c118 (.split 6 10 c51 (.split 6 11 (.leaf [0,1,9,7] [10,3,4,5,6,11] [1,9,0,4,5,6,11,1,0,7,3,4]) (.split 6 12 c53 (.dead 6))))))))))

def c128 : Cert :=
  .leaf [0,7,8,2,3,11,5] [10,4,6,1,9,12] [7,9,3,11,6,0,1,8,2,12,4,5,6]

def c129 : Cert :=
  .leaf [0,7,8,2,6] [10,3,4,5,1,9] [7,9,6,4,5,1,0,8,2,3,3]

def c130 : Cert :=
  .leaf [0,7,8,6] [10,3,4,5,2] [7,0,3,4,5,2,0,8,6,0,3]

def c131 : Cert :=
  .leaf [0,1,2,6] [10,3,4,5] [1,2,6,4,5,3,0,0,0,0,3]

def c132 : Cert :=
  .leaf [0,1,2,6] [10,3,4,5] [1,2,6,4,5,4,0,0,0,0,3]

def c133 : Cert :=
  .leaf [0,1,2,6] [10,3,4,5,9] [1,2,6,4,5,9,0,0,0,3,3]

def c134 : Cert :=
  .leaf [0,1,2,6] [10,3,4,5] [1,2,6,4,5,10,0,0,0,0,3]

def c135 : Cert :=
  .leaf [0,1,2,6] [10,3,4,5,11] [1,2,6,4,5,11,0,0,0,0,3,4]

def c136 : Cert :=
  .leaf [0,1,2,3,11,5,12] [10,4,6,9,8] [1,2,3,11,6,12,9,0,6,8,4,5]

def c137 : Cert :=
  .split 6 2 c25 (.split 6 3 c32 (.split 6 4 c37 (.split 6 5 c126 (.split 6 7 c39 (.split 6 8 c40 (.split 6 9 c136 (.split 6 10 c51 (.split 6 11 (.leaf [0,1,9,8] [10,3,4,5,6,11] [1,9,0,4,5,6,11,0,1,8,3,4]) (.split 6 12 c53 (.dead 6))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c138 : Cert :=
  .split 7 2 (.split 5 0 (.split 11 0 c17 (.split 11 1 c18 (.split 11 2 c113 (.split 11 3 c20 (.split 11 6 c21 (.split 11 7 (.split 3 0 c22 (.split 3 1 c23 (.split 3 2 c114 (.split 3 5 c54 (.split 3 6 c55 (.split 3 7 c60 (.split 3 8 c62 (.split 3 9 c70 (.split 3 10 c115 (.split 3 12 (.split 9 0 c116 (.split 9 1 c27 (.split 9 4 c28 (.split 9 5 c117 (.split 9 6 c30 (.split 9 7 c120 (.split 9 8 c121 (.split 9 10 c33 (.split 9 11 c122 (.split 9 12 c123 (.dead 9))))))))))) (.dead 3))))))))))) (.split 11 8 c78 (.split 11 9 c80 (.split 11 10 c124 (.split 11 12 (.split 9 0 c116 (.split 9 1 c27 (.split 9 4 c28 (.split 9 5 c125 (.split 9 6 c30 (.split 9 7 c127 (.split 9 8 c121 (.split 9 10 c33 (.split 9 11 (.split 3 0 c22 (.split 3 1 c23 (.split 3 2 c114 (.split 3 5 c34 (.split 3 6 c55 (.split 3 7 c56 (.split 3 8 c62 (.split 3 9 c70 (.split 3 10 c115 (.split 3 12 c122 (.dead 3))))))))))) (.split 9 12 c128 (.dead 9))))))))))) (.dead 11))))))))))) (.split 5 1 c129 (.split 5 2 c130 (.split 5 3 c131 (.split 5 4 c132 (.split 5 7 (.split 11 0 c17 (.split 11 1 c18 (.split 11 2 c113 (.split 11 3 c20 (.split 11 6 c21 (.split 11 7 (.split 3 0 c22 (.split 3 1 c23 (.split 3 2 c114 (.split 3 5 c74 (.split 3 6 c55 (.split 3 7 c75 (.split 3 8 c62 (.split 3 9 c70 (.split 3 10 c115 (.split 3 12 c76 (.dead 3))))))))))) (.split 11 8 c78 (.split 11 9 c80 (.split 11 10 c124 (.split 11 12 c4 (.dead 11))))))))))) (.split 5 8 (.leaf [0,7,2,6] [10,3,4,5,8,1,9] [7,9,6,4,5,8,0,2,1,3,3]) (.split 5 9 c133 (.split 5 10 c134 (.split 5 11 c135 (.dead 5))))))))))) (.split 7 3 c63 (.split 7 4 (.leaf [0,1,2,6] [10,3,4,5,12,7] [1,2,6,4,5,12,0,4,0,0,3,0,7]) (.split 7 5 c64 (.split 7 6 (.split 5 0 (.split 11 0 c17 (.split 11 1 c18 (.split 11 2 c113 (.split 11 3 c20 (.split 11 6 c21 (.split 11 7 (.split 3 0 c22 (.split 3 1 c23 (.split 3 2 c114 (.split 3 5 c54 (.split 3 6 c55 (.split 3 7 c60 (.split 3 8 c65 (.split 3 9 c70 (.split 3 10 c115 (.split 3 12 (.split 9 0 c116 (.split 9 1 c27 (.split 9 4 c28 (.split 9 5 c117 (.split 9 6 c30 (.split 9 7 c120 (.split 9 8 (.split 6 2 c25 (.split 6 3 c32 (.split 6 4 c37 (.split 6 5 c38 (.split 6 7 c39 (.split 6 8 c40 (.split 6 9 c136 (.split 6 10 c51 (.split 6 11 c119 (.split 6 12 c53 (.dead 6))))))))))) (.split 9 10 c33 (.split 9 11 c122 (.split 9 12 c123 (.dead 9))))))))))) (.dead 3))))))))))) (.split 11 8 c79 (.split 11 9 c80 (.split 11 10 c124 (.split 11 12 (.split 9 0 c116 (.split 9 1 c27 (.split 9 4 c28 (.split 9 5 c125 (.split 9 6 c30 (.split 9 7 c127 (.split 9 8 c137 (.split 9 10 c33 (.split 9 11 (.split 3 0 c22 (.split 3 1 c23 (.split 3 2 c114 (.split 3 5 c34 (.split 3 6 c55 (.split 3 7 c56 (.split 3 8 c65 (.split 3 9 c70 (.split 3 10 c115 (.split 3 12 c122 (.dead 3))))))))))) (.split 9 12 c128 (.dead 9))))))))))) (.dead 11))))))))))) (.split 5 1 c129 (.split 5 2 c130 (.split 5 3 c131 (.split 5 4 c132 (.split 5 7 (.split 11 0 c17 (.split 11 1 c18 (.split 11 2 c113 (.split 11 3 c20 (.split 11 6 c21 (.split 11 7 (.split 3 0 c22 (.split 3 1 c23 (.split 3 2 c114 (.split 3 5 c74 (.split 3 6 c55 (.split 3 7 c75 (.split 3 8 c65 (.split 3 9 c70 (.split 3 10 c115 (.split 3 12 c76 (.dead 3))))))))))) (.split 11 8 c79 (.split 11 9 c80 (.split 11 10 c124 (.split 11 12 c4 (.dead 11))))))))))) (.split 5 8 (.leaf [0,7,6] [10,3,4,5,8,1,2] [7,2,3,4,5,8,0,6,1,0,3]) (.split 5 9 c133 (.split 5 10 c134 (.split 5 11 c135 (.dead 5))))))))))) (.split 7 9 c66 (.split 7 10 (.leaf [0,1,2,6] [10,3,4,5,12,7] [1,2,6,4,5,12,0,10,0,0,3,0,7]) (.split 7 11 c67 (.split 7 12 c68 (.dead 7)))))))))

def c139 : Cert :=
  .split 6 2 c25 (.split 6 3 (.leaf [0,1,2,9] [10,3,4,5,6] [1,2,9,4,5,6,3,0,0,2,3]) (.split 6 4 c37 (.split 6 5 (.leaf [0,1,2,9] [10,3,4,5,6] [1,2,9,4,5,6,5,0,0,2,3]) (.split 6 7 c39 (.split 6 8 c40 (.split 6 9 (.split 1 0 c41 (.split 1 3 c42 (.split 1 4 c43 (.split 1 5 c44 (.split 1 6 c45 (.split 1 7 c46 (.split 1 8 c47 (.split 1 10 c48 (.split 1 11 (.leaf [0,7,8,2,9] [10,3,4,5,6,1,11] [7,11,9,4,5,6,1,8,2,2,3,4]) (.split 1 12 c49 (.dead 1))))))))))) (.split 6 10 c51 (.split 6 11 (.leaf [0,1,2,9] [10,3,4,5,6,11] [1,2,9,4,5,6,11,0,0,2,3,4]) (.split 6 12 (.leaf [0,1,2,9] [10,3,4,5,6,12] [1,2,9,4,5,6,12,0,0,2,3,0,6]) (.dead 6))))))))))

def c140 : Cert :=
  .leaf [0,1,9,5,6] [10,3,11,8,2] [1,9,3,11,0,6,0,0,2,5,3,8]

def c141 : Cert :=
  .leaf [0,7,8,6] [10,3,4,5,12,9] [7,0,0,4,5,12,0,8,6,3,3,0,9]

def c142 : Cert :=
  .leaf [0,7,8,6] [10,3,4,5,12] [7,0,0,4,5,12,0,8,6,0,3,0,10]

def c143 : Cert :=
  .leaf [0,7,8,6] [10,3,4,5,12,11] [7,0,0,4,5,12,0,8,6,0,3,4,11]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c144 : Cert :=
  .split 12 7 (.split 2 0 c0 (.split 2 1 c111 (.split 2 4 c112 (.split 2 5 c10 (.split 2 6 (.split 7 0 c61 c138) (.split 2 7 c12 (.split 2 8 c13 (.split 2 9 c139 (.split 2 11 c14 (.split 2 12 c15 (.dead 2))))))))))) (.split 12 8 (.split 2 0 c0 (.split 2 1 c111 (.split 2 4 c112 (.split 2 5 c10 (.split 2 6 (.split 7 0 c61 (.split 7 2 (.leaf [0,7,2,6] [10,3,4,5,12,8,1,9] [7,9,6,4,5,12,0,2,1,3,3,0,8]) (.split 7 3 c63 (.split 7 4 c81 (.split 7 5 c64 (.split 7 6 c82 (.split 7 9 c66 (.split 7 10 (.split 5 0 (.split 11 0 c83 (.split 11 1 c84 (.split 11 2 c113 (.split 11 3 c85 (.split 11 6 c86 (.split 11 7 c87 (.split 11 8 (.split 3 0 c88 (.split 3 1 c89 (.split 3 2 c114 (.split 3 5 c91 (.split 3 6 c92 (.split 3 7 c93 (.split 3 8 (.split 9 0 c94 (.split 9 1 c27 (.split 9 4 c28 (.split 9 5 c95 (.split 9 6 c30 (.split 9 7 c96 (.split 9 8 (.split 6 2 c25 (.split 6 3 c32 (.split 6 4 c37 (.split 6 5 c90 (.split 6 7 c39 (.split 6 8 c40 (.split 6 9 c136 (.split 6 10 c51 (.split 6 11 c98 (.split 6 12 c53 (.dead 6))))))))))) (.split 9 10 c33 (.split 9 11 c99 (.split 9 12 c100 (.dead 9))))))))))) (.split 3 9 c101 (.split 3 10 c115 (.split 3 12 (.split 9 0 c94 (.split 9 1 c27 (.split 9 4 c28 (.split 9 5 c140 (.split 9 6 c30 (.split 9 7 c96 (.split 9 8 (.split 6 2 c25 (.split 6 3 c32 (.split 6 4 c37 (.split 6 5 c90 (.split 6 7 c39 (.split 6 8 c40 (.split 6 9 c136 (.split 6 10 c51 (.split 6 11 c119 (.split 6 12 c53 (.dead 6))))))))))) (.split 9 10 c33 (.split 9 11 c122 (.split 9 12 c128 (.dead 9))))))))))) (.dead 3))))))))))) (.split 11 9 c105 (.split 11 10 c124 (.split 11 12 (.split 9 0 c94 (.split 9 1 c27 (.split 9 4 c28 (.split 9 5 c125 (.split 9 6 c30 (.split 9 7 c96 (.split 9 8 c137 (.split 9 10 c33 (.split 9 11 (.split 3 0 c88 (.split 3 1 c89 (.split 3 2 c114 (.split 3 5 c34 (.split 3 6 c92 (.split 3 7 c56 (.split 3 8 c99 (.split 3 9 c101 (.split 3 10 c115 (.split 3 12 c122 (.dead 3))))))))))) (.split 9 12 c128 (.dead 9))))))))))) (.dead 11))))))))))) (.split 5 1 c129 (.split 5 2 c130 (.split 5 3 c131 (.split 5 4 c132 (.split 5 7 (.leaf [0,1,2,6] [10,3,4,5,7] [1,2,6,4,5,7,0,10,0,0,3]) (.split 5 8 (.split 11 0 c83 (.split 11 1 c84 (.split 11 2 c113 (.split 11 3 c85 (.split 11 6 c86 (.split 11 7 c77 (.split 11 8 (.split 3 0 c88 (.split 3 1 c89 (.split 3 2 c114 (.split 3 5 c103 (.split 3 6 c92 (.split 3 7 c93 (.split 3 8 (.split 9 0 c94 (.split 9 1 c27 (.split 9 4 c28 (.split 9 5 c95 (.split 9 6 c30 (.split 9 7 c96 (.split 9 8 (.split 6 2 c25 (.split 6 3 c32 (.split 6 4 c37 (.split 6 5 c90 (.split 6 7 c39 (.split 6 8 c40 (.split 6 9 c136 (.split 6 10 c51 (.split 6 11 c98 (.split 6 12 c102 (.dead 6))))))))))) (.split 9 10 c33 (.split 9 11 c99 (.split 9 12 c100 (.dead 9))))))))))) (.split 3 9 c101 (.split 3 10 c115 (.split 3 12 c104 (.dead 3))))))))))) (.split 11 9 c105 (.split 11 10 c124 (.split 11 12 c5 (.dead 11))))))))))) (.split 5 9 c133 (.split 5 10 c134 (.split 5 11 c135 (.dead 5))))))))))) (.split 7 11 c67 (.split 7 12 c68 (.dead 7))))))))))) (.split 2 7 c12 (.split 2 8 c13 (.split 2 9 c139 (.split 2 11 c14 (.split 2 12 c15 (.dead 2))))))))))) (.split 12 9 c141 (.split 12 10 c142 (.split 12 11 c143 (.dead 12)))))

def c145 : Cert :=
  .leaf [0,1,9,3,11] [10,4,5,12,2] [1,9,10,11,5,12,0,0,0,3,4,0,2]

def c146 : Cert :=
  .leaf [0,1,9,3,11] [10,4,5,12,2] [1,9,10,11,5,12,0,0,0,3,4,1,2]

def c147 : Cert :=
  .leaf [0,1,9] [10,3,4,5,12,2] [1,9,3,4,5,12,0,0,0,0,3,0,2]

def c148 : Cert :=
  .leaf [0,1,9,5,6] [10,3,11,2] [1,9,3,11,0,6,0,0,0,5,3,2]

def c149 : Cert :=
  .leaf [0,1,9,7] [10,3,4,5,12,2] [1,9,3,4,5,12,0,1,0,7,3,0,2]

def c150 : Cert :=
  .leaf [0,1,9,8] [10,3,4,5,12,2] [1,9,3,4,5,12,0,0,1,8,3,0,2]

def c151 : Cert :=
  .leaf [0,1,9,3] [10,4,5,12,2] [1,9,10,0,5,12,0,0,0,3,4,0,2]

def c152 : Cert :=
  .leaf [0,1,9,3] [10,4,5,12,2] [1,9,10,1,5,12,0,0,0,3,4,0,2]

def c153 : Cert :=
  .leaf [0,1,9,11,4,5,6] [10,3,2] [1,9,3,2,5,6,0,0,0,11,3,4]

def c154 : Cert :=
  .leaf [0,1,9,3,6] [10,4,5,12,2] [1,9,10,6,5,12,0,0,0,3,4,0,2]

def c155 : Cert :=
  .leaf [0,1,9,3,11,6] [10,4,5,12,2] [1,9,10,11,5,12,0,0,0,3,4,6,2]

def c156 : Cert :=
  .split 11 0 c145 (.split 11 1 c146 (.split 11 2 c148 (.split 11 3 (.leaf [0,1,2,6] [10,3,11] [1,2,6,11,0,0,0,0,0,0,3,3]) (.split 11 6 c155 (.split 11 7 c117 (.split 11 8 c140 (.split 11 9 (.leaf [0,1,2,6] [10,3,11,9] [1,2,6,11,0,0,0,0,0,3,3,9]) (.split 11 10 c124 (.split 11 12 c125 (.dead 11))))))))))

def c157 : Cert :=
  .split 3 0 c151 (.split 3 1 c152 (.split 3 2 c153 (.split 3 5 c34 (.split 3 6 c154 (.split 3 7 c56 (.split 3 8 c99 (.split 3 9 (.leaf [0,1,2,6] [10,3,9] [1,2,6,9,0,0,0,0,0,3,3]) (.split 3 10 c115 (.split 3 12 c122 (.dead 3))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c158 : Cert :=
  .split 2 4 (.split 12 1 (.leaf [0,7,8,2,4,6] [10,3,11,5,12,1,9] [7,9,4,11,6,12,0,8,2,3,3,5,1]) (.split 12 2 (.split 11 0 c145 (.split 11 1 c146 (.split 11 2 (.split 9 0 c147 (.split 9 1 c27 (.split 9 4 c28 (.split 9 5 c148 (.split 9 6 c30 (.split 9 7 c149 (.split 9 8 c150 (.split 9 10 c33 (.split 9 11 (.split 3 0 c151 (.split 3 1 c152 (.split 3 2 c153 (.split 3 5 c34 (.split 3 6 c154 (.split 3 7 c56 (.split 3 8 c99 (.split 3 9 (.leaf [0,1,2,4,5,6] [10,3,9] [1,2,4,9,5,6,0,0,0,3,3]) (.split 3 10 c71 (.split 3 12 c122 (.dead 3))))))))))) (.split 9 12 (.leaf [0,1,9,12] [10,3,11,2] [1,9,3,11,0,0,0,0,0,12,3,2]) (.dead 9))))))))))) (.split 11 3 (.leaf [0,1,2,4,5,6] [10,3,11] [1,2,4,11,5,6,0,0,0,0,3,3]) (.split 11 6 c155 (.split 11 7 (.leaf [0,1,2,4,5,6] [10,3,11,7,8] [1,2,4,11,5,6,0,8,10,0,3,7]) (.split 11 8 (.leaf [0,1,2,4,5,6] [10,3,11,8] [1,2,4,11,5,6,0,0,10,0,3,8]) (.split 11 9 (.leaf [0,1,2,4,5,6] [10,3,11,9] [1,2,4,11,5,6,0,0,0,3,3,9]) (.split 11 10 c1 (.split 11 12 c8 (.dead 11))))))))))) (.split 12 3 (.leaf [0,1,2,4,6] [10,3,11,5,12] [1,2,4,11,6,12,0,0,0,0,3,5,3]) (.split 12 4 c9 (.split 12 5 (.leaf [0,1,2,4,6] [10,3,11,5,12] [1,2,4,11,6,12,0,0,0,0,3,5,5]) (.split 12 7 (.leaf [0,1,2,4,6] [10,3,11,5,12,7,8] [1,2,4,11,6,12,0,8,10,0,3,5,7]) (.split 12 8 (.leaf [0,1,2,4,6] [10,3,11,5,12,8] [1,2,4,11,6,12,0,0,10,0,3,5,8]) (.split 12 9 (.leaf [0,1,2,4,6] [10,3,11,5,12,9] [1,2,4,11,6,12,0,0,0,3,3,5,9]) (.split 12 10 (.leaf [0,1,2,4,6] [10,3,11,5,12] [1,2,4,11,6,12,0,0,0,0,3,5,10]) (.split 12 11 (.leaf [0,1,2,4,6] [10,3,11,5,12] [1,2,4,11,6,12,0,0,0,0,3,5,11]) (.dead 12))))))))))) (.split 2 5 c10 (.split 2 6 (.split 12 1 (.leaf [0,7,8,2,6] [10,3,4,5,12,1,9] [7,9,6,4,5,12,0,8,2,3,3,0,1]) (.split 12 2 (.split 5 0 (.split 9 0 c147 (.split 9 1 c27 (.split 9 4 c28 (.split 9 5 c156 (.split 9 6 c30 (.split 9 7 c149 (.split 9 8 c150 (.split 9 10 c33 (.split 9 11 c157 (.split 9 12 c128 (.dead 9))))))))))) (.split 5 1 c129 (.split 5 2 (.split 9 0 c147 (.split 9 1 c27 (.split 9 4 c28 (.split 9 5 c156 (.split 9 6 c30 (.split 9 7 c149 (.split 9 8 c150 (.split 9 10 c33 (.split 9 11 c157 (.split 9 12 (.leaf [0,1,9,12] [10,3,4,5,2] [1,9,3,4,5,2,0,0,0,12,3]) (.dead 9))))))))))) (.split 5 3 c131 (.split 5 4 c132 (.split 5 7 (.leaf [0,1,2,6] [10,3,4,5,7,8] [1,2,6,4,5,7,0,8,10,0,3]) (.split 5 8 (.leaf [0,1,2,6] [10,3,4,5,8] [1,2,6,4,5,8,0,0,10,0,3]) (.split 5 9 c133 (.split 5 10 c134 (.split 5 11 c135 (.dead 5))))))))))) (.split 12 3 (.leaf [0,1,2,6] [10,3,4,5,12] [1,2,6,4,5,12,0,0,0,0,3,0,3]) (.split 12 4 c11 (.split 12 5 (.leaf [0,1,2,6] [10,3,4,5,12] [1,2,6,4,5,12,0,0,0,0,3,0,5]) (.split 12 7 (.leaf [0,1,2,6] [10,3,4,5,12,7,8] [1,2,6,4,5,12,0,8,10,0,3,0,7]) (.split 12 8 (.leaf [0,1,2,6] [10,3,4,5,12,8] [1,2,6,4,5,12,0,0,10,0,3,0,8]) (.split 12 9 (.leaf [0,1,2,6] [10,3,4,5,12,9] [1,2,6,4,5,12,0,0,0,3,3,0,9]) (.split 12 10 (.leaf [0,1,2,6] [10,3,4,5,12] [1,2,6,4,5,12,0,0,0,0,3,0,10]) (.split 12 11 (.leaf [0,1,2,6] [10,3,4,5,12,11] [1,2,6,4,5,12,0,0,0,0,3,4,11]) (.dead 12))))))))))) (.split 2 7 c12 (.split 2 8 c13 (.split 2 9 c139 (.split 2 11 c14 (.split 2 12 c15 (.dead 2))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c159 : Cert :=
  .split 8 3 (.leaf [0,7,8,3,11,5,12] [10,4,6,1,2] [7,2,10,11,6,12,1,8,3,0,4,5]) (.split 8 4 (.split 12 1 (.leaf [0,7,8,4,6] [10,3,11,5,12,1,2] [7,2,3,11,6,12,0,8,4,0,3,5,1]) (.split 12 2 (.leaf [0,7,8,4,6] [10,3,11,5,12,2] [7,0,3,11,6,12,0,8,4,0,3,5,2]) (.split 12 3 (.leaf [0,7,8,4,6] [10,3,11,5,12] [7,0,0,11,6,12,0,8,4,0,3,5,3]) (.split 12 4 c16 (.split 12 5 (.leaf [0,7,8,4,6] [10,3,11,5,12] [7,0,0,11,6,12,0,8,4,0,3,5,5]) c106))))) (.split 8 5 (.leaf [0,7,8,5,12] [10,3,4,6,1,2] [7,2,3,4,6,12,1,8,5,0,3]) (.split 8 6 (.split 4 0 (.split 12 1 c107 (.split 12 2 c108 (.split 12 3 c109 (.split 12 4 c16 (.split 12 5 c110 c144))))) (.split 4 1 (.leaf [0,7,8,6] [10,3,4,1,2] [7,2,3,4,1,0,0,8,6,0,3]) (.split 4 2 (.leaf [0,1,9,3,11,5,6] [10,4,2] [1,9,10,11,2,6,0,0,0,3,4,5]) (.split 4 3 (.leaf [0,7,8,6] [10,3,4] [7,0,0,4,3,0,0,8,6,0,3]) (.split 4 7 (.leaf [0,1,9,3,11,5,6] [10,4,7,8,2] [1,9,10,11,7,6,0,8,2,3,4,5]) (.split 4 8 (.leaf [0,1,9,3,11,5,6] [10,4,8,2] [1,9,10,11,8,6,0,0,2,3,4,5]) (.split 4 9 (.leaf [0,7,8,6] [10,3,4,9] [7,0,0,4,9,0,0,8,6,3,3]) (.split 4 10 (.leaf [0,1,2,3,11,5,6] [10,4] [1,2,3,11,10,6,0,0,0,0,4,5]) (.split 4 11 (.leaf [0,7,8,6] [10,3,4,11] [7,0,0,4,11,0,0,8,6,0,3,4]) (.split 4 12 (.split 12 1 c107 (.split 12 2 c108 (.split 12 3 c109 (.split 12 4 c16 (.split 12 5 c110 (.split 12 7 (.leaf [0,1,9,3,11,5,6] [10,4,12,7,8,2] [1,9,10,11,12,6,0,8,2,3,4,5,7]) (.split 12 8 (.leaf [0,1,9,3,11,5,6] [10,4,12,8,2] [1,9,10,11,12,6,0,0,2,3,4,5,8]) (.split 12 9 c141 (.split 12 10 c142 (.split 12 11 c143 (.dead 12))))))))))) (.dead 4))))))))))) (.split 8 7 (.leaf [0,7,8] [10,3,4,5,6,1,2] [7,2,3,4,5,6,1,8,7,0,3]) (.split 8 9 (.leaf [0,7,8,9,3,11,5,12] [10,4,6,1,2] [7,2,10,11,6,12,1,8,9,3,4,5]) (.split 8 10 (.split 2 0 c0 (.split 2 1 c111 c158)) (.split 8 11 (.leaf [0,7,8,11,5,12] [10,3,4,6,1,2] [7,2,3,4,6,12,1,8,11,0,3,5]) (.split 8 12 (.leaf [0,7,8,12] [10,3,4,5,6,1,2] [7,2,3,4,5,6,1,8,12,0,3]) (.dead 8)))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c160 : Cert :=
  .split 8 4 (.split 12 1 (.leaf [0,7,8,4,6] [10,3,11,5,12,1,2] [7,2,3,11,6,12,0,8,4,0,3,5,1]) (.split 12 2 (.leaf [0,7,8,4,6] [10,3,11,5,12,2] [7,0,3,11,6,12,0,8,4,0,3,5,2]) (.split 12 3 (.leaf [0,7,8,4,6] [10,3,11,5,12] [7,0,0,11,6,12,0,8,4,0,3,5,3]) (.split 12 4 c16 (.split 12 5 (.leaf [0,7,8,4,6] [10,3,11,5,12] [7,0,0,11,6,12,0,8,4,0,3,5,5]) c106))))) (.split 8 5 (.leaf [0,7,8,5,12] [10,3,4,6,1,2] [7,2,3,4,6,12,1,8,5,0,3]) (.split 8 6 (.split 4 0 (.split 12 1 c107 (.split 12 2 c108 (.split 12 3 c109 (.split 12 4 c16 (.split 12 5 c110 c144))))) (.split 4 1 (.leaf [0,7,8,6] [10,3,4,1,2] [7,2,3,4,1,0,0,8,6,0,3]) (.split 4 2 (.leaf [0,1,9,3,11,5,6] [10,4,2] [1,9,10,11,2,6,0,0,0,3,4,5]) (.split 4 3 (.leaf [0,7,8,6] [10,3,4] [7,0,0,4,3,0,0,8,6,0,3]) (.split 4 7 (.leaf [0,1,9,3,11,5,6] [10,4,7,8,2] [1,9,10,11,7,6,0,8,2,3,4,5]) (.split 4 8 (.leaf [0,1,9,3,11,5,6] [10,4,8,2] [1,9,10,11,8,6,0,0,2,3,4,5]) (.split 4 9 (.leaf [0,7,8,6] [10,3,4,9] [7,0,0,4,9,0,0,8,6,3,3]) (.split 4 10 (.leaf [0,1,2,3,11,5,6] [10,4] [1,2,3,11,10,6,0,0,0,0,4,5]) (.split 4 11 (.leaf [0,7,8,6] [10,3,4,11] [7,0,0,4,11,0,0,8,6,0,3,4]) (.split 4 12 (.split 12 1 c107 (.split 12 2 c108 (.split 12 3 c109 (.split 12 4 c16 (.split 12 5 c110 (.split 12 7 (.leaf [0,1,9,3,11,5,6] [10,4,12,7,8,2] [1,9,10,11,12,6,0,8,2,3,4,5,7]) (.split 12 8 (.leaf [0,1,9,3,11,5,6] [10,4,12,8,2] [1,9,10,11,12,6,0,0,2,3,4,5,8]) (.split 12 9 c141 (.split 12 10 c142 (.split 12 11 c143 (.dead 12))))))))))) (.dead 4))))))))))) (.split 8 7 (.leaf [0,7,8] [10,3,4,5,6,1,2] [7,2,3,4,5,6,1,8,7,0,3]) (.split 8 9 (.leaf [0,7,8,9,3,11,5,12] [10,4,6,1,2] [7,2,10,11,6,12,1,8,9,3,4,5]) (.split 8 10 (.split 2 0 c0 (.split 2 1 c111 c158)) (.split 8 11 (.leaf [0,7,8,11,5,12] [10,3,4,6,1,2] [7,2,3,4,6,12,1,8,11,0,3,5]) (.split 8 12 (.leaf [0,7,8,12] [10,3,4,5,6,1,2] [7,2,3,4,5,6,1,8,12,0,3]) (.dead 8))))))))

def c161 : Cert :=
  .split 12 1 (.leaf [0,7,8,4,6] [10,3,11,5,12,1,2] [7,2,3,11,6,12,0,8,4,0,3,5,1]) (.split 12 2 (.leaf [0,7,8,4,6] [10,3,11,5,12,2] [7,0,3,11,6,12,0,8,4,0,3,5,2]) (.split 12 3 (.leaf [0,7,8,4,6] [10,3,11,5,12] [7,0,0,11,6,12,0,8,4,0,3,5,3]) (.split 12 4 c16 (.split 12 5 (.leaf [0,7,8,4,6] [10,3,11,5,12] [7,0,0,11,6,12,0,8,4,0,3,5,5]) c106))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c162 : Cert :=
  .split 8 5 (.leaf [0,7,8,5,12] [10,3,4,6,1,2] [7,2,3,4,6,12,1,8,5,0,3]) (.split 8 6 (.split 4 0 (.split 12 1 c107 (.split 12 2 c108 (.split 12 3 c109 (.split 12 4 c16 (.split 12 5 c110 c144))))) (.split 4 1 (.leaf [0,7,8,6] [10,3,4,1,2] [7,2,3,4,1,0,0,8,6,0,3]) (.split 4 2 (.leaf [0,1,9,3,11,5,6] [10,4,2] [1,9,10,11,2,6,0,0,0,3,4,5]) (.split 4 3 (.leaf [0,7,8,6] [10,3,4] [7,0,0,4,3,0,0,8,6,0,3]) (.split 4 7 (.leaf [0,1,9,3,11,5,6] [10,4,7,8,2] [1,9,10,11,7,6,0,8,2,3,4,5]) (.split 4 8 (.leaf [0,1,9,3,11,5,6] [10,4,8,2] [1,9,10,11,8,6,0,0,2,3,4,5]) (.split 4 9 (.leaf [0,7,8,6] [10,3,4,9] [7,0,0,4,9,0,0,8,6,3,3]) (.split 4 10 (.leaf [0,1,2,3,11,5,6] [10,4] [1,2,3,11,10,6,0,0,0,0,4,5]) (.split 4 11 (.leaf [0,7,8,6] [10,3,4,11] [7,0,0,4,11,0,0,8,6,0,3,4]) (.split 4 12 (.split 12 1 c107 (.split 12 2 c108 (.split 12 3 c109 (.split 12 4 c16 (.split 12 5 c110 (.split 12 7 (.leaf [0,1,9,3,11,5,6] [10,4,12,7,8,2] [1,9,10,11,12,6,0,8,2,3,4,5,7]) (.split 12 8 (.leaf [0,1,9,3,11,5,6] [10,4,12,8,2] [1,9,10,11,12,6,0,0,2,3,4,5,8]) (.split 12 9 c141 (.split 12 10 c142 (.split 12 11 c143 (.dead 12))))))))))) (.dead 4))))))))))) (.split 8 7 (.leaf [0,7,8] [10,3,4,5,6,1,2] [7,2,3,4,5,6,1,8,7,0,3]) (.split 8 9 (.leaf [0,7,8,9,3,11,5,12] [10,4,6,1,2] [7,2,10,11,6,12,1,8,9,3,4,5]) (.split 8 10 (.split 2 0 c0 (.split 2 1 c111 c158)) (.split 8 11 (.leaf [0,7,8,11,5,12] [10,3,4,6,1,2] [7,2,3,4,6,12,1,8,11,0,3,5]) (.split 8 12 (.leaf [0,7,8,12] [10,3,4,5,6,1,2] [7,2,3,4,5,6,1,8,12,0,3]) (.dead 8)))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c163 : Cert :=
  .split 8 6 (.split 4 0 (.split 12 1 c107 (.split 12 2 c108 (.split 12 3 c109 (.split 12 4 c16 (.split 12 5 c110 c144))))) (.split 4 1 (.leaf [0,7,8,6] [10,3,4,1,2] [7,2,3,4,1,0,0,8,6,0,3]) (.split 4 2 (.leaf [0,1,9,3,11,5,6] [10,4,2] [1,9,10,11,2,6,0,0,0,3,4,5]) (.split 4 3 (.leaf [0,7,8,6] [10,3,4] [7,0,0,4,3,0,0,8,6,0,3]) (.split 4 7 (.leaf [0,1,9,3,11,5,6] [10,4,7,8,2] [1,9,10,11,7,6,0,8,2,3,4,5]) (.split 4 8 (.leaf [0,1,9,3,11,5,6] [10,4,8,2] [1,9,10,11,8,6,0,0,2,3,4,5]) (.split 4 9 (.leaf [0,7,8,6] [10,3,4,9] [7,0,0,4,9,0,0,8,6,3,3]) (.split 4 10 (.leaf [0,1,2,3,11,5,6] [10,4] [1,2,3,11,10,6,0,0,0,0,4,5]) (.split 4 11 (.leaf [0,7,8,6] [10,3,4,11] [7,0,0,4,11,0,0,8,6,0,3,4]) (.split 4 12 (.split 12 1 c107 (.split 12 2 c108 (.split 12 3 c109 (.split 12 4 c16 (.split 12 5 c110 (.split 12 7 (.leaf [0,1,9,3,11,5,6] [10,4,12,7,8,2] [1,9,10,11,12,6,0,8,2,3,4,5,7]) (.split 12 8 (.leaf [0,1,9,3,11,5,6] [10,4,12,8,2] [1,9,10,11,12,6,0,0,2,3,4,5,8]) (.split 12 9 c141 (.split 12 10 c142 (.split 12 11 c143 (.dead 12))))))))))) (.dead 4))))))))))) (.split 8 7 (.leaf [0,7,8] [10,3,4,5,6,1,2] [7,2,3,4,5,6,1,8,7,0,3]) (.split 8 9 (.leaf [0,7,8,9,3,11,5,12] [10,4,6,1,2] [7,2,10,11,6,12,1,8,9,3,4,5]) (.split 8 10 (.split 2 0 c0 (.split 2 1 c111 c158)) (.split 8 11 (.leaf [0,7,8,11,5,12] [10,3,4,6,1,2] [7,2,3,4,6,12,1,8,11,0,3,5]) (.split 8 12 (.leaf [0,7,8,12] [10,3,4,5,6,1,2] [7,2,3,4,5,6,1,8,12,0,3]) (.dead 8))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c164 : Cert :=
  .split 4 0 (.split 12 1 c107 (.split 12 2 c108 (.split 12 3 c109 (.split 12 4 c16 (.split 12 5 c110 c144))))) (.split 4 1 (.leaf [0,7,8,6] [10,3,4,1,2] [7,2,3,4,1,0,0,8,6,0,3]) (.split 4 2 (.leaf [0,1,9,3,11,5,6] [10,4,2] [1,9,10,11,2,6,0,0,0,3,4,5]) (.split 4 3 (.leaf [0,7,8,6] [10,3,4] [7,0,0,4,3,0,0,8,6,0,3]) (.split 4 7 (.leaf [0,1,9,3,11,5,6] [10,4,7,8,2] [1,9,10,11,7,6,0,8,2,3,4,5]) (.split 4 8 (.leaf [0,1,9,3,11,5,6] [10,4,8,2] [1,9,10,11,8,6,0,0,2,3,4,5]) (.split 4 9 (.leaf [0,7,8,6] [10,3,4,9] [7,0,0,4,9,0,0,8,6,3,3]) (.split 4 10 (.leaf [0,1,2,3,11,5,6] [10,4] [1,2,3,11,10,6,0,0,0,0,4,5]) (.split 4 11 (.leaf [0,7,8,6] [10,3,4,11] [7,0,0,4,11,0,0,8,6,0,3,4]) (.split 4 12 (.split 12 1 c107 (.split 12 2 c108 (.split 12 3 c109 (.split 12 4 c16 (.split 12 5 c110 (.split 12 7 (.leaf [0,1,9,3,11,5,6] [10,4,12,7,8,2] [1,9,10,11,12,6,0,8,2,3,4,5,7]) (.split 12 8 (.leaf [0,1,9,3,11,5,6] [10,4,12,8,2] [1,9,10,11,12,6,0,0,2,3,4,5,8]) (.split 12 9 c141 (.split 12 10 c142 (.split 12 11 c143 (.dead 12))))))))))) (.dead 4))))))))))

def c165 : Cert :=
  .split 8 7 (.leaf [0,7,8] [10,3,4,5,6,1,2] [7,2,3,4,5,6,1,8,7,0,3]) (.split 8 9 (.leaf [0,7,8,9,3,11,5,12] [10,4,6,1,2] [7,2,10,11,6,12,1,8,9,3,4,5]) (.split 8 10 (.split 2 0 c0 (.split 2 1 c111 c158)) (.split 8 11 (.leaf [0,7,8,11,5,12] [10,3,4,6,1,2] [7,2,3,4,6,12,1,8,11,0,3,5]) (.split 8 12 (.leaf [0,7,8,12] [10,3,4,5,6,1,2] [7,2,3,4,5,6,1,8,12,0,3]) (.dead 8)))))

def c166 : Cert :=
  .split 4 1 (.leaf [0,7,8,6] [10,3,4,1,2] [7,2,3,4,1,0,0,8,6,0,3]) (.split 4 2 (.leaf [0,1,9,3,11,5,6] [10,4,2] [1,9,10,11,2,6,0,0,0,3,4,5]) (.split 4 3 (.leaf [0,7,8,6] [10,3,4] [7,0,0,4,3,0,0,8,6,0,3]) (.split 4 7 (.leaf [0,1,9,3,11,5,6] [10,4,7,8,2] [1,9,10,11,7,6,0,8,2,3,4,5]) (.split 4 8 (.leaf [0,1,9,3,11,5,6] [10,4,8,2] [1,9,10,11,8,6,0,0,2,3,4,5]) (.split 4 9 (.leaf [0,7,8,6] [10,3,4,9] [7,0,0,4,9,0,0,8,6,3,3]) (.split 4 10 (.leaf [0,1,2,3,11,5,6] [10,4] [1,2,3,11,10,6,0,0,0,0,4,5]) (.split 4 11 (.leaf [0,7,8,6] [10,3,4,11] [7,0,0,4,11,0,0,8,6,0,3,4]) (.split 4 12 (.split 12 1 c107 (.split 12 2 c108 (.split 12 3 c109 (.split 12 4 c16 (.split 12 5 c110 (.split 12 7 (.leaf [0,1,9,3,11,5,6] [10,4,12,7,8,2] [1,9,10,11,12,6,0,8,2,3,4,5,7]) (.split 12 8 (.leaf [0,1,9,3,11,5,6] [10,4,12,8,2] [1,9,10,11,12,6,0,0,2,3,4,5,8]) (.split 12 9 c141 (.split 12 10 c142 (.split 12 11 c143 (.dead 12))))))))))) (.dead 4)))))))))

def c167 : Cert :=
  .split 2 0 c0 (.split 2 1 c111 (.split 2 4 c112 (.split 2 5 c10 (.split 2 6 (.split 7 0 c61 c138) (.split 2 7 c12 (.split 2 8 c13 (.split 2 9 c139 (.split 2 11 c14 (.split 2 12 c15 (.dead 2))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c168 : Cert :=
  .split 12 8 (.split 2 0 c0 (.split 2 1 c111 (.split 2 4 c112 (.split 2 5 c10 (.split 2 6 (.split 7 0 c61 (.split 7 2 (.leaf [0,7,2,6] [10,3,4,5,12,8,1,9] [7,9,6,4,5,12,0,2,1,3,3,0,8]) (.split 7 3 c63 (.split 7 4 c81 (.split 7 5 c64 (.split 7 6 c82 (.split 7 9 c66 (.split 7 10 (.split 5 0 (.split 11 0 c83 (.split 11 1 c84 (.split 11 2 c113 (.split 11 3 c85 (.split 11 6 c86 (.split 11 7 c87 (.split 11 8 (.split 3 0 c88 (.split 3 1 c89 (.split 3 2 c114 (.split 3 5 c91 (.split 3 6 c92 (.split 3 7 c93 (.split 3 8 (.split 9 0 c94 (.split 9 1 c27 (.split 9 4 c28 (.split 9 5 c95 (.split 9 6 c30 (.split 9 7 c96 (.split 9 8 (.split 6 2 c25 (.split 6 3 c32 (.split 6 4 c37 (.split 6 5 c90 (.split 6 7 c39 (.split 6 8 c40 (.split 6 9 c136 (.split 6 10 c51 (.split 6 11 c98 (.split 6 12 c53 (.dead 6))))))))))) (.split 9 10 c33 (.split 9 11 c99 (.split 9 12 c100 (.dead 9))))))))))) (.split 3 9 c101 (.split 3 10 c115 (.split 3 12 (.split 9 0 c94 (.split 9 1 c27 (.split 9 4 c28 (.split 9 5 c140 (.split 9 6 c30 (.split 9 7 c96 (.split 9 8 (.split 6 2 c25 (.split 6 3 c32 (.split 6 4 c37 (.split 6 5 c90 (.split 6 7 c39 (.split 6 8 c40 (.split 6 9 c136 (.split 6 10 c51 (.split 6 11 c119 (.split 6 12 c53 (.dead 6))))))))))) (.split 9 10 c33 (.split 9 11 c122 (.split 9 12 c128 (.dead 9))))))))))) (.dead 3))))))))))) (.split 11 9 c105 (.split 11 10 c124 (.split 11 12 (.split 9 0 c94 (.split 9 1 c27 (.split 9 4 c28 (.split 9 5 c125 (.split 9 6 c30 (.split 9 7 c96 (.split 9 8 c137 (.split 9 10 c33 (.split 9 11 (.split 3 0 c88 (.split 3 1 c89 (.split 3 2 c114 (.split 3 5 c34 (.split 3 6 c92 (.split 3 7 c56 (.split 3 8 c99 (.split 3 9 c101 (.split 3 10 c115 (.split 3 12 c122 (.dead 3))))))))))) (.split 9 12 c128 (.dead 9))))))))))) (.dead 11))))))))))) (.split 5 1 c129 (.split 5 2 c130 (.split 5 3 c131 (.split 5 4 c132 (.split 5 7 (.leaf [0,1,2,6] [10,3,4,5,7] [1,2,6,4,5,7,0,10,0,0,3]) (.split 5 8 (.split 11 0 c83 (.split 11 1 c84 (.split 11 2 c113 (.split 11 3 c85 (.split 11 6 c86 (.split 11 7 c77 (.split 11 8 (.split 3 0 c88 (.split 3 1 c89 (.split 3 2 c114 (.split 3 5 c103 (.split 3 6 c92 (.split 3 7 c93 (.split 3 8 (.split 9 0 c94 (.split 9 1 c27 (.split 9 4 c28 (.split 9 5 c95 (.split 9 6 c30 (.split 9 7 c96 (.split 9 8 (.split 6 2 c25 (.split 6 3 c32 (.split 6 4 c37 (.split 6 5 c90 (.split 6 7 c39 (.split 6 8 c40 (.split 6 9 c136 (.split 6 10 c51 (.split 6 11 c98 (.split 6 12 c102 (.dead 6))))))))))) (.split 9 10 c33 (.split 9 11 c99 (.split 9 12 c100 (.dead 9))))))))))) (.split 3 9 c101 (.split 3 10 c115 (.split 3 12 c104 (.dead 3))))))))))) (.split 11 9 c105 (.split 11 10 c124 (.split 11 12 c5 (.dead 11))))))))))) (.split 5 9 c133 (.split 5 10 c134 (.split 5 11 c135 (.dead 5))))))))))) (.split 7 11 c67 (.split 7 12 c68 (.dead 7))))))))))) (.split 2 7 c12 (.split 2 8 c13 (.split 2 9 c139 (.split 2 11 c14 (.split 2 12 c15 (.dead 2))))))))))) (.split 12 9 c141 (.split 12 10 c142 (.split 12 11 c143 (.dead 12))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert : Cert :=
  .split 8 0 (.leaf [0,7,8] [10,3,4,5,6,1,2] [7,2,3,4,5,6,1,8,0,0,3]) (.split 8 3 (.leaf [0,7,8,3,11,5,12] [10,4,6,1,2] [7,2,10,11,6,12,1,8,3,0,4,5]) (.split 8 4 (.split 12 1 (.leaf [0,7,8,4,6] [10,3,11,5,12,1,2] [7,2,3,11,6,12,0,8,4,0,3,5,1]) (.split 12 2 (.leaf [0,7,8,4,6] [10,3,11,5,12,2] [7,0,3,11,6,12,0,8,4,0,3,5,2]) (.split 12 3 (.leaf [0,7,8,4,6] [10,3,11,5,12] [7,0,0,11,6,12,0,8,4,0,3,5,3]) (.split 12 4 c16 (.split 12 5 (.leaf [0,7,8,4,6] [10,3,11,5,12] [7,0,0,11,6,12,0,8,4,0,3,5,5]) c106))))) (.split 8 5 (.leaf [0,7,8,5,12] [10,3,4,6,1,2] [7,2,3,4,6,12,1,8,5,0,3]) (.split 8 6 (.split 4 0 (.split 12 1 c107 (.split 12 2 c108 (.split 12 3 c109 (.split 12 4 c16 (.split 12 5 c110 c144))))) (.split 4 1 (.leaf [0,7,8,6] [10,3,4,1,2] [7,2,3,4,1,0,0,8,6,0,3]) (.split 4 2 (.leaf [0,1,9,3,11,5,6] [10,4,2] [1,9,10,11,2,6,0,0,0,3,4,5]) (.split 4 3 (.leaf [0,7,8,6] [10,3,4] [7,0,0,4,3,0,0,8,6,0,3]) (.split 4 7 (.leaf [0,1,9,3,11,5,6] [10,4,7,8,2] [1,9,10,11,7,6,0,8,2,3,4,5]) (.split 4 8 (.leaf [0,1,9,3,11,5,6] [10,4,8,2] [1,9,10,11,8,6,0,0,2,3,4,5]) (.split 4 9 (.leaf [0,7,8,6] [10,3,4,9] [7,0,0,4,9,0,0,8,6,3,3]) (.split 4 10 (.leaf [0,1,2,3,11,5,6] [10,4] [1,2,3,11,10,6,0,0,0,0,4,5]) (.split 4 11 (.leaf [0,7,8,6] [10,3,4,11] [7,0,0,4,11,0,0,8,6,0,3,4]) (.split 4 12 (.split 12 1 c107 (.split 12 2 c108 (.split 12 3 c109 (.split 12 4 c16 (.split 12 5 c110 (.split 12 7 (.leaf [0,1,9,3,11,5,6] [10,4,12,7,8,2] [1,9,10,11,12,6,0,8,2,3,4,5,7]) (.split 12 8 (.leaf [0,1,9,3,11,5,6] [10,4,12,8,2] [1,9,10,11,12,6,0,0,2,3,4,5,8]) (.split 12 9 c141 (.split 12 10 c142 (.split 12 11 c143 (.dead 12))))))))))) (.dead 4))))))))))) (.split 8 7 (.leaf [0,7,8] [10,3,4,5,6,1,2] [7,2,3,4,5,6,1,8,7,0,3]) (.split 8 9 (.leaf [0,7,8,9,3,11,5,12] [10,4,6,1,2] [7,2,10,11,6,12,1,8,9,3,4,5]) (.split 8 10 (.split 2 0 c0 (.split 2 1 c111 c158)) (.split 8 11 (.leaf [0,7,8,11,5,12] [10,3,4,6,1,2] [7,2,3,4,6,12,1,8,11,0,3,5]) (.split 8 12 (.leaf [0,7,8,12] [10,3,4,5,6,1,2] [7,2,3,4,5,6,1,8,12,0,3]) (.dead 8))))))))))

theorem chkSplit (n : ℕ) (N : List (List ℕ)) (a b v w : ℕ) (y no : Cert) (K X : List (ℕ × ℕ)) :
    chk n N a b (.split v w y no) K X = (chk n N a b y ((v, w) :: K) X && chk n N a b no K ((v, w) :: X)) := rfl

theorem andI {x y : Bool} (hx : x = true) (hy : y = true) : (x && y) = true := by
  subst hx
  subst hy
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p24 : chk 13 NN 0 10 c165 [] [(8, 6), (8, 5), (8, 4), (8, 3), (8, 0)] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p23 : chk 13 NN 0 10 c166 [(8, 6)] [(4, 0), (8, 5), (8, 4), (8, 3), (8, 0)] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p22 : chk 13 NN 0 10 c168 [(4, 0), (8, 6)] [(12, 7), (12, 5), (12, 4), (12, 3), (12, 2), (12, 1), (8, 5), (8, 4), (8, 3), (8, 0)] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21 : chk 13 NN 0 10 c167 [(12, 7), (4, 0), (8, 6)] [(12, 5), (12, 4), (12, 3), (12, 2), (12, 1), (8, 5), (8, 4), (8, 3), (8, 0)] = true := by decide +kernel

theorem p20 : chk 13 NN 0 10 (.split 12 7 c167 c168) [(4, 0), (8, 6)] [(12, 5), (12, 4), (12, 3), (12, 2), (12, 1), (8, 5), (8, 4), (8, 3), (8, 0)] = true :=
  (chkSplit 13 NN 0 10 12 7 c167 c168 [(4, 0), (8, 6)] [(12, 5), (12, 4), (12, 3), (12, 2), (12, 1), (8, 5), (8, 4), (8, 3), (8, 0)]).trans (andI p21 p22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19 : chk 13 NN 0 10 c110 [(12, 5), (4, 0), (8, 6)] [(12, 4), (12, 3), (12, 2), (12, 1), (8, 5), (8, 4), (8, 3), (8, 0)] = true := by decide +kernel

theorem p18 : chk 13 NN 0 10 (.split 12 5 c110 c144) [(4, 0), (8, 6)] [(12, 4), (12, 3), (12, 2), (12, 1), (8, 5), (8, 4), (8, 3), (8, 0)] = true :=
  (chkSplit 13 NN 0 10 12 5 c110 c144 [(4, 0), (8, 6)] [(12, 4), (12, 3), (12, 2), (12, 1), (8, 5), (8, 4), (8, 3), (8, 0)]).trans (andI p19 p20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p17 : chk 13 NN 0 10 c16 [(12, 4), (4, 0), (8, 6)] [(12, 3), (12, 2), (12, 1), (8, 5), (8, 4), (8, 3), (8, 0)] = true := by decide +kernel

theorem p16 : chk 13 NN 0 10 (.split 12 4 c16 (.split 12 5 c110 c144)) [(4, 0), (8, 6)] [(12, 3), (12, 2), (12, 1), (8, 5), (8, 4), (8, 3), (8, 0)] = true :=
  (chkSplit 13 NN 0 10 12 4 c16 (.split 12 5 c110 c144) [(4, 0), (8, 6)] [(12, 3), (12, 2), (12, 1), (8, 5), (8, 4), (8, 3), (8, 0)]).trans (andI p17 p18)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15 : chk 13 NN 0 10 c109 [(12, 3), (4, 0), (8, 6)] [(12, 2), (12, 1), (8, 5), (8, 4), (8, 3), (8, 0)] = true := by decide +kernel

theorem p14 : chk 13 NN 0 10 (.split 12 3 c109 (.split 12 4 c16 (.split 12 5 c110 c144))) [(4, 0), (8, 6)] [(12, 2), (12, 1), (8, 5), (8, 4), (8, 3), (8, 0)] = true :=
  (chkSplit 13 NN 0 10 12 3 c109 (.split 12 4 c16 (.split 12 5 c110 c144)) [(4, 0), (8, 6)] [(12, 2), (12, 1), (8, 5), (8, 4), (8, 3), (8, 0)]).trans (andI p15 p16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13 : chk 13 NN 0 10 c108 [(12, 2), (4, 0), (8, 6)] [(12, 1), (8, 5), (8, 4), (8, 3), (8, 0)] = true := by decide +kernel

theorem p12 : chk 13 NN 0 10 (.split 12 2 c108 (.split 12 3 c109 (.split 12 4 c16 (.split 12 5 c110 c144)))) [(4, 0), (8, 6)] [(12, 1), (8, 5), (8, 4), (8, 3), (8, 0)] = true :=
  (chkSplit 13 NN 0 10 12 2 c108 (.split 12 3 c109 (.split 12 4 c16 (.split 12 5 c110 c144))) [(4, 0), (8, 6)] [(12, 1), (8, 5), (8, 4), (8, 3), (8, 0)]).trans (andI p13 p14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11 : chk 13 NN 0 10 c107 [(12, 1), (4, 0), (8, 6)] [(8, 5), (8, 4), (8, 3), (8, 0)] = true := by decide +kernel

theorem p10 : chk 13 NN 0 10 (.split 12 1 c107 (.split 12 2 c108 (.split 12 3 c109 (.split 12 4 c16 (.split 12 5 c110 c144))))) [(4, 0), (8, 6)] [(8, 5), (8, 4), (8, 3), (8, 0)] = true :=
  (chkSplit 13 NN 0 10 12 1 c107 (.split 12 2 c108 (.split 12 3 c109 (.split 12 4 c16 (.split 12 5 c110 c144)))) [(4, 0), (8, 6)] [(8, 5), (8, 4), (8, 3), (8, 0)]).trans (andI p11 p12)

theorem p9 : chk 13 NN 0 10 (.split 4 0 (.split 12 1 c107 (.split 12 2 c108 (.split 12 3 c109 (.split 12 4 c16 (.split 12 5 c110 c144))))) c166) [(8, 6)] [(8, 5), (8, 4), (8, 3), (8, 0)] = true :=
  (chkSplit 13 NN 0 10 4 0 (.split 12 1 c107 (.split 12 2 c108 (.split 12 3 c109 (.split 12 4 c16 (.split 12 5 c110 c144))))) c166 [(8, 6)] [(8, 5), (8, 4), (8, 3), (8, 0)]).trans (andI p10 p23)

theorem p8 : chk 13 NN 0 10 (.split 8 6 c164 c165) [] [(8, 5), (8, 4), (8, 3), (8, 0)] = true :=
  (chkSplit 13 NN 0 10 8 6 c164 c165 [] [(8, 5), (8, 4), (8, 3), (8, 0)]).trans (andI p9 p24)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7 : chk 13 NN 0 10 (.leaf [0,7,8,5,12] [10,3,4,6,1,2] [7,2,3,4,6,12,1,8,5,0,3]) [(8, 5)] [(8, 4), (8, 3), (8, 0)] = true := by decide +kernel

theorem p6 : chk 13 NN 0 10 (.split 8 5 (.leaf [0,7,8,5,12] [10,3,4,6,1,2] [7,2,3,4,6,12,1,8,5,0,3]) c163) [] [(8, 4), (8, 3), (8, 0)] = true :=
  (chkSplit 13 NN 0 10 8 5 (.leaf [0,7,8,5,12] [10,3,4,6,1,2] [7,2,3,4,6,12,1,8,5,0,3]) c163 [] [(8, 4), (8, 3), (8, 0)]).trans (andI p7 p8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5 : chk 13 NN 0 10 c161 [(8, 4)] [(8, 3), (8, 0)] = true := by decide +kernel

theorem p4 : chk 13 NN 0 10 (.split 8 4 c161 c162) [] [(8, 3), (8, 0)] = true :=
  (chkSplit 13 NN 0 10 8 4 c161 c162 [] [(8, 3), (8, 0)]).trans (andI p5 p6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3 : chk 13 NN 0 10 (.leaf [0,7,8,3,11,5,12] [10,4,6,1,2] [7,2,10,11,6,12,1,8,3,0,4,5]) [(8, 3)] [(8, 0)] = true := by decide +kernel

theorem p2 : chk 13 NN 0 10 (.split 8 3 (.leaf [0,7,8,3,11,5,12] [10,4,6,1,2] [7,2,10,11,6,12,1,8,3,0,4,5]) c160) [] [(8, 0)] = true :=
  (chkSplit 13 NN 0 10 8 3 (.leaf [0,7,8,3,11,5,12] [10,4,6,1,2] [7,2,10,11,6,12,1,8,3,0,4,5]) c160 [] [(8, 0)]).trans (andI p3 p4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1 : chk 13 NN 0 10 (.leaf [0,7,8] [10,3,4,5,6,1,2] [7,2,3,4,5,6,1,8,0,0,3]) [(8, 0)] [] = true := by decide +kernel

theorem p0 : chk 13 NN 0 10 (.split 8 0 (.leaf [0,7,8] [10,3,4,5,6,1,2] [7,2,3,4,5,6,1,8,0,0,3]) c159) [] [] = true :=
  (chkSplit 13 NN 0 10 8 0 (.leaf [0,7,8] [10,3,4,5,6,1,2] [7,2,3,4,5,6,1,8,0,0,3]) c159 [] []).trans (andI p1 p2)

theorem ok : chk 13 NN 0 10 cert [] [] = true := p0

end PEqualNP.Outside.L_lib_29197

theorem PEqualNP.Outside.L_lib_29197 : let N : List (List ℕ) := [[1, 7], [2, 9], [3, 10], [4, 11], [5, 6], [6, 12], [0, 1], [1, 8], [1, 2], [2, 3], [3, 4], [4, 5], [0, 6]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 10 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  exact PEqualNP.Outside.L_lib_29197.sound 13 PEqualNP.Outside.L_lib_29197.NN 0 10 PEqualNP.Outside.L_lib_29197.cert PEqualNP.Outside.L_lib_29197.ok
