import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28867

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

def NN : List (List ℕ) := [[1, 4], [5, 7], [3, 11], [0, 1], [1, 6], [2, 10], [1, 5], [5, 8], [2, 5], [2, 3], [2, 9], [0, 3]]

def c0 : Cert :=
  .leaf [5,10,0,4,6] [9,2,3,1,7,8] [4,7,3,1,6,10,5,8,2,2]

def c1 : Cert :=
  .leaf [5,10,1] [9,2,3,0,4,6] [4,5,3,0,6,10,0,0,0,2,1]

def c2 : Cert :=
  .leaf [5,10,1] [9,2,3,0,4,6] [4,5,3,0,6,10,2,0,0,2,1]

def c3 : Cert :=
  .leaf [5,10,1] [9,2,3,0,4,6] [4,5,3,0,6,10,3,0,0,2,1]

def c4 : Cert :=
  .leaf [5,10,1] [9,2,3,0,4,6] [4,5,3,0,6,10,4,0,0,2,1]

def c5 : Cert :=
  .leaf [5,10,1] [9,2,3,0,4,6,7,8] [4,5,3,0,6,10,7,8,2,2,1]

def c6 : Cert :=
  .leaf [5,10,1] [9,2,3,0,4,6,8] [4,5,3,0,6,10,8,0,2,2,1]

def c7 : Cert :=
  .leaf [5,10,1] [9,2,3,0,4,6] [4,5,3,0,6,10,9,0,0,2,1]

def c8 : Cert :=
  .leaf [5,2,11] [9,3,0,1,7,8] [1,7,11,0,0,2,0,8,0,3,0,2]

def c9 : Cert :=
  .leaf [5,2,11,4,6] [9,3,0,1,7,8] [1,7,11,0,6,2,5,8,0,3,0,4]

def c10 : Cert :=
  .leaf [5,2,11] [9,3,0,1,7,8] [1,7,11,0,0,2,0,8,0,3,0,5]

def c11 : Cert :=
  .leaf [5,2,11,6] [9,3,0,1,7,8] [1,7,11,0,0,2,5,8,0,3,0,6]

def c12 : Cert :=
  .leaf [5,2,11,10] [9,3,0,1,7,8] [1,7,11,0,0,2,0,8,0,3,2,10]

def c13 : Cert :=
  .leaf [5,10,1] [9,2,3,0,4,6,11] [4,5,3,0,6,10,11,0,0,2,1]

def c14 : Cert :=
  .leaf [5,10,3,0,4,6] [9,2,11,1,7,8] [4,7,11,0,6,10,5,8,2,2,3,1]

def c15 : Cert :=
  .leaf [5,10,3,0,1] [9,2,11,7,8] [1,5,11,0,0,10,0,8,2,2,3,7]

def c16 : Cert :=
  .leaf [5,10,3,0,1] [9,2,11,8] [1,5,11,0,0,10,0,0,2,2,3,8]

def c17 : Cert :=
  .leaf [5,10,3,0,1] [9,2,11] [1,5,11,0,0,10,0,0,0,2,3,9]

def c18 : Cert :=
  .leaf [5,10,4,6] [9,2,3,0,1,7,8] [1,7,3,0,6,10,5,8,2,2,4]

def c19 : Cert :=
  .leaf [5,10] [9,2,3,0,1,7,8] [1,7,3,0,0,10,0,8,2,2,5]

def c20 : Cert :=
  .leaf [5,10,6] [9,2,3,0,1,7,8] [1,7,3,0,0,10,5,8,2,2,6]

def c21 : Cert :=
  .split 1 0 (.leaf [5,10,7] [9,2,3,0,1] [1,0,3,0,0,10,0,5,0,2,7]) (.split 1 2 (.leaf [5,10,7] [9,2,3,0,1] [1,2,3,0,0,10,0,5,0,2,7]) (.split 1 3 (.leaf [5,2,11,0,4,6] [9,3,1] [4,3,11,1,6,2,5,0,0,3]) (.split 1 4 (.leaf [5,10,7] [9,2,3,0,1,4] [1,4,3,0,1,10,0,5,0,2,7]) (.split 1 6 (.leaf [5,10,7] [9,2,3,0,1,6] [1,6,3,0,0,10,1,5,0,2,7]) (.split 1 8 (.leaf [5,10,7] [9,2,3,0,1,8] [1,8,3,0,0,10,0,5,2,2,7]) (.split 1 9 (.leaf [5,2,11,0,4,6] [9,3,1] [4,9,11,1,6,2,5,0,0,3]) (.split 1 10 (.leaf [5,2,11,0,4,6] [9,3,1,10] [4,10,11,1,6,2,5,0,0,3,9]) (.split 1 11 (.leaf [5,10,7] [9,2,3,0,1,11] [1,11,3,0,0,10,0,5,0,2,7]) (.dead 1)))))))))

def c22 : Cert :=
  .split 7 0 (.leaf [5,10,8] [9,2,3,0,1,7] [1,7,3,0,0,10,0,0,5,2,8]) (.split 7 1 (.leaf [5,2,11,0,4,6] [9,3,1,7] [4,7,11,1,6,2,5,1,0,3]) (.split 7 2 (.leaf [5,10,8] [9,2,3,0,1,7] [1,7,3,0,0,10,0,2,5,2,8]) (.split 7 3 (.leaf [5,2,11,0,4,6] [9,3,1,7] [4,7,11,1,6,2,5,3,0,3]) (.split 7 4 (.leaf [5,10,8] [9,2,3,0,1,7,4] [1,7,3,0,1,10,0,4,5,2,8]) (.split 7 6 (.leaf [5,10,8] [9,2,3,0,1,7,6] [1,7,3,0,0,10,1,6,5,2,8]) (.split 7 9 (.leaf [5,2,11,0,4,6] [9,3,1,7] [4,7,11,1,6,2,5,9,0,3]) (.split 7 10 (.leaf [5,2,11,0,4,6] [9,3,1,7,10] [4,7,11,1,6,2,5,10,0,3,9]) (.split 7 11 (.leaf [5,10,8] [9,2,3,0,1,7,11] [1,7,3,0,0,10,0,11,5,2,8]) (.dead 7)))))))))

def c23 : Cert :=
  .leaf [5,10,11,0,4,6] [9,2,3,1,7,8] [4,7,3,1,6,10,5,8,2,2,11]

def c24 : Cert :=
  .leaf [5,2,11,0] [9,3,1,7,8,4] [2,7,11,1,1,2,0,8,4,3]

def c25 : Cert :=
  .leaf [5,2,11,0] [9,3,1,7,8,4] [5,7,11,1,1,2,0,8,4,3]

def c26 : Cert :=
  .leaf [5,2,11,0,6] [9,3,1,7,8,4] [6,7,11,1,1,2,5,8,4,3]

def c27 : Cert :=
  .leaf [5,2,11,0,10] [9,3,1,7,8,4] [10,7,11,1,1,2,0,8,4,3,2]

def c28 : Cert :=
  .leaf [5,2,11,0] [9,3,1,7,8,4] [11,7,11,1,1,2,0,8,4,3]

def c29 : Cert :=
  .split 11 1 c14 (.split 11 2 (.leaf [5,2,11] [9,3,0] [3,0,11,0,0,2,0,0,0,3,0,2]) (.split 11 4 (.leaf [5,2,11,4,1] [9,3,0] [3,5,11,0,1,2,0,0,0,3,0,4]) (.split 11 5 (.leaf [5,2,11] [9,3,0] [3,0,11,0,0,2,0,0,0,3,0,5]) (.split 11 6 (.leaf [5,2,11,6,1] [9,3,0] [3,5,11,0,0,2,1,0,0,3,0,6]) (.split 11 7 c15 (.split 11 8 c16 (.split 11 9 c17 (.split 11 10 (.leaf [5,2,11,10] [9,3,0] [3,0,11,0,0,2,0,0,0,3,2,10]) (.dead 11)))))))))

def c30 : Cert :=
  .leaf [5,10,3,1] [9,2,11,0,7,8] [7,5,11,1,0,10,0,8,2,2,3]

def c31 : Cert :=
  .leaf [5,10,3,1] [9,2,11,0,8] [8,5,11,1,0,10,0,0,2,2,3]

def c32 : Cert :=
  .leaf [5,10,3,1] [9,2,11,0] [9,5,11,1,0,10,0,0,0,2,3]

def c33 : Cert :=
  .leaf [5,2,11,0,4] [9,3,1,7,8,6] [4,7,11,1,0,2,1,8,6,3]

def c34 : Cert :=
  .leaf [5,2,11,0,4] [9,3,1,7,8,6] [4,7,11,1,2,2,1,8,6,3]

def c35 : Cert :=
  .leaf [5,2,11,0,4] [9,3,1,7,8,6] [4,7,11,1,5,2,1,8,6,3]

def c36 : Cert :=
  .leaf [5,2,11,0,4,10] [9,3,1,7,8,6] [4,7,11,1,10,2,1,8,6,3,2]

def c37 : Cert :=
  .leaf [5,2,11,0,4] [9,3,1,7,8,6] [4,7,11,1,11,2,1,8,6,3]

def c38 : Cert :=
  .leaf [5,2,0,4,6] [9,3,1,7,8,11] [4,7,0,1,6,2,5,8,11,3,0,3]

def c39 : Cert :=
  .leaf [5,2,4,6] [9,3,0,1,7,8,11] [1,7,4,0,6,2,5,8,11,3]

def c40 : Cert :=
  .leaf [5,2] [9,3,0,1,7,8,11] [1,7,5,0,0,2,0,8,11,3]

def c41 : Cert :=
  .leaf [5,2,6] [9,3,0,1,7,8,11] [1,7,6,0,0,2,5,8,11,3]

def c42 : Cert :=
  .leaf [5,2,10] [9,3,0,1,7,8,11] [1,7,10,0,0,2,0,8,11,3,2]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c43 : Cert :=
  .split 8 6 (.split 10 0 c0 (.split 10 1 (.split 4 0 c33 (.split 4 2 c34 (.split 4 3 (.leaf [5,10,1] [9,2,3,0,4] [4,5,3,0,3,10,0,0,0,2,1]) (.split 4 5 c35 (.split 4 7 (.leaf [5,10,1] [9,2,3,0,4,7,8] [4,5,3,0,7,10,0,8,2,2,1]) (.split 4 8 (.leaf [5,10,1] [9,2,3,0,4,8] [4,5,3,0,8,10,0,0,2,2,1]) (.split 4 9 (.leaf [5,10,1] [9,2,3,0,4] [4,5,3,0,9,10,0,0,0,2,1]) (.split 4 10 c36 (.split 4 11 c37 (.dead 4)))))))))) (.split 10 3 (.split 0 2 (.leaf [5,2,11,0] [9,3,1,7,8,6] [2,7,11,1,0,2,1,8,6,3]) (.split 0 3 c29 (.split 0 5 (.leaf [5,2,11,0] [9,3,1,7,8,6] [5,7,11,1,0,2,1,8,6,3]) (.split 0 6 (.split 4 0 c33 (.split 4 2 c34 (.split 4 3 (.split 11 1 c14 (.split 11 2 (.leaf [5,2,11] [9,3,0,1,7,8,6] [1,7,11,0,0,2,1,8,6,3,0,2]) (.split 11 4 (.leaf [5,10,3,0,6] [9,2,11,4,1,7,8] [6,7,11,0,1,10,5,8,2,2,3,4]) (.split 11 5 (.leaf [5,2,11] [9,3,0,1,7,8,6] [1,7,11,0,0,2,1,8,6,3,0,5]) (.split 11 6 (.leaf [5,2,11,6,1] [9,3,0,4] [4,5,11,0,3,2,1,0,0,3,0,6]) (.split 11 7 c15 (.split 11 8 c16 (.split 11 9 c17 (.split 11 10 (.leaf [5,2,11,10] [9,3,0,1,7,8,6] [1,7,11,0,0,2,1,8,6,3,2,10]) (.dead 11)))))))))) (.split 4 5 c35 (.split 4 7 (.leaf [5,10,3,1] [9,2,11,0,4,7,8] [4,5,11,1,7,10,0,8,2,2,3]) (.split 4 8 (.leaf [5,10,3,1] [9,2,11,0,4,8] [4,5,11,1,8,10,0,0,2,2,3]) (.split 4 9 (.leaf [5,10,3,1] [9,2,11,0,4] [4,5,11,1,9,10,0,0,0,2,3]) (.split 4 10 c36 (.split 4 11 c37 (.dead 4)))))))))) (.split 0 7 c30 (.split 0 8 c31 (.split 0 9 c32 (.split 0 10 (.leaf [5,2,11,0,10] [9,3,1,7,8,6] [10,7,11,1,0,2,1,8,6,3,2]) (.split 0 11 (.leaf [5,2,11,0] [9,3,1,7,8,6] [11,7,11,1,0,2,1,8,6,3]) (.dead 0)))))))))) (.split 10 4 c18 (.split 10 5 c19 (.split 10 6 c20 (.split 10 7 c21 (.split 10 8 c22 (.split 10 11 c23 (.dead 10)))))))))) (.split 8 7 (.leaf [5,2,11,0,4,6] [9,3,1,7,8] [4,7,11,1,6,2,5,8,7,3]) (.split 8 9 (.leaf [5,2,11,0,4,6] [9,3,1,7,8] [4,7,11,1,6,2,5,8,9,3]) (.split 8 10 (.leaf [5,2,11,0,4,6] [9,3,1,7,8,10] [4,7,11,1,6,2,5,8,10,3,9]) (.split 8 11 (.split 10 0 c0 (.split 10 1 (.split 2 0 c38 (.split 2 1 (.split 6 0 c1 (.split 6 2 c2 (.split 6 3 c3 (.split 6 4 c4 (.split 6 7 c5 (.split 6 8 c6 (.split 6 9 c7 (.split 6 10 (.leaf [5,2,1] [9,3,0,4,6,10] [4,5,1,0,6,2,10,0,0,3,9]) (.split 6 11 c13 (.dead 6)))))))))) (.split 2 4 c39 (.split 2 5 c40 (.split 2 6 c41 (.split 2 7 (.leaf [5,10,1] [9,2,7,8] [0,5,7,0,0,10,0,8,2,2,1]) (.split 2 8 (.leaf [5,10,1] [9,2,8] [0,5,8,0,0,10,0,0,2,2,1]) (.split 2 9 (.leaf [5,10,1] [9,2] [0,5,9,0,0,10,0,0,0,2,1]) (.split 2 10 c42 (.dead 2)))))))))) (.split 10 3 (.split 2 0 c38 (.split 2 1 (.leaf [5,10,3,0,4,6] [9,2,1,7,8] [4,7,1,0,6,10,5,8,2,2,3]) (.split 2 4 c39 (.split 2 5 c40 (.split 2 6 c41 (.split 2 7 (.leaf [5,10,3,0,1] [9,2,7,8] [1,5,7,0,0,10,0,8,2,2,3]) (.split 2 8 (.leaf [5,10,3,0,1] [9,2,8] [1,5,8,0,0,10,0,0,2,2,3]) (.split 2 9 (.leaf [5,10,3,0,1] [9,2] [1,5,9,0,0,10,0,0,0,2,3]) (.split 2 10 c42 (.dead 2)))))))))) (.split 10 4 c18 (.split 10 5 c19 (.split 10 6 c20 (.split 10 7 c21 (.split 10 8 c22 (.split 10 11 c23 (.dead 10)))))))))) (.dead 8)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert : Cert :=
  .split 8 0 (.split 10 0 c0 (.split 10 1 (.split 6 0 c1 (.split 6 2 c2 (.split 6 3 c3 (.split 6 4 c4 (.split 6 7 c5 (.split 6 8 c6 (.split 6 9 c7 (.split 6 10 (.split 11 1 (.leaf [5,2,11,1] [9,3,0,4,6,10] [4,5,11,0,6,2,10,0,0,3,9,1]) (.split 11 2 c8 (.split 11 4 c9 (.split 11 5 c10 (.split 11 6 c11 (.split 11 7 (.leaf [5,2,11,7] [9,3,0,4,6,10] [4,0,11,0,6,2,10,5,0,3,9,7]) (.split 11 8 (.leaf [5,2,11,8] [9,3,0,4,6,10] [4,0,11,0,6,2,10,0,2,3,9,8]) (.split 11 9 (.leaf [5,10,1] [9,2,11] [0,5,11,0,0,10,0,0,0,2,1,9]) (.split 11 10 c12 (.dead 11)))))))))) (.split 6 11 c13 (.dead 6)))))))))) (.split 10 3 (.split 11 1 c14 (.split 11 2 c8 (.split 11 4 c9 (.split 11 5 c10 (.split 11 6 c11 (.split 11 7 c15 (.split 11 8 c16 (.split 11 9 c17 (.split 11 10 c12 (.dead 11)))))))))) (.split 10 4 c18 (.split 10 5 c19 (.split 10 6 c20 (.split 10 7 c21 (.split 10 8 c22 (.split 10 11 c23 (.dead 10)))))))))) (.split 8 1 (.leaf [5,2,11,0,4,6] [9,3,1,7,8] [4,7,11,1,6,2,5,8,1,3]) (.split 8 3 (.leaf [5,2,11,0,4,6] [9,3,1,7,8] [4,7,11,1,6,2,5,8,3,3]) (.split 8 4 (.split 10 0 c0 (.split 10 1 (.split 0 2 c24 (.split 0 3 (.leaf [5,10,1] [9,2,3,0] [3,5,3,0,0,10,0,0,0,2,1]) (.split 0 5 c25 (.split 0 6 c26 (.split 0 7 (.leaf [5,10,1] [9,2,3,0,7,8] [7,5,3,0,0,10,0,8,2,2,1]) (.split 0 8 (.leaf [5,10,1] [9,2,3,0,8] [8,5,3,0,0,10,0,0,2,2,1]) (.split 0 9 (.leaf [5,10,1] [9,2,3,0] [9,5,3,0,0,10,0,0,0,2,1]) (.split 0 10 c27 (.split 0 11 c28 (.dead 0)))))))))) (.split 10 3 (.split 0 2 c24 (.split 0 3 c29 (.split 0 5 c25 (.split 0 6 c26 (.split 0 7 c30 (.split 0 8 c31 (.split 0 9 c32 (.split 0 10 c27 (.split 0 11 c28 (.dead 0)))))))))) (.split 10 4 c18 (.split 10 5 c19 (.split 10 6 c20 (.split 10 7 c21 (.split 10 8 c22 (.split 10 11 c23 (.dead 10)))))))))) c43)))

theorem chkSplit (n : ℕ) (N : List (List ℕ)) (a b v w : ℕ) (y no : Cert) (K X : List (ℕ × ℕ)) :
    chk n N a b (.split v w y no) K X = (chk n N a b y ((v, w) :: K) X && chk n N a b no K ((v, w) :: X)) := rfl

theorem andI {x y : Bool} (hx : x = true) (hy : y = true) : (x && y) = true := by
  subst hx
  subst hy
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0 : chk 12 NN 5 9 cert [] [] = true := by decide +kernel

theorem ok : chk 12 NN 5 9 cert [] [] = true := p0

end PEqualNP.Outside.L_lib_28867

theorem PEqualNP.Outside.L_lib_28867 : let N : List (List ℕ) := [[1, 4], [5, 7], [3, 11], [0, 1], [1, 6], [2, 10], [1, 5], [5, 8], [2, 5], [2, 3], [2, 9], [0, 3]]
∀ M : List (List ℕ), M.length = 12 →
  (∀ v : ℕ, v < 12 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 12 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 9 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  exact PEqualNP.Outside.L_lib_28867.sound 12 PEqualNP.Outside.L_lib_28867.NN 5 9 PEqualNP.Outside.L_lib_28867.cert PEqualNP.Outside.L_lib_28867.ok
