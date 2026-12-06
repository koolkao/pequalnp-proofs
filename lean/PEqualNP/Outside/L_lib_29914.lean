import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29914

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

def NN : List (List ℕ) := [[1, 7], [2, 3], [3, 10], [4, 5], [5, 6], [6, 11], [0, 13], [1, 8], [2, 9], [1, 2], [3, 4], [6, 12], [0, 6], [0, 14], [0, 1]]

def c0 : Cert :=
  .leaf [2,3,5,11,12,0,7,8] [13,14,1,4,6] [7,4,3,5,6,11,13,8,2,0,0,12,0,14,1]

def c1 : Cert :=
  .split 3 0 (.leaf [2,3,0,7,8] [13,14,1,5,6] [7,5,3,0,0,6,13,8,2,0,0,0,0,14,1]) (.split 3 1 (.leaf [2,10,4,5,6,0,7,8] [13,14,1,3] [7,3,10,1,5,6,0,8,2,0,4,0,0,14,1]) (.split 3 2 (.leaf [2,3] [13,0,1,5,6] [1,5,3,2,0,6]) (.split 3 6 (.leaf [2,10,4,5,11,12,0,7,8] [13,14,1,3,6] [7,3,10,6,5,11,13,8,2,0,4,12,0,14,1]) (.split 3 7 (.leaf [2,3,7,8] [13,0,1,5,6] [1,5,3,7,0,6,0,8,2]) (.split 3 8 (.leaf [2,3,8] [13,0,1,5,6] [1,5,3,8,0,6,0,0,2]) (.split 3 9 (.leaf [2,10,4,5,6,0,7,8] [13,14,1,3,9] [7,3,10,9,5,6,0,8,2,1,4,0,0,14,1]) (.split 3 10 (.leaf [2,3,10] [13,0,1,5,6] [1,5,3,10,0,6,0,0,0,0,3]) (.split 3 11 (.leaf [2,3,11,12,0,7,8] [13,14,1,5,6] [7,5,3,11,0,6,13,8,2,0,0,12,0,14,1]) (.split 3 12 (.leaf [2,3,12,0,7,8] [13,14,1,5,6] [7,5,3,12,0,6,13,8,2,0,0,0,0,14,1]) (.split 3 13 (.leaf [2,10,4,5,6,0,7,8] [13,14,1,3] [7,3,10,13,5,6,0,8,2,0,4,0,0,14,1]) (.split 3 14 (.leaf [2,10,4,5,6,0,7,8] [13,14,1,3] [7,3,10,14,5,6,0,8,2,0,4,0,0,14,1]) (.dead 3))))))))))))

def c2 : Cert :=
  .leaf [2,3,4,5,11,12,0,7,8] [13,14,1,6] [7,6,3,4,5,11,13,8,2,0,0,12,0,14,1]

def c3 : Cert :=
  .leaf [2,3,4,5,6,0,7,8] [13,14,1,9] [7,9,3,4,5,6,0,8,2,1,0,0,0,14,1]

def c4 : Cert :=
  .leaf [2,3,5,11,12,0,7,8] [13,14,1,10,4,6] [7,10,3,5,6,11,13,8,2,0,4,12,0,14,1]

def c5 : Cert :=
  .split 5 0 (.leaf [2,3,4,5,0,7,8] [13,14,1,11,6] [7,11,3,4,5,0,13,8,2,0,0,6,0,14,1]) (.split 5 1 (.leaf [2,10,4,6,0,7,8] [13,14,1,3,5] [7,3,10,5,6,1,0,8,2,0,4,0,0,14,1]) (.split 5 2 (.leaf [2,3,4,5] [13,0,1,11,6] [1,11,3,4,5,2,0,0,0,0,0,6]) (.split 5 3 (.leaf [2,10,4,6,0,7,8] [13,14,1,3,5] [7,3,10,5,6,3,0,8,2,0,4,0,0,14,1]) (.split 5 4 (.leaf [2,3,4,5] [13,0,1,11,6] [1,11,3,4,5,4,0,0,0,0,0,6]) (.split 5 7 (.leaf [2,3,4,5,7,8] [13,0,1,11,6] [1,11,3,4,5,7,0,8,2,0,0,6]) (.split 5 8 (.leaf [2,3,4,5,8] [13,0,1,11,6] [1,11,3,4,5,8,0,0,2,0,0,6]) (.split 5 9 (.leaf [2,10,4,6,0,7,8] [13,14,1,3,5,9] [7,3,10,5,6,9,0,8,2,1,4,0,0,14,1]) (.split 5 10 (.leaf [2,3,4,5,10] [13,0,1,11,6] [1,11,3,4,5,10,0,0,0,0,3,6]) (.split 5 12 (.leaf [2,3,4,5,12,0,7,8] [13,14,1,11,6] [7,11,3,4,5,12,13,8,2,0,0,6,0,14,1]) (.split 5 13 (.leaf [2,10,4,6,0,7,8] [13,14,1,3,5] [7,3,10,5,6,13,0,8,2,0,4,0,0,14,1]) (.split 5 14 (.leaf [2,10,4,6,0,7,8] [13,14,1,3,5] [7,3,10,5,6,14,0,8,2,0,4,0,0,14,1]) (.dead 5))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c6 : Cert :=
  .split 11 0 (.leaf [2,3,4,5,11,0,7,8] [13,14,1,12,6] [7,12,3,4,5,11,13,8,2,0,0,0,6,14,1]) (.split 11 1 (.leaf [2,10,4,6,0,7,8] [13,14,1,3,5,11] [7,3,10,5,6,11,0,8,2,0,4,1,0,14,1]) (.split 11 2 (.leaf [2,3,4,5,11] [13,0,1,12] [1,12,3,4,5,11,0,0,0,0,0,2]) (.split 11 3 (.leaf [2,10,4,6,0,7,8] [13,14,1,3,5,11] [7,3,10,5,6,11,0,8,2,0,4,3,0,14,1]) (.split 11 4 (.leaf [2,3,4,5,11] [13,0,1,12] [1,12,3,4,5,11,0,0,0,0,0,4]) (.split 11 5 (.leaf [2,10,4,6,0,7,8] [13,14,1,3,5,11] [7,3,10,5,6,11,0,8,2,0,4,5,0,14,1]) (.split 11 7 (.leaf [2,3,4,5,11,7,8] [13,0,1,12] [1,12,3,4,5,11,0,8,2,0,0,7]) (.split 11 8 (.leaf [2,3,4,5,11,8] [13,0,1,12] [1,12,3,4,5,11,0,0,2,0,0,8]) (.split 11 9 (.leaf [2,10,4,6,0,7,8] [13,14,1,3,5,11,9] [7,3,10,5,6,11,0,8,2,1,4,9,0,14,1]) (.split 11 10 (.leaf [2,3,4,5,11,10] [13,0,1,12] [1,12,3,4,5,11,0,0,0,0,3,10]) (.split 11 13 (.leaf [2,10,4,6,0,7,8] [13,14,1,3,5,11] [7,3,10,5,6,11,0,8,2,0,4,13,0,14,1]) (.split 11 14 (.leaf [2,10,4,6,0,7,8] [13,14,1,3,5,11] [7,3,10,5,6,11,0,8,2,0,4,14,0,14,1]) (.dead 11))))))))))))

def c7 : Cert :=
  .leaf [2,3,4,5,6,0,7,8] [13,14,1] [7,13,3,4,5,6,0,8,2,0,0,0,0,14,1]

def c8 : Cert :=
  .leaf [2,3,4,5,6,0,7,8] [13,14,1] [7,14,3,4,5,6,0,8,2,0,0,0,0,14,1]

def c9 : Cert :=
  .leaf [2,10,4,6,0] [13,14,1,3,5,11,12,7] [2,3,10,5,6,11,0,1,0,0,4,12,7,14,1]

def c10 : Cert :=
  .leaf [2,3,5,11,12,7,1] [13,0,4,6] [4,2,3,5,6,11,0,1,0,0,0,12,7]

def c11 : Cert :=
  .leaf [2,10,4,6,0,8] [13,14,1,3,5,11,12,7] [8,3,10,5,6,11,0,1,2,0,4,12,7,14,1]

def c12 : Cert :=
  .leaf [2,10,4,6,0,9] [13,14,1,3,5,11,12,7] [9,3,10,5,6,11,0,1,0,2,4,12,7,14,1]

def c13 : Cert :=
  .leaf [2,3,5,11,12,7,1] [13,0,10,4,6] [10,2,3,5,6,11,0,1,0,0,4,12,7]

def c14 : Cert :=
  .leaf [2,3,4,5,11,12,7,1] [13,0] [13,2,3,4,5,11,0,1,0,0,0,12,7]

def c15 : Cert :=
  .leaf [2,3,4,5,11,12,7,1] [13,0,14] [14,2,3,4,5,11,0,1,0,0,0,12,7]

def c16 : Cert :=
  .leaf [2,3,4,5,6,0,7,9] [13,14,1,8] [7,8,3,4,5,6,0,9,1,2,0,0,0,14,1]

def c17 : Cert :=
  .leaf [2,10,4,6,0,7,9] [13,14,1,3,5,11,12,8] [7,3,10,5,6,11,0,9,3,2,4,12,8,14,1]

def c18 : Cert :=
  .leaf [2,3,5,11,12,0,7,9] [13,14,1,8,4,6] [7,8,3,5,6,11,13,9,4,2,0,12,0,14,1]

def c19 : Cert :=
  .leaf [2,10,4,6,0,7,9] [13,14,1,3,5,11,12,8] [7,3,10,5,6,11,0,9,5,2,4,12,8,14,1]

def c20 : Cert :=
  .leaf [2,3,4,5,11,12,0,7,9] [13,14,1,8,6] [7,8,3,4,5,11,13,9,6,2,0,12,0,14,1]

def c21 : Cert :=
  .leaf [2,3,5,11,12,0,7,9] [13,14,1,8,10,4,6] [7,8,3,5,6,11,13,9,10,2,4,12,0,14,1]

def c22 : Cert :=
  .leaf [2,10,4,6,0,7,9] [13,14,1,3,5,11,12,8] [7,3,10,5,6,11,0,9,11,2,4,12,8,14,1]

def c23 : Cert :=
  .leaf [2,10,4,6,0,7,9] [13,14,1,3,5,11,12,8] [7,3,10,5,6,11,0,9,12,2,4,12,8,14,1]

def c24 : Cert :=
  .leaf [2,3,4,5,6,0,7,9] [13,14,1,8] [7,8,3,4,5,6,0,9,13,2,0,0,0,14,1]

def c25 : Cert :=
  .leaf [2,3,4,5,6,0,7,9] [13,14,1,8] [7,8,3,4,5,6,0,9,14,2,0,0,0,14,1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c26 : Cert :=
  .split 12 8 (.split 1 0 (.leaf [2,3,4,5,11,12,8] [13,0,1] [1,0,3,4,5,11,0,0,2,0,0,12,8]) (.split 1 4 c0 (.split 1 5 c1 (.split 1 6 c2 (.split 1 7 (.leaf [2,3,4,5,11,12,8] [13,0,1,7] [1,7,3,4,5,11,0,1,2,0,0,12,8]) (.split 1 8 (.split 7 0 (.leaf [2,3,4,5,6,0,7] [13,14,1,8,9] [7,8,3,4,5,6,0,0,9,1,0,0,0,14,1]) (.split 7 2 (.leaf [2,3,4,5,6,0,7] [13,14,1,8,9] [7,8,3,4,5,6,0,2,9,1,0,0,0,14,1]) (.split 7 3 (.leaf [2,3,4,5,6,0,7] [13,14,1,8,9] [7,8,3,4,5,6,0,3,9,1,0,0,0,14,1]) (.split 7 4 (.leaf [2,3,4,5,6,0,7] [13,14,1,8,9] [7,8,3,4,5,6,0,4,9,1,0,0,0,14,1]) (.split 7 5 (.leaf [2,3,4,5,6,0,7] [13,14,1,8,9] [7,8,3,4,5,6,0,5,9,1,0,0,0,14,1]) (.split 7 6 (.leaf [2,3,4,5,6,0,7] [13,14,1,8,9] [7,8,3,4,5,6,0,6,9,1,0,0,0,14,1]) (.split 7 9 (.split 6 1 (.split 8 0 (.leaf [2,3,4,5,6,1] [13,0,7,8] [7,2,3,4,5,6,1,8]) (.split 8 1 c16 (.split 8 3 c17 (.split 8 4 c18 (.split 8 5 c19 (.split 8 6 c20 (.split 8 7 (.leaf [2,3,4,5,6,1] [13,0,7,8] [7,2,3,4,5,6,1,8,7]) (.split 8 10 c21 (.split 8 11 c22 (.split 8 12 c23 (.split 8 13 c24 (.split 8 14 c25 (.dead 8))))))))))))) (.split 6 2 (.leaf [2,10,4,6] [13,0,1,3,5,11,12] [1,3,10,5,6,11,2,0,0,0,4,12]) (.split 6 3 (.leaf [2,3,4,5,6] [13,0,1,8,9] [1,8,3,4,5,6,3,0,9,1]) (.split 6 4 (.leaf [2,10,4,6] [13,0,1,3,5,11,12] [1,3,10,5,6,11,4,0,0,0,4,12]) (.split 6 5 (.leaf [2,3,4,5,6] [13,0,1,8,9] [1,8,3,4,5,6,5,0,9,1]) (.split 6 7 (.leaf [2,10,4,6,7,8] [13,0,1,3,5,11,12] [1,3,10,5,6,11,7,8,2,0,4,12]) (.split 6 8 (.leaf [2,10,4,6,8] [13,0,1,3,5,11,12] [1,3,10,5,6,11,8,0,2,0,4,12]) (.split 6 9 (.leaf [2,10,4,6,9] [13,0,1,3,5,11,12] [1,3,10,5,6,11,9,0,0,2,4,12]) (.split 6 10 (.leaf [2,10,4,6] [13,0,1,3,5,11,12] [1,3,10,5,6,11,10,0,0,0,4,12]) (.split 6 11 (.leaf [2,3,4,5,6,11] [13,0,1,8,9] [1,8,3,4,5,6,11,0,9,1,0,6]) (.split 6 12 (.leaf [2,3,4,5,6,12] [13,0,1,8,9] [1,8,3,4,5,6,12,0,9,1,0,0,6]) (.split 6 14 (.split 8 0 (.leaf [2,3,4,5,6,14,1] [13,0,7,8] [7,2,3,4,5,6,14,8,0,0,0,0,0,0,1]) (.split 8 1 c16 (.split 8 3 c17 (.split 8 4 c18 (.split 8 5 c19 (.split 8 6 c20 (.split 8 7 (.leaf [2,3,4,5,6,14,1] [13,0,7,8] [7,2,3,4,5,6,14,8,7,0,0,0,0,0,1]) (.split 8 10 c21 (.split 8 11 c22 (.split 8 12 c23 (.split 8 13 c24 (.split 8 14 c25 (.dead 8))))))))))))) (.dead 6))))))))))))) (.split 7 10 (.leaf [2,3,5,11,12,8] [13,0,7,10,4,6] [7,0,3,5,6,11,0,10,2,0,4,12,8]) (.split 7 11 (.leaf [2,3,4,5,6,0,7,11] [13,14,1,8,9] [7,8,3,4,5,6,0,11,9,1,0,6,0,14,1]) (.split 7 12 (.leaf [2,3,4,5,6,0,7,12] [13,14,1,8,9] [7,8,3,4,5,6,0,12,9,1,0,0,0,14,1]) (.split 7 13 (.leaf [2,3,4,5,11,12,8] [13,0,7] [7,0,3,4,5,11,0,13,2,0,0,12,8]) (.split 7 14 (.leaf [2,3,4,5,11,12,8] [13,0,7,14] [7,0,3,4,5,11,0,14,2,0,0,12,8]) (.dead 7))))))))))))) (.split 1 9 c3 (.split 1 10 c4 (.split 1 11 c5 (.split 1 12 c6 (.split 1 13 c7 (.split 1 14 c8 (.dead 1))))))))))))) (.split 12 9 (.leaf [2,10,4,6,0,7,8] [13,14,1,3,5,11,12,9] [7,3,10,5,6,11,0,8,2,1,4,12,9,14,1]) (.split 12 10 (.split 1 0 (.leaf [2,3,4,5,11,12,10] [13,0,1] [1,0,3,4,5,11,0,0,0,0,3,12,10]) (.split 1 4 c0 (.split 1 5 c1 (.split 1 6 c2 (.split 1 7 (.leaf [2,3,4,5,11,12,10] [13,0,1,7] [1,7,3,4,5,11,0,1,0,0,3,12,10]) (.split 1 8 (.leaf [2,3,4,5,11,12,10] [13,0,1,8,9] [1,8,3,4,5,11,0,0,9,1,3,12,10]) (.split 1 9 c3 (.split 1 10 c4 (.split 1 11 c5 (.split 1 12 c6 (.split 1 13 c7 (.split 1 14 c8 (.dead 1))))))))))))) (.split 12 11 (.leaf [2,10,4,6,0,7,8] [13,14,1,3,5,11,12] [7,3,10,5,6,11,0,8,2,0,4,12,11,14,1]) (.split 12 13 (.leaf [2,10,4,6,0,7,8] [13,14,1,3,5,11,12] [7,3,10,5,6,11,0,8,2,0,4,12,13,14,1]) (.split 12 14 (.leaf [2,10,4,6,0,7,8] [13,14,1,3,5,11,12] [7,3,10,5,6,11,0,8,2,0,4,12,14,14,1]) (.dead 12))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert : Cert :=
  .split 12 1 (.leaf [2,10,4,6,0,7,8] [13,14,1,3,5,11,12] [7,3,10,5,6,11,0,8,2,0,4,12,1,14,1]) (.split 12 2 (.split 1 0 (.leaf [2,3,4,5,11,12] [13,0,1] [1,0,3,4,5,11,0,0,0,0,0,12,2]) (.split 1 4 c0 (.split 1 5 c1 (.split 1 6 c2 (.split 1 7 (.leaf [2,3,4,5,11,12] [13,0,1,7] [1,7,3,4,5,11,0,1,0,0,0,12,2]) (.split 1 8 (.leaf [2,3,4,5,11,12] [13,0,1,8,9] [1,8,3,4,5,11,0,0,9,1,0,12,2]) (.split 1 9 c3 (.split 1 10 c4 (.split 1 11 c5 (.split 1 12 c6 (.split 1 13 c7 (.split 1 14 c8 (.dead 1))))))))))))) (.split 12 3 (.leaf [2,10,4,6,0,7,8] [13,14,1,3,5,11,12] [7,3,10,5,6,11,0,8,2,0,4,12,3,14,1]) (.split 12 4 (.split 1 0 (.leaf [2,3,4,5,11,12] [13,0,1] [1,0,3,4,5,11,0,0,0,0,0,12,4]) (.split 1 4 c0 (.split 1 5 c1 (.split 1 6 c2 (.split 1 7 (.leaf [2,3,4,5,11,12] [13,0,1,7] [1,7,3,4,5,11,0,1,0,0,0,12,4]) (.split 1 8 (.leaf [2,3,4,5,11,12] [13,0,1,8,9] [1,8,3,4,5,11,0,0,9,1,0,12,4]) (.split 1 9 c3 (.split 1 10 c4 (.split 1 11 c5 (.split 1 12 c6 (.split 1 13 c7 (.split 1 14 c8 (.dead 1))))))))))))) (.split 12 5 (.leaf [2,10,4,6,0,7,8] [13,14,1,3,5,11,12] [7,3,10,5,6,11,0,8,2,0,4,12,5,14,1]) (.split 12 7 (.split 1 0 (.leaf [2,3,4,5,11,12,7,8] [13,0,1] [1,0,3,4,5,11,0,8,2,0,0,12,7]) (.split 1 4 c0 (.split 1 5 c1 (.split 1 6 c2 (.split 1 7 (.split 0 2 c9 (.split 0 3 (.leaf [2,3,4,5,6,0] [13,14,1,7] [3,7,3,4,5,6,0,1,0,0,0,0,0,14,1]) (.split 0 4 c10 (.split 0 5 (.leaf [2,3,4,5,6,0] [13,14,1,7] [5,7,3,4,5,6,0,1,0,0,0,0,0,14,1]) (.split 0 6 (.leaf [2,3,4,5,6,0] [13,14,1,7] [6,7,3,4,5,6,0,1,0,0,0,0,0,14,1]) (.split 0 8 c11 (.split 0 9 c12 (.split 0 10 c13 (.split 0 11 (.leaf [2,3,4,5,6,0,11] [13,14,1,7] [11,7,3,4,5,6,0,1,0,0,0,6,0,14,1]) (.split 0 12 (.leaf [2,3,4,5,6,0,12] [13,14,1,7] [12,7,3,4,5,6,0,1,0,0,0,0,0,14,1]) (.split 0 13 c14 (.split 0 14 c15 (.dead 0))))))))))))) (.split 1 8 (.split 0 2 c9 (.split 0 3 (.leaf [2,3,4,5,6,0] [13,14,1,8,9] [3,8,3,4,5,6,0,0,9,1,0,0,0,14,1]) (.split 0 4 c10 (.split 0 5 (.leaf [2,3,4,5,6,0] [13,14,1,8,9] [5,8,3,4,5,6,0,0,9,1,0,0,0,14,1]) (.split 0 6 (.leaf [2,3,4,5,6,0] [13,14,1,8,9] [6,8,3,4,5,6,0,0,9,1,0,0,0,14,1]) (.split 0 8 c11 (.split 0 9 c12 (.split 0 10 c13 (.split 0 11 (.leaf [2,3,4,5,6,0,11] [13,14,1,8,9] [11,8,3,4,5,6,0,0,9,1,0,6,0,14,1]) (.split 0 12 (.leaf [2,3,4,5,6,0,12] [13,14,1,8,9] [12,8,3,4,5,6,0,0,9,1,0,0,0,14,1]) (.split 0 13 c14 (.split 0 14 c15 (.dead 0))))))))))))) (.split 1 9 c3 (.split 1 10 c4 (.split 1 11 c5 (.split 1 12 c6 (.split 1 13 c7 (.split 1 14 c8 (.dead 1))))))))))))) c26)))))

theorem chkSplit (n : ℕ) (N : List (List ℕ)) (a b v w : ℕ) (y no : Cert) (K X : List (ℕ × ℕ)) :
    chk n N a b (.split v w y no) K X = (chk n N a b y ((v, w) :: K) X && chk n N a b no K ((v, w) :: X)) := rfl

theorem andI {x y : Bool} (hx : x = true) (hy : y = true) : (x && y) = true := by
  subst hx
  subst hy
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0 : chk 15 NN 2 13 cert [] [] = true := by decide +kernel

theorem ok : chk 15 NN 2 13 cert [] [] = true := p0

end PEqualNP.Outside.L_lib_29914

theorem PEqualNP.Outside.L_lib_29914 : let N : List (List ℕ) := [[1, 7], [2, 3], [3, 10], [4, 5], [5, 6], [6, 11], [0, 13], [1, 8], [2, 9], [1, 2], [3, 4], [6, 12], [0, 6], [0, 14], [0, 1]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  exact PEqualNP.Outside.L_lib_29914.sound 15 PEqualNP.Outside.L_lib_29914.NN 2 13 PEqualNP.Outside.L_lib_29914.cert PEqualNP.Outside.L_lib_29914.ok
