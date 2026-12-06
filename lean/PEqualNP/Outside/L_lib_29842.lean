import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29842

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

def NN : List (List ℕ) := [[1, 8], [2, 10], [3, 11], [4, 6], [5, 12], [0, 7], [4, 5], [0, 1], [1, 9], [1, 2], [2, 3], [3, 4], [5, 7]]

def c0 : Cert :=
  .leaf [2,11,4,12,0,8,9] [6,5,7,1,10,3] [8,10,11,6,12,7,5,1,9,2,3,4]

def c1 : Cert :=
  .leaf [2,11,4,12] [6,5,0,1,10,3] [1,10,11,6,12,0,5,0,0,0,3,4,2]

def c2 : Cert :=
  .leaf [2,11,0,8,9] [6,4,5,7,1,10,3] [8,10,11,4,5,7,4,1,9,2,3]

def c3 : Cert :=
  .leaf [2,11] [6,4,5,0,1,10,3] [1,10,11,4,5,0,4,0,0,0,3,2]

def c4 : Cert :=
  .leaf [2,11,5,0,8,9] [6,4,12,7,1,10,3] [8,10,11,4,12,0,4,1,9,2,3,5,7]

def c5 : Cert :=
  .leaf [2,3,4,12,7,1] [6,5,0,8,9] [8,2,3,4,12,0,5,1,9,0,0,0,7]

def c6 : Cert :=
  .leaf [2,11,4,12,7,1] [6,5,0,8,9,3] [8,2,11,6,12,0,5,1,9,3,0,4,7]

def c7 : Cert :=
  .leaf [2,3,1] [6,4,5,0,8,9] [8,2,3,1,5,0,4,0,9,4]

def c8 : Cert :=
  .leaf [2,3,7,1] [6,4,5,0,8,9] [8,2,3,7,5,0,4,1,9,4]

def c9 : Cert :=
  .leaf [2,3,10] [6,4,5,0,8,9] [8,0,3,10,5,0,4,0,9,4,2]

def c10 : Cert :=
  .leaf [2,3,11] [6,4,5,0,1,10] [1,10,3,11,5,0,4,0,0,0,4,3]

def c11 : Cert :=
  .leaf [2,3,11] [6,4,5,0,1,10,12] [1,10,3,11,5,0,4,0,0,0,12,3,5]

def c12 : Cert :=
  .leaf [2,3,12,7,1] [6,4,5,0,8,9] [8,2,3,12,5,0,4,1,9,4,0,0,7]

def c13 : Cert :=
  .leaf [2,3,4,12,7,1] [6,5,0,8,9] [8,2,3,4,12,0,5,1,9,5,0,0,7]

def c14 : Cert :=
  .leaf [2,3,4,12,7,1] [6,5,0,8,9] [8,2,3,4,12,0,5,1,9,6,0,0,7]

def c15 : Cert :=
  .leaf [2,3,4,12,7,1] [6,5,0,8,9] [8,2,3,4,12,0,5,1,9,8,0,0,7]

def c16 : Cert :=
  .leaf [2,11,4,12,7,1] [6,5,0,8,9,10,3] [8,2,11,6,12,0,5,1,9,10,3,4,7]

def c17 : Cert :=
  .leaf [2,3,4,12,7,1] [6,5,0,8,9,11] [8,2,3,4,12,0,5,1,9,11,0,6,7]

def c18 : Cert :=
  .leaf [2,11,4,0,8,9] [6,5,7,1,10,3] [8,10,11,6,0,7,5,1,9,2,3,4]

def c19 : Cert :=
  .leaf [2,11,4] [6,5,0,1,10,3] [1,10,11,6,2,0,5,0,0,0,3,4]

def c20 : Cert :=
  .leaf [2,3,4] [6,5,0,8,9,12] [8,0,3,4,3,0,5,0,9,12,0,0,5]

def c21 : Cert :=
  .leaf [2,3,12,5,0,1] [6,4] [1,2,3,12,6,0,4,0,0,0,0,0,5]

def c22 : Cert :=
  .split 3 0 (.leaf [2,3,0,1] [6,4] [1,2,3,0,6,0,4]) (.split 3 1 (.leaf [2,3,1] [6,4] [0,2,3,1,6,0,4]) (.split 3 2 (.leaf [2,3] [6,4] [0,0,3,2,6,0,4]) (.split 3 5 (.leaf [2,3,5,0,1] [6,4] [1,2,3,5,6,0,4]) (.split 3 7 (.leaf [2,3,7,0,1] [6,4] [1,2,3,7,6,0,4]) (.split 3 8 (.leaf [2,3,8,1] [6,4] [0,2,3,8,6,0,4,0,1]) (.split 3 9 (.leaf [2,3,9,1] [6,4] [0,2,3,9,6,0,4,0,0,1]) (.split 3 10 (.leaf [2,3,10] [6,4] [0,0,3,10,6,0,4,0,0,0,2]) (.split 3 11 (.leaf [2,3,11] [6,4] [0,0,3,11,6,0,4,0,0,0,0,3]) (.split 3 12 c21 (.dead 3))))))))))

def c23 : Cert :=
  .leaf [2,3,4,7,1] [6,5,0,8,9,12] [8,2,3,4,7,0,5,1,9,12,0,0,5]

def c24 : Cert :=
  .leaf [2,11,4,8,9] [6,5,0,1,10,3] [1,10,11,6,8,0,5,0,9,2,3,4]

def c25 : Cert :=
  .leaf [2,11,4,9] [6,5,0,1,10,3] [1,10,11,6,9,0,5,0,0,2,3,4]

def c26 : Cert :=
  .leaf [2,3,4,10] [6,5,0,8,9,12] [8,0,3,4,10,0,5,0,9,12,2,0,5]

def c27 : Cert :=
  .leaf [2,11,4] [6,5,0,1,10,3] [1,10,11,6,11,0,5,0,0,0,3,4]

def c28 : Cert :=
  .split 4 0 c18 (.split 4 1 (.leaf [2,3,4,1] [6,5,0,8,9,12] [8,2,3,4,1,0,5,0,9,12,0,0,5]) (.split 4 2 c19 (.split 4 3 c20 (.split 4 6 c22 (.split 4 7 c23 (.split 4 8 c24 (.split 4 9 c25 (.split 4 10 c26 (.split 4 11 c27 (.dead 4))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c29 : Cert :=
  .split 9 0 c5 (.split 9 3 c6 (.split 9 4 (.split 10 0 (.leaf [2,3,4,12] [6,5,0,1,10] [1,10,3,4,12,0,5,0,0,0,0,0,3]) (.split 10 1 (.leaf [2,3,4,12] [6,5,0,1,10] [1,10,3,4,12,0,5,0,0,0,1,0,3]) (.split 10 4 (.split 3 0 (.leaf [2,3,0,8,9] [6,4,5,7,1,10] [8,10,3,0,5,7,4,1,9,2,4]) (.split 3 1 c7 (.split 3 2 (.leaf [2,3] [6,4,5,0,1,10] [1,10,3,2,5,0,4,0,0,0,4]) (.split 3 5 (.leaf [2,3,5,0,8,9] [6,4,12,7,1,10] [8,10,3,5,12,0,4,1,9,2,4,0,7]) (.split 3 7 c8 (.split 3 8 (.leaf [2,3,8,9] [6,4,5,0,1,10] [1,10,3,8,5,0,4,0,9,2,4]) (.split 3 9 (.leaf [2,3,9] [6,4,5,0,1,10] [1,10,3,9,5,0,4,0,0,2,4]) (.split 3 10 c9 (.split 3 11 c10 (.split 3 12 (.leaf [2,3,12] [6,4,5,0,1,10] [1,10,3,12,5,0,4,0,0,0,4,0,3]) (.dead 3))))))))))) (.split 10 5 (.leaf [2,3,4,12] [6,5,0,1,10] [1,10,3,4,12,0,5,0,0,0,5,0,3]) (.split 10 6 (.leaf [2,3,4,12] [6,5,0,1,10] [1,10,3,4,12,0,5,0,0,0,6,0,3]) (.split 10 7 (.leaf [2,3,4,12] [6,5,0,1,10,7] [1,10,3,4,12,0,5,0,0,0,7,0,3]) (.split 10 8 (.leaf [2,3,4,12] [6,5,0,1,10,8] [1,10,3,4,12,0,5,0,1,0,8,0,3]) (.split 10 9 (.leaf [2,3,4,12] [6,5,0,1,10,9] [1,10,3,4,12,0,5,0,0,1,9,0,3]) (.split 10 11 (.leaf [2,3,4,12] [6,5,0,1,10,11] [1,10,3,4,12,0,5,0,0,0,11,6,3]) (.split 10 12 (.split 3 0 (.leaf [2,3,0,8,9] [6,4,5,7,1,10,12] [8,10,3,0,5,7,4,1,9,2,12,0,5]) (.split 3 1 c7 (.split 3 2 (.leaf [2,3] [6,4,5,0,1,10,12] [1,10,3,2,5,0,4,0,0,0,12,0,5]) (.split 3 5 (.leaf [2,3,5,0,8,9] [6,4,12,7,1,10] [8,10,3,5,12,0,4,1,9,2,12,0,7]) (.split 3 7 c8 (.split 3 8 (.leaf [2,3,8,9] [6,4,5,0,1,10,12] [1,10,3,8,5,0,4,0,9,2,12,0,5]) (.split 3 9 (.leaf [2,3,9] [6,4,5,0,1,10,12] [1,10,3,9,5,0,4,0,0,2,12,0,5]) (.split 3 10 c9 (.split 3 11 c11 (.split 3 12 c12 (.dead 3))))))))))) (.dead 10))))))))))) (.split 9 5 c13 (.split 9 6 c14 (.split 9 7 (.leaf [2,3,4,12] [6,5,0,8,9,7] [8,0,3,4,12,0,5,0,9,7,0,0,3]) (.split 9 8 c15 (.split 9 10 c16 (.split 9 11 c17 (.split 9 12 c28 (.dead 9))))))))))

def c30 : Cert :=
  .leaf [2,11,7,0,1] [6,4,12,3] [1,2,11,4,12,0,4,0,0,0,0,7,3]

def c31 : Cert :=
  .leaf [2,11,8,9] [6,4,5,0,1,10,3] [1,10,11,4,5,0,4,0,9,2,3,8]

def c32 : Cert :=
  .leaf [2,11,9] [6,4,5,0,1,10,3] [1,10,11,4,5,0,4,0,0,2,3,9]

def c33 : Cert :=
  .leaf [2,11,4,1] [6,5,7,3] [0,2,11,6,1,7,5,3,0,0,0,4]

def c34 : Cert :=
  .leaf [2,11,12,5,0,1] [6,4,3] [1,2,11,4,3,0,4,0,0,0,0,12,5]

def c35 : Cert :=
  .leaf [2,11,12,5,0,8,9] [6,4,7,1,10,3] [8,10,11,4,7,0,4,1,9,2,3,12,5]

def c36 : Cert :=
  .leaf [2,11,4,10] [6,5,7,3] [0,0,11,6,10,7,5,3,0,0,2,4]

def c37 : Cert :=
  .leaf [2,11,4,12] [6,5,0,1,10,3] [1,10,11,6,12,0,5,0,0,0,3,4,4]

def c38 : Cert :=
  .leaf [2,3,0,1] [6,4,12] [1,2,3,0,12,0,4,0,0,0,0,0,6]

def c39 : Cert :=
  .leaf [2,3,1] [6,4,12] [0,2,3,1,12,0,4,0,0,0,0,0,6]

def c40 : Cert :=
  .leaf [2,3] [6,4,12] [0,0,3,2,12,0,4,0,0,0,0,0,6]

def c41 : Cert :=
  .leaf [2,3,5,0,1] [6,4,12] [1,2,3,5,12,0,4,0,0,0,0,0,6]

def c42 : Cert :=
  .leaf [2,3,7,0,1] [6,4,12] [1,2,3,7,12,0,4,0,0,0,0,0,6]

def c43 : Cert :=
  .leaf [2,3,8,1] [6,4,12] [0,2,3,8,12,0,4,0,1,0,0,0,6]

def c44 : Cert :=
  .leaf [2,3,9,1] [6,4,12] [0,2,3,9,12,0,4,0,0,1,0,0,6]

def c45 : Cert :=
  .leaf [2,3,10] [6,4,12] [0,0,3,10,12,0,4,0,0,0,2,0,6]

def c46 : Cert :=
  .leaf [2,3,11] [6,4,12] [0,0,3,11,12,0,4,0,0,0,0,3,6]

def c47 : Cert :=
  .leaf [2,3,4] [6,5,0,8,9,7] [8,0,3,4,3,0,5,0,9,7]

def c48 : Cert :=
  .leaf [2,3,12,7,1] [6,4,5,0,8,9,11] [8,2,3,12,5,0,4,1,9,11,0,4,7]

def c49 : Cert :=
  .leaf [2,11,4,12,8,9] [6,5,0,1,10,3] [1,10,11,6,12,0,5,0,9,2,3,4,8]

def c50 : Cert :=
  .leaf [2,11,4,12,9] [6,5,0,1,10,3] [1,10,11,6,12,0,5,0,0,2,3,4,9]

def c51 : Cert :=
  .leaf [2,11,4,12] [6,5,0,1,10,3] [1,10,11,6,12,0,5,0,0,0,3,4,11]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c52 : Cert :=
  .split 3 0 c38 (.split 3 1 c39 (.split 3 2 c40 (.split 3 5 c41 (.split 3 7 c42 (.split 3 8 c43 (.split 3 9 c44 (.split 3 10 c45 (.split 3 11 c46 (.split 3 12 (.split 9 0 c5 (.split 9 3 c6 (.split 9 4 c12 (.split 9 5 c13 (.split 9 6 c14 (.split 9 7 (.split 11 0 c2 (.split 11 1 (.leaf [2,11,1] [6,4,5,0,8,9,7] [8,2,11,0,5,0,4,0,9,7,0,1]) (.split 11 2 c3 (.split 11 5 c4 (.split 11 6 (.split 5 1 (.leaf [2,11,4,12,7,0,8,9] [6,5,1,10,3] [8,10,11,6,12,1,5,0,9,2,3,4,7]) (.split 5 2 (.leaf [2,3,12,5] [6,4,7,0,8,9] [8,0,3,12,7,2,4,0,9,7,0,0,5]) (.split 5 3 (.leaf [2,11,4,12,7,0,1] [6,5,3] [1,2,11,6,12,3,5,0,0,0,0,4,7]) (.split 5 4 (.leaf [2,3,12,7,0,1] [6,4,5] [1,2,3,12,5,4,4,0,0,0,0,0,7]) (.split 5 6 (.leaf [2,3,4,12,7,0,1] [6,5] [1,2,3,4,12,6,5,0,0,0,0,0,7]) (.split 5 8 (.split 0 2 (.leaf [2,11,4,12,7,0] [6,5,8,1,10,3] [2,10,11,6,12,8,5,0,1,0,3,4,7]) (.split 0 3 (.leaf [2,11,4,12,7,1] [6,5,0,3] [3,2,11,6,12,0,5,1,0,0,0,4,7]) (.split 0 4 (.leaf [2,11,4,12,7,0] [6,5,8,1,10,3] [4,10,11,6,12,8,5,0,1,0,3,4,7]) (.split 0 5 (.leaf [2,3,4,12,7,1] [6,5,0] [5,2,3,4,12,0,5,1,0,0,0,0,7]) (.split 0 6 (.leaf [2,3,4,12,7,1] [6,5,0] [6,2,3,4,12,0,5,1,0,0,0,0,7]) (.split 0 7 (.leaf [2,11,4,12,7,0] [6,5,8,1,10,3] [7,10,11,6,12,8,5,0,1,0,3,4,7]) (.split 0 9 (.leaf [2,11,4,12,7,0,9] [6,5,8,1,10,3] [9,10,11,6,12,8,5,0,1,2,3,4,7]) (.split 0 10 (.leaf [2,11,4,12,7,1] [6,5,0,10,3] [10,2,11,6,12,0,5,1,0,0,3,4,7]) (.split 0 11 (.leaf [2,3,4,12,7,1] [6,5,0,11] [11,2,3,4,12,0,5,1,0,0,0,6,7]) (.split 0 12 (.leaf [2,3,4,7,1] [6,5,0,12] [12,2,3,4,7,0,5,1,0,0,0,0,5]) (.dead 0))))))))))) (.split 5 9 (.split 8 0 (.leaf [2,3,4,12,7,1] [6,5,0,8] [8,2,3,4,12,0,5,1,0,0,0,0,7]) (.split 8 2 (.leaf [2,11,4,12,7,0,8] [6,5,9,1,10,3] [8,10,11,6,12,9,5,0,2,1,3,4,7]) (.split 8 3 (.leaf [2,11,4,12,7,1] [6,5,0,8,3] [8,2,11,6,12,0,5,1,3,0,0,4,7]) (.split 8 4 (.leaf [2,11,4,12,7,0,8] [6,5,9,1,10,3] [8,10,11,6,12,9,5,0,4,1,3,4,7]) (.split 8 5 (.leaf [2,3,4,12,7,1] [6,5,0,8] [8,2,3,4,12,0,5,1,5,0,0,0,7]) (.split 8 6 (.leaf [2,3,4,12,7,1] [6,5,0,8] [8,2,3,4,12,0,5,1,6,0,0,0,7]) (.split 8 7 (.leaf [2,11,4,12,7,0,8] [6,5,9,1,10,3] [8,10,11,6,12,9,5,0,7,1,3,4,7]) (.split 8 10 (.leaf [2,11,4,12,7,1] [6,5,0,8,10,3] [8,2,11,6,12,0,5,1,10,0,3,4,7]) (.split 8 11 (.leaf [2,3,4,12,7,1] [6,5,0,8,11] [8,2,3,4,12,0,5,1,11,0,0,6,7]) (.split 8 12 (.leaf [2,3,4,7,1] [6,5,0,8,12] [8,2,3,4,7,0,5,1,12,0,0,0,5]) (.dead 8))))))))))) (.split 5 10 (.leaf [2,11,4,12,7,0,1] [6,5,10,3] [1,2,11,6,12,10,5,0,0,0,3,4,7]) (.split 5 11 (.leaf [2,3,4,12,7,0,1] [6,5,11] [1,2,3,4,12,11,5,0,0,0,0,6,7]) (.split 5 12 (.leaf [2,3,4,7,0,1] [6,5,12] [1,2,3,4,7,12,5,0,0,0,0,0,5]) (.dead 5))))))))))) (.split 11 7 (.leaf [2,11,7,0,1] [6,4,12] [1,2,11,0,12,0,4,0,0,0,0,7,6]) (.split 11 8 c31 (.split 11 9 c32 (.split 11 10 (.leaf [2,11,10] [6,4,5,0,8,9,7] [8,0,11,0,5,0,4,0,9,7,2,10]) (.split 11 12 c35 (.dead 11))))))))))) (.split 9 8 c15 (.split 9 10 c16 (.split 9 11 c48 (.split 9 12 c23 (.dead 9))))))))))) (.dead 3))))))))))

def c53 : Cert :=
  .leaf [2,11,4,12,7,10] [6,5,0,1,3] [1,3,11,6,12,0,5,10,0,0,2,4,7]

def c54 : Cert :=
  .leaf [2,3,0,8,9] [6,4,5,7,1] [8,4,3,0,5,7,4,1,9,2]

def c55 : Cert :=
  .leaf [2,3] [6,4,5,0,1] [1,4,3,2,5,0,4]

def c56 : Cert :=
  .leaf [2,3,5,0,8,9] [6,4,12,7,1] [8,4,3,5,12,0,4,1,9,2,0,0,7]

def c57 : Cert :=
  .leaf [2,3,7,10] [6,4,5,0,1] [1,4,3,7,5,0,4,10,0,0,2]

def c58 : Cert :=
  .leaf [2,3,8,9] [6,4,5,0,1] [1,4,3,8,5,0,4,0,9,2]

def c59 : Cert :=
  .leaf [2,3,9] [6,4,5,0,1] [1,4,3,9,5,0,4,0,0,2]

def c60 : Cert :=
  .leaf [2,3,10] [6,4,5,0,1] [1,4,3,10,5,0,4,0,0,0,2]

def c61 : Cert :=
  .leaf [2,3,11] [6,4,5,0,1] [1,4,3,11,5,0,4,0,0,0,0,3]

def c62 : Cert :=
  .leaf [2,3,12,7,10] [6,4,5,0,1] [1,4,3,12,5,0,4,10,0,0,2,0,7]

def c63 : Cert :=
  .leaf [2,11,1] [6,4,5,7,10,3] [0,2,11,4,5,7,4,10,0,0,3,1]

def c64 : Cert :=
  .leaf [2,3,4,12,7,10] [6,5,0,1] [1,0,3,4,12,0,5,10,0,0,2,0,7]

def c65 : Cert :=
  .leaf [2,3,1] [6,4,5,0,8,9,7] [8,2,3,1,5,0,4,0,9,7]

def c66 : Cert :=
  .leaf [2,3,1] [6,4,5,0,8,9,11] [8,2,3,1,5,0,4,0,9,11,0,4]

def c67 : Cert :=
  .split 9 0 c5 (.split 9 3 c6 (.split 9 4 c7 (.split 9 5 c13 (.split 9 6 c14 (.split 9 7 c65 (.split 9 8 c15 (.split 9 10 c16 (.split 9 11 c66 (.split 9 12 c23 (.dead 9))))))))))

def c68 : Cert :=
  .leaf [2,3,4,12,7,10] [6,5,0,1] [1,5,3,4,12,0,5,10,0,0,2,0,7]

def c69 : Cert :=
  .leaf [2,3,4,12,7,10] [6,5,0,1] [1,6,3,4,12,0,5,10,0,0,2,0,7]

def c70 : Cert :=
  .leaf [2,3,4,12,7,10] [6,5,0,1,8] [1,8,3,4,12,0,5,10,1,0,2,0,7]

def c71 : Cert :=
  .leaf [2,3,4,12,7,10] [6,5,0,1,9] [1,9,3,4,12,0,5,10,0,1,2,0,7]

def c72 : Cert :=
  .leaf [2,3,0,8,9] [6,4,5,7,1,11] [8,11,3,0,5,7,4,1,9,2,0,4]

def c73 : Cert :=
  .leaf [2,3] [6,4,5,0,1,11] [1,11,3,2,5,0,4,0,0,0,0,4]

def c74 : Cert :=
  .leaf [2,3,5,0,8,9] [6,4,12,7,1,11] [8,11,3,5,12,0,4,1,9,2,0,4,7]

def c75 : Cert :=
  .leaf [2,3,7,10] [6,4,5,0,1,11] [1,11,3,7,5,0,4,10,0,0,2,4]

def c76 : Cert :=
  .leaf [2,3,8,9] [6,4,5,0,1,11] [1,11,3,8,5,0,4,0,9,2,0,4]

def c77 : Cert :=
  .leaf [2,3,9] [6,4,5,0,1,11] [1,11,3,9,5,0,4,0,0,2,0,4]

def c78 : Cert :=
  .leaf [2,3,10] [6,4,5,0,1,11] [1,11,3,10,5,0,4,0,0,0,2,4]

def c79 : Cert :=
  .leaf [2,3,11] [6,4,5,0,8,9] [8,0,3,11,5,0,4,0,9,4,0,3]

def c80 : Cert :=
  .leaf [2,3,11] [6,4,5,0,1,10] [1,10,3,11,5,0,4,0,0,0,0,3]

def c81 : Cert :=
  .leaf [2,3,11] [6,4,5,0,1,10] [1,10,3,11,5,0,4,0,0,0,1,3]

def c82 : Cert :=
  .leaf [2,3,11] [6,4,5,0,1,10] [1,10,3,11,5,0,4,0,0,0,5,3]

def c83 : Cert :=
  .leaf [2,3,11] [6,4,5,0,1,10] [1,10,3,11,5,0,4,0,0,0,6,3]

def c84 : Cert :=
  .leaf [2,3,11] [6,4,5,0,1,10,7] [1,10,3,11,5,0,4,0,0,0,7,3]

def c85 : Cert :=
  .leaf [2,3,11] [6,4,5,0,1,10,8] [1,10,3,11,5,0,4,0,1,0,8,3]

def c86 : Cert :=
  .leaf [2,3,11] [6,4,5,0,1,10,9] [1,10,3,11,5,0,4,0,0,1,9,3]

def c87 : Cert :=
  .leaf [2,3,4,12,7,1] [6,5,0,8,9,11,10] [8,2,3,4,12,0,5,1,9,11,11,10,7]

def c88 : Cert :=
  .split 9 0 c5 (.split 9 3 c6 (.split 9 4 c7 (.split 9 5 c13 (.split 9 6 c14 (.split 9 7 c65 (.split 9 8 c15 (.split 9 10 c16 (.split 9 11 c66 (.split 9 12 c26 (.dead 9))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c89 : Cert :=
  .split 4 7 (.split 12 0 c0 (.split 12 1 (.leaf [2,11,4,12,1] [6,5,7,10,3] [0,2,11,6,12,7,5,10,0,0,3,4,1]) (.split 12 2 c1 (.split 12 3 (.split 11 0 c2 (.split 11 1 c63 (.split 11 2 c3 (.split 11 5 c4 (.split 11 6 c29 (.split 11 7 c30 (.split 11 8 c31 (.split 11 9 c32 (.split 11 10 (.leaf [2,11,10] [6,4,12,3] [0,0,11,4,12,0,4,0,0,0,2,10,3]) (.split 11 12 c35 (.dead 11))))))))))) (.split 12 4 c37 (.split 12 6 c52 (.split 12 8 c49 (.split 12 9 c50 (.split 12 10 (.split 1 0 c64 (.split 1 3 c53 (.split 1 4 (.split 3 0 c54 (.split 3 1 c67 (.split 3 2 c55 (.split 3 5 c56 (.split 3 7 c57 (.split 3 8 c58 (.split 3 9 c59 (.split 3 10 c60 (.split 3 11 c61 (.split 3 12 c62 (.dead 3))))))))))) (.split 1 5 c68 (.split 1 6 c69 (.split 1 7 (.leaf [2,3,4,12,10] [6,5,0,1,7] [1,7,3,4,12,0,5,0,0,0,2,0,10]) (.split 1 8 c70 (.split 1 9 c71 (.split 1 11 (.split 3 0 c72 (.split 3 1 c67 (.split 3 2 c73 (.split 3 5 c74 (.split 3 7 c75 (.split 3 8 c76 (.split 3 9 c77 (.split 3 10 c78 (.split 3 11 (.split 9 0 c5 (.split 9 3 c6 (.split 9 4 c79 (.split 9 5 c13 (.split 9 6 c14 (.split 9 7 (.leaf [2,3,4,12,10] [6,5,0,8,9,7] [8,0,3,4,12,0,5,0,9,7,2,0,10]) (.split 9 8 c15 (.split 9 10 c16 (.split 9 11 (.split 10 0 c80 (.split 10 1 c81 (.split 10 4 c10 (.split 10 5 c82 (.split 10 6 c83 (.split 10 7 c84 (.split 10 8 c85 (.split 10 9 c86 (.split 10 11 (.split 11 0 c2 (.split 11 1 c63 (.split 11 2 c3 (.split 11 5 c4 (.split 11 6 c17 (.split 11 7 (.leaf [2,11,7,0,1] [6,4,12,10,3] [1,2,11,4,12,0,4,0,0,0,3,7,10]) (.split 11 8 c31 (.split 11 9 c32 (.split 11 10 c87 (.split 11 12 c35 (.dead 11))))))))))) (.split 10 12 c11 (.dead 10))))))))))) (.split 9 12 c23 (.dead 9))))))))))) (.split 3 12 (.leaf [2,3,12,5,0,8,9] [6,4,7,1,11] [8,11,3,12,7,0,4,1,9,2,0,4,5]) (.dead 3))))))))))) (.split 1 12 (.leaf [2,3,4,7,10] [6,5,0,1,12] [1,12,3,4,7,0,5,10,0,0,2,0,5]) (.dead 1))))))))))) (.split 12 11 c51 (.dead 12))))))))))) (.split 4 8 c24 (.split 4 9 c25 (.split 4 10 (.split 1 0 c64 (.split 1 3 c53 (.split 1 4 (.split 3 0 c54 (.split 3 1 c88 (.split 3 2 c55 (.split 3 5 c56 (.split 3 7 c57 (.split 3 8 c58 (.split 3 9 c59 (.split 3 10 c60 (.split 3 11 c61 (.split 3 12 c62 (.dead 3))))))))))) (.split 1 5 c68 (.split 1 6 c69 (.split 1 7 (.leaf [2,3,4,10] [6,5,0,1,7] [1,7,3,4,10,0,5,0,0,0,2]) (.split 1 8 c70 (.split 1 9 c71 (.split 1 11 (.split 3 0 c72 (.split 3 1 c88 (.split 3 2 c73 (.split 3 5 c74 (.split 3 7 c75 (.split 3 8 c76 (.split 3 9 c77 (.split 3 10 c78 (.split 3 11 (.split 9 0 c5 (.split 9 3 c6 (.split 9 4 c79 (.split 9 5 c13 (.split 9 6 c14 (.split 9 7 (.leaf [2,3,4,10] [6,5,0,8,9,7] [8,0,3,4,10,0,5,0,9,7,2]) (.split 9 8 c15 (.split 9 10 c16 (.split 9 11 (.split 10 0 c80 (.split 10 1 c81 (.split 10 4 c10 (.split 10 5 c82 (.split 10 6 c83 (.split 10 7 c84 (.split 10 8 c85 (.split 10 9 c86 (.split 10 11 (.split 11 0 c2 (.split 11 1 c63 (.split 11 2 c3 (.split 11 5 c4 (.split 11 6 c17 (.split 11 7 (.leaf [2,11,7,0,1] [6,4,10,3] [1,2,11,4,10,0,4,0,0,0,3,7]) (.split 11 8 c31 (.split 11 9 c32 (.split 11 10 c87 (.split 11 12 (.leaf [2,11,12,5,0,1] [6,4,10,3] [1,2,11,4,10,0,4,0,0,0,3,12,5]) (.dead 11))))))))))) (.split 10 12 c11 (.dead 10))))))))))) (.split 9 12 c26 (.dead 9))))))))))) (.split 3 12 (.leaf [2,3,12,7,10] [6,4,5,0,1,11] [1,11,3,12,5,0,4,10,0,0,2,4,7]) (.dead 3))))))))))) (.split 1 12 (.leaf [2,3,4,10] [6,5,0,1,12] [1,12,3,4,10,0,5,0,0,0,2,0,5]) (.dead 1))))))))))) (.split 4 11 c27 (.dead 4)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c90 : Cert :=
  .split 7 5 (.split 4 0 c18 (.split 4 1 (.leaf [2,3,4,1] [6,5,7] [0,2,3,4,1,7,5,5]) (.split 4 2 c19 (.split 4 3 (.leaf [2,3,4] [6,5,7] [0,0,3,4,3,7,5,5]) (.split 4 6 c22 (.split 4 7 (.split 12 0 c0 (.split 12 1 (.leaf [2,3,4,12,1] [6,5,7] [0,2,3,4,12,7,5,5,0,0,0,0,1]) (.split 12 2 c1 (.split 12 3 (.leaf [2,3,4,12] [6,5,7] [0,0,3,4,12,7,5,5,0,0,0,0,3]) (.split 12 4 c37 (.split 12 6 c52 (.split 12 8 c49 (.split 12 9 c50 (.split 12 10 (.leaf [2,3,4,12,10] [6,5,7] [0,0,3,4,12,7,5,5,0,0,2,0,10]) (.split 12 11 c51 (.dead 12))))))))))) (.split 4 8 c24 (.split 4 9 c25 (.split 4 10 (.leaf [2,3,4,10] [6,5,7] [0,0,3,4,10,7,5,5,0,0,2]) (.split 4 11 c27 (.dead 4))))))))))) (.split 7 6 (.split 4 0 c18 (.split 4 1 (.leaf [2,3,4,1] [6,5,7] [0,2,3,4,1,7,5,6]) (.split 4 2 c19 (.split 4 3 (.leaf [2,3,4] [6,5,7] [0,0,3,4,3,7,5,6]) (.split 4 6 c22 (.split 4 7 (.split 12 0 c0 (.split 12 1 (.leaf [2,3,4,12,1] [6,5,7] [0,2,3,4,12,7,5,6,0,0,0,0,1]) (.split 12 2 c1 (.split 12 3 (.leaf [2,3,4,12] [6,5,7] [0,0,3,4,12,7,5,6,0,0,0,0,3]) (.split 12 4 c37 (.split 12 6 c52 (.split 12 8 c49 (.split 12 9 c50 (.split 12 10 (.leaf [2,3,4,12,10] [6,5,7] [0,0,3,4,12,7,5,6,0,0,2,0,10]) (.split 12 11 c51 (.dead 12))))))))))) (.split 4 8 c24 (.split 4 9 c25 (.split 4 10 (.leaf [2,3,4,10] [6,5,7] [0,0,3,4,10,7,5,6,0,0,2]) (.split 4 11 c27 (.dead 4))))))))))) (.split 7 8 (.leaf [2,11,4,12,7,8,9] [6,5,0,1,10,3] [1,10,11,6,12,0,5,8,9,2,3,4,7]) (.split 7 9 (.leaf [2,11,4,12,7,9] [6,5,0,1,10,3] [1,10,11,6,12,0,5,9,0,2,3,4,7]) (.split 7 10 (.split 4 0 c18 (.split 4 1 (.leaf [2,11,4,1] [6,5,7,10,3] [0,2,11,6,1,7,5,10,0,0,3,4]) (.split 4 2 c19 (.split 4 3 (.split 11 0 c2 (.split 11 1 (.leaf [2,11,1] [6,4,3] [0,2,11,4,3,0,4,0,0,0,0,1]) (.split 11 2 c3 (.split 11 5 c4 (.split 11 6 (.split 1 0 (.leaf [2,3,4] [6,5,0,1] [1,0,3,4,3,0,5]) (.split 1 3 c53 (.split 1 4 (.split 3 0 c54 (.split 3 1 (.split 9 0 c5 (.split 9 3 c6 (.split 9 4 c7 (.split 9 5 c13 (.split 9 6 c14 (.split 9 7 c47 (.split 9 8 c15 (.split 9 10 c16 (.split 9 11 c17 (.split 9 12 c20 (.dead 9))))))))))) (.split 3 2 c55 (.split 3 5 c56 (.split 3 7 c57 (.split 3 8 c58 (.split 3 9 c59 (.split 3 10 c60 (.split 3 11 c61 (.split 3 12 c62 (.dead 3))))))))))) (.split 1 5 (.leaf [2,3,4] [6,5,0,1] [1,5,3,4,3,0,5]) (.split 1 6 (.leaf [2,3,4] [6,5,0,1] [1,6,3,4,3,0,5]) (.split 1 7 (.leaf [2,3,4] [6,5,0,1,7] [1,7,3,4,3,0,5]) (.split 1 8 (.leaf [2,3,4] [6,5,0,1,8] [1,8,3,4,3,0,5,0,1]) (.split 1 9 (.leaf [2,3,4] [6,5,0,1,9] [1,9,3,4,3,0,5,0,0,1]) (.split 1 11 (.leaf [2,3,4] [6,5,0,1,11] [1,11,3,4,3,0,5,0,0,0,0,6]) (.split 1 12 (.leaf [2,3,4] [6,5,0,1,12] [1,12,3,4,3,0,5,0,0,0,0,0,5]) (.dead 1))))))))))) (.split 11 7 (.leaf [2,11,7,0,1] [6,4,3] [1,2,11,4,3,0,4,0,0,0,0,7]) (.split 11 8 c31 (.split 11 9 c32 (.split 11 10 (.leaf [2,11,10] [6,4,3] [0,0,11,4,3,0,4,0,0,0,2,10]) (.split 11 12 c34 (.dead 11))))))))))) (.split 4 6 c22 c89))))) (.split 7 11 (.leaf [2,11,4,12,7] [6,5,0,1,10,3] [1,10,11,6,12,0,5,11,0,0,3,4,7]) (.split 7 12 (.leaf [2,11,4,12,7] [6,5,0,1,10,3] [1,10,11,6,12,0,5,12,0,0,3,4,7]) (.dead 7)))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c91 : Cert :=
  .split 7 3 (.split 12 0 c0 (.split 12 1 (.leaf [2,11,4,12,1] [6,5,7,3] [0,2,11,6,12,7,5,3,0,0,0,4,1]) (.split 12 2 c1 (.split 12 3 (.split 11 0 c2 (.split 11 1 (.leaf [2,11,1] [6,4,5,7,3] [0,2,11,4,5,7,4,3,0,0,0,1]) (.split 11 2 c3 (.split 11 5 c4 (.split 11 6 c29 (.split 11 7 c30 (.split 11 8 c31 (.split 11 9 c32 (.split 11 10 (.leaf [2,11,10] [6,4,5,7,3] [0,0,11,4,5,7,4,3,0,0,2,10]) (.split 11 12 (.split 4 0 c18 (.split 4 1 c33 (.split 4 2 c19 (.split 4 3 c34 (.split 4 6 c22 (.split 4 7 c35 (.split 4 8 c24 (.split 4 9 c25 (.split 4 10 c36 (.split 4 11 c27 (.dead 4))))))))))) (.dead 11))))))))))) (.split 12 4 c37 (.split 12 6 (.split 3 0 c38 (.split 3 1 c39 (.split 3 2 c40 (.split 3 5 c41 (.split 3 7 c42 (.split 3 8 c43 (.split 3 9 c44 (.split 3 10 c45 (.split 3 11 c46 (.split 3 12 (.split 9 0 c5 (.split 9 3 c6 (.split 9 4 c12 (.split 9 5 c13 (.split 9 6 c14 (.split 9 7 (.split 4 0 c18 (.split 4 1 c33 (.split 4 2 c19 (.split 4 3 c47 (.split 4 6 c21 (.split 4 7 (.split 10 0 (.leaf [2,3,4,12,7] [6,5,0,1,10] [1,10,3,4,12,0,5,3,0,0,0,0,7]) (.split 10 1 (.leaf [2,3,4,12,7] [6,5,0,1,10] [1,10,3,4,12,0,5,3,0,0,1,0,7]) (.split 10 4 (.leaf [2,3,12,5,0,8,9] [6,4,7,1,10] [8,10,3,12,7,0,4,1,9,2,4,0,5]) (.split 10 5 (.leaf [2,3,4,12,7] [6,5,0,1,10] [1,10,3,4,12,0,5,3,0,0,5,0,7]) (.split 10 6 (.leaf [2,3,4,12,7] [6,5,0,1,10] [1,10,3,4,12,0,5,3,0,0,6,0,7]) (.split 10 7 (.leaf [2,3,12,5,0,8,9] [6,4,7,1,10] [8,10,3,12,7,0,4,1,9,2,7,0,5]) (.split 10 8 (.leaf [2,3,4,12,7] [6,5,0,1,10,8] [1,10,3,4,12,0,5,3,1,0,8,0,7]) (.split 10 9 (.leaf [2,3,4,12,7] [6,5,0,1,10,9] [1,10,3,4,12,0,5,3,0,1,9,0,7]) (.split 10 11 (.leaf [2,3,12,5,0,8,9] [6,4,7,1,10,11] [8,10,3,12,7,0,4,1,9,2,11,4,5]) (.split 10 12 (.leaf [2,3,4,7] [6,5,0,1,10,12] [1,10,3,4,7,0,5,3,0,0,12,0,5]) (.dead 10))))))))))) (.split 4 8 c24 (.split 4 9 c25 (.split 4 10 c36 (.split 4 11 c27 (.dead 4))))))))))) (.split 9 8 c15 (.split 9 10 c16 (.split 9 11 c48 (.split 9 12 c28 (.dead 9))))))))))) (.dead 3))))))))))) (.split 12 8 c49 (.split 12 9 c50 (.split 12 10 (.leaf [2,11,4,12,10] [6,5,7,3] [0,0,11,6,12,7,5,3,0,0,2,4,10]) (.split 12 11 c51 (.dead 12))))))))))) (.split 7 4 (.leaf [2,11,4,12,7] [6,5,0,1,10,3] [1,10,11,6,12,0,5,4,0,0,3,4,7]) c90)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c92 : Cert :=
  .split 12 0 c0 (.split 12 1 (.leaf [2,11,4,12,1] [6,5,7,3] [0,2,11,6,12,7,5,3,0,0,0,4,1]) (.split 12 2 c1 (.split 12 3 (.split 11 0 c2 (.split 11 1 (.leaf [2,11,1] [6,4,5,7,3] [0,2,11,4,5,7,4,3,0,0,0,1]) (.split 11 2 c3 (.split 11 5 c4 (.split 11 6 c29 (.split 11 7 c30 (.split 11 8 c31 (.split 11 9 c32 (.split 11 10 (.leaf [2,11,10] [6,4,5,7,3] [0,0,11,4,5,7,4,3,0,0,2,10]) (.split 11 12 (.split 4 0 c18 (.split 4 1 c33 (.split 4 2 c19 (.split 4 3 c34 (.split 4 6 c22 (.split 4 7 c35 (.split 4 8 c24 (.split 4 9 c25 (.split 4 10 c36 (.split 4 11 c27 (.dead 4))))))))))) (.dead 11))))))))))) (.split 12 4 c37 (.split 12 6 (.split 3 0 c38 (.split 3 1 c39 (.split 3 2 c40 (.split 3 5 c41 (.split 3 7 c42 (.split 3 8 c43 (.split 3 9 c44 (.split 3 10 c45 (.split 3 11 c46 (.split 3 12 (.split 9 0 c5 (.split 9 3 c6 (.split 9 4 c12 (.split 9 5 c13 (.split 9 6 c14 (.split 9 7 (.split 4 0 c18 (.split 4 1 c33 (.split 4 2 c19 (.split 4 3 c47 (.split 4 6 c21 (.split 4 7 (.split 10 0 (.leaf [2,3,4,12,7] [6,5,0,1,10] [1,10,3,4,12,0,5,3,0,0,0,0,7]) (.split 10 1 (.leaf [2,3,4,12,7] [6,5,0,1,10] [1,10,3,4,12,0,5,3,0,0,1,0,7]) (.split 10 4 (.leaf [2,3,12,5,0,8,9] [6,4,7,1,10] [8,10,3,12,7,0,4,1,9,2,4,0,5]) (.split 10 5 (.leaf [2,3,4,12,7] [6,5,0,1,10] [1,10,3,4,12,0,5,3,0,0,5,0,7]) (.split 10 6 (.leaf [2,3,4,12,7] [6,5,0,1,10] [1,10,3,4,12,0,5,3,0,0,6,0,7]) (.split 10 7 (.leaf [2,3,12,5,0,8,9] [6,4,7,1,10] [8,10,3,12,7,0,4,1,9,2,7,0,5]) (.split 10 8 (.leaf [2,3,4,12,7] [6,5,0,1,10,8] [1,10,3,4,12,0,5,3,1,0,8,0,7]) (.split 10 9 (.leaf [2,3,4,12,7] [6,5,0,1,10,9] [1,10,3,4,12,0,5,3,0,1,9,0,7]) (.split 10 11 (.leaf [2,3,12,5,0,8,9] [6,4,7,1,10,11] [8,10,3,12,7,0,4,1,9,2,11,4,5]) (.split 10 12 (.leaf [2,3,4,7] [6,5,0,1,10,12] [1,10,3,4,7,0,5,3,0,0,12,0,5]) (.dead 10))))))))))) (.split 4 8 c24 (.split 4 9 c25 (.split 4 10 c36 (.split 4 11 c27 (.dead 4))))))))))) (.split 9 8 c15 (.split 9 10 c16 (.split 9 11 c48 (.split 9 12 c28 (.dead 9))))))))))) (.dead 3))))))))))) (.split 12 8 c49 (.split 12 9 c50 (.split 12 10 (.leaf [2,11,4,12,10] [6,5,7,3] [0,0,11,6,12,7,5,3,0,0,2,4,10]) (.split 12 11 c51 (.dead 12))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert : Cert :=
  .split 7 2 (.leaf [2,11,4,12,7] [6,5,0,1,10,3] [1,10,11,6,12,0,5,2,0,0,3,4,7]) (.split 7 3 (.split 12 0 c0 (.split 12 1 (.leaf [2,11,4,12,1] [6,5,7,3] [0,2,11,6,12,7,5,3,0,0,0,4,1]) (.split 12 2 c1 (.split 12 3 (.split 11 0 c2 (.split 11 1 (.leaf [2,11,1] [6,4,5,7,3] [0,2,11,4,5,7,4,3,0,0,0,1]) (.split 11 2 c3 (.split 11 5 c4 (.split 11 6 c29 (.split 11 7 c30 (.split 11 8 c31 (.split 11 9 c32 (.split 11 10 (.leaf [2,11,10] [6,4,5,7,3] [0,0,11,4,5,7,4,3,0,0,2,10]) (.split 11 12 (.split 4 0 c18 (.split 4 1 c33 (.split 4 2 c19 (.split 4 3 c34 (.split 4 6 c22 (.split 4 7 c35 (.split 4 8 c24 (.split 4 9 c25 (.split 4 10 c36 (.split 4 11 c27 (.dead 4))))))))))) (.dead 11))))))))))) (.split 12 4 c37 (.split 12 6 (.split 3 0 c38 (.split 3 1 c39 (.split 3 2 c40 (.split 3 5 c41 (.split 3 7 c42 (.split 3 8 c43 (.split 3 9 c44 (.split 3 10 c45 (.split 3 11 c46 (.split 3 12 (.split 9 0 c5 (.split 9 3 c6 (.split 9 4 c12 (.split 9 5 c13 (.split 9 6 c14 (.split 9 7 (.split 4 0 c18 (.split 4 1 c33 (.split 4 2 c19 (.split 4 3 c47 (.split 4 6 c21 (.split 4 7 (.split 10 0 (.leaf [2,3,4,12,7] [6,5,0,1,10] [1,10,3,4,12,0,5,3,0,0,0,0,7]) (.split 10 1 (.leaf [2,3,4,12,7] [6,5,0,1,10] [1,10,3,4,12,0,5,3,0,0,1,0,7]) (.split 10 4 (.leaf [2,3,12,5,0,8,9] [6,4,7,1,10] [8,10,3,12,7,0,4,1,9,2,4,0,5]) (.split 10 5 (.leaf [2,3,4,12,7] [6,5,0,1,10] [1,10,3,4,12,0,5,3,0,0,5,0,7]) (.split 10 6 (.leaf [2,3,4,12,7] [6,5,0,1,10] [1,10,3,4,12,0,5,3,0,0,6,0,7]) (.split 10 7 (.leaf [2,3,12,5,0,8,9] [6,4,7,1,10] [8,10,3,12,7,0,4,1,9,2,7,0,5]) (.split 10 8 (.leaf [2,3,4,12,7] [6,5,0,1,10,8] [1,10,3,4,12,0,5,3,1,0,8,0,7]) (.split 10 9 (.leaf [2,3,4,12,7] [6,5,0,1,10,9] [1,10,3,4,12,0,5,3,0,1,9,0,7]) (.split 10 11 (.leaf [2,3,12,5,0,8,9] [6,4,7,1,10,11] [8,10,3,12,7,0,4,1,9,2,11,4,5]) (.split 10 12 (.leaf [2,3,4,7] [6,5,0,1,10,12] [1,10,3,4,7,0,5,3,0,0,12,0,5]) (.dead 10))))))))))) (.split 4 8 c24 (.split 4 9 c25 (.split 4 10 c36 (.split 4 11 c27 (.dead 4))))))))))) (.split 9 8 c15 (.split 9 10 c16 (.split 9 11 c48 (.split 9 12 c28 (.dead 9))))))))))) (.dead 3))))))))))) (.split 12 8 c49 (.split 12 9 c50 (.split 12 10 (.leaf [2,11,4,12,10] [6,5,7,3] [0,0,11,6,12,7,5,3,0,0,2,4,10]) (.split 12 11 c51 (.dead 12))))))))))) (.split 7 4 (.leaf [2,11,4,12,7] [6,5,0,1,10,3] [1,10,11,6,12,0,5,4,0,0,3,4,7]) c90))

theorem chkSplit (n : ℕ) (N : List (List ℕ)) (a b v w : ℕ) (y no : Cert) (K X : List (ℕ × ℕ)) :
    chk n N a b (.split v w y no) K X = (chk n N a b y ((v, w) :: K) X && chk n N a b no K ((v, w) :: X)) := rfl

theorem andI {x y : Bool} (hx : x = true) (hy : y = true) : (x && y) = true := by
  subst hx
  subst hy
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p4 : chk 13 NN 2 6 (.split 7 4 (.leaf [2,11,4,12,7] [6,5,0,1,10,3] [1,10,11,6,12,0,5,4,0,0,3,4,7]) c90) [] [(7, 3), (7, 2)] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3 : chk 13 NN 2 6 c92 [(7, 3)] [(7, 2)] = true := by decide +kernel

theorem p2 : chk 13 NN 2 6 (.split 7 3 c92 (.split 7 4 (.leaf [2,11,4,12,7] [6,5,0,1,10,3] [1,10,11,6,12,0,5,4,0,0,3,4,7]) c90)) [] [(7, 2)] = true :=
  (chkSplit 13 NN 2 6 7 3 c92 (.split 7 4 (.leaf [2,11,4,12,7] [6,5,0,1,10,3] [1,10,11,6,12,0,5,4,0,0,3,4,7]) c90) [] [(7, 2)]).trans (andI p3 p4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1 : chk 13 NN 2 6 (.leaf [2,11,4,12,7] [6,5,0,1,10,3] [1,10,11,6,12,0,5,2,0,0,3,4,7]) [(7, 2)] [] = true := by decide +kernel

theorem p0 : chk 13 NN 2 6 (.split 7 2 (.leaf [2,11,4,12,7] [6,5,0,1,10,3] [1,10,11,6,12,0,5,2,0,0,3,4,7]) c91) [] [] = true :=
  (chkSplit 13 NN 2 6 7 2 (.leaf [2,11,4,12,7] [6,5,0,1,10,3] [1,10,11,6,12,0,5,2,0,0,3,4,7]) c91 [] []).trans (andI p1 p2)

theorem ok : chk 13 NN 2 6 cert [] [] = true := p0

end PEqualNP.Outside.L_lib_29842

theorem PEqualNP.Outside.L_lib_29842 : let N : List (List ℕ) := [[1, 8], [2, 10], [3, 11], [4, 6], [5, 12], [0, 7], [4, 5], [0, 1], [1, 9], [1, 2], [2, 3], [3, 4], [5, 7]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 6 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  exact PEqualNP.Outside.L_lib_29842.sound 13 PEqualNP.Outside.L_lib_29842.NN 2 6 PEqualNP.Outside.L_lib_29842.cert PEqualNP.Outside.L_lib_29842.ok
