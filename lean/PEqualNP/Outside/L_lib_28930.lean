import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28930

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

def NN : List (List ℕ) := [[1, 3], [2, 6], [0, 8], [1, 4], [2, 5], [1, 2], [2, 7], [0, 2], [0, 9], [0, 1]]

def c0 : Cert :=
  .leaf [6,2,0] [9,1,3] [2,3,0,1,0,0,2,0,0,1]

def c1 : Cert :=
  .leaf [6,2,0] [9,1,4,5] [2,4,0,0,5,1,2,0,0,1]

def c2 : Cert :=
  .split 1 0 (.leaf [6,2,3,4] [9,0,1] [1,0,3,4,2,0,2]) (.split 1 3 c0 (.split 1 4 c1 (.split 1 5 (.leaf [6,2,0] [9,1,5] [2,5,0,0,0,1,2,0,0,1]) (.split 1 7 (.leaf [6,2,3,4] [9,0,1,7] [1,7,3,4,2,0,2]) (.split 1 8 (.leaf [6,2,0] [9,1,8] [2,8,0,0,0,0,2,0,9,1]) (.split 1 9 (.leaf [6,2,0] [9,1] [2,9,0,0,0,0,2,0,0,1]) (.dead 1)))))))

def c3 : Cert :=
  .leaf [6,7,0] [9,1,2,3] [6,2,3,1,0,0,7,0,0,1]

def c4 : Cert :=
  .leaf [6,2,3,1] [9,0,7] [7,2,3,1,0,0,2]

def c5 : Cert :=
  .leaf [6,2,3,1] [9,0,8] [8,2,3,1,0,0,2]

def c6 : Cert :=
  .leaf [6,2,3,1] [9,0] [9,2,3,1,0,0,2]

def c7 : Cert :=
  .leaf [6,2,4] [9,0,1] [1,0,4,0,2,0,2]

def c8 : Cert :=
  .leaf [6,2,4] [9,0,1,3] [1,3,4,1,2,0,2]

def c9 : Cert :=
  .leaf [6,2,0,3] [9,1,4,5] [3,4,0,0,5,1,2,0,0,1]

def c10 : Cert :=
  .leaf [6,2,0,3] [9,1,4,5] [3,4,0,2,5,1,2,0,0,1]

def c11 : Cert :=
  .leaf [6,2,0,3] [9,1,4,5] [3,4,0,6,5,1,2,0,0,1]

def c12 : Cert :=
  .leaf [6,2,0,3,7] [9,1,4,5] [3,4,0,7,5,1,2,0,0,1]

def c13 : Cert :=
  .leaf [6,2,0,3,8] [9,1,4,5] [3,4,0,8,5,1,2,0,0,1]

def c14 : Cert :=
  .leaf [6,2,4] [9,0,3] [3,0,4,9,2,0,2]

def c15 : Cert :=
  .leaf [6,2,0,3,4] [9,1,5] [3,5,0,4,2,1,2,0,0,1]

def c16 : Cert :=
  .leaf [6,2,4] [9,0,1,7] [1,7,4,0,2,0,2]

def c17 : Cert :=
  .leaf [6,2,0,3,4] [9,1,8] [3,8,0,4,2,0,2,0,9,1]

def c18 : Cert :=
  .leaf [6,2,0,3,4] [9,1] [3,9,0,4,2,0,2,0,0,1]

def c19 : Cert :=
  .split 1 0 (.leaf [6,2,5] [9,0,1] [1,0,5,0,0,2,2]) (.split 1 3 (.leaf [6,2,5] [9,0,1,3] [1,3,5,1,0,2,2]) (.split 1 4 (.split 4 0 (.leaf [6,2,5,1] [9,0,3,4] [3,2,5,4,0,1,2]) (.split 4 1 (.leaf [6,2,5] [9,0,1,4] [1,4,5,0,1,2,2]) (.split 4 3 (.leaf [6,2,5,1] [9,0,3,4] [3,2,5,4,3,1,2]) (.split 4 6 (.leaf [6,7,0,3,4] [9,1,2,5] [3,2,5,4,6,1,7,0,0,1]) (.split 4 7 (.leaf [6,2,5,1] [9,0,3,4,7] [3,2,5,4,7,1,2]) (.split 4 8 (.leaf [6,2,5,1] [9,0,3,4,8] [3,2,5,4,8,1,2]) (.split 4 9 (.leaf [6,2,5,1] [9,0,3,4] [3,2,5,4,9,1,2]) (.dead 4)))))))) (.split 1 5 c15 (.split 1 7 (.leaf [6,2,5] [9,0,1,7] [1,7,5,0,0,2,2]) (.split 1 8 c17 (.split 1 9 c18 (.dead 1)))))))

def c20 : Cert :=
  .leaf [6,2,8,1] [9,0,3,4,5] [3,2,8,4,5,9,2,0,1]

def c21 : Cert :=
  .leaf [6,2,8] [9,0,1] [1,0,8,0,0,0,2,0,2]

def c22 : Cert :=
  .leaf [6,2,8,4] [9,0,1] [1,0,8,0,2,0,2,0,4]

def c23 : Cert :=
  .leaf [6,2,8,5] [9,0,1] [1,0,8,0,0,2,2,0,5]

def c24 : Cert :=
  .leaf [6,2,8] [9,0,1] [1,0,8,0,0,0,2,0,6]

def c25 : Cert :=
  .leaf [6,2,8,7] [9,0,1] [1,0,8,0,0,0,2,2,7]

def c26 : Cert :=
  .leaf [6,2,0,4] [9,1,3] [4,3,0,1,2,0,2,0,0,1]

def c27 : Cert :=
  .leaf [6,2,0,5] [9,1,3] [5,3,0,1,0,2,2,0,0,1]

def c28 : Cert :=
  .leaf [6,2,0] [9,1,3] [6,3,0,1,0,0,2,0,0,1]

def c29 : Cert :=
  .leaf [6,2,0,7] [9,1,3] [7,3,0,1,0,0,2,0,0,1]

def c30 : Cert :=
  .leaf [6,2,0,8] [9,1,3] [8,3,0,1,0,0,2,0,0,1]

def c31 : Cert :=
  .leaf [6,2,8] [9,0] [9,0,8,0,0,0,2,0,2]

def c32 : Cert :=
  .leaf [6,2,8,3,1] [9,0] [9,2,8,1,0,0,2,0,3]

def c33 : Cert :=
  .leaf [6,2,8,5,1] [9,0] [9,2,8,0,0,1,2,0,5]

def c34 : Cert :=
  .leaf [6,2,8] [9,0] [9,0,8,0,0,0,2,0,6]

def c35 : Cert :=
  .leaf [6,2,8,7] [9,0] [9,0,8,0,0,0,2,2,7]

def c36 : Cert :=
  .split 8 1 c20 (.split 8 2 c31 (.split 8 3 c32 (.split 8 4 (.leaf [6,2,8,4,1] [9,0] [9,2,8,0,1,0,2,0,4]) (.split 8 5 c33 (.split 8 6 c34 (.split 8 7 c35 (.dead 8)))))))

def c37 : Cert :=
  .split 0 2 c0 (.split 0 4 c26 (.split 0 5 c27 (.split 0 6 c28 (.split 0 7 c29 (.split 0 8 c30 (.split 0 9 c36 (.dead 0)))))))

def c38 : Cert :=
  .leaf [6,2,8] [9,0,1,7] [1,7,8,0,0,0,2,0,2]

def c39 : Cert :=
  .leaf [6,2,8,4] [9,0,1,7] [1,7,8,0,2,0,2,0,4]

def c40 : Cert :=
  .leaf [6,2,8,5] [9,0,1,7] [1,7,8,0,0,2,2,0,5]

def c41 : Cert :=
  .leaf [6,2,8] [9,0,1,7] [1,7,8,0,0,0,2,0,6]

def c42 : Cert :=
  .leaf [6,2,8,7] [9,0,3,4,5] [3,0,8,4,5,9,2,2,7]

def c43 : Cert :=
  .split 8 1 c20 (.split 8 2 c21 (.split 8 3 (.leaf [6,2,8,3,4] [9,0,1] [1,0,8,4,2,0,2,0,3]) (.split 8 4 c22 (.split 8 5 c23 (.split 8 6 c24 (.split 8 7 c25 (.dead 8)))))))

def c44 : Cert :=
  .split 8 1 c20 (.split 8 2 c38 (.split 8 3 (.leaf [6,2,8,3,4] [9,0,1,7] [1,7,8,4,2,0,2,0,3]) (.split 8 4 c39 (.split 8 5 c40 (.split 8 6 c41 (.split 8 7 c42 (.dead 8)))))))

def c45 : Cert :=
  .leaf [6,2,8,3,1] [9,0,4,5] [4,2,8,1,5,9,2,0,3]

def c46 : Cert :=
  .leaf [6,2,8,5,1] [9,0,3] [3,2,8,9,0,1,2,0,5]

def c47 : Cert :=
  .split 8 1 c20 (.split 8 2 c31 (.split 8 3 c32 (.split 8 4 (.leaf [6,2,8,4] [9,0] [9,0,8,0,2,0,2,0,4]) (.split 8 5 c33 (.split 8 6 c34 (.split 8 7 c35 (.dead 8)))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c48 : Cert :=
  .split 2 7 (.leaf [6,2,7] [9,0,3,4,5] [3,0,7,4,5,9,2,2]) (.split 2 9 (.split 4 0 (.leaf [6,7,0,3,4] [9,1,2] [3,2,9,4,0,0,7,0,0,1]) (.split 4 1 (.split 3 0 (.leaf [6,7,0,3] [9,1,2] [3,2,9,0,0,0,7,0,0,1]) (.split 3 2 (.split 1 0 (.split 8 1 c20 (.split 8 2 c21 (.split 8 3 (.leaf [6,2,8,3] [9,0,1] [1,0,8,2,0,0,2,0,3]) (.split 8 4 c22 (.split 8 5 c23 (.split 8 6 c24 (.split 8 7 c25 (.dead 8)))))))) (.split 1 3 c37 (.split 1 4 c10 (.split 1 5 c15 (.split 1 7 (.split 8 1 c20 (.split 8 2 c38 (.split 8 3 (.leaf [6,2,8,3] [9,0,1,7] [1,7,8,2,0,0,2,0,3]) (.split 8 4 c39 (.split 8 5 c40 (.split 8 6 c41 (.split 8 7 c42 (.dead 8)))))))) (.split 1 8 c17 (.split 1 9 c18 (.dead 1)))))))) (.split 3 5 (.split 1 0 c43 (.split 1 3 c37 (.split 1 4 (.leaf [6,2,0,3,5] [9,1,4] [3,4,0,5,1,2,2,0,0,1]) (.split 1 5 c15 (.split 1 7 c44 (.split 1 8 c17 (.split 1 9 c18 (.dead 1)))))))) (.split 3 6 (.leaf [6,7,0,3] [9,1,2] [3,2,9,6,0,0,7,0,0,1]) (.split 3 7 (.leaf [6,7,0,3] [9,1,2] [3,2,9,7,0,0,7,0,0,1]) (.split 3 8 (.leaf [6,7,0,3,8] [9,1,2] [3,2,9,8,0,0,7,0,0,1]) (.split 3 9 (.split 1 0 c43 (.split 1 3 c37 (.split 1 4 (.split 0 2 c1 (.split 0 4 (.split 8 1 c20 (.split 8 2 (.leaf [6,2,8] [9,0,1,4] [1,4,8,0,1,0,2,0,2]) (.split 8 3 c45 (.split 8 4 (.leaf [6,2,8,4,1] [9,0,3] [3,2,8,9,1,0,2,0,4]) (.split 8 5 c46 (.split 8 6 (.leaf [6,2,8] [9,0,1,4] [1,4,8,0,1,0,2,0,6]) (.split 8 7 c42 (.dead 8)))))))) (.split 0 5 (.leaf [6,2,0,5] [9,1,4] [5,4,0,0,1,2,2,0,0,1]) (.split 0 6 (.leaf [6,2,0] [9,1,4] [6,4,0,0,1,0,2,0,0,1]) (.split 0 7 (.leaf [6,2,0,7] [9,1,4] [7,4,0,0,1,0,2,0,0,1]) (.split 0 8 (.leaf [6,2,0,8] [9,1,4] [8,4,0,0,1,0,2,0,0,1]) (.split 0 9 c36 (.dead 0)))))))) (.split 1 5 c15 (.split 1 7 c44 (.split 1 8 c17 (.split 1 9 c18 (.dead 1)))))))) (.dead 3)))))))) (.split 4 3 (.leaf [6,7,0,3,4] [9,1,2] [3,2,9,4,3,0,7,0,0,1]) (.split 4 6 (.leaf [6,7,0,3,4] [9,1,2] [3,2,9,4,6,0,7,0,0,1]) (.split 4 7 (.leaf [6,7,0,3,4] [9,1,2] [3,2,9,4,7,0,7,0,0,1]) (.split 4 8 (.leaf [6,7,0,3,4,8] [9,1,2] [3,2,9,4,8,0,7,0,0,1]) (.split 4 9 (.split 1 0 c43 (.split 1 3 (.split 0 2 c0 (.split 0 4 c26 (.split 0 5 c27 (.split 0 6 c28 (.split 0 7 c29 (.split 0 8 c30 (.split 0 9 c47 (.dead 0)))))))) (.split 1 4 (.split 0 2 c1 (.split 0 4 (.split 3 0 c9 (.split 3 2 c10 (.split 3 5 (.leaf [6,2,0,3,5] [9,1,4] [3,4,0,5,9,2,2,0,0,1]) (.split 3 6 c11 (.split 3 7 c12 (.split 3 8 c13 (.split 3 9 (.split 8 1 c20 (.split 8 2 (.leaf [6,2,8] [9,0,1,4] [1,4,8,0,9,0,2,0,2]) (.split 8 3 c45 (.split 8 4 (.leaf [6,2,8,4] [9,0,3] [3,0,8,9,2,0,2,0,4]) (.split 8 5 c46 (.split 8 6 (.leaf [6,2,8] [9,0,1,4] [1,4,8,0,9,0,2,0,6]) (.split 8 7 c42 (.dead 8)))))))) (.dead 3)))))))) (.split 0 5 (.leaf [6,2,0,5] [9,1,4] [5,4,0,0,9,2,2,0,0,1]) (.split 0 6 (.leaf [6,2,0] [9,1,4] [6,4,0,0,9,0,2,0,0,1]) (.split 0 7 (.leaf [6,2,0,7] [9,1,4] [7,4,0,0,9,0,2,0,0,1]) (.split 0 8 (.leaf [6,2,0,8] [9,1,4] [8,4,0,0,9,0,2,0,0,1]) (.split 0 9 c47 (.dead 0)))))))) (.split 1 5 c15 (.split 1 7 c44 (.split 1 8 c17 (.split 1 9 c18 (.dead 1)))))))) (.dead 4)))))))) (.dead 2))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert : Cert :=
  .split 5 0 (.leaf [6,7,0,3,4,5] [9,1,2,8] [3,2,8,4,5,0,7,0,9,1]) (.split 5 3 (.leaf [6,7,0,3,4,5] [9,1,2,8] [3,2,8,4,5,3,7,0,9,1]) (.split 5 4 (.leaf [6,7,0,3,4,5] [9,1,2,8] [3,2,8,4,5,4,7,0,9,1]) (.split 5 6 (.leaf [6,7,0,3,4,5] [9,1,2,8] [3,2,8,4,5,6,7,0,9,1]) (.split 5 7 (.leaf [6,7,0,3,4,5] [9,1,2,8] [3,2,8,4,5,7,7,0,9,1]) (.split 5 8 (.split 2 1 (.leaf [6,2,1] [9,0,3,4,5,8] [3,2,1,4,5,8,2]) (.split 2 3 (.split 0 2 c2 (.split 0 4 (.leaf [6,2,3,1] [9,0,4,5,8] [4,2,3,1,5,8,2]) (.split 0 5 (.leaf [6,2,3,1] [9,0,5,8] [5,2,3,1,0,8,2]) (.split 0 6 c3 (.split 0 7 c4 (.split 0 8 c5 (.split 0 9 c6 (.dead 0)))))))) (.split 2 4 (.split 1 0 c7 (.split 1 3 c8 (.split 1 4 (.split 3 0 c9 (.split 3 2 c10 (.split 3 5 (.leaf [6,2,4] [9,0,3,5,8] [3,0,4,5,2,8,2]) (.split 3 6 c11 (.split 3 7 c12 (.split 3 8 c13 (.split 3 9 c14 (.dead 3)))))))) (.split 1 5 c15 (.split 1 7 c16 (.split 1 8 c17 (.split 1 9 c18 (.dead 1)))))))) (.split 2 5 c19 (.split 2 6 (.leaf [6,2] [9,0,3,4,5,8] [3,0,6,4,5,8,2]) (.split 2 7 (.leaf [6,2,7] [9,0,3,4,5,8] [3,0,7,4,5,8,2,2]) (.split 2 9 (.leaf [6,7,0,3,4,5,8] [9,1,2] [3,2,9,4,5,8,7,0,0,1]) (.dead 2)))))))) (.split 5 9 (.split 2 1 (.leaf [6,2,1] [9,0,3,4,5] [3,2,1,4,5,9,2]) (.split 2 3 (.split 0 2 c2 (.split 0 4 (.leaf [6,2,3,1] [9,0,4,5] [4,2,3,1,5,9,2]) (.split 0 5 (.leaf [6,2,3,1] [9,0,5] [5,2,3,1,0,9,2]) (.split 0 6 c3 (.split 0 7 c4 (.split 0 8 c5 (.split 0 9 c6 (.dead 0)))))))) (.split 2 4 (.split 1 0 c7 (.split 1 3 c8 (.split 1 4 (.split 3 0 c9 (.split 3 2 c10 (.split 3 5 (.leaf [6,2,4] [9,0,3,5] [3,0,4,5,2,9,2]) (.split 3 6 c11 (.split 3 7 c12 (.split 3 8 c13 (.split 3 9 c14 (.dead 3)))))))) (.split 1 5 c15 (.split 1 7 c16 (.split 1 8 c17 (.split 1 9 c18 (.dead 1)))))))) (.split 2 5 c19 (.split 2 6 (.leaf [6,2] [9,0,3,4,5] [3,0,6,4,5,9,2]) c48))))) (.dead 5)))))))

theorem chkSplit (n : ℕ) (N : List (List ℕ)) (a b v w : ℕ) (y no : Cert) (K X : List (ℕ × ℕ)) :
    chk n N a b (.split v w y no) K X = (chk n N a b y ((v, w) :: K) X && chk n N a b no K ((v, w) :: X)) := rfl

theorem andI {x y : Bool} (hx : x = true) (hy : y = true) : (x && y) = true := by
  subst hx
  subst hy
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0 : chk 10 NN 6 9 cert [] [] = true := by decide +kernel

theorem ok : chk 10 NN 6 9 cert [] [] = true := p0

end PEqualNP.Outside.L_lib_28930

theorem PEqualNP.Outside.L_lib_28930 : let N : List (List ℕ) := [[1, 3], [2, 6], [0, 8], [1, 4], [2, 5], [1, 2], [2, 7], [0, 2], [0, 9], [0, 1]]
∀ M : List (List ℕ), M.length = 10 →
  (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 9 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  exact PEqualNP.Outside.L_lib_28930.sound 10 PEqualNP.Outside.L_lib_28930.NN 6 9 PEqualNP.Outside.L_lib_28930.cert PEqualNP.Outside.L_lib_28930.ok
