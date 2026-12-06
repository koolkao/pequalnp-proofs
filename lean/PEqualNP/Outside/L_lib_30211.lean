import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30211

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

def NN : List (List ℕ) := [[7, 8], [2, 9], [3, 10], [4, 11], [5, 6], [6, 12], [0, 13], [1, 2, 8], [1, 2], [2, 3], [3, 4], [4, 5], [0, 6], [0, 1]]

def c0 : Cert :=
  .leaf [3,4,6,13,1,9] [11,5,12,0,7,2] [7,9,0,4,6,12,13,2,0,3,0,5,0,1]

def c1 : Cert :=
  .leaf [3,0,7,1,9] [11,4,5,6,13,2,10] [7,9,10,0,5,6,13,1,0,3,4,4,0,2]

def c2 : Cert :=
  .leaf [3,4,6,13] [11,5,12,0,7,1,2] [7,2,1,4,6,12,13,1,0,0,0,5,0,3]

def c3 : Cert :=
  .leaf [3,0,7,1,2] [11,4,5,6,13] [7,2,3,0,5,6,13,1,0,0,0,4,0,4]

def c4 : Cert :=
  .leaf [3,0,7,1,2] [11,4,5,6,13] [7,2,3,0,5,6,13,1,0,0,0,4,0,5]

def c5 : Cert :=
  .leaf [3,0,7,1,2] [11,4,5,6,13] [7,2,3,0,5,6,13,1,0,0,0,4,0,6]

def c6 : Cert :=
  .leaf [3,0,8,1,9] [11,4,5,6,13,7,2,10] [8,9,10,0,5,6,13,2,1,3,4,4,0,7]

def c7 : Cert :=
  .leaf [3,0,7,1,9] [11,4,5,6,13,8,2,10] [7,9,10,0,5,6,13,1,2,3,4,4,0,8]

def c8 : Cert :=
  .leaf [3,4,6,13,9] [11,5,12,0,7,1,2] [7,2,1,4,6,12,13,1,0,3,0,5,0,9]

def c9 : Cert :=
  .leaf [3,0,7,1,2] [11,4,5,6,13,10] [7,2,3,0,5,6,13,1,0,0,4,4,0,10]

def c10 : Cert :=
  .leaf [3,0,7,1,2] [11,4,5,6,13] [7,2,3,0,5,6,13,1,0,0,0,4,0,11]

def c11 : Cert :=
  .leaf [3,0,7,1,2] [11,4,5,6,13,12] [7,2,3,0,5,6,13,1,0,0,0,4,6,12]

def c12 : Cert :=
  .leaf [3,1,9] [11,4,5,6,0,7,2,10] [7,9,10,1,5,6,0,2,0,3,4,4]

def c13 : Cert :=
  .split 9 0 (.leaf [3,2] [11,4,5,6,0,7,1,9] [7,9,3,2,5,6,0,1,0,0,0,4]) (.split 9 1 (.leaf [3,2] [11,4,5,6,0,7,1,9] [7,9,3,2,5,6,0,1,0,1,0,4]) (.split 9 4 (.leaf [3,2] [11,4,5,6,0,7,1,9] [7,9,3,2,5,6,0,1,0,4,0,4]) (.split 9 5 (.leaf [3,2] [11,4,5,6,0,7,1,9] [7,9,3,2,5,6,0,1,0,5,0,4]) (.split 9 6 (.leaf [3,2] [11,4,5,6,0,7,1,9] [7,9,3,2,5,6,0,1,0,6,0,4]) (.split 9 7 (.leaf [3,2] [11,4,5,6,0,7,1,9] [7,9,3,2,5,6,0,1,0,7,0,4]) (.split 9 8 (.leaf [3,2] [11,4,5,6,0,7,1,9,8] [7,9,3,2,5,6,0,1,1,8,0,4]) (.split 9 10 (.leaf [3,2] [11,4,5,6,0,7,1,9,10] [7,9,3,2,5,6,0,1,0,10,4,4]) (.split 9 11 (.leaf [3,2] [11,4,5,6,0,7,1,9] [7,9,3,2,5,6,0,1,0,11,0,4]) (.split 9 12 (.leaf [3,2] [11,4,5,6,0,7,1,9,12] [7,9,3,2,5,6,0,1,0,12,0,4]) (.split 9 13 (.leaf [3,2] [11,4,5,6,0,7,1,9,13] [7,9,3,2,5,6,0,1,0,13,0,4]) (.dead 9)))))))))))

def c14 : Cert :=
  .leaf [3,5,6,13,1,9] [11,4,0,7,2,10] [7,9,10,5,0,6,13,2,0,3,4,4,0,1]

def c15 : Cert :=
  .leaf [3,5,12,0,7,1,9] [11,4,6,13,2,10] [7,9,10,5,6,12,13,1,0,3,4,4,0,2]

def c16 : Cert :=
  .leaf [3,4,6,13] [11,5,12,0,7,1,2] [7,2,1,4,6,12,13,1,0,0,0,5,0,4]

def c17 : Cert :=
  .leaf [3,4,1,2] [11,5,6,13] [0,2,3,4,1,6,13,0,0,0,0,5,0,5]

def c18 : Cert :=
  .leaf [3,4,1,2] [11,5,6,13] [0,2,3,4,1,6,13,0,0,0,0,5,0,6]

def c19 : Cert :=
  .leaf [3,5,12,0,8,1,9] [11,4,6,13,7,2,10] [8,9,10,5,6,12,13,2,1,3,4,4,0,7]

def c20 : Cert :=
  .leaf [3,5,12,0,7,1,9] [11,4,6,13,8,2,10] [7,9,10,5,6,12,13,1,2,3,4,4,0,8]

def c21 : Cert :=
  .leaf [3,4,6,13,10] [11,5,12,0,7,1,2] [7,2,1,4,6,12,13,1,0,0,3,5,0,10]

def c22 : Cert :=
  .leaf [3,4,1,2] [11,5,6,13] [0,2,3,4,1,6,13,0,0,0,0,5,0,11]

def c23 : Cert :=
  .leaf [3,4,1,2] [11,5,6,13,12] [0,2,3,4,1,6,13,0,0,0,0,5,6,12]

def c24 : Cert :=
  .leaf [3,5,6,0,7,1,9] [11,4,2,10] [7,9,10,5,2,6,0,1,0,3,4,4]

def c25 : Cert :=
  .leaf [3,4] [11,5,6,0,7,1,2] [7,2,1,4,3,6,0,1,0,0,0,5]

def c26 : Cert :=
  .leaf [3,5,6,0,8,1,9] [11,4,7,2,10] [8,9,10,5,7,6,0,2,1,3,4,4]

def c27 : Cert :=
  .leaf [3,5,6,0,7,1,9] [11,4,8,2,10] [7,9,10,5,8,6,0,1,2,3,4,4]

def c28 : Cert :=
  .leaf [3,4,9] [11,5,6,0,7,1,2] [7,2,1,4,9,6,0,1,0,3,0,5]

def c29 : Cert :=
  .leaf [3,4,10] [11,5,6,0,7,1,2] [7,2,1,4,10,6,0,1,0,0,3,5]

def c30 : Cert :=
  .leaf [3,5,6,0,7,1,2] [11,4] [7,2,3,5,11,6,0,1,0,0,0,4]

def c31 : Cert :=
  .leaf [3,5,6,13,1,9] [11,4,12,0,7,2,10] [7,9,10,5,12,6,13,2,0,3,4,4,0,1]

def c32 : Cert :=
  .leaf [3,5,6,1,9] [11,4,13,0,7,2,10] [7,9,10,5,13,6,1,2,0,3,4,4]

def c33 : Cert :=
  .leaf [3,5,12,0,7,1,9] [11,4,6,2,10] [7,9,10,5,6,12,2,1,0,3,4,4]

def c34 : Cert :=
  .leaf [3,4,6] [11,5,12,0,7,1,2] [7,2,1,4,6,12,3,1,0,0,0,5]

def c35 : Cert :=
  .leaf [3,4,6] [11,5,12,0,7,1,2] [7,2,1,4,6,12,4,1,0,0,0,5]

def c36 : Cert :=
  .leaf [3,4,13,0,7,1,2] [11,5,6] [7,2,3,4,13,6,5,1,0,0,0,5]

def c37 : Cert :=
  .leaf [3,5,12,0,8,1,9] [11,4,6,7,2,10] [8,9,10,5,6,12,7,2,1,3,4,4]

def c38 : Cert :=
  .leaf [3,5,12,0,7,1,9] [11,4,6,8,2,10] [7,9,10,5,6,12,8,1,2,3,4,4]

def c39 : Cert :=
  .leaf [3,4,6,9] [11,5,12,0,7,1,2] [7,2,1,4,6,12,9,1,0,3,0,5]

def c40 : Cert :=
  .leaf [3,4,6,10] [11,5,12,0,7,1,2] [7,2,1,4,6,12,10,1,0,0,3,5]

def c41 : Cert :=
  .leaf [3,4,13,0,7,1,2] [11,5,6] [7,2,3,4,13,6,11,1,0,0,0,5]

def c42 : Cert :=
  .leaf [3,4,13,0,7,1,2] [11,5,6,12] [7,2,3,4,13,6,12,1,0,0,0,5,6]

def c43 : Cert :=
  .leaf [3,6,13,1,9] [11,4,5,12,0,7,2,10] [7,9,10,6,5,12,13,2,0,3,4,4,0,1]

def c44 : Cert :=
  .leaf [3,7,1,9] [11,4,5,6,0,8,2,10] [8,9,10,7,5,6,0,1,2,3,4,4]

def c45 : Cert :=
  .leaf [3,8,1,9] [11,4,5,6,0,7,2,10] [7,9,10,8,5,6,0,2,1,3,4,4]

def c46 : Cert :=
  .leaf [3,9] [11,4,5,6,0,7,1,2,10] [7,2,10,9,5,6,0,1,0,3,4,4]

def c47 : Cert :=
  .leaf [3,10] [11,4,5,6,0,7,1,2] [7,2,1,10,5,6,0,1,0,0,3,4]

def c48 : Cert :=
  .leaf [3,12,0,7,1,9] [11,4,5,6,13,2,10] [7,9,10,12,5,6,13,1,0,3,4,4,0,2]

def c49 : Cert :=
  .leaf [3,12,0,7,1,2] [11,4,5,6,13] [7,2,3,12,5,6,13,1,0,0,0,4,0,5]

def c50 : Cert :=
  .leaf [3,12,0,8,1,9] [11,4,5,6,13,7,2,10] [8,9,10,12,5,6,13,2,1,3,4,4,0,7]

def c51 : Cert :=
  .leaf [3,12,0,7,1,9] [11,4,5,6,13,8,2,10] [7,9,10,12,5,6,13,1,2,3,4,4,0,8]

def c52 : Cert :=
  .leaf [3,12,0,7,1,2] [11,4,5,6,13] [7,2,3,12,5,6,13,1,0,0,0,4,0,11]

def c53 : Cert :=
  .leaf [3,4,0,7,1,2] [11,5,6,13,12] [7,2,3,4,0,6,13,1,0,0,0,5,6,12]

def c54 : Cert :=
  .leaf [3,4,2] [11,5,6,13,12] [0,0,3,4,2,6,13,0,0,0,0,5,6,12]

def c55 : Cert :=
  .leaf [3,4,7,1,2] [11,5,6,13,12] [0,2,3,4,7,6,13,1,0,0,0,5,6,12]

def c56 : Cert :=
  .leaf [3,4,8,1,2] [11,5,6,13,12] [0,2,3,4,8,6,13,0,1,0,0,5,6,12]

def c57 : Cert :=
  .leaf [3,12,0,7,1,2] [11,4] [7,2,3,12,11,0,0,1,0,0,0,4]

def c58 : Cert :=
  .leaf [3,12,1,9] [11,4,5,6,0,7,2,10] [7,9,10,12,5,6,0,2,0,3,4,4,1]

def c59 : Cert :=
  .leaf [3,4,6,13,1,2] [11,5,12,0,7,8] [7,2,3,4,6,12,13,8,0,0,0,5,0,1]

def c60 : Cert :=
  .leaf [3,4,6,13,1,2] [11,5,12,0,7,8] [7,2,3,4,6,12,13,8,5,0,0,5,0,1]

def c61 : Cert :=
  .leaf [3,4,6,13,1,2] [11,5,12,0,7,8] [7,2,3,4,6,12,13,8,7,0,0,5,0,1]

def c62 : Cert :=
  .leaf [3,4,6,13,1,2] [11,5,12,0,7,8] [7,2,3,4,6,12,13,8,11,0,0,5,0,1]

def c63 : Cert :=
  .leaf [3,4,6,13,1,2] [11,5,12,0,7,8] [7,2,3,4,6,12,13,8,12,0,0,5,0,1]

def c64 : Cert :=
  .leaf [3,4,6,0,7,1,2] [11,5,12] [7,2,3,4,6,12,0,1,0,0,0,5,5]

def c65 : Cert :=
  .leaf [3,12,7,1,9] [11,4,5,6,0,8,2,10] [8,9,10,12,5,6,0,1,2,3,4,4,7]

def c66 : Cert :=
  .leaf [3,12,8,1,9] [11,4,5,6,0,7,2,10] [7,9,10,12,5,6,0,2,1,3,4,4,8]

def c67 : Cert :=
  .leaf [3,4,6,0,7,1,2] [11,5,12] [7,2,3,4,6,12,0,1,0,0,0,5,11]

def c68 : Cert :=
  .leaf [3,4,6,0,7,1,2] [11,5,12,13] [7,2,3,4,6,12,0,1,0,0,0,5,13,12]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c69 : Cert :=
  .split 12 1 c58 (.split 12 2 (.split 8 0 c59 (.split 8 3 (.leaf [3,4,6,0,7,8] [11,5,12,2,1] [7,2,1,4,6,12,0,8,3,0,0,5,2]) (.split 8 4 (.leaf [3,4,6,0,7,8] [11,5,12,2,1] [7,2,1,4,6,12,0,8,4,0,0,5,2]) (.split 8 5 c60 (.split 8 6 (.leaf [3,4,6,0,7,8] [11,5,12,2,1] [7,2,1,4,6,12,0,8,6,0,0,5,2]) (.split 8 7 c61 (.split 8 9 (.leaf [3,4,6,0,7,8,9] [11,5,12,2,1] [7,2,1,4,6,12,0,8,9,3,0,5,2]) (.split 8 10 (.leaf [3,4,6,0,7,8,10] [11,5,12,2,1] [7,2,1,4,6,12,0,8,10,0,3,5,2]) (.split 8 11 c62 (.split 8 12 c63 (.split 8 13 (.leaf [3,4,6,0,7,8,13] [11,5,12,2,1] [7,2,1,4,6,12,0,8,13,0,0,5,2]) (.dead 8)))))))))))) (.split 12 3 (.leaf [3,4,12] [11,5,6,0,7,1,2] [7,2,1,4,12,6,0,1,0,0,0,5,3]) (.split 12 4 (.leaf [3,4,12] [11,5,6,0,7,1,2] [7,2,1,4,12,6,0,1,0,0,0,5,4]) (.split 12 5 c64 (.split 12 7 c65 (.split 12 8 c66 (.split 12 9 (.leaf [3,4,12,9] [11,5,6,0,7,1,2] [7,2,1,4,12,6,0,1,0,3,0,5,9]) (.split 12 10 (.leaf [3,4,12,10] [11,5,6,0,7,1,2] [7,2,1,4,12,6,0,1,0,0,3,5,10]) (.split 12 11 c67 (.split 12 13 c68 (.dead 12)))))))))))

def c70 : Cert :=
  .leaf [3,12,6,1,9] [11,4,13,0,7,2,10] [7,9,10,12,13,0,1,2,0,3,4,4,6]

def c71 : Cert :=
  .leaf [3,12,0,7,1,9] [11,4,5,6,2,10] [7,9,10,12,5,6,2,1,0,3,4,4]

def c72 : Cert :=
  .leaf [3,12,0,8,1,9] [11,4,5,6,7,2,10] [8,9,10,12,5,6,7,2,1,3,4,4]

def c73 : Cert :=
  .leaf [3,12,0,7,1,9] [11,4,5,6,8,2,10] [7,9,10,12,5,6,8,1,2,3,4,4]

def c74 : Cert :=
  .leaf [3,13,1,9] [11,4,5,6,0,7,2,10] [7,9,10,13,5,6,0,2,0,3,4,4,0,1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c75 : Cert :=
  .split 3 0 (.split 13 2 c1 (.split 13 3 c2 (.split 13 4 c3 (.split 13 5 c4 (.split 13 6 c5 (.split 13 7 c6 (.split 13 8 c7 (.split 13 9 c8 (.split 13 10 c9 (.split 13 11 c10 (.split 13 12 c11 (.dead 13)))))))))))) (.split 3 1 c12 (.split 3 2 c13 (.split 3 5 (.split 4 0 c14 (.split 4 1 (.split 13 2 c15 (.split 13 3 c2 (.split 13 4 c16 (.split 13 5 c17 (.split 13 6 c18 (.split 13 7 c19 (.split 13 8 c20 (.split 13 9 c8 (.split 13 10 c21 (.split 13 11 c22 (.split 13 12 c23 (.dead 13)))))))))))) (.split 4 2 c24 (.split 4 3 c25 (.split 4 7 c26 (.split 4 8 c27 (.split 4 9 c28 (.split 4 10 c29 (.split 4 11 c30 (.split 4 12 c31 (.split 4 13 (.split 6 1 c32 (.split 6 2 c33 (.split 6 3 c34 (.split 6 4 c35 (.split 6 5 c36 (.split 6 7 c37 (.split 6 8 c38 (.split 6 9 c39 (.split 6 10 c40 (.split 6 11 c41 (.split 6 12 c42 (.dead 6)))))))))))) (.dead 4)))))))))))) (.split 3 6 c43 (.split 3 7 c44 (.split 3 8 c45 (.split 3 9 c46 (.split 3 10 c47 (.split 3 12 (.split 13 2 c48 (.split 13 3 c2 (.split 13 4 c16 (.split 13 5 c49 (.split 13 6 (.leaf [3,4,6,13] [11,5,12,0,7,1,2] [7,2,1,4,6,12,13,1,0,0,0,5,0,6]) (.split 13 7 c50 (.split 13 8 c51 (.split 13 9 c8 (.split 13 10 c21 (.split 13 11 c52 (.split 13 12 (.split 4 0 c53 (.split 4 1 c23 (.split 4 2 c54 (.split 4 3 c25 (.split 4 7 c55 (.split 4 8 c56 (.split 4 9 c28 (.split 4 10 c29 (.split 4 11 c57 (.split 4 12 c69 (.split 4 13 (.split 6 1 c70 (.split 6 2 c71 (.split 6 3 c34 (.split 6 4 c35 (.split 6 5 c36 (.split 6 7 c72 (.split 6 8 c73 (.split 6 9 c39 (.split 6 10 c40 (.split 6 11 c41 (.split 6 12 c42 (.dead 6)))))))))))) (.dead 4)))))))))))) (.dead 13)))))))))))) (.split 3 13 c74 (.dead 3)))))))))))

def c76 : Cert :=
  .leaf [3,4,6,13] [11,5,12,0,7,1,2,10] [7,2,10,4,6,12,13,1,0,0,1,5,0,3]

def c77 : Cert :=
  .leaf [3,4,6,13,9] [11,5,12,0,7,1,2,10] [7,2,10,4,6,12,13,1,0,3,1,5,0,9]

def c78 : Cert :=
  .split 13 2 c1 (.split 13 3 c76 (.split 13 4 c3 (.split 13 5 c4 (.split 13 6 c5 (.split 13 7 c6 (.split 13 8 c7 (.split 13 9 c77 (.split 13 10 c9 (.split 13 11 c10 (.split 13 12 c11 (.dead 13)))))))))))

def c79 : Cert :=
  .leaf [3,4,6,13] [11,5,12,0,7,1,2,10] [7,2,10,4,6,12,13,1,0,0,1,5,0,4]

def c80 : Cert :=
  .leaf [3,5,12,0,7,1,2] [11,4,6,13,10] [7,2,3,5,6,12,13,1,0,0,4,4,0,10]

def c81 : Cert :=
  .leaf [3,4] [11,5,6,0,7,1,2,10] [7,2,10,4,3,6,0,1,0,0,1,5]

def c82 : Cert :=
  .leaf [3,4,9] [11,5,6,0,7,1,2,10] [7,2,10,4,9,6,0,1,0,3,1,5]

def c83 : Cert :=
  .leaf [3,5,6,0,7,1,2] [11,4,10] [7,2,3,5,10,6,0,1,0,0,4,4]

def c84 : Cert :=
  .leaf [3,4,6] [11,5,12,0,7,1,2,10] [7,2,10,4,6,12,3,1,0,0,1,5]

def c85 : Cert :=
  .leaf [3,4,6] [11,5,12,0,7,1,2,10] [7,2,10,4,6,12,4,1,0,0,1,5]

def c86 : Cert :=
  .leaf [3,4,6,9] [11,5,12,0,7,1,2,10] [7,2,10,4,6,12,9,1,0,3,1,5]

def c87 : Cert :=
  .leaf [3,5,12,0,7,1,2] [11,4,6,10] [7,2,3,5,6,12,10,1,0,0,4,4]

def c88 : Cert :=
  .split 4 0 c14 (.split 4 1 (.split 13 2 c15 (.split 13 3 c76 (.split 13 4 c79 (.split 13 5 c17 (.split 13 6 c18 (.split 13 7 c19 (.split 13 8 c20 (.split 13 9 c77 (.split 13 10 c80 (.split 13 11 c22 (.split 13 12 c23 (.dead 13)))))))))))) (.split 4 2 c24 (.split 4 3 c81 (.split 4 7 c26 (.split 4 8 c27 (.split 4 9 c82 (.split 4 10 c83 (.split 4 11 c30 (.split 4 12 c31 (.split 4 13 (.split 6 1 c32 (.split 6 2 c33 (.split 6 3 c84 (.split 6 4 c85 (.split 6 5 c36 (.split 6 7 c37 (.split 6 8 c38 (.split 6 9 c86 (.split 6 10 c87 (.split 6 11 c41 (.split 6 12 c42 (.dead 6)))))))))))) (.dead 4)))))))))))

def c89 : Cert :=
  .leaf [3,10] [11,4,5,6,0,7,1,2] [7,2,4,10,5,6,0,1,0,0,3,4]

def c90 : Cert :=
  .leaf [3,4,6,13] [11,5,12,0,7,1,2,10] [7,2,10,4,6,12,13,1,0,0,1,5,0,6]

def c91 : Cert :=
  .leaf [3,12,0,7,1,2] [11,4,5,6,13,10] [7,2,3,12,5,6,13,1,0,0,4,4,0,10]

def c92 : Cert :=
  .leaf [3,4,10] [11,5,6,13,12] [0,0,0,4,10,6,13,0,0,0,3,5,6,12]

def c93 : Cert :=
  .leaf [3,4,6,0,7,8] [11,5,12,2,10,1] [7,2,10,4,6,12,0,8,3,0,1,5,2]

def c94 : Cert :=
  .leaf [3,4,6,0,7,8] [11,5,12,2,10,1] [7,2,10,4,6,12,0,8,4,0,1,5,2]

def c95 : Cert :=
  .leaf [3,4,6,0,7,8] [11,5,12,2,10,1] [7,2,10,4,6,12,0,8,6,0,1,5,2]

def c96 : Cert :=
  .leaf [3,4,6,0,7,8,9] [11,5,12,2,10,1] [7,2,10,4,6,12,0,8,9,3,1,5,2]

def c97 : Cert :=
  .leaf [3,12,0,7,8,10] [11,4,5,6,13,1,2] [7,2,4,12,5,6,13,8,10,0,3,4,0,1]

def c98 : Cert :=
  .leaf [3,4,6,0,7,8,13] [11,5,12,2,10,1] [7,2,10,4,6,12,0,8,13,0,1,5,2]

def c99 : Cert :=
  .leaf [3,4,12] [11,5,6,0,7,1,2,10] [7,2,10,4,12,6,0,1,0,0,1,5,3]

def c100 : Cert :=
  .leaf [3,4,12] [11,5,6,0,7,1,2,10] [7,2,10,4,12,6,0,1,0,0,1,5,4]

def c101 : Cert :=
  .leaf [3,4,12,9] [11,5,6,0,7,1,2,10] [7,2,10,4,12,6,0,1,0,3,1,5,9]

def c102 : Cert :=
  .leaf [3,12,10] [11,4,5,6,0,7,1,2] [7,2,4,12,5,6,0,1,0,0,3,4,10]

def c103 : Cert :=
  .leaf [3,12,0,7,1,2] [11,4,5,6,10] [7,2,3,12,5,6,10,1,0,0,4,4]

def c104 : Cert :=
  .split 6 1 c70 (.split 6 2 c71 (.split 6 3 c84 (.split 6 4 c85 (.split 6 5 c36 (.split 6 7 c72 (.split 6 8 c73 (.split 6 9 c86 (.split 6 10 c103 (.split 6 11 c41 (.split 6 12 c42 (.dead 6)))))))))))

def c105 : Cert :=
  .leaf [3,4,6,13,1,9] [11,5,12,0,7,2] [7,9,5,4,6,12,13,2,0,3,0,5,0,1]

def c106 : Cert :=
  .leaf [3,10] [11,4,5,6,0,7,1,2] [7,2,6,10,5,6,0,1,0,0,3,4]

def c107 : Cert :=
  .leaf [3,12,6,13,1,9] [11,4,0,7,2,10] [7,9,10,12,0,0,13,2,0,3,4,4,6,1]

def c108 : Cert :=
  .leaf [3,4,1,9] [11,5,6,0,7,2] [7,9,6,4,1,6,0,2,0,3,0,5]

def c109 : Cert :=
  .leaf [3,12,0,7,1,9] [11,4,2,10] [7,9,10,12,2,0,0,1,0,3,4,4]

def c110 : Cert :=
  .leaf [3,4,7,1,9] [11,5,6,0,8,2] [8,9,6,4,7,6,0,1,2,3,0,5]

def c111 : Cert :=
  .leaf [3,4,8,1,9] [11,5,6,0,7,2] [7,9,6,4,8,6,0,2,1,3,0,5]

def c112 : Cert :=
  .leaf [3,4,10] [11,5,6,0,7,1,2] [7,2,6,4,10,6,0,1,0,0,3,5]

def c113 : Cert :=
  .leaf [3,4,12,0,7,8,10] [11,5,6,13,1,2] [7,2,6,4,12,6,13,8,10,0,3,5,0,1]

def c114 : Cert :=
  .leaf [3,4,12,10] [11,5,6,0,7,1,2] [7,2,6,4,12,6,0,1,0,0,3,5,10]

def c115 : Cert :=
  .leaf [3,4,12,13,1,9] [11,5,6,0,7,2] [7,9,6,4,12,6,0,2,0,3,0,5,13,1]

def c116 : Cert :=
  .leaf [3,4,6,13,1,9] [11,5,12,0,7,2] [7,9,7,4,6,12,13,2,0,3,0,5,0,1]

def c117 : Cert :=
  .leaf [3,4,6,13,1,9] [11,5,12,0,7,2,8] [7,9,8,4,6,12,13,2,2,3,0,5,0,1]

def c118 : Cert :=
  .leaf [3,10] [11,4,5,6,0,7,1,2,9] [7,2,9,10,5,6,0,1,0,2,3,4]

def c119 : Cert :=
  .leaf [3,4,6,0,7,8,10] [11,5,12,2,9] [7,0,9,4,6,12,0,8,10,2,3,5,2]

def c120 : Cert :=
  .leaf [3,4,12,10] [11,5,6,0,7,1,2,9] [7,2,9,4,12,6,0,1,0,2,3,5,10]

def c121 : Cert :=
  .leaf [3,4,6,13,1,9] [11,5,12,0,7,2] [7,9,11,4,6,12,13,2,0,3,0,5,0,1]

def c122 : Cert :=
  .leaf [3,4,6,13,1,9] [11,5,12,0,7,2] [7,9,12,4,6,12,13,2,0,3,0,5,0,1]

def c123 : Cert :=
  .leaf [3,10] [11,4,5,6,0,7,1,2,13] [7,2,13,10,5,6,0,1,0,0,3,4]

def c124 : Cert :=
  .leaf [3,4,1,9] [11,5,6,0,7,2,13] [7,9,13,4,1,6,0,2,0,3,0,5]

def c125 : Cert :=
  .leaf [3,4,7,1,9] [11,5,6,0,8,2,13] [8,9,13,4,7,6,0,1,2,3,0,5]

def c126 : Cert :=
  .leaf [3,4,8,1,9] [11,5,6,0,7,2,13] [7,9,13,4,8,6,0,2,1,3,0,5]

def c127 : Cert :=
  .leaf [3,4,10] [11,5,6,0,7,1,2,13] [7,2,13,4,10,6,0,1,0,0,3,5]

def c128 : Cert :=
  .leaf [3,4,6,0,7,8,10] [11,5,12,2,13,1] [7,2,13,4,6,12,0,8,10,0,3,5,2,1]

def c129 : Cert :=
  .leaf [3,4,12,10] [11,5,6,0,7,1,2,13] [7,2,13,4,12,6,0,1,0,0,3,5,10]

def c130 : Cert :=
  .leaf [3,12,13,1,9] [11,4,5,6,0,7,2,10] [7,9,10,12,5,6,0,2,0,3,4,4,13,1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c131 : Cert :=
  .split 2 4 (.split 3 0 c78 (.split 3 1 c12 (.split 3 2 c13 (.split 3 5 c88 (.split 3 6 c43 (.split 3 7 c44 (.split 3 8 c45 (.split 3 9 c46 (.split 3 10 c89 (.split 3 12 (.split 13 2 c48 (.split 13 3 c76 (.split 13 4 c79 (.split 13 5 c49 (.split 13 6 c90 (.split 13 7 c50 (.split 13 8 c51 (.split 13 9 c77 (.split 13 10 c91 (.split 13 11 c52 (.split 13 12 (.split 4 0 c53 (.split 4 1 c23 (.split 4 2 c54 (.split 4 3 c81 (.split 4 7 c55 (.split 4 8 c56 (.split 4 9 c82 (.split 4 10 c92 (.split 4 11 c57 (.split 4 12 (.split 12 1 c58 (.split 12 2 (.split 8 0 c59 (.split 8 3 c93 (.split 8 4 c94 (.split 8 5 c60 (.split 8 6 c95 (.split 8 7 c61 (.split 8 9 c96 (.split 8 10 c97 (.split 8 11 c62 (.split 8 12 c63 (.split 8 13 c98 (.dead 8)))))))))))) (.split 12 3 c99 (.split 12 4 c100 (.split 12 5 c64 (.split 12 7 c65 (.split 12 8 c66 (.split 12 9 c101 (.split 12 10 c102 (.split 12 11 c67 (.split 12 13 c68 (.dead 12)))))))))))) (.split 4 13 c104 (.dead 4)))))))))))) (.dead 13)))))))))))) (.split 3 13 c74 (.dead 3)))))))))))) (.split 2 5 c105 (.split 2 6 (.split 3 0 c78 (.split 3 1 c12 (.split 3 2 c13 (.split 3 5 c88 (.split 3 6 c43 (.split 3 7 c44 (.split 3 8 c45 (.split 3 9 c46 (.split 3 10 c106 (.split 3 12 (.split 4 0 c107 (.split 4 1 c108 (.split 4 2 c109 (.split 4 3 c81 (.split 4 7 c110 (.split 4 8 c111 (.split 4 9 c82 (.split 4 10 c112 (.split 4 11 c57 (.split 4 12 (.split 12 1 c58 (.split 12 2 (.split 8 0 c59 (.split 8 3 c93 (.split 8 4 c94 (.split 8 5 c60 (.split 8 6 c95 (.split 8 7 c61 (.split 8 9 c96 (.split 8 10 c113 (.split 8 11 c62 (.split 8 12 c63 (.split 8 13 c98 (.dead 8)))))))))))) (.split 12 3 c99 (.split 12 4 c100 (.split 12 5 c64 (.split 12 7 c65 (.split 12 8 c66 (.split 12 9 c101 (.split 12 10 c114 (.split 12 11 c67 (.split 12 13 c115 (.dead 12)))))))))))) (.split 4 13 c104 (.dead 4)))))))))))) (.split 3 13 c74 (.dead 3)))))))))))) (.split 2 7 c116 (.split 2 8 c117 (.split 2 9 (.split 3 0 c78 (.split 3 1 c12 (.split 3 2 c13 (.split 3 5 c88 (.split 3 6 c43 (.split 3 7 c44 (.split 3 8 c45 (.split 3 9 c46 (.split 3 10 c118 (.split 3 12 (.split 13 2 c48 (.split 13 3 c76 (.split 13 4 c79 (.split 13 5 c49 (.split 13 6 c90 (.split 13 7 c50 (.split 13 8 c51 (.split 13 9 c77 (.split 13 10 c91 (.split 13 11 c52 (.split 13 12 (.split 4 0 c53 (.split 4 1 c23 (.split 4 2 c54 (.split 4 3 c81 (.split 4 7 c55 (.split 4 8 c56 (.split 4 9 c82 (.split 4 10 c92 (.split 4 11 c57 (.split 4 12 (.split 12 1 c58 (.split 12 2 (.split 8 0 c59 (.split 8 3 c93 (.split 8 4 c94 (.split 8 5 c60 (.split 8 6 c95 (.split 8 7 c61 (.split 8 9 c96 (.split 8 10 c119 (.split 8 11 c62 (.split 8 12 c63 (.split 8 13 c98 (.dead 8)))))))))))) (.split 12 3 c99 (.split 12 4 c100 (.split 12 5 c64 (.split 12 7 c65 (.split 12 8 c66 (.split 12 9 c101 (.split 12 10 c120 (.split 12 11 c67 (.split 12 13 c68 (.dead 12)))))))))))) (.split 4 13 c104 (.dead 4)))))))))))) (.dead 13)))))))))))) (.split 3 13 c74 (.dead 3)))))))))))) (.split 2 11 c121 (.split 2 12 c122 (.split 2 13 (.split 3 0 c78 (.split 3 1 c12 (.split 3 2 c13 (.split 3 5 c88 (.split 3 6 c43 (.split 3 7 c44 (.split 3 8 c45 (.split 3 9 c46 (.split 3 10 c123 (.split 3 12 (.split 4 0 c107 (.split 4 1 c124 (.split 4 2 c109 (.split 4 3 c81 (.split 4 7 c125 (.split 4 8 c126 (.split 4 9 c82 (.split 4 10 c127 (.split 4 11 c57 (.split 4 12 (.split 12 1 c58 (.split 12 2 (.split 8 0 c59 (.split 8 3 c93 (.split 8 4 c94 (.split 8 5 c60 (.split 8 6 c95 (.split 8 7 c61 (.split 8 9 c96 (.split 8 10 c128 (.split 8 11 c62 (.split 8 12 c63 (.split 8 13 c98 (.dead 8)))))))))))) (.split 12 3 c99 (.split 12 4 c100 (.split 12 5 c64 (.split 12 7 c65 (.split 12 8 c66 (.split 12 9 c101 (.split 12 10 c129 (.split 12 11 c67 (.split 12 13 c130 (.dead 12)))))))))))) (.split 4 13 c104 (.dead 4)))))))))))) (.split 3 13 c74 (.dead 3)))))))))))) (.dead 2)))))))))

def c132 : Cert :=
  .leaf [3,4,6,13,9,2] [11,5,12,0,7,1] [7,0,3,4,6,12,13,1,0,2,0,5,0,9]

def c133 : Cert :=
  .leaf [3,4,6,13,9,2] [11,5,12,0,7,1] [7,5,3,4,6,12,13,1,0,2,0,5,0,9]

def c134 : Cert :=
  .leaf [3,4,6,13,9,2] [11,5,12,0,7,1] [7,12,3,4,6,12,13,1,0,2,0,5,0,9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c135 : Cert :=
  .split 9 0 (.split 13 2 c1 (.split 13 3 (.leaf [3,4,6,13] [11,5,12,0,7,1,9] [7,9,0,4,6,12,13,1,0,0,0,5,0,3]) (.split 13 4 c3 (.split 13 5 c4 (.split 13 6 c5 (.split 13 7 c6 (.split 13 8 c7 (.split 13 9 (.split 1 0 c132 (.split 1 3 (.leaf [3,0,7,1] [11,4,5,6,13,9,2,10] [7,3,10,0,5,6,13,1,0,2,4,4,0,9]) (.split 1 4 (.leaf [3,0,7,2] [11,4,5,6,13,1] [7,4,3,0,5,6,13,2,0,0,0,4,0,1]) (.split 1 5 c133 (.split 1 6 (.leaf [3,0,7,2] [11,4,5,6,13,1] [7,6,3,0,5,6,13,2,0,0,0,4,0,1]) (.split 1 7 (.leaf [3,4,6,13,9,2] [11,5,12,0,7,1] [7,7,3,4,6,12,13,1,0,2,0,5,0,9]) (.split 1 8 (.leaf [3,4,6,13,9,2] [11,5,12,0,7,1,8] [7,8,3,4,6,12,13,1,1,2,0,5,0,9]) (.split 1 10 (.leaf [3,0,7,2] [11,4,5,6,13,1,10] [7,10,3,0,5,6,13,2,0,0,4,4,0,1]) (.split 1 11 (.leaf [3,0,7,2] [11,4,5,6,13,1] [7,11,3,0,5,6,13,2,0,0,0,4,0,1]) (.split 1 12 c134 (.split 1 13 (.leaf [3,0,7,2] [11,4,5,6,13,1] [7,13,3,0,5,6,13,2,0,0,0,4,0,1]) (.dead 1)))))))))))) (.split 13 10 c9 (.split 13 11 c10 (.split 13 12 c11 (.dead 13)))))))))))) (.split 9 1 (.leaf [3,0,7,2] [11,4,5,6,13,1,9] [7,9,3,0,5,6,13,2,0,1,0,4,0,1]) (.split 9 4 (.leaf [3,0,7,2] [11,4,5,6,13,1,9] [7,9,3,0,5,6,13,2,0,4,0,4,0,1]) (.split 9 5 (.leaf [3,0,7,2] [11,4,5,6,13,1,9] [7,9,3,0,5,6,13,2,0,5,0,4,0,1]) (.split 9 6 (.leaf [3,0,7,2] [11,4,5,6,13,1,9] [7,9,3,0,5,6,13,2,0,6,0,4,0,1]) (.split 9 7 (.leaf [3,0,8,2] [11,4,5,6,13,1,9,7] [8,9,3,0,5,6,13,1,2,7,0,4,0,1]) (.split 9 8 (.leaf [3,0,7,2] [11,4,5,6,13,1,9,8] [7,9,3,0,5,6,13,2,1,8,0,4,0,1]) (.split 9 10 (.leaf [3,0,7,2] [11,4,5,6,13,1,9,10] [7,9,3,0,5,6,13,2,0,10,4,4,0,1]) (.split 9 11 (.leaf [3,0,7,2] [11,4,5,6,13,1,9] [7,9,3,0,5,6,13,2,0,11,0,4,0,1]) (.split 9 12 (.leaf [3,0,7,2] [11,4,5,6,13,1,9,12] [7,9,3,0,5,6,13,2,0,12,0,4,6,1]) (.split 9 13 (.leaf [3,0,7,2] [11,4,5,6,13,1,9] [7,9,3,0,5,6,13,2,0,13,0,4,0,1]) (.dead 9)))))))))))

def c136 : Cert :=
  .leaf [3,4,1,9] [11,5,6,0,7,2,10] [7,9,10,4,1,6,0,2,0,3,6,5]

def c137 : Cert :=
  .leaf [3,4] [11,5,6,0,7,1,2,10] [7,2,10,4,3,6,0,1,0,0,6,5]

def c138 : Cert :=
  .leaf [3,4,9] [11,5,6,0,7,1,2,10] [7,2,10,4,9,6,0,1,0,3,6,5]

def c139 : Cert :=
  .leaf [3,4,13,1,9] [11,5,6,0,7,2,10] [7,9,10,4,13,6,0,2,0,3,6,5,0,1]

def c140 : Cert :=
  .split 4 0 c14 (.split 4 1 c136 (.split 4 2 c24 (.split 4 3 c137 (.split 4 7 c26 (.split 4 8 c27 (.split 4 9 c138 (.split 4 10 c83 (.split 4 11 c30 (.split 4 12 c31 (.split 4 13 c139 (.dead 4)))))))))))

def c141 : Cert :=
  .leaf [3,4,7,1,9] [11,5,6,0,8,2,10] [8,9,10,4,7,6,0,1,2,3,6,5]

def c142 : Cert :=
  .leaf [3,4,8,1,9] [11,5,6,0,7,2,10] [7,9,10,4,8,6,0,2,1,3,6,5]

def c143 : Cert :=
  .leaf [3,12,0,7,1,2] [11,4,10] [7,2,3,12,10,0,0,1,0,0,4,4]

def c144 : Cert :=
  .leaf [3,4,12,0,7,8] [11,5,6,13,1,2,10] [7,2,10,4,12,6,13,8,3,0,6,5,0,1]

def c145 : Cert :=
  .leaf [3,4,12,0,7,8] [11,5,6,13,1,2,10] [7,2,10,4,12,6,13,8,4,0,6,5,0,1]

def c146 : Cert :=
  .leaf [3,4,12,2] [11,5,6,0,7,8] [7,0,3,4,12,6,0,8,6,0,0,5,2]

def c147 : Cert :=
  .leaf [3,4,12,0,7,8,9] [11,5,6,13,1,2,10] [7,2,10,4,12,6,13,8,9,3,6,5,0,1]

def c148 : Cert :=
  .leaf [3,4,12,2] [11,5,6,0,7,8,13] [7,0,3,4,12,6,0,8,13,0,0,5,2]

def c149 : Cert :=
  .leaf [3,4,12] [11,5,6,0,7,1,2,10] [7,2,10,4,12,6,0,1,0,0,6,5,3]

def c150 : Cert :=
  .leaf [3,4,12] [11,5,6,0,7,1,2,10] [7,2,10,4,12,6,0,1,0,0,6,5,4]

def c151 : Cert :=
  .leaf [3,4,12,9] [11,5,6,0,7,1,2,10] [7,2,10,4,12,6,0,1,0,3,6,5,9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c152 : Cert :=
  .split 2 4 (.split 3 0 c135 (.split 3 1 c12 (.split 3 2 c13 (.split 3 5 c140 (.split 3 6 c43 (.split 3 7 c44 (.split 3 8 c45 (.split 3 9 c46 (.split 3 10 c89 (.split 3 12 (.split 4 0 c107 (.split 4 1 c136 (.split 4 2 c109 (.split 4 3 c137 (.split 4 7 c141 (.split 4 8 c142 (.split 4 9 c138 (.split 4 10 c143 (.split 4 11 c57 (.split 4 12 (.split 12 1 c58 (.split 12 2 (.split 8 0 c59 (.split 8 3 c144 (.split 8 4 c145 (.split 8 5 c60 (.split 8 6 c146 (.split 8 7 c61 (.split 8 9 c147 (.split 8 10 c97 (.split 8 11 c62 (.split 8 12 c63 (.split 8 13 c148 (.dead 8)))))))))))) (.split 12 3 c149 (.split 12 4 c150 (.split 12 5 c64 (.split 12 7 c65 (.split 12 8 c66 (.split 12 9 c151 (.split 12 10 c102 (.split 12 11 c67 (.split 12 13 c130 (.dead 12)))))))))))) (.split 4 13 c139 (.dead 4)))))))))))) (.split 3 13 c74 (.dead 3)))))))))))) (.split 2 5 c105 (.split 2 6 (.split 3 0 c135 (.split 3 1 c12 (.split 3 2 c13 (.split 3 5 c140 (.split 3 6 c43 (.split 3 7 c44 (.split 3 8 c45 (.split 3 9 c46 (.split 3 10 c106 (.split 3 12 (.split 4 0 c107 (.split 4 1 c108 (.split 4 2 c109 (.split 4 3 c137 (.split 4 7 c110 (.split 4 8 c111 (.split 4 9 c138 (.split 4 10 c112 (.split 4 11 c57 (.split 4 12 (.split 12 1 c58 (.split 12 2 (.split 8 0 c59 (.split 8 3 c144 (.split 8 4 c145 (.split 8 5 c60 (.split 8 6 c146 (.split 8 7 c61 (.split 8 9 c147 (.split 8 10 c113 (.split 8 11 c62 (.split 8 12 c63 (.split 8 13 c148 (.dead 8)))))))))))) (.split 12 3 c149 (.split 12 4 c150 (.split 12 5 c64 (.split 12 7 c65 (.split 12 8 c66 (.split 12 9 c151 (.split 12 10 c114 (.split 12 11 c67 (.split 12 13 c115 (.dead 12)))))))))))) (.split 4 13 c139 (.dead 4)))))))))))) (.split 3 13 c74 (.dead 3)))))))))))) (.split 2 7 c116 (.split 2 8 c117 (.split 2 9 (.split 3 0 c135 (.split 3 1 c12 (.split 3 2 c13 (.split 3 5 c140 (.split 3 6 c43 (.split 3 7 c44 (.split 3 8 c45 (.split 3 9 c46 (.split 3 10 c118 (.split 3 12 (.split 4 0 c107 (.split 4 1 c136 (.split 4 2 c109 (.split 4 3 c137 (.split 4 7 c141 (.split 4 8 c142 (.split 4 9 c138 (.split 4 10 c143 (.split 4 11 c57 (.split 4 12 (.split 12 1 c58 (.split 12 2 (.split 8 0 c59 (.split 8 3 c144 (.split 8 4 c145 (.split 8 5 c60 (.split 8 6 c146 (.split 8 7 c61 (.split 8 9 c147 (.split 8 10 c119 (.split 8 11 c62 (.split 8 12 c63 (.split 8 13 c148 (.dead 8)))))))))))) (.split 12 3 c149 (.split 12 4 c150 (.split 12 5 c64 (.split 12 7 c65 (.split 12 8 c66 (.split 12 9 c151 (.split 12 10 c120 (.split 12 11 c67 (.split 12 13 c130 (.dead 12)))))))))))) (.split 4 13 c139 (.dead 4)))))))))))) (.split 3 13 c74 (.dead 3)))))))))))) (.split 2 11 c121 (.split 2 12 c122 (.split 2 13 (.split 3 0 c135 (.split 3 1 c12 (.split 3 2 c13 (.split 3 5 c140 (.split 3 6 c43 (.split 3 7 c44 (.split 3 8 c45 (.split 3 9 c46 (.split 3 10 c123 (.split 3 12 (.split 4 0 c107 (.split 4 1 c124 (.split 4 2 c109 (.split 4 3 c137 (.split 4 7 c125 (.split 4 8 c126 (.split 4 9 c138 (.split 4 10 c127 (.split 4 11 c57 (.split 4 12 (.split 12 1 c58 (.split 12 2 (.split 8 0 c59 (.split 8 3 c144 (.split 8 4 c145 (.split 8 5 c60 (.split 8 6 c146 (.split 8 7 c61 (.split 8 9 c147 (.split 8 10 c128 (.split 8 11 c62 (.split 8 12 c63 (.split 8 13 c148 (.dead 8)))))))))))) (.split 12 3 c149 (.split 12 4 c150 (.split 12 5 c64 (.split 12 7 c65 (.split 12 8 c66 (.split 12 9 c151 (.split 12 10 c129 (.split 12 11 c67 (.split 12 13 c130 (.dead 12)))))))))))) (.split 4 13 c139 (.dead 4)))))))))))) (.split 3 13 c74 (.dead 3)))))))))))) (.dead 2)))))))))

def c153 : Cert :=
  .leaf [3,4,6,13] [11,5,12,0,7,1] [7,0,0,4,6,12,13,1,0,0,0,5,0,3]

def c154 : Cert :=
  .leaf [3,4,6,13] [11,5,12,0,7,1] [7,0,0,4,6,12,13,1,0,0,0,5,0,4]

def c155 : Cert :=
  .leaf [3,4] [11,5,6,0,7,1] [7,0,0,4,3,6,0,1,0,0,0,5]

def c156 : Cert :=
  .leaf [3,4,9,2] [11,5,6,0,7,1] [7,0,3,4,9,6,0,1,0,2,0,5]

def c157 : Cert :=
  .leaf [3,4,6,13,1] [11,5,12,0,7,2,10,9] [7,3,10,4,6,12,13,2,0,2,9,5,0,1]

def c158 : Cert :=
  .leaf [3,4,6,13,1] [11,5,12,0,7,2,10,9] [7,4,10,4,6,12,13,2,0,2,9,5,0,1]

def c159 : Cert :=
  .leaf [3,4,6,13,1] [11,5,12,0,7,2,10,9] [7,6,10,4,6,12,13,2,0,2,9,5,0,1]

def c160 : Cert :=
  .leaf [3,4,6,13,1,7] [11,5,12,0,8,2,10,9] [8,7,10,4,6,12,13,1,2,2,9,5,0,1]

def c161 : Cert :=
  .leaf [3,4,6,13,1,8] [11,5,12,0,7,2,10,9] [7,8,10,4,6,12,13,2,1,2,9,5,0,1]

def c162 : Cert :=
  .leaf [3,4,6,13] [11,5,12,0,7,1] [7,12,0,4,6,12,13,1,0,0,0,5,0,3]

def c163 : Cert :=
  .leaf [3,4,6,13] [11,5,12,0,7,1] [7,12,0,4,6,12,13,1,0,0,0,5,0,4]

def c164 : Cert :=
  .leaf [3,4] [11,5,6,0,7,1,2,10,9] [7,2,10,4,3,6,0,1,0,2,9,5]

def c165 : Cert :=
  .leaf [3,4,9,2] [11,5,6,0,7,1,12] [7,12,3,4,9,6,0,1,0,2,0,5]

def c166 : Cert :=
  .leaf [3,4,6] [11,5,12,0,7,1] [7,12,0,4,6,12,3,1,0,0,0,5]

def c167 : Cert :=
  .leaf [3,4,6] [11,5,12,0,7,1] [7,12,0,4,6,12,4,1,0,0,0,5]

def c168 : Cert :=
  .leaf [3,4,6,9,2] [11,5,12,0,7,1] [7,12,3,4,6,12,9,1,0,2,0,5]

def c169 : Cert :=
  .leaf [3,4,6,13,1] [11,5,12,0,7,2,10,9] [7,13,10,4,6,12,13,2,0,2,9,5,0,1]

def c170 : Cert :=
  .split 2 0 c0 (.split 2 1 c47 (.split 2 4 c89 (.split 2 5 c105 (.split 2 6 c106 (.split 2 7 c116 (.split 2 8 c117 (.split 2 9 c118 (.split 2 11 c121 (.split 2 12 c122 (.split 2 13 c123 (.dead 2)))))))))))

def c171 : Cert :=
  .leaf [3,12] [11,4,5,6,0,7,1,2,10] [7,2,10,12,5,6,0,1,0,0,4,4,3]

def c172 : Cert :=
  .leaf [3,4,12] [11,5,6,0,7,1,2,10,9] [7,2,10,4,12,6,0,1,0,2,9,5,4]

def c173 : Cert :=
  .leaf [3,12,0,7,8,9] [11,4,5,6,13,1,2,10] [7,2,10,12,5,6,13,8,9,3,4,4,0,1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c174 : Cert :=
  .split 1 0 (.split 12 1 c58 (.split 12 2 (.leaf [3,4,6,0,7,1] [11,5,12,2,10,9] [7,0,10,4,6,12,0,1,0,2,9,5,2]) (.split 12 3 c171 (.split 12 4 (.split 13 2 c48 (.split 13 3 c153 (.split 13 4 c154 (.split 13 5 c49 (.split 13 6 (.leaf [3,4,6,13] [11,5,12,0,7,1] [7,0,0,4,6,12,13,1,0,0,0,5,0,6]) (.split 13 7 c50 (.split 13 8 c51 (.split 13 9 c132 (.split 13 10 c91 (.split 13 11 c52 (.split 13 12 (.split 4 0 c53 (.split 4 1 c23 (.split 4 2 c54 (.split 4 3 c155 (.split 4 7 c55 (.split 4 8 c56 (.split 4 9 c156 (.split 4 10 c92 (.split 4 11 c57 (.split 4 12 (.leaf [3,4,12] [11,5,6,0,7,1] [7,0,0,4,12,6,0,1,0,0,0,5,4]) (.split 4 13 (.leaf [3,4,13,12] [11,5,6,0,7,1] [7,0,0,4,13,6,0,1,0,0,0,5,4,12]) (.dead 4)))))))))))) (.dead 13)))))))))))) (.split 12 5 c64 (.split 12 7 c65 (.split 12 8 c66 (.split 12 9 (.leaf [3,4,6,0,7,1] [11,5,12,9,2,10] [7,0,10,4,6,12,0,1,0,2,9,5,9]) (.split 12 10 (.leaf [3,4,6,0,7,1] [11,5,12,10,9,2] [7,0,10,4,6,12,0,1,0,2,9,5,10]) (.split 12 11 c67 (.split 12 13 c130 (.dead 12)))))))))))) (.split 1 3 c157 (.split 1 4 c158 (.split 1 5 (.leaf [3,12,0,7,2] [11,4,5,6,13,1] [7,5,3,12,5,6,13,2,0,0,0,4,0,1]) (.split 1 6 c159 (.split 1 7 c160 (.split 1 8 c161 (.split 1 10 (.leaf [3,12,0,7,2] [11,4,5,6,13,1,10] [7,10,3,12,5,6,13,2,0,0,4,4,0,1]) (.split 1 11 (.leaf [3,12,0,7,2] [11,4,5,6,13,1] [7,11,3,12,5,6,13,2,0,0,0,4,0,1]) (.split 1 12 (.split 13 2 c48 (.split 13 3 c162 (.split 13 4 c163 (.split 13 5 c49 (.split 13 6 (.leaf [3,4,6,13] [11,5,12,0,7,1] [7,12,0,4,6,12,13,1,0,0,0,5,0,6]) (.split 13 7 c50 (.split 13 8 c51 (.split 13 9 c134 (.split 13 10 c91 (.split 13 11 c52 (.split 13 12 (.split 4 0 c53 (.split 4 1 c23 (.split 4 2 c54 (.split 4 3 c164 (.split 4 7 c55 (.split 4 8 c56 (.split 4 9 c165 (.split 4 10 c92 (.split 4 11 c57 (.split 4 12 (.split 8 0 c59 (.split 8 3 (.leaf [3,4,12,0,7,8] [11,5,6,13,1,2,10,9] [7,2,10,4,12,6,13,8,3,2,9,5,0,1]) (.split 8 4 (.leaf [3,4,12,0,7,8] [11,5,6,13,1,2,10,9] [7,2,10,4,12,6,13,8,4,2,9,5,0,1]) (.split 8 5 c60 (.split 8 6 (.split 12 1 c58 (.split 12 2 c146 (.split 12 3 c171 (.split 12 4 c172 (.split 12 5 c64 (.split 12 7 c65 (.split 12 8 c66 (.split 12 9 (.leaf [3,4,6,0,7,8] [11,5,12,9,2,10] [7,0,10,4,6,12,0,8,6,2,9,5,9]) (.split 12 10 (.leaf [3,4,6,0,7,8] [11,5,12,10,9,2] [7,0,10,4,6,12,0,8,6,2,9,5,10]) (.split 12 11 c67 (.split 12 13 c68 (.dead 12)))))))))))) (.split 8 7 c61 (.split 8 9 c173 (.split 8 10 (.split 2 0 c0 (.split 2 1 c69 (.split 2 4 c97 (.split 2 5 c105 (.split 2 6 c113 (.split 2 7 c116 (.split 2 8 c117 (.split 2 9 (.leaf [3,4,12,0,7,8,10] [11,5,6,13,1,2,9] [7,2,9,4,12,6,13,8,10,2,3,5,0,1]) (.split 2 11 c121 (.split 2 12 c122 (.split 2 13 (.leaf [3,4,12,0,7,8,10] [11,5,6,13,1,2] [7,2,13,4,12,6,13,8,10,0,3,5,0,1]) (.dead 2)))))))))))) (.split 8 11 c62 (.split 8 12 c63 (.split 8 13 (.split 12 1 c58 (.split 12 2 c148 (.split 12 3 c171 (.split 12 4 c172 (.split 12 5 c64 (.split 12 7 c65 (.split 12 8 c66 (.split 12 9 (.leaf [3,4,6,0,7,8,13] [11,5,12,9,2,10] [7,0,10,4,6,12,0,8,13,2,9,5,9]) (.split 12 10 (.leaf [3,4,6,0,7,8,13] [11,5,12,10,9,2] [7,0,10,4,6,12,0,8,13,2,9,5,10]) (.split 12 11 c67 (.split 12 13 c68 (.dead 12)))))))))))) (.dead 8)))))))))))) (.split 4 13 (.split 6 1 c70 (.split 6 2 c71 (.split 6 3 c166 (.split 6 4 c167 (.split 6 5 c36 (.split 6 7 c72 (.split 6 8 c73 (.split 6 9 c168 (.split 6 10 c103 (.split 6 11 c41 (.split 6 12 c42 (.dead 6)))))))))))) (.dead 4)))))))))))) (.dead 13)))))))))))) (.split 1 13 c169 (.dead 1)))))))))))

def c175 : Cert :=
  .leaf [3,4,1,9] [11,5,6,0,7,2,10,13] [7,9,10,4,1,6,0,2,0,3,13,5]

def c176 : Cert :=
  .leaf [3,4] [11,5,6,0,7,1,2,10,13] [7,2,10,4,3,6,0,1,0,0,13,5]

def c177 : Cert :=
  .leaf [3,4,9] [11,5,6,0,7,1,2,10,13] [7,2,10,4,9,6,0,1,0,3,13,5]

def c178 : Cert :=
  .leaf [3,4,6] [11,5,12,0,7,1,2,10,13] [7,2,10,4,6,12,3,1,0,0,13,5]

def c179 : Cert :=
  .leaf [3,4,6] [11,5,12,0,7,1,2,10,13] [7,2,10,4,6,12,4,1,0,0,13,5]

def c180 : Cert :=
  .leaf [3,4,6,9] [11,5,12,0,7,1,2,10,13] [7,2,10,4,6,12,9,1,0,3,13,5]

def c181 : Cert :=
  .leaf [3,4,12] [11,5,6,0,7,1,2,10,13] [7,2,10,4,12,6,0,1,0,0,13,5,4]

def c182 : Cert :=
  .leaf [3,4,12,9] [11,5,6,0,7,1,2,10,13] [7,2,10,4,12,6,0,1,0,3,13,5,9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c183 : Cert :=
  .split 3 5 (.split 4 0 c14 (.split 4 1 c175 (.split 4 2 c24 (.split 4 3 c176 (.split 4 7 c26 (.split 4 8 c27 (.split 4 9 c177 (.split 4 10 c83 (.split 4 11 c30 (.split 4 12 c31 (.split 4 13 (.split 6 1 c32 (.split 6 2 c33 (.split 6 3 c178 (.split 6 4 c179 (.split 6 5 c36 (.split 6 7 c37 (.split 6 8 c38 (.split 6 9 c180 (.split 6 10 c87 (.split 6 11 c41 (.split 6 12 c42 (.dead 6)))))))))))) (.dead 4)))))))))))) (.split 3 6 c43 (.split 3 7 c44 (.split 3 8 c45 (.split 3 9 c46 (.split 3 10 c170 (.split 3 12 (.split 6 1 (.leaf [3,4,6,1,9] [11,5,12,0,7,2,10,13] [7,9,10,4,6,12,1,2,0,3,13,5]) (.split 6 2 c71 (.split 6 3 c178 (.split 6 4 c179 (.split 6 5 (.leaf [3,12,0,7,1,2] [11,4,5,6] [7,2,3,12,5,6,5,1,0,0,0,4]) (.split 6 7 c72 (.split 6 8 c73 (.split 6 9 c180 (.split 6 10 c103 (.split 6 11 (.leaf [3,12,0,7,1,2] [11,4,5,6] [7,2,3,12,5,6,11,1,0,0,0,4]) (.split 6 12 (.split 4 0 c107 (.split 4 1 c175 (.split 4 2 c109 (.split 4 3 c176 (.split 4 7 (.leaf [3,4,7,1,2] [11,5,6,12] [0,2,3,4,7,6,12,1,0,0,0,5,6]) (.split 4 8 (.leaf [3,4,8,1,2] [11,5,6,12] [0,2,3,4,8,6,12,0,1,0,0,5,6]) (.split 4 9 c177 (.split 4 10 c143 (.split 4 11 c57 (.split 4 12 (.split 9 0 (.split 12 1 c58 (.split 12 2 (.leaf [3,4,12,2] [11,5,6,0,7,1,9] [7,9,3,4,12,6,0,1,0,0,0,5,2]) (.split 12 3 c171 (.split 12 4 c181 (.split 12 5 c64 (.split 12 7 c65 (.split 12 8 c66 (.split 12 9 c182 (.split 12 10 (.leaf [3,4,12,10] [11,5,6,0,7,1,9] [7,9,0,4,12,6,0,1,0,0,3,5,10]) (.split 12 11 c67 (.split 12 13 c130 (.dead 12)))))))))))) (.split 9 1 (.leaf [3,4,12,0,7,2] [11,5,6,13,1,9] [7,9,3,4,12,6,13,2,0,1,0,5,0,1]) (.split 9 4 (.leaf [3,12,0,7,2] [11,4,5,6,13,1,9] [7,9,3,12,5,6,13,2,0,4,0,4,0,1]) (.split 9 5 (.leaf [3,4,12,0,7,2] [11,5,6,13,1,9] [7,9,3,4,12,6,13,2,0,5,0,5,0,1]) (.split 9 6 (.leaf [3,4,12,0,7,2] [11,5,6,13,1,9] [7,9,3,4,12,6,13,2,0,6,0,5,0,1]) (.split 9 7 (.leaf [3,4,12,0,8,2] [11,5,6,13,1,9,7] [8,9,3,4,12,6,13,1,2,7,0,5,0,1]) (.split 9 8 (.leaf [3,4,12,0,7,2] [11,5,6,13,1,9,8] [7,9,3,4,12,6,13,2,1,8,0,5,0,1]) (.split 9 10 (.leaf [3,4,12,0,7,2] [11,5,6,13,1,9,10] [7,9,3,4,12,6,13,2,0,10,13,5,0,1]) (.split 9 11 (.leaf [3,4,12,0,7,2] [11,5,6,13,1,9] [7,9,3,4,12,6,13,2,0,11,0,5,0,1]) (.split 9 12 (.split 12 1 c58 (.split 12 2 (.split 8 0 c59 (.split 8 3 (.leaf [3,4,6,0,7,8] [11,5,12,2,10,13,1] [7,2,10,4,6,12,0,8,3,0,13,5,2,1]) (.split 8 4 (.leaf [3,4,6,0,7,8] [11,5,12,2,10,13,1] [7,2,10,4,6,12,0,8,4,0,13,5,2,1]) (.split 8 5 c60 (.split 8 6 c146 (.split 8 7 c61 (.split 8 9 c173 (.split 8 10 (.leaf [3,4,12,2] [11,5,6,0,7,8,10,13] [7,0,3,4,12,6,0,8,10,0,13,5,2]) (.split 8 11 c62 (.split 8 12 c63 (.split 8 13 c148 (.dead 8)))))))))))) (.split 12 3 c171 (.split 12 4 c181 (.split 12 5 c64 (.split 12 7 c65 (.split 12 8 c66 (.split 12 9 c182 (.split 12 10 (.leaf [3,4,6,0,7,2] [11,5,12,10,13,1,9] [7,9,3,4,6,12,0,2,0,12,13,5,10,1]) (.split 12 11 c67 (.split 12 13 c130 (.dead 12)))))))))))) (.split 9 13 (.leaf [3,4,12,0,7,2] [11,5,6,13,1,9] [7,9,3,4,12,6,13,2,0,13,0,5,0,1]) (.dead 9)))))))))))) (.split 4 13 c42 (.dead 4)))))))))))) (.dead 6)))))))))))) (.split 3 13 c74 (.dead 3))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c184 : Cert :=
  .split 10 9 (.split 3 0 c135 (.split 3 1 c12 (.split 3 2 c13 (.split 3 5 (.split 1 0 (.split 4 0 c14 (.split 4 1 (.split 13 2 c15 (.split 13 3 c153 (.split 13 4 c154 (.split 13 5 c17 (.split 13 6 c18 (.split 13 7 c19 (.split 13 8 c20 (.split 13 9 c132 (.split 13 10 c80 (.split 13 11 c22 (.split 13 12 c23 (.dead 13)))))))))))) (.split 4 2 c24 (.split 4 3 c155 (.split 4 7 c26 (.split 4 8 c27 (.split 4 9 c156 (.split 4 10 c83 (.split 4 11 c30 (.split 4 12 c31 (.split 4 13 (.split 6 1 c32 (.split 6 2 c33 (.split 6 3 (.leaf [3,4,6] [11,5,12,0,7,1] [7,0,0,4,6,12,3,1,0,0,0,5]) (.split 6 4 (.leaf [3,4,6] [11,5,12,0,7,1] [7,0,0,4,6,12,4,1,0,0,0,5]) (.split 6 5 c36 (.split 6 7 c37 (.split 6 8 c38 (.split 6 9 (.leaf [3,4,6,9,2] [11,5,12,0,7,1] [7,0,3,4,6,12,9,1,0,2,0,5]) (.split 6 10 c87 (.split 6 11 c41 (.split 6 12 c42 (.dead 6)))))))))))) (.dead 4)))))))))))) (.split 1 3 c157 (.split 1 4 c158 (.split 1 5 (.split 4 0 c14 (.split 4 1 (.split 13 2 c15 (.split 13 3 (.leaf [3,4,6,13] [11,5,12,0,7,1] [7,5,0,4,6,12,13,1,0,0,0,5,0,3]) (.split 13 4 (.leaf [3,4,6,13] [11,5,12,0,7,1] [7,5,0,4,6,12,13,1,0,0,0,5,0,4]) (.split 13 5 c17 (.split 13 6 c18 (.split 13 7 c19 (.split 13 8 c20 (.split 13 9 c133 (.split 13 10 c80 (.split 13 11 c22 (.split 13 12 c23 (.dead 13)))))))))))) (.split 4 2 c24 (.split 4 3 (.leaf [3,4] [11,5,6,0,7,1] [7,5,0,4,3,6,0,1,0,0,0,5]) (.split 4 7 c26 (.split 4 8 c27 (.split 4 9 (.leaf [3,4,9,2] [11,5,6,0,7,1] [7,5,3,4,9,6,0,1,0,2,0,5]) (.split 4 10 c83 (.split 4 11 c30 (.split 4 12 c31 (.split 4 13 (.split 6 1 c32 (.split 6 2 c33 (.split 6 3 (.leaf [3,4,6] [11,5,12,0,7,1] [7,5,0,4,6,12,3,1,0,0,0,5]) (.split 6 4 (.leaf [3,4,6] [11,5,12,0,7,1] [7,5,0,4,6,12,4,1,0,0,0,5]) (.split 6 5 c36 (.split 6 7 c37 (.split 6 8 c38 (.split 6 9 (.leaf [3,4,6,9,2] [11,5,12,0,7,1] [7,5,3,4,6,12,9,1,0,2,0,5]) (.split 6 10 c87 (.split 6 11 c41 (.split 6 12 c42 (.dead 6)))))))))))) (.dead 4)))))))))))) (.split 1 6 c159 (.split 1 7 c160 (.split 1 8 c161 (.split 1 10 (.leaf [3,5,12,0,7,2] [11,4,6,13,1,10] [7,10,3,5,6,12,13,2,0,0,4,4,0,1]) (.split 1 11 (.leaf [3,5,12,0,7,2] [11,4,6,13,1] [7,11,3,5,6,12,13,2,0,0,0,4,0,1]) (.split 1 12 (.split 4 0 c14 (.split 4 1 (.split 13 2 c15 (.split 13 3 c162 (.split 13 4 c163 (.split 13 5 c17 (.split 13 6 c18 (.split 13 7 c19 (.split 13 8 c20 (.split 13 9 c134 (.split 13 10 c80 (.split 13 11 c22 (.split 13 12 c23 (.dead 13)))))))))))) (.split 4 2 c24 (.split 4 3 c164 (.split 4 7 c26 (.split 4 8 c27 (.split 4 9 c165 (.split 4 10 c83 (.split 4 11 c30 (.split 4 12 c31 (.split 4 13 (.split 6 1 c32 (.split 6 2 c33 (.split 6 3 c166 (.split 6 4 c167 (.split 6 5 c36 (.split 6 7 c37 (.split 6 8 c38 (.split 6 9 c168 (.split 6 10 c87 (.split 6 11 c41 (.split 6 12 c42 (.dead 6)))))))))))) (.dead 4)))))))))))) (.split 1 13 c169 (.dead 1)))))))))))) (.split 3 6 c43 (.split 3 7 c44 (.split 3 8 c45 (.split 3 9 c46 (.split 3 10 c170 (.split 3 12 c174 (.split 3 13 c74 (.dead 3)))))))))))) (.split 10 11 (.leaf [3,4,6,13,1,9] [11,5,12,0,7,2,10] [7,9,10,4,6,12,13,2,0,3,11,5,0,1]) (.split 10 12 (.leaf [3,4,6,13,1,9] [11,5,12,0,7,2,10] [7,9,10,4,6,12,13,2,0,3,12,5,0,1]) (.split 10 13 (.split 3 0 c135 (.split 3 1 c12 (.split 3 2 c13 c183))) (.dead 10))))

def c185 : Cert :=
  .split 10 1 (.split 2 0 c0 (.split 2 1 c75 c131)) (.split 10 2 (.leaf [3,4,6,13,1,9] [11,5,12,0,7,2,10] [7,9,10,4,6,12,13,2,0,3,2,5,0,1]) (.split 10 5 (.leaf [3,4,6,13,1,9] [11,5,12,0,7,2,10] [7,9,10,4,6,12,13,2,0,3,5,5,0,1]) (.split 10 6 (.split 2 0 c0 (.split 2 1 c75 c152)) (.split 10 7 (.leaf [3,4,6,13,1,9] [11,5,12,0,7,2,10] [7,9,10,4,6,12,13,2,0,3,7,5,0,1]) (.split 10 8 (.leaf [3,4,6,13,1,9] [11,5,12,0,7,2,10,8] [7,9,10,4,6,12,13,2,2,3,8,5,0,1]) c184)))))

def c186 : Cert :=
  .split 10 2 (.leaf [3,4,6,13,1,9] [11,5,12,0,7,2,10] [7,9,10,4,6,12,13,2,0,3,2,5,0,1]) (.split 10 5 (.leaf [3,4,6,13,1,9] [11,5,12,0,7,2,10] [7,9,10,4,6,12,13,2,0,3,5,5,0,1]) (.split 10 6 (.split 2 0 c0 (.split 2 1 c75 c152)) (.split 10 7 (.leaf [3,4,6,13,1,9] [11,5,12,0,7,2,10] [7,9,10,4,6,12,13,2,0,3,7,5,0,1]) (.split 10 8 (.leaf [3,4,6,13,1,9] [11,5,12,0,7,2,10,8] [7,9,10,4,6,12,13,2,2,3,8,5,0,1]) c184))))

def c187 : Cert :=
  .split 10 5 (.leaf [3,4,6,13,1,9] [11,5,12,0,7,2,10] [7,9,10,4,6,12,13,2,0,3,5,5,0,1]) (.split 10 6 (.split 2 0 c0 (.split 2 1 c75 c152)) (.split 10 7 (.leaf [3,4,6,13,1,9] [11,5,12,0,7,2,10] [7,9,10,4,6,12,13,2,0,3,7,5,0,1]) (.split 10 8 (.leaf [3,4,6,13,1,9] [11,5,12,0,7,2,10,8] [7,9,10,4,6,12,13,2,2,3,8,5,0,1]) c184)))

def c188 : Cert :=
  .split 10 6 (.split 2 0 c0 (.split 2 1 c75 c152)) (.split 10 7 (.leaf [3,4,6,13,1,9] [11,5,12,0,7,2,10] [7,9,10,4,6,12,13,2,0,3,7,5,0,1]) (.split 10 8 (.leaf [3,4,6,13,1,9] [11,5,12,0,7,2,10,8] [7,9,10,4,6,12,13,2,2,3,8,5,0,1]) c184))

def c189 : Cert :=
  .split 10 7 (.leaf [3,4,6,13,1,9] [11,5,12,0,7,2,10] [7,9,10,4,6,12,13,2,0,3,7,5,0,1]) (.split 10 8 (.leaf [3,4,6,13,1,9] [11,5,12,0,7,2,10,8] [7,9,10,4,6,12,13,2,2,3,8,5,0,1]) c184)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert : Cert :=
  .split 10 0 (.leaf [3,4,6,13,1,9] [11,5,12,0,7,2,10] [7,9,10,4,6,12,13,2,0,3,0,5,0,1]) (.split 10 1 (.split 2 0 c0 (.split 2 1 c75 c131)) (.split 10 2 (.leaf [3,4,6,13,1,9] [11,5,12,0,7,2,10] [7,9,10,4,6,12,13,2,0,3,2,5,0,1]) (.split 10 5 (.leaf [3,4,6,13,1,9] [11,5,12,0,7,2,10] [7,9,10,4,6,12,13,2,0,3,5,5,0,1]) (.split 10 6 (.split 2 0 c0 (.split 2 1 c75 c152)) (.split 10 7 (.leaf [3,4,6,13,1,9] [11,5,12,0,7,2,10] [7,9,10,4,6,12,13,2,0,3,7,5,0,1]) (.split 10 8 (.leaf [3,4,6,13,1,9] [11,5,12,0,7,2,10,8] [7,9,10,4,6,12,13,2,2,3,8,5,0,1]) c184))))))

theorem chkSplit (n : ℕ) (N : List (List ℕ)) (a b v w : ℕ) (y no : Cert) (K X : List (ℕ × ℕ)) :
    chk n N a b (.split v w y no) K X = (chk n N a b y ((v, w) :: K) X && chk n N a b no K ((v, w) :: X)) := rfl

theorem andI {x y : Bool} (hx : x = true) (hy : y = true) : (x && y) = true := by
  subst hx
  subst hy
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p10 : chk 14 NN 3 11 c189 [] [(10, 6), (10, 5), (10, 2), (10, 1), (10, 0)] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p9 : chk 14 NN 3 11 (.split 2 0 c0 (.split 2 1 c75 c152)) [(10, 6)] [(10, 5), (10, 2), (10, 1), (10, 0)] = true := by decide +kernel

theorem p8 : chk 14 NN 3 11 (.split 10 6 (.split 2 0 c0 (.split 2 1 c75 c152)) c189) [] [(10, 5), (10, 2), (10, 1), (10, 0)] = true :=
  (chkSplit 14 NN 3 11 10 6 (.split 2 0 c0 (.split 2 1 c75 c152)) c189 [] [(10, 5), (10, 2), (10, 1), (10, 0)]).trans (andI p9 p10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7 : chk 14 NN 3 11 (.leaf [3,4,6,13,1,9] [11,5,12,0,7,2,10] [7,9,10,4,6,12,13,2,0,3,5,5,0,1]) [(10, 5)] [(10, 2), (10, 1), (10, 0)] = true := by decide +kernel

theorem p6 : chk 14 NN 3 11 (.split 10 5 (.leaf [3,4,6,13,1,9] [11,5,12,0,7,2,10] [7,9,10,4,6,12,13,2,0,3,5,5,0,1]) c188) [] [(10, 2), (10, 1), (10, 0)] = true :=
  (chkSplit 14 NN 3 11 10 5 (.leaf [3,4,6,13,1,9] [11,5,12,0,7,2,10] [7,9,10,4,6,12,13,2,0,3,5,5,0,1]) c188 [] [(10, 2), (10, 1), (10, 0)]).trans (andI p7 p8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5 : chk 14 NN 3 11 (.leaf [3,4,6,13,1,9] [11,5,12,0,7,2,10] [7,9,10,4,6,12,13,2,0,3,2,5,0,1]) [(10, 2)] [(10, 1), (10, 0)] = true := by decide +kernel

theorem p4 : chk 14 NN 3 11 (.split 10 2 (.leaf [3,4,6,13,1,9] [11,5,12,0,7,2,10] [7,9,10,4,6,12,13,2,0,3,2,5,0,1]) c187) [] [(10, 1), (10, 0)] = true :=
  (chkSplit 14 NN 3 11 10 2 (.leaf [3,4,6,13,1,9] [11,5,12,0,7,2,10] [7,9,10,4,6,12,13,2,0,3,2,5,0,1]) c187 [] [(10, 1), (10, 0)]).trans (andI p5 p6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3 : chk 14 NN 3 11 (.split 2 0 c0 (.split 2 1 c75 c131)) [(10, 1)] [(10, 0)] = true := by decide +kernel

theorem p2 : chk 14 NN 3 11 (.split 10 1 (.split 2 0 c0 (.split 2 1 c75 c131)) c186) [] [(10, 0)] = true :=
  (chkSplit 14 NN 3 11 10 1 (.split 2 0 c0 (.split 2 1 c75 c131)) c186 [] [(10, 0)]).trans (andI p3 p4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1 : chk 14 NN 3 11 (.leaf [3,4,6,13,1,9] [11,5,12,0,7,2,10] [7,9,10,4,6,12,13,2,0,3,0,5,0,1]) [(10, 0)] [] = true := by decide +kernel

theorem p0 : chk 14 NN 3 11 (.split 10 0 (.leaf [3,4,6,13,1,9] [11,5,12,0,7,2,10] [7,9,10,4,6,12,13,2,0,3,0,5,0,1]) c185) [] [] = true :=
  (chkSplit 14 NN 3 11 10 0 (.leaf [3,4,6,13,1,9] [11,5,12,0,7,2,10] [7,9,10,4,6,12,13,2,0,3,0,5,0,1]) c185 [] []).trans (andI p1 p2)

theorem ok : chk 14 NN 3 11 cert [] [] = true := p0

end PEqualNP.Outside.L_lib_30211

theorem PEqualNP.Outside.L_lib_30211 : let N : List (List ℕ) := [[7, 8], [2, 9], [3, 10], [4, 11], [5, 6], [6, 12], [0, 13], [1, 2, 8], [1, 2], [2, 3], [3, 4], [4, 5], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 11 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  exact PEqualNP.Outside.L_lib_30211.sound 14 PEqualNP.Outside.L_lib_30211.NN 3 11 PEqualNP.Outside.L_lib_30211.cert PEqualNP.Outside.L_lib_30211.ok
