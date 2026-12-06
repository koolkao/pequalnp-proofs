import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29779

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

def NN : List (List ℕ) := [[7, 8], [2, 10], [3, 4], [11, 12], [5, 13], [6, 14], [0, 1], [1, 8, 9], [1, 2, 9], [1, 2], [2, 3], [4, 5, 12], [4, 5], [5, 6], [0, 6]]

def c0 : Cert :=
  .leaf [3,11,4,5,6,1,10] [14,0,7,8,2] [7,10,0,11,5,6,1,8,2,0,3,4]

def c1 : Cert :=
  .leaf [3,11,4,5,6] [14,0,7,1,2] [7,2,1,11,5,6,3,1,0,0,0,4]

def c2 : Cert :=
  .leaf [3,11,4,5,6] [14,0,7,1,2] [7,2,1,11,5,6,4,1,0,0,0,4]

def c3 : Cert :=
  .leaf [3,11,4,13,1,2] [14,6,5] [0,2,3,11,13,6,5,0,0,0,0,4,0,1,6]

def c4 : Cert :=
  .leaf [3,11,4,5,6,10,2] [14,0,7,1] [7,0,3,11,5,6,10,1,0,0,2,4]

def c5 : Cert :=
  .leaf [3,11,4,5,0,7,8,2] [14,6,1] [7,14,3,11,5,0,1,8,2,0,0,4,0,0,6]

def c6 : Cert :=
  .leaf [3,11,4,5,6] [14,0,7,1,2] [7,2,1,11,5,6,11,1,0,0,0,4]

def c7 : Cert :=
  .leaf [3,11,4,13,1,2] [14,6,12,5] [0,2,3,11,13,6,12,0,0,0,0,4,5,1,6]

def c8 : Cert :=
  .leaf [3,11,5,1,10] [14,0,7,8,2,4,13,6] [7,10,4,11,13,1,0,8,2,0,3,5,0,6]

def c9 : Cert :=
  .leaf [3,11,4,13,1,2] [14,6] [0,2,3,11,13,0,14,0,0,0,0,4,0,1,6]

def c10 : Cert :=
  .leaf [3,11,5] [14,0,7,1,2,4,13,6] [7,2,4,11,13,3,0,1,0,0,0,5,0,6]

def c11 : Cert :=
  .leaf [3,11,5,7,1,10] [14,0,8,2,4,13,6] [8,10,4,11,13,7,0,1,2,0,3,5,0,6]

def c12 : Cert :=
  .leaf [3,11,5,8,1,10] [14,0,7,9,2,4,13,6] [7,10,4,11,13,8,0,9,1,2,3,5,0,6]

def c13 : Cert :=
  .leaf [3,11,5,9,1,10] [14,0,7,8,2,4,13,6] [7,10,4,11,13,9,0,8,2,1,3,5,0,6]

def c14 : Cert :=
  .leaf [3,11,5,10] [14,0,7,1,2,4,13,6] [7,2,4,11,13,10,0,1,0,0,3,5,0,6]

def c15 : Cert :=
  .leaf [3,11,5] [14,0,7,1,2,4,13,6] [7,2,4,11,13,11,0,1,0,0,0,5,0,6]

def c16 : Cert :=
  .leaf [3,11,5,12] [14,0,7,1,2,4,13,6] [7,2,4,11,13,12,0,1,0,0,0,5,5,6]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c17 : Cert :=
  .split 5 0 (.split 6 2 (.leaf [3,11,5,0,7,1,10] [14,6,2,4,13] [7,10,4,11,13,0,2,1,0,0,3,5,0,6,6]) (.split 6 3 c1 (.split 6 4 c2 (.split 6 5 c3 (.split 6 7 (.leaf [3,11,5,0,8,1,10] [14,6,7,9,2,4,13] [8,10,4,11,13,0,7,9,1,2,3,5,0,6,6]) (.split 6 8 (.leaf [3,11,5,0,7,1,10] [14,6,8,2,4,13] [7,10,4,11,13,0,8,1,2,0,3,5,0,6,6]) (.split 6 9 (.leaf [3,11,5,0,7,1,10] [14,6,9,2,4,13] [7,10,4,11,13,0,9,1,0,2,3,5,0,6,6]) (.split 6 10 (.split 1 0 c4 (.split 1 3 (.leaf [3,11,5,0,7,1] [14,6,10,2,4,13] [7,3,4,11,13,0,10,1,0,0,2,5,0,6,6]) (.split 1 4 (.leaf [3,11,5,0,7,8,2] [14,6,1,4,13] [7,4,3,11,13,0,1,8,2,0,0,5,0,6,6]) (.split 1 5 (.leaf [3,11,4,13,6,10,2] [14,0,7,1,5] [7,5,3,11,13,14,10,1,0,0,2,4,0,6]) (.split 1 6 (.leaf [3,11,4,5,0,7,8,2] [14,6,1] [7,6,3,11,5,0,1,8,2,0,0,4,0,0,6]) (.split 1 7 (.leaf [3,11,4,5,0,8,2] [14,6,1,7] [8,7,3,11,5,0,1,1,2,0,0,4,0,0,6]) (.split 1 8 (.leaf [3,11,4,5,0,7,9,2] [14,6,1,8] [7,8,3,11,5,0,1,9,1,2,0,4,0,0,6]) (.split 1 9 (.leaf [3,11,4,5,0,7,8,2] [14,6,1,9] [7,9,3,11,5,0,1,8,2,1,0,4,0,0,6]) (.split 1 11 (.leaf [3,12,4,13,6,10,2] [14,0,7,1,11,5] [7,11,3,12,13,14,10,1,0,0,2,5,4,6]) (.split 1 12 (.leaf [3,11,4,13,6,10,2] [14,0,7,1,12,5] [7,12,3,11,13,14,10,1,0,0,2,4,5,6]) (.split 1 13 (.leaf [3,11,4,5,0,7,8,2] [14,6,1,13] [7,13,3,11,5,0,1,8,2,0,0,4,0,6,6]) (.split 1 14 c5 (.dead 1))))))))))))) (.split 6 11 c6 (.split 6 12 c7 (.split 6 13 (.leaf [3,11,4,5,0,7,1,2] [14,6,13] [7,2,3,11,5,0,13,1,0,0,0,4,0,6,6]) (.split 6 14 (.leaf [3,11,4,5,0,7,1,2] [14,6] [7,2,3,11,5,0,14,1,0,0,0,4,0,0,6]) (.dead 6))))))))))))) (.split 5 1 c8 (.split 5 2 (.split 10 0 (.leaf [3,11,4,5,2] [14,0,7,1,10] [7,10,3,11,5,2,0,1,0,0,0,4]) (.split 10 1 (.leaf [3,11,4,5,2] [14,0,7,1,10] [7,10,3,11,5,2,0,1,0,0,1,4]) (.split 10 4 (.leaf [3,11,5,2] [14,0,7,1,10,4,13,6] [7,10,3,11,13,2,0,1,0,0,4,5,0,6]) (.split 10 5 (.split 6 2 (.leaf [3,11,4,13,6,2] [14,0,7,1,10,5] [7,10,3,11,13,14,2,1,0,0,5,4,0,6]) (.split 6 3 c1 (.split 6 4 c2 (.split 6 5 c3 (.split 6 7 (.leaf [3,11,4,13,6,7,9,2] [14,0,8,1,10,5] [8,10,3,11,13,14,7,9,1,2,5,4,0,6]) (.split 6 8 (.leaf [3,11,4,13,6,8,2] [14,0,7,1,10,5] [7,10,3,11,13,14,8,1,2,0,5,4,0,6]) (.split 6 9 (.leaf [3,11,4,13,6,9,2] [14,0,7,1,10,5] [7,10,3,11,13,14,9,1,0,2,5,4,0,6]) (.split 6 10 (.leaf [3,11,5,6,10] [14,0,7,1,2,4,13] [7,2,4,11,13,6,10,1,0,0,3,5,0,1]) (.split 6 11 c6 (.split 6 12 c7 (.split 6 13 (.leaf [3,11,4,5,2] [14,6,13] [0,0,3,11,5,2,13,0,0,0,0,4,0,6,6]) (.split 6 14 c9 (.dead 6))))))))))))) (.split 10 6 (.leaf [3,11,4,5,2] [14,0,7,1,10,6] [7,10,3,11,5,2,0,1,0,0,6,4]) (.split 10 7 (.leaf [3,11,4,5,2] [14,0,7,1,10] [7,10,3,11,5,2,0,1,0,0,7,4]) (.split 10 8 (.leaf [3,11,4,5,2] [14,0,7,1,10,8] [7,10,3,11,5,2,0,1,1,0,8,4]) (.split 10 9 (.leaf [3,11,4,5,2] [14,0,7,1,10,9] [7,10,3,11,5,2,0,1,0,1,9,4]) (.split 10 11 (.leaf [3,12,5,2] [14,0,7,1,10,11,4,13,6] [7,10,3,12,13,2,0,1,0,0,11,4,5,6]) (.split 10 12 (.leaf [3,11,5,2] [14,0,7,1,10,12,4,13,6] [7,10,3,11,13,2,0,1,0,0,12,5,4,6]) (.split 10 13 (.leaf [3,11,4,5,2] [14,0,7,1,10,13,6] [7,10,3,11,5,2,0,1,0,0,13,4,0,6]) (.split 10 14 (.leaf [3,11,4,5,2] [14,0,7,1,10] [7,10,3,11,5,2,0,1,0,0,14,4]) (.dead 10))))))))))))) (.split 5 3 c10 (.split 5 4 (.leaf [3,11,4,5] [14,0,7,1,2] [7,2,1,11,5,4,0,1,0,0,0,4]) (.split 5 7 c11 (.split 5 8 c12 (.split 5 9 c13 (.split 5 10 c14 (.split 5 11 c15 (.split 5 12 c16 (.split 5 13 (.leaf [3,11,4,5,13] [14,0,7,1,2] [7,2,1,11,5,13,0,1,0,0,0,4,0,5]) (.dead 5))))))))))))

def c18 : Cert :=
  .leaf [3,11,4,13,6,1,10] [14,0,7,8,2,5] [7,10,5,11,13,14,1,8,2,0,3,4,0,6]

def c19 : Cert :=
  .leaf [3,11,4,5,6,1,10] [14,0,7,8,2] [7,10,7,11,5,6,1,8,2,0,3,4]

def c20 : Cert :=
  .leaf [3,11,4,5,6,1,10] [14,0,7,8,2] [7,10,8,11,5,6,1,8,2,0,3,4]

def c21 : Cert :=
  .leaf [3,11,4,5,6,1,10] [14,0,7,8,2,9] [7,10,9,11,5,6,1,8,2,2,3,4]

def c22 : Cert :=
  .leaf [3,11,4,5,6,1] [14,0,7,8,2,10] [7,4,10,11,5,6,1,8,2,0,2,4]

def c23 : Cert :=
  .leaf [3,11,4,5,6,1] [14,0,7,8,2,10] [7,5,10,11,5,6,1,8,2,0,2,4]

def c24 : Cert :=
  .leaf [3,11,4,5,6,1] [14,0,7,8,2,10] [7,6,10,11,5,6,1,8,2,0,2,4]

def c25 : Cert :=
  .leaf [3,11,4,5,6,1,7] [14,0,8,2,10] [8,7,10,11,5,6,1,1,2,0,2,4]

def c26 : Cert :=
  .leaf [3,11,4,5,6,1,8] [14,0,7,9,2,10] [7,8,10,11,5,6,1,9,1,2,2,4]

def c27 : Cert :=
  .leaf [3,11,4,5,6,1,9] [14,0,7,8,2,10] [7,9,10,11,5,6,1,8,2,1,2,4]

def c28 : Cert :=
  .leaf [3,11,4,5,6,1] [14,0,7,8,2,10] [7,11,10,11,5,6,1,8,2,0,2,4]

def c29 : Cert :=
  .leaf [3,11,4,5,6,1,13] [14,0,7,8,2,10] [7,13,10,11,5,6,1,8,2,0,2,4,0,5]

def c30 : Cert :=
  .split 5 0 c5 (.split 5 1 c8 (.split 5 2 (.leaf [3,11,4,5,2] [14,0,7,1] [7,14,3,11,5,2,0,1,0,0,0,4]) (.split 5 3 c10 (.split 5 4 (.leaf [3,11,4,5] [14,0,7,1] [7,14,0,11,5,4,0,1,0,0,0,4]) (.split 5 7 c11 (.split 5 8 c12 (.split 5 9 c13 (.split 5 10 c14 (.split 5 11 c15 (.split 5 12 c16 (.split 5 13 (.leaf [3,11,4,5,13] [14,0,7,1] [7,14,0,11,5,13,0,1,0,0,0,4,0,5]) (.dead 5))))))))))))

def c31 : Cert :=
  .leaf [3,12,4,13,6,1,10] [14,0,7,8,2,11,5] [7,10,11,12,13,14,1,8,2,0,3,5,4,6]

def c32 : Cert :=
  .leaf [3,11,4,13,6,1,10] [14,0,7,8,2,12,5] [7,10,12,11,13,14,1,8,2,0,3,4,5,6]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c33 : Cert :=
  .split 4 0 (.leaf [3,11,5,6,1,10] [14,0,7,8,2,4] [7,10,4,11,0,6,1,8,2,0,3,5]) (.split 4 1 (.leaf [3,11,4,1,10] [14,0,7,8,2,13,5] [7,10,13,11,1,14,0,8,2,0,3,4,0,5]) (.split 4 2 (.leaf [3,11,5,6,1,10] [14,0,7,8,2,4] [7,10,4,11,2,6,1,8,2,0,3,5]) (.split 4 3 (.leaf [3,11,4] [14,0,7,1,2,13,5] [7,2,13,11,3,14,0,1,0,0,0,4,0,5]) (.split 4 6 (.leaf [3,11,4,6,1,10] [14,0,7,8,2,13,5] [7,10,13,11,6,14,1,8,2,0,3,4,0,5]) (.split 4 7 (.leaf [3,11,5,6,1,10] [14,0,7,8,2,4] [7,10,4,11,7,6,1,8,2,0,3,5]) (.split 4 8 (.leaf [3,11,5,6,1,10] [14,0,7,8,2,4] [7,10,4,11,8,6,1,8,2,0,3,5]) (.split 4 9 (.leaf [3,11,5,6,1,10] [14,0,7,8,2,4,9] [7,10,4,11,9,6,1,8,2,2,3,5]) (.split 4 10 (.leaf [3,11,4,10] [14,0,7,1,2,13,5] [7,2,13,11,10,14,0,1,0,0,3,4,0,5]) (.split 4 11 (.leaf [3,12,5,6,1,10] [14,0,7,8,2,4,11] [7,10,4,12,11,6,1,8,2,0,3,4,5]) (.split 4 12 (.leaf [3,11,5,6,1,10] [14,0,7,8,2,4,12] [7,10,4,11,12,6,1,8,2,0,3,5,4]) (.split 4 14 (.leaf [3,11,5,6,1,10] [14,0,7,8,2,4] [7,10,4,11,14,6,1,8,2,0,3,5]) (.dead 4))))))))))))

def c34 : Cert :=
  .leaf [3,11,4,5,6,1,10] [14,0,7,8,2] [7,10,14,11,5,6,1,8,2,0,3,4]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c35 : Cert :=
  .split 13 1 (.split 2 0 c0 (.split 2 1 c17 (.split 2 5 c18 (.split 2 6 (.leaf [3,11,4,13,1,10] [14,0,7,8,2,6] [7,10,6,11,13,0,0,8,2,0,3,4,0,1]) (.split 2 7 c19 (.split 2 8 c20 (.split 2 9 c21 (.split 2 10 (.split 1 0 (.split 6 2 (.leaf [3,11,4,5,6,2] [14,0,7,1] [7,0,3,11,5,6,2,1,0,0,0,4]) (.split 6 3 (.leaf [3,11,4,5,6] [14,0,7,1] [7,0,0,11,5,6,3,1,0,0,0,4]) (.split 6 4 (.leaf [3,11,4,5,6] [14,0,7,1] [7,0,0,11,5,6,4,1,0,0,0,4]) (.split 6 5 c3 (.split 6 7 (.leaf [3,11,4,5,6,7,9,2] [14,0,8,1] [8,0,3,11,5,6,7,9,1,2,0,4]) (.split 6 8 (.leaf [3,11,4,5,6,8,2] [14,0,7,1] [7,0,3,11,5,6,8,1,2,0,0,4]) (.split 6 9 (.leaf [3,11,4,5,6,9,2] [14,0,7,1] [7,0,3,11,5,6,9,1,0,2,0,4]) (.split 6 10 c4 (.split 6 11 (.leaf [3,11,4,5,6] [14,0,7,1] [7,0,0,11,5,6,11,1,0,0,0,4]) (.split 6 12 c7 (.split 6 13 (.leaf [3,11,4,5,6,13] [14,0,7,1] [7,0,0,11,5,6,13,1,0,0,0,4,0,5]) (.split 6 14 c9 (.dead 6))))))))))))) (.split 1 3 (.leaf [3,11,4,5,6,1] [14,0,7,8,2,10] [7,3,10,11,5,6,1,8,2,0,2,4]) (.split 1 4 c22 (.split 1 5 c23 (.split 1 6 c24 (.split 1 7 c25 (.split 1 8 c26 (.split 1 9 c27 (.split 1 11 c28 (.split 1 12 (.leaf [3,11,4,5,6,1,12] [14,0,7,8,2,10] [7,12,10,11,5,6,1,8,2,0,2,4,4]) (.split 1 13 c29 (.split 1 14 c30 (.dead 1))))))))))))) (.split 2 11 c31 (.split 2 12 c32 (.split 2 13 c33 (.split 2 14 c34 (.dead 2))))))))))))) (.split 13 2 (.leaf [3,11,5,6,1,10] [14,0,7,8,2,4,13] [7,10,4,11,13,6,1,8,2,0,3,5,0,2]) (.split 13 3 (.split 2 0 c0 (.split 2 1 (.leaf [3,11,4,13] [14,0,7,1,2] [7,2,1,11,13,0,0,1,0,0,0,4,0,3]) (.split 2 5 c18 (.split 2 6 (.leaf [3,11,4,13] [14,0,7,1,2,6] [7,2,6,11,13,0,0,1,0,0,0,4,0,3]) (.split 2 7 c19 (.split 2 8 c20 (.split 2 9 c21 (.split 2 10 (.leaf [3,11,4,13] [14,0,7,1,2,10] [7,2,10,11,13,0,0,1,0,0,2,4,0,3]) (.split 2 11 c31 (.split 2 12 c32 (.split 2 13 c33 (.split 2 14 c34 (.dead 2))))))))))))) (.split 13 4 (.leaf [3,11,5,6,1,10] [14,0,7,8,2,4,13] [7,10,4,11,13,6,1,8,2,0,3,5,0,4]) (.split 13 7 (.leaf [3,11,5,6,1,10] [14,0,7,8,2,4,13] [7,10,4,11,13,6,1,8,2,0,3,5,0,7]) (.split 13 8 (.leaf [3,11,5,6,1,10] [14,0,7,8,2,4,13] [7,10,4,11,13,6,1,8,2,0,3,5,0,8]) (.split 13 9 (.leaf [3,11,5,6,1,10] [14,0,7,8,2,4,13,9] [7,10,4,11,13,6,1,8,2,2,3,5,0,9]) (.split 13 10 (.split 2 0 c0 (.split 2 1 (.leaf [3,11,4,13,10] [14,0,7,1,2] [7,2,1,11,13,0,0,1,0,0,3,4,0,10]) (.split 2 5 c18 (.split 2 6 (.leaf [3,11,4,13,10] [14,0,7,1,2,6] [7,2,6,11,13,0,0,1,0,0,3,4,0,10]) (.split 2 7 c19 (.split 2 8 c20 (.split 2 9 c21 (.split 2 10 (.split 1 0 (.leaf [3,11,4,13,10,2] [14,0,7,1] [7,0,3,11,13,0,0,1,0,0,2,4,0,10]) (.split 1 3 (.leaf [3,11,5,6,1] [14,0,7,8,2,4,13,10] [7,3,4,11,13,6,1,8,2,0,2,5,0,10]) (.split 1 4 c22 (.split 1 5 c23 (.split 1 6 c24 (.split 1 7 c25 (.split 1 8 c26 (.split 1 9 c27 (.split 1 11 c28 (.split 1 12 (.leaf [3,11,4,13,10,2] [14,0,7,1,12,5] [7,12,3,11,13,14,0,1,0,0,2,4,5,10]) (.split 1 13 c29 (.split 1 14 c30 (.dead 1))))))))))))) (.split 2 11 c31 (.split 2 12 c32 (.split 2 13 c33 (.split 2 14 c34 (.dead 2))))))))))))) (.split 13 11 (.leaf [3,12,5,6,1,10] [14,0,7,8,2,4,13,11] [7,10,4,12,13,6,1,8,2,0,3,4,5,11]) (.split 13 12 (.leaf [3,11,5,6,1,10] [14,0,7,8,2,4,13,12] [7,10,4,11,13,6,1,8,2,0,3,5,4,12]) (.split 13 14 (.leaf [3,11,5,6,1,10] [14,0,7,8,2,4,13] [7,10,4,11,13,6,1,8,2,0,3,5,0,14]) (.dead 13)))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert : Cert :=
  .split 13 0 (.leaf [3,11,5,6,1,10] [14,0,7,8,2,4,13] [7,10,4,11,13,6,1,8,2,0,3,5]) c35

theorem chkSplit (n : ℕ) (N : List (List ℕ)) (a b v w : ℕ) (y no : Cert) (K X : List (ℕ × ℕ)) :
    chk n N a b (.split v w y no) K X = (chk n N a b y ((v, w) :: K) X && chk n N a b no K ((v, w) :: X)) := rfl

theorem andI {x y : Bool} (hx : x = true) (hy : y = true) : (x && y) = true := by
  subst hx
  subst hy
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0 : chk 15 NN 3 14 cert [] [] = true := by decide +kernel

theorem ok : chk 15 NN 3 14 cert [] [] = true := p0

end PEqualNP.Outside.L_lib_29779

theorem PEqualNP.Outside.L_lib_29779 : let N : List (List ℕ) := [[7, 8], [2, 10], [3, 4], [11, 12], [5, 13], [6, 14], [0, 1], [1, 8, 9], [1, 2, 9], [1, 2], [2, 3], [4, 5, 12], [4, 5], [5, 6], [0, 6]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 14 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  exact PEqualNP.Outside.L_lib_29779.sound 15 PEqualNP.Outside.L_lib_29779.NN 3 14 PEqualNP.Outside.L_lib_29779.cert PEqualNP.Outside.L_lib_29779.ok
