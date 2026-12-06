import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30413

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

def NN : List (List ℕ) := [[4, 8], [2, 3], [3, 5], [5, 10], [1, 2], [6, 12], [0, 13], [1, 4], [4, 9], [1, 7], [5, 11], [5, 6], [0, 6], [0, 14], [0, 4]]

def c0 : Cert :=
  .leaf [4,2,3,5,6,13,14] [7,1,0,8,9] [8,0,3,5,2,6,13,1,9,1,0,0,0,14,4]

def c1 : Cert :=
  .leaf [4,1,2,3,5,6,13,14] [7,0,8,9] [8,2,3,5,1,6,13,0,9,7,0,0,0,14,4]

def c2 : Cert :=
  .leaf [4,1,3,10,11,6,13,14] [7,2,5,12,0,8,9] [8,3,5,10,1,12,13,2,9,7,11,6,0,14,4]

def c3 : Cert :=
  .leaf [4,1] [7,3,5,6,0,8,9] [8,4,0,5,1,6,0,3,9,7]

def c4 : Cert :=
  .leaf [4,1,2,3,10,11,6,13,14] [7,5,12,0,8,9] [8,2,3,10,1,12,13,5,9,7,11,6,0,14,4]

def c5 : Cert :=
  .leaf [4,1,2,3,5,6,0] [7,8,9] [4,2,3,5,1,6,0,8,9,7]

def c6 : Cert :=
  .leaf [4,1,2,3,5,6,0] [7,9] [4,2,3,5,1,6,0,9,0,7]

def c7 : Cert :=
  .leaf [4,1] [7,10,5,6,0,8,9] [8,4,0,0,1,6,0,10,9,7,5]

def c8 : Cert :=
  .leaf [4,1] [7,11,5,6,0,8,9] [8,4,0,0,1,6,0,11,9,7,0,5]

def c9 : Cert :=
  .leaf [4,1,2,3,5,6,13,14] [7,12,0,8,9] [8,2,3,5,1,6,13,12,9,7,0,0,0,14,4]

def c10 : Cert :=
  .leaf [4,2,3,10,11,6,13,14] [7,1,5,12,0,8,9] [8,5,3,10,2,12,13,1,9,1,11,6,0,14,4]

def c11 : Cert :=
  .leaf [4,2,3,5,6,0] [7,1] [4,7,3,5,2,6,0,1]

def c12 : Cert :=
  .leaf [4,2,3,5,6,0] [7,1,8,9] [4,8,3,5,2,6,0,1,9,1]

def c13 : Cert :=
  .leaf [4,2,3,5,6,0] [7,1,9] [4,9,3,5,2,6,0,1,0,1]

def c14 : Cert :=
  .split 3 0 (.leaf [4,2,5,6,13,14] [7,1,3,0,8,9] [8,3,5,0,2,6,13,1,9,1,0,0,0,14,4]) (.split 3 1 (.leaf [4,2,5,6,0] [7,1,3] [4,3,5,1,2,6,0,1]) (.split 3 2 (.leaf [4,2,3] [7,1,10,5,6,0,8,9] [8,10,3,2,2,6,0,1,9,1,5]) (.split 3 4 (.leaf [4,2,3] [7,1,10,5,6,0,8,9] [8,10,3,4,2,6,0,1,9,1,5]) (.split 3 6 (.leaf [4,2,3,6,13,14] [7,1,10,5,12,0,8,9] [8,10,3,6,2,12,13,1,9,1,5,0,0,14,4]) (.split 3 7 (.leaf [4,2,5,6,0] [7,1,3] [4,3,5,7,2,6,0,1]) (.split 3 8 (.leaf [4,2,5,6,0] [7,1,3,8,9] [4,3,5,8,2,6,0,1,9,1]) (.split 3 9 (.leaf [4,2,5,6,0] [7,1,3,9] [4,3,5,9,2,6,0,1,0,1]) (.split 3 11 (.leaf [4,2,3,11,6,13,14] [7,1,10,5,12,0,8,9] [8,10,3,11,2,12,13,1,9,1,5,6,0,14,4]) (.split 3 12 (.leaf [4,2,5,6,13,14] [7,1,3,12,0,8,9] [8,3,5,12,2,6,13,1,9,1,0,0,0,14,4]) (.split 3 13 (.leaf [4,2,3,13,14] [7,1,10,5,6,0,8,9] [8,10,3,13,2,6,0,1,9,1,5,0,0,14,4]) (.split 3 14 (.leaf [4,2,3,14] [7,1,10,5,6,0,8,9] [8,10,3,14,2,6,0,1,9,1,5,0,0,0,4]) (.dead 3))))))))))))

def c15 : Cert :=
  .split 10 0 (.leaf [4,2,5,6,13,14] [7,1,3,10,0,8,9] [8,3,5,10,2,6,13,1,9,1,0,0,0,14,4]) (.split 10 1 (.leaf [4,2,5,6,0] [7,1,3,10] [4,3,5,10,2,6,0,1,0,0,1]) (.split 10 2 (.leaf [4,2,3,10] [7,1,11,5,6,0,8,9] [8,11,3,10,2,6,0,1,9,1,2,5]) (.split 10 3 (.leaf [4,2,5,6,0] [7,1,3,10] [4,3,5,10,2,6,0,1,0,0,3]) (.split 10 4 (.leaf [4,2,3,10] [7,1,11,5,6,0,8,9] [8,11,3,10,2,6,0,1,9,1,4,5]) (.split 10 6 (.leaf [4,2,3,10,6,13,14] [7,1,11,5,12,0,8,9] [8,11,3,10,2,12,13,1,9,1,6,5,0,14,4]) (.split 10 7 (.leaf [4,2,5,6,0] [7,1,3,10] [4,3,5,10,2,6,0,1,0,0,7]) (.split 10 8 (.leaf [4,2,5,6,0] [7,1,3,10,8,9] [4,3,5,10,2,6,0,1,9,1,8]) (.split 10 9 (.leaf [4,2,5,6,0] [7,1,3,10,9] [4,3,5,10,2,6,0,1,0,1,9]) (.split 10 12 (.leaf [4,2,5,6,13,14] [7,1,3,10,12,0,8,9] [8,3,5,10,2,6,13,1,9,1,12,0,0,14,4]) (.split 10 13 (.leaf [4,2,3,10,13,14] [7,1,11,5,6,0,8,9] [8,11,3,10,2,6,0,1,9,1,13,5,0,14,4]) (.split 10 14 (.leaf [4,2,3,10,14] [7,1,11,5,6,0,8,9] [8,11,3,10,2,6,0,1,9,1,14,5,0,0,4]) (.dead 10))))))))))))

def c16 : Cert :=
  .leaf [4,2,3,5,6,13,14] [7,1,12,0,8,9] [8,12,3,5,2,6,13,1,9,1,0,0,0,14,4]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c17 : Cert :=
  .split 11 4 (.split 1 0 c0 (.split 1 4 (.split 7 0 c1 (.split 7 2 c2 (.split 7 3 c3 (.split 7 5 c4 (.split 7 6 (.leaf [4,1,2,3,10,11] [7,6,0,8,9] [8,2,3,10,1,0,0,6,9,7,11,4]) (.split 7 8 c5 (.split 7 9 c6 (.split 7 10 c7 (.split 7 11 c8 (.split 7 12 c9 (.split 7 13 (.leaf [4,1,2,3,10,11] [7,13,0,8,9] [8,2,3,10,1,0,0,13,9,7,11,4]) (.split 7 14 (.leaf [4,1,2,3,10,11] [7,14,0,8,9] [8,2,3,10,1,0,0,14,9,7,11,4]) (.dead 7))))))))))))) (.split 1 5 c10 (.split 1 6 (.leaf [4,2,3,10,11] [7,1,6,0,8,9] [8,6,3,10,2,0,0,1,9,1,11,4]) (.split 1 7 c11 (.split 1 8 c12 (.split 1 9 c13 (.split 1 10 c14 (.split 1 11 c15 (.split 1 12 c16 (.split 1 13 (.leaf [4,2,3,10,11] [7,1,13,0,8,9] [8,13,3,10,2,0,0,1,9,1,11,4]) (.split 1 14 (.leaf [4,2,3,10,11] [7,1,14,0,8,9] [8,14,3,10,2,0,0,1,9,1,11,4]) (.dead 1))))))))))))) (.split 11 7 (.leaf [4,2,5,6,0] [7,1,3,10,11] [4,3,5,10,2,6,0,1,0,0,11,7]) (.split 11 8 (.leaf [4,2,5,6,0] [7,1,3,10,11,8,9] [4,3,5,10,2,6,0,1,9,1,11,8]) (.split 11 9 (.leaf [4,2,5,6,0] [7,1,3,10,11,9] [4,3,5,10,2,6,0,1,0,1,11,9]) (.split 11 10 (.leaf [4,2,5,6,0] [7,1,3,10,11] [4,3,5,10,2,6,0,1,0,0,11,10]) (.split 11 12 (.leaf [4,2,5,6,13,14] [7,1,3,10,11,12,0,8,9] [8,3,5,10,2,6,13,1,9,1,11,12,0,14,4]) (.split 11 13 (.split 6 1 (.leaf [4,2,5,12,0] [7,1,3,10,11,6] [4,3,5,10,2,12,1,1,0,0,11,6]) (.split 6 2 (.leaf [4,2,5,6] [7,1,3,10,11,13,0,8,9] [8,3,5,10,2,6,2,1,9,1,11,13]) (.split 6 3 (.leaf [4,2,5,12,0] [7,1,3,10,11,6] [4,3,5,10,2,12,3,1,0,0,11,6]) (.split 6 4 (.leaf [4,2,5,6] [7,1,3,10,11,13,0,8,9] [8,3,5,10,2,6,4,1,9,1,11,13]) (.split 6 5 (.leaf [4,2,5,6] [7,1,3,10,11,13,0,8,9] [8,3,5,10,2,6,5,1,9,1,11,13]) (.split 6 7 (.leaf [4,2,5,12,0] [7,1,3,10,11,6] [4,3,5,10,2,12,7,1,0,0,11,6]) (.split 6 8 (.leaf [4,2,5,12,0] [7,1,3,10,11,6,8,9] [4,3,5,10,2,12,8,1,9,1,11,6]) (.split 6 9 (.leaf [4,2,5,12,0] [7,1,3,10,11,6,9] [4,3,5,10,2,12,9,1,0,1,11,6]) (.split 6 10 (.leaf [4,2,5,12,0] [7,1,3,10,11,6] [4,3,5,10,2,12,10,1,0,0,11,6]) (.split 6 11 (.leaf [4,2,5,12,0] [7,1,3,10,11,6] [4,3,5,10,2,12,11,1,0,0,11,6]) (.split 6 12 (.leaf [4,2,5,6,12] [7,1,3,10,11,13,0,8,9] [8,3,5,10,2,6,12,1,9,1,11,13,6]) (.split 6 14 (.leaf [4,2,5,6,14] [7,1,3,10,11,13,0,8,9] [8,3,5,10,2,6,14,1,9,1,11,13,0,0,4]) (.dead 6))))))))))))) (.split 11 14 (.split 13 1 (.leaf [4,2,5,12,0] [7,1,3,10,11,6,13] [4,3,5,10,2,12,13,1,0,0,11,6,0,1]) (.split 13 2 (.leaf [4,2,5,6,13] [7,1,3,10,11,14,0,8,9] [8,3,5,10,2,6,13,1,9,1,11,14,0,2]) (.split 13 3 (.leaf [4,2,5,12,0] [7,1,3,10,11,6,13] [4,3,5,10,2,12,13,1,0,0,11,6,0,3]) (.split 13 4 (.leaf [4,2,5,6,13] [7,1,3,10,11,14,0,8,9] [8,3,5,10,2,6,13,1,9,1,11,14,0,4]) (.split 13 5 (.leaf [4,2,5,6,13] [7,1,3,10,11,14,0,8,9] [8,3,5,10,2,6,13,1,9,1,11,14,0,5]) (.split 13 6 (.leaf [4,2,5,12,0] [7,1,3,10,11,6,13] [4,3,5,10,2,12,13,1,0,0,11,6,0,6]) (.split 13 7 (.leaf [4,2,5,12,0] [7,1,3,10,11,6,13] [4,3,5,10,2,12,13,1,0,0,11,6,0,7]) (.split 13 8 (.leaf [4,2,5,12,0] [7,1,3,10,11,6,13,8,9] [4,3,5,10,2,12,13,1,9,1,11,6,0,8]) (.split 13 9 (.leaf [4,2,5,12,0] [7,1,3,10,11,6,13,9] [4,3,5,10,2,12,13,1,0,1,11,6,0,9]) (.split 13 10 (.leaf [4,2,5,12,0] [7,1,3,10,11,6,13] [4,3,5,10,2,12,13,1,0,0,11,6,0,10]) (.split 13 11 (.leaf [4,2,5,12,0] [7,1,3,10,11,6,13] [4,3,5,10,2,12,13,1,0,0,11,6,0,11]) (.split 13 12 (.leaf [4,2,5,6,13,12] [7,1,3,10,11,14,0,8,9] [8,3,5,10,2,6,13,1,9,1,11,14,6,12]) (.dead 13))))))))))))) (.dead 11))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert : Cert :=
  .split 11 0 (.leaf [4,2,5,6,13,14] [7,1,3,10,11,0,8,9] [8,3,5,10,2,6,13,1,9,1,11,0,0,14,4]) (.split 11 1 (.leaf [4,2,5,6,0] [7,1,3,10,11] [4,3,5,10,2,6,0,1,0,0,11,1]) (.split 11 2 (.split 1 0 c0 (.split 1 4 (.split 7 0 c1 (.split 7 2 c2 (.split 7 3 c3 (.split 7 5 c4 (.split 7 6 (.leaf [4,1,2,3,10,11] [7,6,0,8,9] [8,2,3,10,1,0,0,6,9,7,11,2]) (.split 7 8 c5 (.split 7 9 c6 (.split 7 10 c7 (.split 7 11 c8 (.split 7 12 c9 (.split 7 13 (.leaf [4,1,2,3,10,11] [7,13,0,8,9] [8,2,3,10,1,0,0,13,9,7,11,2]) (.split 7 14 (.leaf [4,1,2,3,10,11] [7,14,0,8,9] [8,2,3,10,1,0,0,14,9,7,11,2]) (.dead 7))))))))))))) (.split 1 5 c10 (.split 1 6 (.leaf [4,2,3,10,11] [7,1,6,0,8,9] [8,6,3,10,2,0,0,1,9,1,11,2]) (.split 1 7 c11 (.split 1 8 c12 (.split 1 9 c13 (.split 1 10 c14 (.split 1 11 c15 (.split 1 12 c16 (.split 1 13 (.leaf [4,2,3,10,11] [7,1,13,0,8,9] [8,13,3,10,2,0,0,1,9,1,11,2]) (.split 1 14 (.leaf [4,2,3,10,11] [7,1,14,0,8,9] [8,14,3,10,2,0,0,1,9,1,11,2]) (.dead 1))))))))))))) (.split 11 3 (.leaf [4,2,5,6,0] [7,1,3,10,11] [4,3,5,10,2,6,0,1,0,0,11,3]) c17)))

theorem chkSplit (n : ℕ) (N : List (List ℕ)) (a b v w : ℕ) (y no : Cert) (K X : List (ℕ × ℕ)) :
    chk n N a b (.split v w y no) K X = (chk n N a b y ((v, w) :: K) X && chk n N a b no K ((v, w) :: X)) := rfl

theorem andI {x y : Bool} (hx : x = true) (hy : y = true) : (x && y) = true := by
  subst hx
  subst hy
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0 : chk 15 NN 4 7 cert [] [] = true := by decide +kernel

theorem ok : chk 15 NN 4 7 cert [] [] = true := p0

end PEqualNP.Outside.L_lib_30413

theorem PEqualNP.Outside.L_lib_30413 : let N : List (List ℕ) := [[4, 8], [2, 3], [3, 5], [5, 10], [1, 2], [6, 12], [0, 13], [1, 4], [4, 9], [1, 7], [5, 11], [5, 6], [0, 6], [0, 14], [0, 4]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 7 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  exact PEqualNP.Outside.L_lib_30413.sound 15 PEqualNP.Outside.L_lib_30413.NN 4 7 PEqualNP.Outside.L_lib_30413.cert PEqualNP.Outside.L_lib_30413.ok
