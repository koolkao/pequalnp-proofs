import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29837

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

def NN : List (List ℕ) := [[7, 8], [2, 9], [3, 4], [4, 10], [5, 11], [0, 6], [0, 12], [1, 2, 8], [1, 2], [2, 3], [4, 5], [5, 6], [0, 1]]

def c0 : Cert :=
  .leaf [5,0,7,8] [12,1,2,3,4,11,6] [7,2,3,4,11,0,12,8,0,0,0,6,1]

def c1 : Cert :=
  .leaf [5,0,7,8,3,10] [12,1,2,4,11,6] [7,2,4,10,11,0,12,8,3,0,5,6,1]

def c2 : Cert :=
  .leaf [5,0,7,2] [12,1,9,3,4,11,6] [7,9,0,4,11,0,12,2,0,3,0,6,1]

def c3 : Cert :=
  .leaf [5,0,7,2] [12,1,9,3,4,11,6] [7,9,5,4,11,0,12,2,0,3,0,6,1]

def c4 : Cert :=
  .leaf [5,0,7,2] [12,1,9,3,4,11,6] [7,9,7,4,11,0,12,2,0,3,0,6,1]

def c5 : Cert :=
  .leaf [5,0,7,2,8] [12,1,9,3,4,11,6] [7,9,8,4,11,0,12,2,2,3,0,6,1]

def c6 : Cert :=
  .leaf [5,0,7,2,10] [12,1,9,3,4,11,6] [7,9,10,4,11,0,12,2,0,3,5,6,1]

def c7 : Cert :=
  .split 2 0 c2 (.split 2 1 (.leaf [5,0,7,8,4] [12,1,2] [7,2,1,0,5,0,0,8,4,0,0,0,1]) (.split 2 5 c3 (.split 2 6 (.leaf [5,0,7,8,4] [12,1,2,6] [7,2,6,0,5,0,12,8,4,0,0,0,1]) (.split 2 7 c4 (.split 2 8 c5 (.split 2 9 (.leaf [5,0,7,8,4] [12,1,2,9] [7,2,9,0,5,0,0,8,4,2,0,0,1]) (.split 2 10 c6 (.split 2 11 (.leaf [5,0,7,8,4] [12,1,2,11,6] [7,2,11,0,5,0,12,8,4,0,0,6,1]) (.split 2 12 (.leaf [5,0,7,8,4] [12,1,2] [7,2,12,0,5,0,0,8,4,0,0,0,1]) (.dead 2))))))))))

def c8 : Cert :=
  .leaf [5,0,7,8] [12,1,2,3,4,11,6] [7,2,3,4,11,0,12,8,5,0,0,6,1]

def c9 : Cert :=
  .leaf [5,0,7,8,6] [12,1,2,3,4,11] [7,2,3,4,11,0,0,8,6,0,0,1,1]

def c10 : Cert :=
  .leaf [5,0,7,8,6] [12,1,2,3,4,11] [7,2,3,4,11,0,0,8,6,0,0,2,1]

def c11 : Cert :=
  .leaf [5,0,7,8,6] [12,1,2,3,4,11] [7,2,3,4,11,0,0,8,6,0,0,3,1]

def c12 : Cert :=
  .leaf [5,0,7,8,6] [12,1,2,3,4,11] [7,2,3,4,11,0,0,8,6,0,0,4,1]

def c13 : Cert :=
  .leaf [5,0,8,6] [12,1,2,3,4,11,7] [8,2,3,4,11,0,0,1,6,0,0,7,1]

def c14 : Cert :=
  .leaf [5,0,7,8,6] [12,1,2,3,4,11,9] [7,2,3,4,11,0,0,8,6,2,0,9,1]

def c15 : Cert :=
  .leaf [5,0,7,8,6] [12,1,2,3,4,11,10] [7,2,3,4,11,0,0,8,6,0,4,10,1]

def c16 : Cert :=
  .leaf [5,0,7,8,6] [12,1,2,3,4,11] [7,2,3,4,11,0,0,8,6,0,0,12,1]

def c17 : Cert :=
  .leaf [5,0,7,8] [12,1,2,3,4,11,6] [7,2,3,4,11,0,12,8,7,0,0,6,1]

def c18 : Cert :=
  .leaf [5,0,7,8,9,3,10] [12,1,2,4,11,6] [7,2,4,10,11,0,12,8,9,3,5,6,1]

def c19 : Cert :=
  .leaf [5,0,7,8,10] [12,1,2,3,4,11,6] [7,2,3,4,11,0,12,8,10,0,5,6,1]

def c20 : Cert :=
  .leaf [5,0,7,8,11] [12,1,2,3,4] [7,2,3,4,1,0,0,8,11,0,0,5,1]

def c21 : Cert :=
  .leaf [5,0,7,8,11] [12,1,2,3,4] [7,2,3,4,2,0,0,8,11,0,0,5,1]

def c22 : Cert :=
  .leaf [5,0,7,8,11] [12,1,2,3,4] [7,2,3,4,3,0,0,8,11,0,0,5,1]

def c23 : Cert :=
  .leaf [5,0,7,8,11] [12,1,2,3,4,6] [7,2,3,4,6,0,12,8,11,0,0,5,1]

def c24 : Cert :=
  .leaf [5,0,8,11] [12,1,2,3,4,7] [8,2,3,4,7,0,0,1,11,0,0,5,1]

def c25 : Cert :=
  .leaf [5,0,7,8,11] [12,1,2,3,4,9] [7,2,3,4,9,0,0,8,11,2,0,5,1]

def c26 : Cert :=
  .leaf [5,0,7,8,11] [12,1,2,3,4,10] [7,2,3,4,10,0,0,8,11,0,4,5,1]

def c27 : Cert :=
  .leaf [5,0,7,8,11] [12,1,2,3,4] [7,2,3,4,12,0,0,8,11,0,0,5,1]

def c28 : Cert :=
  .leaf [5,6,1,2,3,4] [12,0,7,8] [7,2,3,4,5,6,1,8,12]

def c29 : Cert :=
  .leaf [5,0,7,2,6] [12,1,9,3,4,11,10] [7,9,6,4,11,0,0,2,0,3,4,10,1]

def c30 : Cert :=
  .leaf [5,0,7,2,11] [12,1,9,3,4] [7,9,11,4,1,0,0,2,0,3,0,5,1]

def c31 : Cert :=
  .leaf [5,0,7,2,11] [12,1,9,3,4] [7,9,11,4,3,0,0,2,0,3,0,5,1]

def c32 : Cert :=
  .leaf [5,0,7,2,11] [12,1,9,3,4,6] [7,9,11,4,6,0,12,2,0,3,0,5,1]

def c33 : Cert :=
  .leaf [5,0,8,2,11] [12,1,9,3,4,7] [8,9,11,4,7,0,0,1,2,3,0,5,1]

def c34 : Cert :=
  .leaf [5,0,7,2,11] [12,1,9,3,4,8] [7,9,11,4,8,0,0,2,1,3,0,5,1]

def c35 : Cert :=
  .leaf [5,0,7,2,11] [12,1,9,3,4] [7,9,11,4,9,0,0,2,0,3,0,5,1]

def c36 : Cert :=
  .leaf [5,0,7,2,11] [12,1,9,3,4,10] [7,9,11,4,10,0,0,2,0,3,4,5,1]

def c37 : Cert :=
  .leaf [5,0,7,2,11] [12,1,9,3,4] [7,9,11,4,12,0,0,2,0,3,0,5,1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c38 : Cert :=
  .split 2 0 c2 (.split 2 1 (.leaf [5,6,3,4] [12,0,7,1,2] [7,2,1,4,5,6,3,1]) (.split 2 5 c3 (.split 2 6 (.split 11 0 (.leaf [5,6,3,10] [12,0,7,1,2,4,11] [7,2,4,10,11,6,3,1,0,0,5]) (.split 11 1 (.leaf [5,0,7,2,6] [12,1,9,3,4,11] [7,9,6,4,11,0,0,2,0,3,0,1,1]) (.split 11 2 (.leaf [5,6,3,10] [12,0,7,1,2,4,11] [7,2,4,10,11,6,3,1,0,0,5,2]) (.split 11 3 (.leaf [5,0,7,2,6] [12,1,9,3,4,11] [7,9,6,4,11,0,0,2,0,3,0,3,1]) (.split 11 4 (.leaf [5,0,7,2,6] [12,1,9,3,4,11] [7,9,6,4,11,0,0,2,0,3,0,4,1]) (.split 11 7 (.leaf [5,0,8,2,6] [12,1,9,3,4,11,7] [8,9,6,4,11,0,0,1,2,3,0,7,1]) (.split 11 8 (.leaf [5,0,7,2,6] [12,1,9,3,4,11,8] [7,9,6,4,11,0,0,2,1,3,0,8,1]) (.split 11 9 (.leaf [5,0,7,2,6] [12,1,9,3,4,11] [7,9,6,4,11,0,0,2,0,3,0,9,1]) (.split 11 10 c29 (.split 11 12 (.leaf [5,0,7,2,6] [12,1,9,3,4,11] [7,9,6,4,11,0,0,2,0,3,0,12,1]) (.dead 11))))))))))) (.split 2 7 c4 (.split 2 8 c5 (.split 2 9 (.leaf [5,6,3,4] [12,0,7,1,2,9] [7,2,9,4,5,6,3,1,0,2]) (.split 2 10 c6 (.split 2 11 (.split 4 0 (.leaf [5,6,3,10] [12,0,7,1,2,4] [7,2,4,10,0,6,3,1,0,0,5]) (.split 4 1 c30 (.split 4 2 (.leaf [5,6,3,10] [12,0,7,1,2,4] [7,2,4,10,2,6,3,1,0,0,5]) (.split 4 3 c31 (.split 4 6 c32 (.split 4 7 c33 (.split 4 8 c34 (.split 4 9 c35 (.split 4 10 c36 (.split 4 12 c37 (.dead 4))))))))))) (.split 2 12 (.leaf [5,6,3,4] [12,0,7,1,2] [7,2,12,4,5,6,3,1]) (.dead 2))))))))))

def c39 : Cert :=
  .leaf [5,6,9,2,3,4] [12,0,7,8] [7,0,3,4,5,6,9,8,12,2]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c40 : Cert :=
  .split 11 0 (.leaf [5,6,10] [12,0,7,1,2,3,4,11] [7,2,3,4,11,6,10,1,0,0,5]) (.split 11 1 (.leaf [5,6,10] [12,0,7,1,2,3,4,11] [7,2,3,4,11,6,10,1,0,0,5,1]) (.split 11 2 (.leaf [5,6,10] [12,0,7,1,2,3,4,11] [7,2,3,4,11,6,10,1,0,0,5,2]) (.split 11 3 (.leaf [5,6,10] [12,0,7,1,2,3,4,11] [7,2,3,4,11,6,10,1,0,0,5,3]) (.split 11 4 (.leaf [5,6,10] [12,0,7,1,2,3,4,11] [7,2,3,4,11,6,10,1,0,0,5,4]) (.split 11 7 (.leaf [5,6,10] [12,0,7,1,2,3,4,11] [7,2,3,4,11,6,10,1,0,0,5,7]) (.split 11 8 (.leaf [5,6,10] [12,0,7,1,2,3,4,11,8] [7,2,3,4,11,6,10,1,1,0,5,8]) (.split 11 9 (.leaf [5,6,10] [12,0,7,1,2,3,4,11,9] [7,2,3,4,11,6,10,1,0,2,5,9]) (.split 11 10 (.split 2 0 c2 (.split 2 1 (.leaf [5,6,10,4] [12,0,7,1,2] [7,2,1,0,5,6,10,1,0,0,4]) (.split 2 5 c3 (.split 2 6 c29 (.split 2 7 c4 (.split 2 8 c5 (.split 2 9 (.leaf [5,6,10,4] [12,0,7,1,2,9] [7,2,9,0,5,6,10,1,0,2,4]) (.split 2 10 c6 (.split 2 11 (.split 4 0 (.leaf [5,6,10] [12,0,7,1,2,3,4] [7,2,3,4,0,6,10,1,0,0,5]) (.split 4 1 c30 (.split 4 2 (.leaf [5,6,10] [12,0,7,1,2,3,4] [7,2,3,4,2,6,10,1,0,0,5]) (.split 4 3 c31 (.split 4 6 c32 (.split 4 7 c33 (.split 4 8 c34 (.split 4 9 c35 (.split 4 10 c36 (.split 4 12 c37 (.dead 4))))))))))) (.split 2 12 (.leaf [5,6,10,4] [12,0,7,1,2] [7,2,12,0,5,6,10,1,0,0,4]) (.dead 2))))))))))) (.split 11 12 (.leaf [5,6,10] [12,0,7,1,2,3,4,11] [7,2,3,4,11,6,10,1,0,0,5,12]) (.dead 11))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert : Cert :=
  .split 10 0 (.split 6 1 (.split 8 0 c0 (.split 8 3 c1 (.split 8 4 c7 (.split 8 5 c8 (.split 8 6 (.split 11 0 (.leaf [5,6,1,9,3,10] [12,0,7,2,4,11] [7,9,4,10,11,6,1,2,0,3,5]) (.split 11 1 c9 (.split 11 2 c10 (.split 11 3 c11 (.split 11 4 c12 (.split 11 7 c13 (.split 11 8 (.leaf [5,6,1,9,3,10] [12,0,7,2,4,11,8] [7,9,4,10,11,6,1,2,2,3,5,8]) (.split 11 9 c14 (.split 11 10 c15 (.split 11 12 c16 (.dead 11))))))))))) (.split 8 7 c17 (.split 8 9 c18 (.split 8 10 c19 (.split 8 11 (.split 4 0 (.leaf [5,6,1,9,3,10] [12,0,7,2,4] [7,9,4,10,0,6,1,2,0,3,5]) (.split 4 1 c20 (.split 4 2 c21 (.split 4 3 c22 (.split 4 6 c23 (.split 4 7 c24 (.split 4 8 (.leaf [5,6,1,9,3,10] [12,0,7,2,4,8] [7,9,4,10,8,6,1,2,2,3,5]) (.split 4 9 c25 (.split 4 10 c26 (.split 4 12 c27 (.dead 4))))))))))) (.split 8 12 c28 (.dead 8))))))))))) (.split 6 2 (.leaf [5,6,2,4] [12,0,7,1,9,3,10] [7,9,4,10,5,6,2,1,0,3]) (.split 6 3 c38 (.split 6 4 (.leaf [5,6,4] [12,0,7,1,2,3,10] [7,2,3,10,5,6,4,1]) (.split 6 5 (.leaf [5,6] [12,0,7,1,2,3,10] [7,2,3,10,0,6,5,1]) (.split 6 7 (.leaf [5,6,7,2,4] [12,0,8,1,9,3,10] [8,9,4,10,5,6,7,2,1,3]) (.split 6 8 (.leaf [5,6,8,2,4] [12,0,7,1,9,3,10] [7,9,4,10,5,6,8,1,2,3]) (.split 6 9 (.split 8 0 c0 (.split 8 3 c1 (.split 8 4 c7 (.split 8 5 c8 (.split 8 6 (.split 11 0 (.leaf [5,6,9,3,10] [12,0,7,1,2,4,11] [7,2,4,10,11,6,9,1,0,3,5]) (.split 11 1 c9 (.split 11 2 c10 (.split 11 3 c11 (.split 11 4 c12 (.split 11 7 c13 (.split 11 8 (.leaf [5,6,9,3,10] [12,0,7,1,2,4,11,8] [7,2,4,10,11,6,9,1,1,3,5,8]) (.split 11 9 c14 (.split 11 10 c15 (.split 11 12 c16 (.dead 11))))))))))) (.split 8 7 c17 (.split 8 9 c18 (.split 8 10 c19 (.split 8 11 (.split 4 0 (.leaf [5,6,9,3,10] [12,0,7,1,2,4] [7,2,4,10,0,6,9,1,0,3,5]) (.split 4 1 c20 (.split 4 2 c21 (.split 4 3 c22 (.split 4 6 c23 (.split 4 7 c24 (.split 4 8 (.leaf [5,6,9,3,10] [12,0,7,1,2,4,8] [7,2,4,10,8,6,9,1,1,3,5]) (.split 4 9 c25 (.split 4 10 c26 (.split 4 12 c27 (.dead 4))))))))))) (.split 8 12 c39 (.dead 8))))))))))) (.split 6 10 c40 (.split 6 11 (.leaf [5,6,11] [12,0,7,1,2,3,10] [7,2,3,10,0,6,11,1,0,0,0,5]) (.dead 6))))))))))) (.split 10 1 (.leaf [5,0,7,2,4] [12,1,9,3,10] [7,9,4,10,5,0,0,2,0,3,1,0,1]) (.split 10 2 (.split 8 0 c0 (.split 8 3 c1 (.split 8 4 c7 (.split 8 5 c8 (.split 8 6 (.leaf [5,0,7,8,6] [12,1,2,3,10] [7,2,3,10,0,0,0,8,6,0,2,0,1]) (.split 8 7 c17 (.split 8 9 c18 (.split 8 10 c19 (.split 8 11 (.leaf [5,0,7,8,11] [12,1,2,3,10] [7,2,3,10,0,0,0,8,11,0,2,5,1]) (.split 8 12 (.split 6 1 c28 (.split 6 2 (.leaf [5,6,2,3,4] [12,0,7,8] [7,0,3,4,5,6,2,8,12]) (.split 6 3 c38 (.split 6 4 (.leaf [5,6,4] [12,0,7,1,2,3,10] [7,2,3,10,5,6,4,1,0,0,2]) (.split 6 5 (.leaf [5,6] [12,0,7,1,2,3,10] [7,2,3,10,0,6,5,1,0,0,2]) (.split 6 7 (.leaf [5,6,7,1,2,3,4] [12,0,8] [8,2,3,4,5,6,7,1,12]) (.split 6 8 (.split 9 0 (.leaf [5,6,8,2,3,4] [12,0,7,1,9] [7,9,3,4,5,6,8,1,2]) (.split 9 1 (.leaf [5,0,7,2,3,4] [12,1,9] [7,9,3,4,5,0,0,2,0,1,0,0,1]) (.split 9 4 (.leaf [5,0,7,2,3,10] [12,1,9,4,11,6] [7,9,3,10,11,0,12,2,0,4,5,6,1]) (.split 9 5 (.leaf [5,6,8,1,9] [12,0,7,2,3,10] [7,9,3,10,0,6,8,2,1,5,2]) (.split 9 6 (.leaf [5,0,7,2,3,4] [12,1,9,6] [7,9,3,4,5,0,12,2,0,6,0,0,1]) (.split 9 7 (.leaf [5,0,8,2,3,4] [12,1,9,7] [8,9,3,4,5,0,0,1,2,7,0,0,1]) (.split 9 8 (.leaf [5,0,7,2,3,4] [12,1,9,8] [7,9,3,4,5,0,0,2,1,8,0,0,1]) (.split 9 10 (.split 3 0 (.leaf [5,6,8,2,4] [12,0,7,1,9,3] [7,9,4,0,5,6,8,1,2,3]) (.split 3 1 (.leaf [5,0,7,2,4] [12,1,9,3] [7,9,4,1,5,0,0,2,0,3,0,0,1]) (.split 3 2 (.leaf [5,0,7,2,3] [12,1,9,10,4,11,6] [7,9,3,2,11,0,12,2,0,10,4,6,1]) (.split 3 5 (.leaf [5,0,7,2,3] [12,1,9,10,4,11,6] [7,9,3,5,11,0,12,2,0,10,4,6,1]) (.split 3 6 (.leaf [5,0,7,2,4] [12,1,9,3,6] [7,9,4,6,5,0,12,2,0,3,0,0,1]) (.split 3 7 (.leaf [5,0,8,2,4] [12,1,9,3,7] [8,9,4,7,5,0,0,1,2,3,0,0,1]) (.split 3 8 (.leaf [5,0,7,2,4] [12,1,9,3,8] [7,9,4,8,5,0,0,2,1,3,0,0,1]) (.split 3 9 (.leaf [5,0,7,2,4] [12,1,9,3] [7,9,4,9,5,0,0,2,0,3,0,0,1]) (.split 3 11 (.leaf [5,0,7,2,4] [12,1,9,3,11,6] [7,9,4,11,5,0,12,2,0,3,0,6,1]) (.split 3 12 (.leaf [5,0,7,2,4] [12,1,9,3] [7,9,4,12,5,0,0,2,0,3,0,0,1]) (.dead 3))))))))))) (.split 9 11 (.leaf [5,0,7,2,3,4] [12,1,9,11,6] [7,9,3,4,5,0,12,2,0,11,0,6,1]) (.split 9 12 (.leaf [5,0,7,2,3,4] [12,1,9] [7,9,3,4,5,0,0,2,0,12,0,0,1]) (.dead 9))))))))))) (.split 6 9 c39 (.split 6 10 c40 (.split 6 11 (.leaf [5,6,11] [12,0,7,1,2,3,10] [7,2,3,10,0,6,11,1,0,0,2,5]) (.dead 6))))))))))) (.dead 8))))))))))) (.split 10 3 (.leaf [5,0,7,2,4] [12,1,9,3,10] [7,9,4,10,5,0,0,2,0,3,3,0,1]) (.split 10 6 (.leaf [5,0,7,2,4] [12,1,9,3,10,6] [7,9,4,10,5,0,12,2,0,3,6,0,1]) (.split 10 7 (.leaf [5,0,8,2,4] [12,1,9,3,10,7] [8,9,4,10,5,0,0,1,2,3,7,0,1]) (.split 10 8 (.leaf [5,0,7,2,4] [12,1,9,3,10,8] [7,9,4,10,5,0,0,2,1,3,8,0,1]) (.split 10 9 (.leaf [5,0,7,2,4] [12,1,9,3,10] [7,9,4,10,5,0,0,2,0,3,9,0,1]) (.split 10 11 (.leaf [5,0,7,2,4] [12,1,9,3,10,11,6] [7,9,4,10,5,0,12,2,0,3,11,6,1]) (.split 10 12 (.leaf [5,0,7,2,4] [12,1,9,3,10] [7,9,4,10,5,0,0,2,0,3,12,0,1]) (.dead 10))))))))))

theorem chkSplit (n : ℕ) (N : List (List ℕ)) (a b v w : ℕ) (y no : Cert) (K X : List (ℕ × ℕ)) :
    chk n N a b (.split v w y no) K X = (chk n N a b y ((v, w) :: K) X && chk n N a b no K ((v, w) :: X)) := rfl

theorem andI {x y : Bool} (hx : x = true) (hy : y = true) : (x && y) = true := by
  subst hx
  subst hy
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0 : chk 13 NN 5 12 cert [] [] = true := by decide +kernel

theorem ok : chk 13 NN 5 12 cert [] [] = true := p0

end PEqualNP.Outside.L_lib_29837

theorem PEqualNP.Outside.L_lib_29837 : let N : List (List ℕ) := [[7, 8], [2, 9], [3, 4], [4, 10], [5, 11], [0, 6], [0, 12], [1, 2, 8], [1, 2], [2, 3], [4, 5], [5, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  exact PEqualNP.Outside.L_lib_29837.sound 13 PEqualNP.Outside.L_lib_29837.NN 5 12 PEqualNP.Outside.L_lib_29837.cert PEqualNP.Outside.L_lib_29837.ok
