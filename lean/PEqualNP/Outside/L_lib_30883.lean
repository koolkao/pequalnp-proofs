import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30883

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

def NN : List (List ℕ) := [[2, 7], [4, 5], [3, 9], [1, 14], [5, 11], [6, 13], [0, 2], [2, 8], [2, 3], [3, 10], [1, 3], [5, 12], [5, 6], [0, 6], [1, 4]]

def Q (c : Cert) (K X : List (ℕ × ℕ)) : Bool := chk 15 NN 1 14 c K X

theorem S (v w : ℕ) (y no : Cert) (K X : List (ℕ × ℕ)) :
    Q (.split v w y no) K X = (Q y ((v, w) :: K) X && Q no K ((v, w) :: X)) := rfl

theorem andI {x y : Bool} (hx : x = true) (hy : y = true) : (x && y) = true := by
  subst hx
  subst hy
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c0 : Cert :=
  .split 12 2 (.split 6 1 (.leaf [1,5,6] [14,4,11,12,2,3] [0,5,3,14,11,6,1,0,0,0,0,12,2,0,4]) (.split 6 3 (.leaf [1,5,13,0,2,9,10] [14,4,11,12,6,3] [2,5,9,14,11,13,3,0,0,10,1,12,6,0,4]) (.split 6 4 (.leaf [1,5,13,0,2,3] [14,4,11,12,6] [2,5,3,1,11,13,4,0,0,0,0,12,6,0,4]) (.split 6 5 (.leaf [1,5,6] [14,4,11,12,2,3] [0,5,3,14,11,6,5,0,0,0,0,12,2,0,4]) (.split 6 7 (.leaf [1,5,13,0,2,9,10] [14,4,11,12,6,7,8,3] [2,5,9,14,11,13,7,8,3,10,1,12,6,0,4]) (.split 6 8 (.leaf [1,5,13,0,2,9,10] [14,4,11,12,6,8,3] [2,5,9,14,11,13,8,0,3,10,1,12,6,0,4]) (.split 6 9 (.leaf [1,5,6,9,10] [14,4,11,12,2,3] [0,5,3,14,11,6,9,0,0,10,1,12,2,0,4]) (.split 6 10 (.leaf [1,5,6,10] [14,4,11,12,2,3] [0,5,3,14,11,6,10,0,0,0,1,12,2,0,4]) (.split 6 11 (.leaf [1,5,13,0,2,3] [14,4,11,12,6] [2,5,3,1,11,13,11,0,0,0,0,12,6,0,4]) (.split 6 12 (.leaf [1,5,13,0,2,3] [14,4,11,12,6] [2,5,3,1,11,13,12,0,0,0,0,12,6,0,4]) (.split 6 13 (.leaf [1,5,6,13] [14,4,11,12,2,3] [0,5,3,14,11,6,13,0,0,0,0,12,2,6,4]) (.split 6 14 (.leaf [1,5,13,0,2,3] [14,4,11,12,6] [2,5,3,1,11,13,14,0,0,0,0,12,6,0,4]) (.dead 6))))))))))))) (.split 12 3 (.leaf [1,5,6,0,2,9,10] [14,4,11,12,3] [2,5,9,14,11,6,0,0,0,10,1,12,3,0,4]) (.split 12 4 (.leaf [1,5,6,0,2,3] [14,4,11,12] [2,5,3,1,11,6,0,0,0,0,0,12,4,0,4]) (.split 12 7 (.leaf [1,5,6,0,2,9,10] [14,4,11,12,7,8,3] [2,5,9,14,11,6,0,8,3,10,1,12,7,0,4]) (.split 12 8 (.leaf [1,5,6,0,2,9,10] [14,4,11,12,8,3] [2,5,9,14,11,6,0,0,3,10,1,12,8,0,4]) (.split 12 9 (.split 2 0 (.leaf [1,5,6,0,2] [14,4,11,12,9,3] [2,5,0,14,11,6,0,0,0,3,0,12,9,0,4]) (.split 2 1 (.leaf [1,5,6,0,2] [14,4,11,12,9,3] [2,5,1,14,11,6,0,0,0,3,0,12,9,0,4]) (.split 2 4 (.leaf [1,5,13,0,7,8,3] [14,4,11,12,6,2] [7,5,4,1,11,13,2,8,3,0,0,12,6,0,4]) (.split 2 5 (.leaf [1,5,6,0,2] [14,4,11,12,9,3] [2,5,5,14,11,6,0,0,0,3,0,12,9,0,4]) (.split 2 6 (.leaf [1,5,13,0,7,8,3] [14,4,11,12,6,2] [7,5,6,1,11,13,2,8,3,0,0,12,6,0,4]) (.split 2 7 (.leaf [1,5,6,0,2,7] [14,4,11,12,9,3] [2,5,7,14,11,6,0,2,0,3,0,12,9,0,4]) (.split 2 8 (.leaf [1,5,6,0,2,8] [14,4,11,12,9,3] [2,5,8,14,11,6,0,0,2,3,0,12,9,0,4]) (.split 2 10 (.leaf [1,5,6,0,2,10] [14,4,11,12,9,3] [2,5,10,14,11,6,0,0,0,3,1,12,9,0,4]) (.split 2 11 (.leaf [1,5,13,0,7,8,3] [14,4,11,12,6,2] [7,5,11,1,11,13,2,8,3,0,0,12,6,0,4]) (.split 2 12 (.leaf [1,5,13,0,7,8,3] [14,4,11,12,6,2] [7,5,12,1,11,13,2,8,3,0,0,12,6,0,4]) (.split 2 13 (.leaf [1,5,6,0,2,13] [14,4,11,12,9,3] [2,5,13,14,11,6,0,0,0,3,0,12,9,0,4]) (.split 2 14 (.leaf [1,5,13,0,7,8,3] [14,4,11,12,6,2] [7,5,14,1,11,13,2,8,3,0,0,12,6,0,4]) (.dead 2))))))))))))) (.split 12 10 (.split 9 0 (.leaf [1,5,6,0,2,9] [14,4,11,12,10,3] [2,5,9,14,11,6,0,0,0,0,3,12,10,0,4]) (.split 9 1 (.leaf [1,5,6,0,2,9] [14,4,11,12,10,3] [2,5,9,14,11,6,0,0,0,1,3,12,10,0,4]) (.split 9 2 (.leaf [1,5,13,0,7,8,3] [14,4,11,12,6,2,9] [7,5,9,1,11,13,2,8,3,2,0,12,6,0,4]) (.split 9 4 (.leaf [1,5,13,0,7,8,3] [14,4,11,12,6,2,9] [7,5,9,1,11,13,2,8,3,4,0,12,6,0,4]) (.split 9 5 (.leaf [1,5,6,0,2,9] [14,4,11,12,10,3] [2,5,9,14,11,6,0,0,0,5,3,12,10,0,4]) (.split 9 6 (.leaf [1,5,13,0,7,8,3] [14,4,11,12,6,2,9] [7,5,9,1,11,13,2,8,3,6,0,12,6,0,4]) (.split 9 7 (.leaf [1,5,6,0,2,9,7] [14,4,11,12,10,3] [2,5,9,14,11,6,0,2,0,7,3,12,10,0,4]) (.split 9 8 (.leaf [1,5,6,0,2,9,8] [14,4,11,12,10,3] [2,5,9,14,11,6,0,0,2,8,3,12,10,0,4]) (.split 9 11 (.leaf [1,5,13,0,7,8,3] [14,4,11,12,6,2,9] [7,5,9,1,11,13,2,8,3,11,0,12,6,0,4]) (.split 9 12 (.leaf [1,5,13,0,7,8,3] [14,4,11,12,6,2,9] [7,5,9,1,11,13,2,8,3,12,0,12,6,0,4]) (.split 9 13 (.leaf [1,5,6,0,2,9,13] [14,4,11,12,10,3] [2,5,9,14,11,6,0,0,0,13,3,12,10,0,4]) (.split 9 14 (.leaf [1,5,13,0,7,8,3] [14,4,11,12,6,2,9] [7,5,9,1,11,13,2,8,3,14,0,12,6,0,4]) (.dead 9))))))))))))) (.split 12 11 (.leaf [1,5,6,0,2,3] [14,4,11,12] [2,5,3,1,11,6,0,0,0,0,0,12,11,0,4]) (.split 12 13 (.leaf [1,5,6,2,9,10] [14,4,11,12,13,0,7,8,3] [7,5,9,14,11,6,2,8,3,10,1,12,13,0,4]) (.split 12 14 (.leaf [1,5,6,0,2,3] [14,4,11,12] [2,5,3,1,11,6,0,0,0,0,0,12,14,0,4]) (.dead 12))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c1 : Cert :=
  .split 12 1 (.split 14 0 (.leaf [1,4,5,6,2,9,10] [14,0,7,8,3] [7,4,9,14,5,6,2,8,3,10,1]) (.split 14 2 (.leaf [1,4,11,12] [14,2,3] [0,4,3,14,11,0,0,0,0,0,0,12,1,0,2]) (.split 14 3 (.leaf [1,4,5,6,0,2,9,10] [14,3] [2,4,9,14,5,6,0,0,0,10,1,0,0,0,3]) (.split 14 5 (.leaf [1,4,11,12,6,2,9,10] [14,5,13,0,7,8,3] [7,4,9,14,11,13,2,8,3,10,1,12,6,0,5]) (.split 14 6 (.leaf [1,4,11,12] [14,6,0,2,3] [2,4,3,14,11,0,0,0,0,0,0,12,1,0,6]) (.split 14 7 (.leaf [1,4,5,6,0,2,9,10] [14,7,8,3] [2,4,9,14,5,6,0,8,3,10,1,0,0,0,7]) (.split 14 8 (.leaf [1,4,5,6,0,2,9,10] [14,8,3] [2,4,9,14,5,6,0,0,3,10,1,0,0,0,8]) (.split 14 9 (.leaf [1,4,11,12] [14,9,3] [0,4,0,14,11,0,0,0,0,3,0,12,1,0,9]) (.split 14 10 (.leaf [1,4,11,12] [14,10,3] [0,4,0,14,11,0,0,0,0,0,3,12,1,0,10]) (.split 14 11 (.split 4 0 (.leaf [1,5,6,2,9,10] [14,4,0,7,8,3] [7,5,9,14,0,6,2,8,3,10,1,0,0,0,4]) (.split 4 1 (.leaf [1,4] [14,11,5,6,0,2,3] [2,4,3,14,1,6,0,0,0,0,0,5,0,0,11]) (.split 4 2 (.leaf [1,4,2,9,10] [14,11,5,6,0,7,8,3] [7,4,9,14,2,6,0,8,3,10,1,5,0,0,11]) (.split 4 3 (.leaf [1,5,6,0,2,9,10] [14,4,3] [2,5,9,14,3,6,0,0,0,10,1,0,0,0,4]) (.split 4 6 (.leaf [1,4,6,2,9,10] [14,11,5,13,0,7,8,3] [7,4,9,14,6,13,2,8,3,10,1,5,0,0,11]) (.split 4 7 (.leaf [1,5,6,0,2,9,10] [14,4,7,8,3] [2,5,9,14,7,6,0,8,3,10,1,0,0,0,4]) (.split 4 8 (.leaf [1,5,6,0,2,9,10] [14,4,8,3] [2,5,9,14,8,6,0,0,3,10,1,0,0,0,4]) (.split 4 9 (.leaf [1,4,9,10] [14,11,5,6,0,2,3] [2,4,3,14,9,6,0,0,0,10,1,5,0,0,11]) (.split 4 10 (.leaf [1,4,10] [14,11,5,6,0,2,3] [2,4,3,14,10,6,0,0,0,0,1,5,0,0,11]) (.split 4 12 (.leaf [1,4,12,6,2,9,10] [14,11,5,13,0,7,8,3] [7,4,9,14,12,13,2,8,3,10,1,5,6,0,11]) (.split 4 13 (.leaf [1,5,6,2,9,10] [14,4,13,0,7,8,3] [7,5,9,14,13,6,2,8,3,10,1,0,0,0,4]) (.split 4 14 (.leaf [1,5,6,0,2,3] [14,4] [2,5,3,1,14,6,0,0,0,0,0,0,0,0,4]) (.dead 4))))))))))))) (.split 14 12 (.split 11 0 (.leaf [1,5,6,2,9,10] [14,4,11,0,7,8,3] [7,5,9,14,11,6,2,8,3,10,1,0,0,0,4]) (.split 11 1 (.leaf [1,4,11] [14,12,5,6,0,2,3] [2,4,3,14,11,6,0,0,0,0,0,1,5,0,12]) (.split 11 2 (.leaf [1,4,11,2,9,10] [14,12,5,6,0,7,8,3] [7,4,9,14,11,6,0,8,3,10,1,2,5,0,12]) (.split 11 3 (.leaf [1,5,6,0,2,9,10] [14,4,11,3] [2,5,9,14,11,6,0,0,0,10,1,3,0,0,4]) (.split 11 4 (.leaf [1,5,6,0,2,3] [14,4,11] [2,5,3,1,11,6,0,0,0,0,0,4,0,0,4]) (.split 11 6 (.leaf [1,4,11,6,2,9,10] [14,12,5,13,0,7,8,3] [7,4,9,14,11,13,2,8,3,10,1,6,5,0,12]) (.split 11 7 (.leaf [1,5,6,0,2,9,10] [14,4,11,7,8,3] [2,5,9,14,11,6,0,8,3,10,1,7,0,0,4]) (.split 11 8 (.leaf [1,5,6,0,2,9,10] [14,4,11,8,3] [2,5,9,14,11,6,0,0,3,10,1,8,0,0,4]) (.split 11 9 (.leaf [1,4,11,9,10] [14,12,5,6,0,2,3] [2,4,3,14,11,6,0,0,0,10,1,9,5,0,12]) (.split 11 10 (.leaf [1,4,11,10] [14,12,5,6,0,2,3] [2,4,3,14,11,6,0,0,0,0,1,10,5,0,12]) (.split 11 13 (.leaf [1,5,6,2,9,10] [14,4,11,13,0,7,8,3] [7,5,9,14,11,6,2,8,3,10,1,13,0,0,4]) (.split 11 14 (.leaf [1,5,6,0,2,3] [14,4,11] [2,5,3,1,11,6,0,0,0,0,0,14,0,0,4]) (.dead 11))))))))))))) (.split 14 13 (.leaf [1,4,5,6,2,9,10] [14,13,0,7,8,3] [7,4,9,14,5,6,2,8,3,10,1,0,0,0,13]) (.dead 14))))))))))))) c0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert : Cert :=
  .split 12 0 (.leaf [1,5,6,2,9,10] [14,4,11,12,0,7,8,3] [7,5,9,14,11,6,2,8,3,10,1,12,0,0,4]) c1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0 : Q cert [] [] = true := by decide +kernel

theorem ok : chk 15 NN 1 14 cert [] [] = true := p0

end PEqualNP.Outside.L_lib_30883

theorem PEqualNP.Outside.L_lib_30883 : let N : List (List ℕ) := [[2, 7], [4, 5], [3, 9], [1, 14], [5, 11], [6, 13], [0, 2], [2, 8], [2, 3], [3, 10], [1, 3], [5, 12], [5, 6], [0, 6], [1, 4]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 14 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  exact PEqualNP.Outside.L_lib_30883.sound 15 PEqualNP.Outside.L_lib_30883.NN 1 14 PEqualNP.Outside.L_lib_30883.cert PEqualNP.Outside.L_lib_30883.ok
