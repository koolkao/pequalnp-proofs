import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28864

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

def NN : List (List ℕ) := [[1, 2], [2, 4], [4, 5], [0, 9], [5, 6], [6, 7], [7, 8], [8, 10], [10, 11], [0, 1], [9, 11], [0, 9]]

def c0 : Cert :=
  .leaf [3,0,2,5,7,10] [9,1,4,6,8,11] [2,4,5,0,6,7,8,10,11,1,0,9]

def c1 : Cert :=
  .leaf [3,0,2,5,7,10] [9,1,4,6,8,11] [2,4,5,0,6,7,8,10,11,1,2,9]

def c2 : Cert :=
  .leaf [3,0,2,5,7,10] [9,1,4,6,8,11] [2,4,5,0,6,7,8,10,11,1,3,9]

def c3 : Cert :=
  .leaf [3,0,2,5,7,10] [9,1,4,6,8,11] [2,4,5,0,6,7,8,10,11,1,5,9]

def c4 : Cert :=
  .leaf [3,0,2,5,7,10] [9,1,4,6,8,11] [2,4,5,0,6,7,8,10,11,1,7,9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c5 : Cert :=
  .split 3 4 (.split 10 0 c0 (.split 10 1 (.leaf [3,4,5,6,7,8,10,1,2] [9,0] [9,2,4,4,5,6,7,8,10,0,1]) (.split 10 2 c1 (.split 10 3 c2 (.split 10 4 (.leaf [3,4,5,6,7,8,10] [9,0] [9,0,0,4,5,6,7,8,10,0,4]) (.split 10 5 c3 (.split 10 6 (.leaf [3,4,5,6,7,8,10] [9,0] [9,0,0,4,5,6,7,8,10,0,6]) (.split 10 7 c4 (.split 10 8 (.leaf [3,4,5,6,7,8,10] [9,0] [9,0,0,4,5,6,7,8,10,0,8]) (.dead 10)))))))))) (.split 3 5 (.split 10 0 c0 (.split 10 1 (.leaf [3,5,6,7,8,10,1,2,4] [9,0] [9,2,4,5,5,6,7,8,10,0,1]) (.split 10 2 c1 (.split 10 3 c2 (.split 10 4 (.leaf [3,5,6,7,8,10,4] [9,0] [9,0,0,5,5,6,7,8,10,0,4]) (.split 10 5 c3 (.split 10 6 (.leaf [3,5,6,7,8,10] [9,0] [9,0,0,5,0,6,7,8,10,0,6]) (.split 10 7 c4 (.split 10 8 (.leaf [3,5,6,7,8,10] [9,0] [9,0,0,5,0,6,7,8,10,0,8]) (.dead 10)))))))))) (.split 3 6 (.split 10 0 c0 (.split 10 1 (.leaf [3,6,7,8,10,1,2,4,5] [9,0] [9,2,4,6,5,6,7,8,10,0,1]) (.split 10 2 c1 (.split 10 3 c2 (.split 10 4 (.leaf [3,6,7,8,10,4,5] [9,0] [9,0,0,6,5,6,7,8,10,0,4]) (.split 10 5 c3 (.split 10 6 (.leaf [3,6,7,8,10] [9,0] [9,0,0,6,0,0,7,8,10,0,6]) (.split 10 7 c4 (.split 10 8 (.leaf [3,6,7,8,10] [9,0] [9,0,0,6,0,0,7,8,10,0,8]) (.dead 10)))))))))) (.split 3 7 (.split 10 0 c0 (.split 10 1 (.leaf [3,7,8,10,1,2,4,5,6] [9,0] [9,2,4,7,5,6,7,8,10,0,1]) (.split 10 2 c1 (.split 10 3 c2 (.split 10 4 (.leaf [3,7,8,10,4,5,6] [9,0] [9,0,0,7,5,6,7,8,10,0,4]) (.split 10 5 c3 (.split 10 6 (.leaf [3,7,8,10,6] [9,0] [9,0,0,7,0,0,7,8,10,0,6]) (.split 10 7 c4 (.split 10 8 (.leaf [3,7,8,10] [9,0] [9,0,0,7,0,0,0,8,10,0,8]) (.dead 10)))))))))) (.split 3 8 (.split 10 0 c0 (.split 10 1 (.leaf [3,8,10,1,2,4,5,6,7] [9,0] [9,2,4,8,5,6,7,8,10,0,1]) (.split 10 2 c1 (.split 10 3 c2 (.split 10 4 (.leaf [3,8,10,4,5,6,7] [9,0] [9,0,0,8,5,6,7,8,10,0,4]) (.split 10 5 c3 (.split 10 6 (.leaf [3,8,10,6,7] [9,0] [9,0,0,8,0,0,7,8,10,0,6]) (.split 10 7 c4 (.split 10 8 (.leaf [3,8,10] [9,0] [9,0,0,8,0,0,0,0,10,0,8]) (.dead 10)))))))))) (.split 3 10 (.split 10 0 c0 (.split 10 1 (.leaf [3,10,1,2,4,5,6,7,8] [9,0] [9,2,4,10,5,6,7,8,10,0,1]) (.split 10 2 c1 (.split 10 3 c2 (.split 10 4 (.leaf [3,10,4,5,6,7,8] [9,0] [9,0,0,10,5,6,7,8,10,0,4]) (.split 10 5 c3 (.split 10 6 (.leaf [3,10,6,7,8] [9,0] [9,0,0,10,0,0,7,8,10,0,6]) (.split 10 7 c4 (.split 10 8 (.leaf [3,10,8] [9,0] [9,0,0,10,0,0,0,0,10,0,8]) (.dead 10)))))))))) (.split 3 11 (.split 11 1 (.leaf [3,11,1,4,6,8] [9,0,2,5,7,10] [2,4,5,11,6,7,8,10,11,0,9,1]) (.split 11 2 (.leaf [3,11,2,4,5,6,7,8,10] [9,0] [9,0,4,11,5,6,7,8,10,0,11,2]) (.split 11 3 (.leaf [3,11] [9,0,1,2,4,5,6,7,8,10] [1,2,4,11,5,6,7,8,10,0,9,3]) (.split 11 4 (.leaf [3,11,4,6,8] [9,0,1,2,5,7,10] [1,2,5,11,6,7,8,10,11,0,9,4]) (.split 11 5 (.leaf [3,11,5,6,7,8,10] [9,0] [9,0,0,11,0,6,7,8,10,0,11,5]) (.split 11 6 (.leaf [3,11,6,8] [9,0,1,2,4,5,7,10] [1,2,4,11,5,7,8,10,11,0,9,6]) (.split 11 7 (.leaf [3,11,7,8,10] [9,0] [9,0,0,11,0,0,0,8,10,0,11,7]) (.split 11 8 (.leaf [3,11,8] [9,0,1,2,4,5,6,7,10] [1,2,4,11,5,6,7,10,11,0,9,8]) (.split 11 10 (.leaf [3,11,10] [9,0] [9,0,0,11,0,0,0,0,0,0,11,10]) (.dead 11)))))))))) (.dead 3)))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c6 : Cert :=
  .split 0 5 (.split 2 0 (.leaf [3,0,2] [9,1,4,5,6,7,8,10] [2,4,0,0,5,6,7,8,10,1,9]) (.split 2 1 (.leaf [3,0,5,6,7,8,10,11] [9,1,2] [5,2,1,0,0,6,7,8,10,1,11]) (.split 2 3 (.leaf [3,0,2] [9,1,4,5,6,7,8,10] [2,4,3,0,5,6,7,8,10,1,9]) (.split 2 6 (.leaf [3,0,2,6,8,11] [9,1,4,5,7,10] [2,4,6,0,5,7,8,10,11,1,9]) (.split 2 7 (.leaf [3,0,5,6,8,11] [9,1,2,7,10] [5,2,7,0,0,6,8,10,11,1,9]) (.split 2 8 (.leaf [3,0,2,8,11] [9,1,4,5,6,7,10] [2,4,8,0,5,6,7,10,11,1,9]) (.split 2 9 (.leaf [3,0,5,6,7,8,10,11] [9,1,2] [5,2,9,0,0,6,7,8,10,1,11]) (.split 2 10 (.leaf [3,0,5,6,7,8,11] [9,1,2,10] [5,2,10,0,0,6,7,8,11,1,9]) (.split 2 11 (.leaf [3,0,2,11] [9,1,4,5,6,7,8,10] [2,4,11,0,5,6,7,8,10,1,9]) (.dead 2)))))))))) (.split 0 6 (.leaf [3,0,6,8,11] [9,1,2,4,5,7,10] [6,2,4,0,5,7,8,10,11,1,9]) (.split 0 7 (.split 5 0 (.leaf [3,0,2,5] [9,1,4,6,7,8,10] [2,4,5,0,6,0,7,8,10,1,9]) (.split 5 1 (.leaf [3,0,7,8,10,11] [9,1,2,4,5] [7,2,4,0,5,1,0,8,10,1,11]) (.split 5 2 (.leaf [3,0,2,5] [9,1,4,6,7,8,10] [2,4,5,0,6,2,7,8,10,1,9]) (.split 5 3 (.leaf [3,0,2,5] [9,1,4,6,7,8,10] [2,4,5,0,6,3,7,8,10,1,9]) (.split 5 4 (.leaf [3,0,7,8,10,11] [9,1,2,4,5] [7,2,4,0,5,4,0,8,10,1,11]) (.split 5 8 (.leaf [3,0,2,5,8,11] [9,1,4,6,7,10] [2,4,5,0,6,8,7,10,11,1,9]) (.split 5 9 (.leaf [3,0,7,8,10,11] [9,1,2,4,5] [7,2,4,0,5,9,0,8,10,1,11]) (.split 5 10 (.leaf [3,0,7,8,11] [9,1,2,4,5,10] [7,2,4,0,5,10,0,8,11,1,9]) (.split 5 11 (.leaf [3,0,2,5,11] [9,1,4,6,7,8,10] [2,4,5,0,6,11,7,8,10,1,9]) (.dead 5)))))))))) (.split 0 8 (.leaf [3,0,8,11] [9,1,2,4,5,6,7,10] [8,2,4,0,5,6,7,10,11,1,9]) (.split 0 9 (.split 3 1 (.split 10 0 c0 (.split 10 1 (.leaf [3,1,2,4,5,6,7,8,10] [9,0] [9,2,4,1,5,6,7,8,10,0,1]) (.split 10 2 c1 (.split 10 3 c2 (.split 10 4 (.leaf [3,1,2,4,5,6,7,8,10] [9,0] [9,2,4,1,5,6,7,8,10,0,4]) (.split 10 5 c3 (.split 10 6 (.leaf [3,1,2,4,5,6,7,8,10] [9,0] [9,2,4,1,5,6,7,8,10,0,6]) (.split 10 7 c4 (.split 10 8 (.leaf [3,1,2,4,5,6,7,8,10] [9,0] [9,2,4,1,5,6,7,8,10,0,8]) (.dead 10)))))))))) (.split 3 2 (.split 10 0 c0 (.split 10 1 (.leaf [3,2,4,5,6,7,8,10,1] [9,0] [9,2,4,2,5,6,7,8,10,0,1]) (.split 10 2 c1 (.split 10 3 c2 (.split 10 4 (.leaf [3,2,4,5,6,7,8,10] [9,0] [9,0,4,2,5,6,7,8,10,0,4]) (.split 10 5 c3 (.split 10 6 (.leaf [3,2,4,5,6,7,8,10] [9,0] [9,0,4,2,5,6,7,8,10,0,6]) (.split 10 7 c4 (.split 10 8 (.leaf [3,2,4,5,6,7,8,10] [9,0] [9,0,4,2,5,6,7,8,10,0,8]) (.dead 10)))))))))) c5)) (.split 0 10 (.split 7 0 (.leaf [3,0,2,5,7] [9,1,4,6,8,10] [2,4,5,0,6,7,8,0,10,1,9]) (.split 7 1 (.leaf [3,0,10,11] [9,1,2,4,5,6,7] [10,2,4,0,5,6,7,1,0,1,11]) (.split 7 2 (.leaf [3,0,2,5,7] [9,1,4,6,8,10] [2,4,5,0,6,7,8,2,10,1,9]) (.split 7 3 (.leaf [3,0,2,5,7] [9,1,4,6,8,10] [2,4,5,0,6,7,8,3,10,1,9]) (.split 7 4 (.leaf [3,0,10,11] [9,1,2,4,5,6,7] [10,2,4,0,5,6,7,4,0,1,11]) (.split 7 5 (.leaf [3,0,2,5,7] [9,1,4,6,8,10] [2,4,5,0,6,7,8,5,10,1,9]) (.split 7 6 (.leaf [3,0,10,11] [9,1,2,4,5,6,7] [10,2,4,0,5,6,7,6,0,1,11]) (.split 7 9 (.leaf [3,0,10,11] [9,1,2,4,5,6,7] [10,2,4,0,5,6,7,9,0,1,11]) (.split 7 11 (.leaf [3,0,2,5,7,11] [9,1,4,6,8,10] [2,4,5,0,6,7,8,11,10,1,9]) (.dead 7)))))))))) (.split 0 11 (.leaf [3,0,11] [9,1,2,4,5,6,7,8,10] [11,2,4,0,5,6,7,8,10,1,9]) (.dead 0)))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert : Cert :=
  .split 0 3 (.leaf [3,0] [9,1,2,4,5,6,7,8,10] [3,2,4,0,5,6,7,8,10,1,9]) (.split 0 4 (.leaf [3,0,4,6,8,11] [9,1,2,5,7,10] [4,2,5,0,6,7,8,10,11,1,9]) c6)

theorem chkSplit (n : ℕ) (N : List (List ℕ)) (a b v w : ℕ) (y no : Cert) (K X : List (ℕ × ℕ)) :
    chk n N a b (.split v w y no) K X = (chk n N a b y ((v, w) :: K) X && chk n N a b no K ((v, w) :: X)) := rfl

theorem andI {x y : Bool} (hx : x = true) (hy : y = true) : (x && y) = true := by
  subst hx
  subst hy
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0 : chk 12 NN 3 9 cert [] [] = true := by decide +kernel

theorem ok : chk 12 NN 3 9 cert [] [] = true := p0

end PEqualNP.Outside.L_lib_28864

theorem PEqualNP.Outside.L_lib_28864 : let N : List (List ℕ) := [[1, 2], [2, 4], [4, 5], [0, 9], [5, 6], [6, 7], [7, 8], [8, 10], [10, 11], [0, 1], [9, 11], [0, 9]]
∀ M : List (List ℕ), M.length = 12 →
  (∀ v : ℕ, v < 12 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 12 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 9 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  exact PEqualNP.Outside.L_lib_28864.sound 12 PEqualNP.Outside.L_lib_28864.NN 3 9 PEqualNP.Outside.L_lib_28864.cert PEqualNP.Outside.L_lib_28864.ok
