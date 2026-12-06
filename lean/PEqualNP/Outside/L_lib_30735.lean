import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30735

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

def NN : List (List ℕ) := [[3, 4], [10, 11], [12, 13], [1, 4, 5], [2, 5, 6], [1, 6, 7], [2, 7, 8], [1, 8, 9], [1, 2, 9], [1, 2], [0, 2, 11], [0, 2], [0, 13, 14], [1, 14, 15], [0, 15, 16], [1, 16, 17], [0, 17, 18], [1, 18, 19], [0, 19, 20], [1, 20, 21], [0, 21, 22], [1, 22, 23], [0, 23, 24], [1, 24, 25], [0, 25, 26], [1, 26, 27], [0, 27, 28], [1, 28, 29], [0, 29, 30], [1, 30, 31], [0, 31, 32], [1, 32, 33], [0, 33, 34], [0, 1, 34], [0, 1]]

def Q (c : Cert) (K X : List (ℕ × ℕ)) : Bool := chk 35 NN 0 5 c K X

theorem S (v w : ℕ) (y no : Cert) (K X : List (ℕ × ℕ)) :
    Q (.split v w y no) K X = (Q y ((v, w) :: K) X && Q no K ((v, w) :: X)) := rfl

theorem andI {x y : Bool} (hx : x = true) (hy : y = true) : (x && y) = true := by
  subst hx
  subst hy
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c0 : Cert :=
  .split 9 3 (.leaf [0,3,4,6,7,8,9] [5,1,10,2,12,13] [3,10,12,4,6,1,7,8,9,3,2,0,13,1]) (.split 9 4 (.leaf [0,3,1,10] [5,6,7,8,9,4] [3,10,0,1,5,6,7,8,9,4]) (.split 9 5 (.leaf [0,3,1,10] [5,6,7,8,9] [3,10,0,1,0,6,7,8,9,5]) (.split 9 6 (.leaf [0,3,1,10] [5,6,7,8,9] [3,10,0,1,0,6,7,8,9,6]) (.split 9 7 (.leaf [0,3,1,10] [5,6,7,8,9] [3,10,0,1,0,6,7,8,9,7]) (.split 9 8 (.leaf [0,3,1,10] [5,6,7,8,9] [3,10,0,1,0,6,7,8,9,8]) (.split 9 10 (.leaf [0,3,4,6,7,8,9,10] [5,1,11,2,12,13] [3,11,12,4,6,1,7,8,9,10,0,2,13,1]) (.split 9 11 (.leaf [0,3,4,6,7,8,9,11] [5,1,10,2,12,13] [3,10,12,4,6,1,7,8,9,11,2,0,13,1]) (.split 9 12 (.leaf [0,3,4,6,7,8,9,12] [5,1,10,2,13] [3,10,13,4,6,1,7,8,9,12,2,0,0,1]) (.split 9 13 (.leaf [0,3,4,6,7,8,9,13,15,17,19,21,23,25,27,29,31,33] [5,1,10,2,12,14,16,18,20,22,24,26,28,30,32,34] [3,10,12,4,6,1,7,8,9,13,2,0,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,0,1]) (.split 9 14 (.leaf [0,3,4,6,7,8,9,14] [5,1,10,2,12,13] [3,10,12,4,6,1,7,8,9,14,2,0,13,1]) (.split 9 15 (.leaf [0,3,4,6,7,8,9,15,16] [5,1,10,2,12,13] [3,10,12,4,6,1,7,8,9,15,2,0,13,1,0,16]) (.split 9 16 (.leaf [0,3,4,6,7,8,9,16] [5,1,10,2,12,13] [3,10,12,4,6,1,7,8,9,16,2,0,13,1]) (.split 9 17 (.leaf [0,3,4,6,7,8,9,17,18] [5,1,10,2,12,13] [3,10,12,4,6,1,7,8,9,17,2,0,13,1,0,0,0,18]) (.split 9 18 (.leaf [0,3,4,6,7,8,9,18] [5,1,10,2,12,13] [3,10,12,4,6,1,7,8,9,18,2,0,13,1]) (.split 9 19 (.leaf [0,3,4,6,7,8,9,19,20] [5,1,10,2,12,13] [3,10,12,4,6,1,7,8,9,19,2,0,13,1,0,0,0,0,0,20]) (.split 9 20 (.leaf [0,3,4,6,7,8,9,20] [5,1,10,2,12,13] [3,10,12,4,6,1,7,8,9,20,2,0,13,1]) (.split 9 21 (.leaf [0,3,4,6,7,8,9,21,22] [5,1,10,2,12,13] [3,10,12,4,6,1,7,8,9,21,2,0,13,1,0,0,0,0,0,0,0,22]) (.split 9 22 (.leaf [0,3,4,6,7,8,9,22] [5,1,10,2,12,13] [3,10,12,4,6,1,7,8,9,22,2,0,13,1]) (.split 9 23 (.leaf [0,3,4,6,7,8,9,23,24] [5,1,10,2,12,13] [3,10,12,4,6,1,7,8,9,23,2,0,13,1,0,0,0,0,0,0,0,0,0,24]) (.split 9 24 (.leaf [0,3,4,6,7,8,9,24] [5,1,10,2,12,13] [3,10,12,4,6,1,7,8,9,24,2,0,13,1]) (.split 9 25 (.leaf [0,3,4,6,7,8,9,25,26] [5,1,10,2,12,13] [3,10,12,4,6,1,7,8,9,25,2,0,13,1,0,0,0,0,0,0,0,0,0,0,0,26]) (.split 9 26 (.leaf [0,3,4,6,7,8,9,26] [5,1,10,2,12,13] [3,10,12,4,6,1,7,8,9,26,2,0,13,1]) (.split 9 27 (.leaf [0,3,4,6,7,8,9,27,28] [5,1,10,2,12,13] [3,10,12,4,6,1,7,8,9,27,2,0,13,1,0,0,0,0,0,0,0,0,0,0,0,0,0,28]) (.split 9 28 (.leaf [0,3,4,6,7,8,9,28] [5,1,10,2,12,13] [3,10,12,4,6,1,7,8,9,28,2,0,13,1]) (.split 9 29 (.leaf [0,3,4,6,7,8,9,29,30] [5,1,10,2,12,13] [3,10,12,4,6,1,7,8,9,29,2,0,13,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,30]) (.split 9 30 (.leaf [0,3,4,6,7,8,9,30] [5,1,10,2,12,13] [3,10,12,4,6,1,7,8,9,30,2,0,13,1]) (.split 9 31 (.leaf [0,3,4,6,7,8,9,31,32] [5,1,10,2,12,13] [3,10,12,4,6,1,7,8,9,31,2,0,13,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32]) (.split 9 32 (.leaf [0,3,4,6,7,8,9,32] [5,1,10,2,12,13] [3,10,12,4,6,1,7,8,9,32,2,0,13,1]) (.split 9 33 (.leaf [0,3,4,6,7,8,9,33] [5,1,10,2,12,13] [3,10,12,4,6,1,7,8,9,33,2,0,13,1]) (.split 9 34 (.leaf [0,3,4,6,7,8,9,34] [5,1,10,2,12,13] [3,10,12,4,6,1,7,8,9,34,2,0,13,1]) (.dead 9)))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert : Cert :=
  .split 9 0 (.leaf [0,3,4,6,7,8,9] [5,1,10,2,12,13] [3,10,12,4,6,1,7,8,9,0,2,0,13,1]) c0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0 : Q cert [] [] = true := by decide +kernel

theorem ok : chk 35 NN 0 5 cert [] [] = true := p0

end PEqualNP.Outside.L_lib_30735

theorem PEqualNP.Outside.L_lib_30735 : let N : List (List ℕ) := [[3, 4], [10, 11], [12, 13], [1, 4, 5], [2, 5, 6], [1, 6, 7], [2, 7, 8], [1, 8, 9], [1, 2, 9], [1, 2], [0, 2, 11], [0, 2], [0, 13, 14], [1, 14, 15], [0, 15, 16], [1, 16, 17], [0, 17, 18], [1, 18, 19], [0, 19, 20], [1, 20, 21], [0, 21, 22], [1, 22, 23], [0, 23, 24], [1, 24, 25], [0, 25, 26], [1, 26, 27], [0, 27, 28], [1, 28, 29], [0, 29, 30], [1, 30, 31], [0, 31, 32], [1, 32, 33], [0, 33, 34], [0, 1, 34], [0, 1]]
∀ M : List (List ℕ), M.length = 35 →
  (∀ v : ℕ, v < 35 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 35 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 5 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  exact PEqualNP.Outside.L_lib_30735.sound 35 PEqualNP.Outside.L_lib_30735.NN 0 5 PEqualNP.Outside.L_lib_30735.cert PEqualNP.Outside.L_lib_30735.ok
