import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30213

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

def NN : List (List ℕ) := [[7, 8], [2, 9], [10, 11], [4, 12], [5, 13], [0, 6], [0, 1], [1, 2, 8], [1, 2], [2, 3], [3, 4, 11], [3, 4], [4, 5], [5, 6]]

def c0 : Cert :=
  .leaf [3,4,5,6,1,9] [10,11,0,7,2] [7,9,10,4,5,6,1,2,0,3,11]

def c1 : Cert :=
  .leaf [3,4,5,0,7,1,9] [10,11,2] [7,9,10,4,5,0,0,1,0,3,11,2]

def c2 : Cert :=
  .leaf [3,4,13,6,1,9] [10,11,5,0,7,2] [7,9,10,4,13,0,1,2,0,3,11,5,0,6]

def c3 : Cert :=
  .leaf [3,12,5,6,1,9] [10,4,13,0,7,2] [7,9,10,12,13,6,1,2,0,3,4,0,5]

def c4 : Cert :=
  .leaf [3,12,5,0,7,1,9] [10,4,13,2] [7,9,10,12,13,0,0,1,0,3,4,0,5,2]

def c5 : Cert :=
  .leaf [3,4,13] [10,11,6,0,7,1,2] [7,2,10,4,13,0,0,1,0,0,11,6,0,3]

def c6 : Cert :=
  .leaf [3,12,5,0,7,1,2,11] [10,4,13] [7,2,11,12,13,0,0,1,0,0,4,3,5,4]

def c7 : Cert :=
  .leaf [3,12,5,0,8,1,9] [10,4,13,7,2] [8,9,10,12,13,0,0,2,1,3,4,0,5,7]

def c8 : Cert :=
  .leaf [3,12,5,0,7,1,9] [10,4,13,8,2] [7,9,10,12,13,0,0,1,2,3,4,0,5,8]

def c9 : Cert :=
  .leaf [3,12,5,0,7,1,2,11] [10,4,13] [7,2,11,12,13,0,0,1,0,0,4,3,5,10]

def c10 : Cert :=
  .leaf [3,12,5,0,7,1,9] [10,4,13,11] [7,9,0,12,13,0,0,1,0,3,4,4,5,11]

def c11 : Cert :=
  .leaf [3,4,13,12] [10,11,6,0,7,1,2] [7,2,10,4,13,0,0,1,0,0,11,6,4,12]

def c12 : Cert :=
  .leaf [3,4,5,0,8,1,9] [10,11,7,2] [8,9,10,4,5,0,0,2,1,3,11,7]

def c13 : Cert :=
  .leaf [3,4,5,0,7,1,9] [10,11,8,2] [7,9,10,4,5,0,0,1,2,3,11,8]

def c14 : Cert :=
  .leaf [3,4,5,0,7,1,9] [10,11] [7,9,0,4,5,0,0,1,0,3,11,10]

def c15 : Cert :=
  .leaf [3,4,13,6,1,9] [10,11,12,5,0,7,2] [7,9,10,4,13,0,1,2,0,3,11,12,5,6]

def c16 : Cert :=
  .split 4 0 (.leaf [3,12,5,6,1,9] [10,4,0,7,2] [7,9,10,12,0,6,1,2,0,3,4,0,5]) (.split 4 1 (.leaf [3,4,1,9] [10,11,13,5,0,7,2] [7,9,10,4,1,0,0,2,0,3,11,13,0,5]) (.split 4 2 (.leaf [3,12,5,0,7,1,9] [10,4,2] [7,9,10,12,2,0,0,1,0,3,4,0,5]) (.split 4 3 (.leaf [3,4] [10,11,13,5,0,7,1,2] [7,2,10,4,3,0,0,1,0,0,11,13,0,5]) (.split 4 6 (.leaf [3,4,6,1,9] [10,11,13,5,0,7,2] [7,9,10,4,6,0,1,2,0,3,11,13,0,5]) (.split 4 7 (.leaf [3,12,5,0,8,1,9] [10,4,7,2] [8,9,10,12,7,0,0,2,1,3,4,0,5]) (.split 4 8 (.leaf [3,12,5,0,7,1,9] [10,4,8,2] [7,9,10,12,8,0,0,1,2,3,4,0,5]) (.split 4 9 (.leaf [3,4,9] [10,11,13,5,0,7,1,2] [7,2,10,4,9,0,0,1,0,3,11,13,0,5]) (.split 4 10 (.leaf [3,12,5,0,7,1,2,11] [10,4] [7,2,11,12,10,0,0,1,0,0,4,3,5]) (.split 4 11 (.leaf [3,12,5,0,7,1,9] [10,4,11] [7,9,0,12,11,0,0,1,0,3,4,4,5]) (.split 4 12 (.leaf [3,4,12] [10,11,13,5,0,7,1,2] [7,2,10,4,12,0,0,1,0,0,11,13,4,5]) (.dead 4)))))))))))

def c17 : Cert :=
  .split 13 0 c3 (.split 13 1 (.leaf [3,4,13,1,9] [10,11,6,0,7,2] [7,9,10,4,13,0,0,2,0,3,11,6,0,1]) (.split 13 2 c4 (.split 13 3 c5 (.split 13 4 c6 (.split 13 7 c7 (.split 13 8 c8 (.split 13 9 (.leaf [3,4,13,9] [10,11,6,0,7,1,2] [7,2,10,4,13,0,0,1,0,3,11,6,0,9]) (.split 13 10 c9 (.split 13 11 c10 (.split 13 12 c11 (.dead 13)))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert : Cert :=
  .split 6 2 (.leaf [3,12,5,0,7,1,9] [10,4,13,6,2] [7,9,10,12,13,0,2,1,0,3,4,0,5,6]) (.split 6 3 (.split 11 0 c0 (.split 11 1 (.leaf [3,4,5,6] [10,11,1,2] [0,2,10,4,5,6,3,0,0,0,11,1]) (.split 11 2 c1 (.split 11 5 c2 (.split 11 6 (.split 13 0 c3 (.split 13 1 (.leaf [3,12,5,6] [10,4,13,1,2] [0,2,10,12,13,6,3,0,0,0,4,0,5,1]) (.split 13 2 c4 (.split 13 3 c5 (.split 13 4 c6 (.split 13 7 c7 (.split 13 8 c8 (.split 13 9 (.leaf [3,12,5,6] [10,4,13,9,2] [0,0,10,12,13,6,3,0,0,2,4,0,5,9]) (.split 13 10 c9 (.split 13 11 c10 (.split 13 12 c11 (.dead 13)))))))))))) (.split 11 7 c12 (.split 11 8 c13 (.split 11 9 (.leaf [3,4,5,6] [10,11,9,2] [0,0,10,4,5,6,3,0,0,2,11,9]) (.split 11 10 c14 (.split 11 12 c15 (.split 11 13 c16 (.dead 11)))))))))))) (.split 6 4 (.leaf [3,12,5,0,7,1,2,11] [10,4,13,6] [7,2,11,12,13,0,4,1,0,0,4,3,5,6]) (.split 6 5 (.split 11 0 c0 (.split 11 1 (.leaf [3,4,5,6] [10,11,1,2] [0,2,10,4,5,6,5,0,0,0,11,1]) (.split 11 2 c1 (.split 11 5 c2 (.split 11 6 c17 (.split 11 7 c12 (.split 11 8 c13 (.split 11 9 (.leaf [3,4,5,6] [10,11,9,2] [0,0,10,4,5,6,5,0,0,2,11,9]) (.split 11 10 c14 (.split 11 12 c15 (.split 11 13 c16 (.dead 11)))))))))))) (.split 6 7 (.leaf [3,12,5,0,8,1,9] [10,4,13,6,7,2] [8,9,10,12,13,0,7,2,1,3,4,0,5,6]) (.split 6 8 (.leaf [3,12,5,0,7,1,9] [10,4,13,6,8,2] [7,9,10,12,13,0,8,1,2,3,4,0,5,6]) (.split 6 9 (.split 1 0 (.leaf [3,12,5,0,7,1] [10,4,13,6,9,2] [7,0,10,12,13,0,9,1,0,2,4,0,5,6]) (.split 1 3 (.leaf [3,12,5,0,7,1] [10,4,13,6,9,2] [7,3,10,12,13,0,9,1,0,2,4,0,5,6]) (.split 1 4 (.leaf [3,12,5,0,7,2,11] [10,4,13,6,1] [7,4,11,12,13,0,1,2,0,0,4,3,5,6]) (.split 1 5 (.leaf [3,12,5,0,7,1] [10,4,13,6,9,2] [7,5,10,12,13,0,9,1,0,2,4,0,5,6]) (.split 1 6 (.leaf [3,12,5,0,7,2,11] [10,4,13,6,1] [7,6,11,12,13,0,1,2,0,0,4,3,5,6]) (.split 1 7 (.leaf [3,12,5,0,8,2,11] [10,4,13,6,1,7] [8,7,11,12,13,0,1,1,2,0,4,3,5,6]) (.split 1 8 (.leaf [3,12,5,0,7,2,11] [10,4,13,6,1,8] [7,8,11,12,13,0,1,2,1,0,4,3,5,6]) (.split 1 10 (.leaf [3,12,5,0,7,2,11] [10,4,13,6,1] [7,10,11,12,13,0,1,2,0,0,4,3,5,6]) (.split 1 11 (.leaf [3,12,5,0,7,1,11] [10,4,13,6,9,2] [7,11,10,12,13,0,9,1,0,2,4,3,5,6]) (.split 1 12 (.leaf [3,12,5,0,7,1] [10,4,13,6,9,2] [7,12,10,12,13,0,9,1,0,2,4,0,5,6]) (.split 1 13 (.leaf [3,12,5,0,7,2,11] [10,4,13,6,1] [7,13,11,12,13,0,1,2,0,0,4,3,5,6]) (.dead 1)))))))))))) (.split 6 10 (.leaf [3,12,5,0,7,1,2,11] [10,4,13,6] [7,2,11,12,13,0,10,1,0,0,4,3,5,6]) (.split 6 11 (.leaf [3,12,5,0,7,1,9] [10,4,13,6,11] [7,9,0,12,13,0,11,1,0,3,4,4,5,6]) (.split 6 12 (.split 11 0 c0 (.split 11 1 (.leaf [3,4,5,6,12] [10,11,1,2] [0,2,10,4,5,6,12,0,0,0,11,1,4]) (.split 11 2 c1 (.split 11 5 c2 (.split 11 6 c17 (.split 11 7 c12 (.split 11 8 c13 (.split 11 9 (.leaf [3,4,5,6,12] [10,11,9,2] [0,0,10,4,5,6,12,0,0,2,11,9,4]) (.split 11 10 c14 (.split 11 12 c15 (.split 11 13 c16 (.dead 11)))))))))))) (.split 6 13 (.leaf [3,12,5,0,7,1,2,11] [10,4,13,6] [7,2,11,12,13,0,13,1,0,0,4,3,5,6]) (.dead 6)))))))))))

theorem chkSplit (n : ℕ) (N : List (List ℕ)) (a b v w : ℕ) (y no : Cert) (K X : List (ℕ × ℕ)) :
    chk n N a b (.split v w y no) K X = (chk n N a b y ((v, w) :: K) X && chk n N a b no K ((v, w) :: X)) := rfl

theorem andI {x y : Bool} (hx : x = true) (hy : y = true) : (x && y) = true := by
  subst hx
  subst hy
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0 : chk 14 NN 3 10 cert [] [] = true := by decide +kernel

theorem ok : chk 14 NN 3 10 cert [] [] = true := p0

end PEqualNP.Outside.L_lib_30213

theorem PEqualNP.Outside.L_lib_30213 : let N : List (List ℕ) := [[7, 8], [2, 9], [10, 11], [4, 12], [5, 13], [0, 6], [0, 1], [1, 2, 8], [1, 2], [2, 3], [3, 4, 11], [3, 4], [4, 5], [5, 6]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 10 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  exact PEqualNP.Outside.L_lib_30213.sound 14 PEqualNP.Outside.L_lib_30213.NN 3 10 PEqualNP.Outside.L_lib_30213.cert PEqualNP.Outside.L_lib_30213.ok
