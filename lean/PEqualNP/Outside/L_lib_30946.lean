import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30946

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

def NN : List (List ℕ) := [[1, 6], [2, 3], [3, 9], [4, 11], [5, 14], [0, 13], [1, 7], [2, 8], [1, 2], [3, 10], [3, 4], [4, 12], [4, 5], [0, 1], [5, 15], [5, 13]]

def Q (c : Cert) (K X : List (ℕ × ℕ)) : Bool := chk 16 NN 0 13 c K X

theorem S (v w : ℕ) (y no : Cert) (K X : List (ℕ × ℕ)) :
    Q (.split v w y no) K X = (Q y ((v, w) :: K) X && Q no K ((v, w) :: X)) := rfl

theorem andI {x y : Bool} (hx : x = true) (hy : y = true) : (x && y) = true := by
  subst hx
  subst hy
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c0 : Cert :=
  .split 13 5 (.split 12 0 (.leaf [0,1,2,3,11,12] [13,5] [1,2,3,11,0,13,0,0,0,0,0,12,0,5]) (.split 12 1 (.leaf [0,6,7,2,9,10,4,5] [13,1,3,11,12] [6,3,9,11,5,0,7,2,0,10,4,12,1,1]) (.split 12 2 (.leaf [0,1,2,3,11,12] [13,5] [1,2,3,11,0,13,0,0,0,0,0,12,2,5]) (.split 12 3 (.leaf [0,6,7,2,9,10,4,5] [13,1,3,11,12] [6,3,9,11,5,0,7,2,0,10,4,12,3,1]) (.split 12 6 (.leaf [0,1,2,3,11,12,6] [13,5] [1,2,3,11,0,13,1,0,0,0,0,12,6,5]) (.split 12 7 (.leaf [0,1,2,3,11,12,7] [13,5] [1,2,3,11,0,13,0,2,0,0,0,12,7,5]) (.split 12 8 (.leaf [0,6,7,2,9,10,4,5] [13,1,3,11,12,8] [6,3,9,11,5,0,7,2,1,10,4,12,8,1]) (.split 12 9 (.leaf [0,1,2,3,11,12,9] [13,5] [1,2,3,11,0,13,0,0,0,3,0,12,9,5]) (.split 12 10 (.leaf [0,1,2,3,11,12,10] [13,5] [1,2,3,11,0,13,0,0,0,0,3,12,10,5]) (.split 12 11 (.leaf [0,6,7,2,9,10,4,5] [13,1,3,11,12] [6,3,9,11,5,0,7,2,0,10,4,12,11,1]) (.split 12 13 (.leaf [0,6,7,2,9,10,4,5] [13,1,3,11,12] [6,3,9,11,5,0,7,2,0,10,4,12,13,1]) (.split 12 14 (.leaf [0,6,7,2,9,10,4,5] [13,1,3,11,12,14,15] [6,3,9,11,5,0,7,2,0,10,4,12,14,1,15,13]) (.split 12 15 (.leaf [0,6,7,2,9,10,4,5] [13,1,3,11,12,15] [6,3,9,11,5,0,7,2,0,10,4,12,15,1,0,13]) (.dead 12)))))))))))))) (.split 13 6 (.leaf [0,1,3,11,12,5] [13,6,7,2,9,10,4,14,15] [1,3,9,11,14,0,7,2,0,10,4,12,5,6,15,13]) (.split 13 7 (.leaf [0,1,3,11,12,5] [13,7,2,9,10,4,14,15] [1,3,9,11,14,0,0,2,0,10,4,12,5,7,15,13]) (.split 13 8 (.leaf [0,1,3,11,12,5] [13,8,2,9,10,4,14,15] [1,3,9,11,14,0,0,0,2,10,4,12,5,8,15,13]) (.split 13 9 (.leaf [0,1,2,3,11,12,5] [13,9,10,4,14,15] [1,2,3,11,14,0,0,0,0,10,4,12,5,9,15,13]) (.split 13 10 (.leaf [0,1,2,3,11,12,5] [13,10,4,14,15] [1,2,3,11,14,0,0,0,0,0,4,12,5,10,15,13]) (.split 13 11 (.split 3 0 (.leaf [0,1,2,3] [13,11,4,5] [1,2,3,0,5,13,0,0,0,0,0,4,0,11]) (.split 3 1 (.leaf [0,6,7,2,9,10,4,5] [13,1,3] [6,3,9,1,5,0,7,2,0,10,4,0,0,1]) (.split 3 2 (.leaf [0,1,2,3] [13,11,4,5] [1,2,3,2,5,13,0,0,0,0,0,4,0,11]) (.split 3 5 (.leaf [0,1,2,3,5] [13,11,4,14,15] [1,2,3,5,14,0,0,0,0,0,0,4,0,11,15,13]) (.split 3 6 (.leaf [0,1,2,3,6] [13,11,4,5] [1,2,3,6,5,13,1,0,0,0,0,4,0,11]) (.split 3 7 (.leaf [0,1,2,3,7] [13,11,4,5] [1,2,3,7,5,13,0,2,0,0,0,4,0,11]) (.split 3 8 (.leaf [0,6,7,2,9,10,4,5] [13,1,3,8] [6,3,9,8,5,0,7,2,1,10,4,0,0,1]) (.split 3 9 (.leaf [0,1,2,3,9] [13,11,4,5] [1,2,3,9,5,13,0,0,0,3,0,4,0,11]) (.split 3 10 (.leaf [0,1,2,3,10] [13,11,4,5] [1,2,3,10,5,13,0,0,0,0,3,4,0,11]) (.split 3 12 (.leaf [0,1,2,3,12,5] [13,11,4,14,15] [1,2,3,12,14,0,0,0,0,0,0,4,5,11,15,13]) (.split 3 13 (.leaf [0,6,7,2,9,10,4,5] [13,1,3] [6,3,9,13,5,0,7,2,0,10,4,0,0,1]) (.split 3 14 (.leaf [0,6,7,2,9,10,4,5] [13,1,3,14,15] [6,3,9,14,5,0,7,2,0,10,4,0,0,1,15,13]) (.split 3 15 (.leaf [0,6,7,2,9,10,4,5] [13,1,3,15] [6,3,9,15,5,0,7,2,0,10,4,0,0,1,0,13]) (.dead 3)))))))))))))) (.split 13 12 (.split 11 0 (.leaf [0,1,2,3,11] [13,12,4,5] [1,2,3,11,5,13,0,0,0,0,0,0,4,12]) (.split 11 1 (.leaf [0,6,7,2,9,10,4,5] [13,1,3,11] [6,3,9,11,5,0,7,2,0,10,4,1,0,1]) (.split 11 2 (.leaf [0,1,2,3,11] [13,12,4,5] [1,2,3,11,5,13,0,0,0,0,0,2,4,12]) (.split 11 3 (.leaf [0,6,7,2,9,10,4,5] [13,1,3,11] [6,3,9,11,5,0,7,2,0,10,4,3,0,1]) (.split 11 5 (.leaf [0,1,2,3,11,5] [13,12,4,14,15] [1,2,3,11,14,0,0,0,0,0,0,5,4,12,15,13]) (.split 11 6 (.leaf [0,1,2,3,11,6] [13,12,4,5] [1,2,3,11,5,13,1,0,0,0,0,6,4,12]) (.split 11 7 (.leaf [0,1,2,3,11,7] [13,12,4,5] [1,2,3,11,5,13,0,2,0,0,0,7,4,12]) (.split 11 8 (.leaf [0,6,7,2,9,10,4,5] [13,1,3,11,8] [6,3,9,11,5,0,7,2,1,10,4,8,0,1]) (.split 11 9 (.leaf [0,1,2,3,11,9] [13,12,4,5] [1,2,3,11,5,13,0,0,0,3,0,9,4,12]) (.split 11 10 (.leaf [0,1,2,3,11,10] [13,12,4,5] [1,2,3,11,5,13,0,0,0,0,3,10,4,12]) (.split 11 13 (.leaf [0,6,7,2,9,10,4,5] [13,1,3,11] [6,3,9,11,5,0,7,2,0,10,4,13,0,1]) (.split 11 14 (.leaf [0,6,7,2,9,10,4,5] [13,1,3,11,14,15] [6,3,9,11,5,0,7,2,0,10,4,14,0,1,15,13]) (.split 11 15 (.leaf [0,6,7,2,9,10,4,5] [13,1,3,11,15] [6,3,9,11,5,0,7,2,0,10,4,15,0,1,0,13]) (.dead 11)))))))))))))) (.split 13 14 (.leaf [0,1,2,3,4,5] [13,14,15] [1,2,3,4,5,0,0,0,0,0,0,0,0,14,15,13]) (.split 13 15 (.leaf [0,1,2,3,4,5] [13,15] [1,2,3,4,5,0,0,0,0,0,0,0,0,15,0,13]) (.dead 13))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert : Cert :=
  .split 13 2 (.leaf [0,1,3,11,12,5] [13,2,9,10,4,14,15] [1,3,9,11,14,0,0,0,0,10,4,12,5,2,15,13]) (.split 13 3 (.split 1 0 (.leaf [0,1] [13,3,4,5] [1,0,0,4,5,13,0,0,0,0,0,0,0,3]) (.split 1 4 (.leaf [0,6,7,2,3,11,12,5] [13,1,4,14,15] [6,4,3,11,14,0,7,2,0,0,0,12,5,1,15,13]) (.split 1 5 (.leaf [0,1,5] [13,3,4,14,15] [1,5,0,4,14,0,0,0,0,0,0,0,0,3,15,13]) (.split 1 6 (.leaf [0,1,6] [13,3,4,5] [1,6,0,4,5,13,1,0,0,0,0,0,0,3]) (.split 1 7 (.leaf [0,1,7,8] [13,3,4,5] [1,7,0,4,5,13,0,8,1,0,0,0,0,3]) (.split 1 8 (.leaf [0,6,7,2,3,4,5] [13,1,8] [6,8,3,4,5,0,7,2,1,0,0,0,0,1]) (.split 1 9 (.leaf [0,6,7,2,3,11,12,5] [13,1,9,10,4,14,15] [6,9,3,11,14,0,7,2,0,10,4,12,5,1,15,13]) (.split 1 10 (.leaf [0,6,7,2,3,11,12,5] [13,1,10,4,14,15] [6,10,3,11,14,0,7,2,0,0,4,12,5,1,15,13]) (.split 1 11 (.leaf [0,1,11,12,5] [13,3,4,14,15] [1,11,0,4,14,0,0,0,0,0,0,12,5,3,15,13]) (.split 1 12 (.leaf [0,1,12,5] [13,3,4,14,15] [1,12,0,4,14,0,0,0,0,0,0,0,5,3,15,13]) (.split 1 13 (.leaf [0,6,7,2,3,4,5] [13,1] [6,13,3,4,5,0,7,2,0,0,0,0,0,1]) (.split 1 14 (.leaf [0,6,7,2,3,4,5] [13,1,14,15] [6,14,3,4,5,0,7,2,0,0,0,0,0,1,15,13]) (.split 1 15 (.leaf [0,6,7,2,3,4,5] [13,1,15] [6,15,3,4,5,0,7,2,0,0,0,0,0,1,0,13]) (.dead 1)))))))))))))) (.split 13 4 (.leaf [0,1,2,3,11,12,5] [13,4,14,15] [1,2,3,11,14,0,0,0,0,0,0,12,5,4,15,13]) c0))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0 : Q cert [] [] = true := by decide +kernel

theorem ok : chk 16 NN 0 13 cert [] [] = true := p0

end PEqualNP.Outside.L_lib_30946

theorem PEqualNP.Outside.L_lib_30946 : let N : List (List ℕ) := [[1, 6], [2, 3], [3, 9], [4, 11], [5, 14], [0, 13], [1, 7], [2, 8], [1, 2], [3, 10], [3, 4], [4, 12], [4, 5], [0, 1], [5, 15], [5, 13]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 13 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  exact PEqualNP.Outside.L_lib_30946.sound 16 PEqualNP.Outside.L_lib_30946.NN 0 13 PEqualNP.Outside.L_lib_30946.cert PEqualNP.Outside.L_lib_30946.ok
