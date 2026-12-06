import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30914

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

def NN : List (List ℕ) := [[1, 6], [3, 4], [8, 12], [2, 4], [2, 10], [0, 15], [1, 7], [3, 9], [5, 14], [1, 3], [2, 11], [2, 8], [8, 13], [5, 8], [0, 5], [0, 1]]

def Q (c : Cert) (K X : List (ℕ × ℕ)) : Bool := chk 16 NN 2 8 c K X

theorem S (v w : ℕ) (y no : Cert) (K X : List (ℕ × ℕ)) :
    Q (.split v w y no) K X = (Q y ((v, w) :: K) X && Q no K ((v, w) :: X)) := rfl

theorem andI {x y : Bool} (hx : x = true) (hy : y = true) : (x && y) = true := by
  subst hx
  subst hy
  rfl

def f5 (y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 : Cert) : Cert :=
  .split 5 1 y0 (.split 5 2 y1 (.split 5 3 y2 (.split 5 4 y3 (.split 5 6 y4 (.split 5 7 y5 (.split 5 8 y6 (.split 5 9 y7 (.split 5 10 y8 (.split 5 11 y9 (.split 5 12 y10 (.split 5 13 y11 (.split 5 14 y12 (.dead 5)))))))))))))

def f13 (y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 : Cert) : Cert :=
  .split 13 0 y0 (.split 13 1 y1 (.split 13 2 y2 (.split 13 3 y3 (.split 13 4 y4 (.split 13 6 y5 (.split 13 7 y6 (.split 13 9 y7 (.split 13 10 y8 (.split 13 11 y9 (.split 13 12 y10 (.split 13 14 y11 (.split 13 15 y12 (.dead 13)))))))))))))

def c0 : Cert :=
  .leaf [2,12,13,0,6,7,3] [8,5,15,1,4,10,11] [6,4,12,2,10,15,7,3,5,0,11,8,13,0,0,1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c1 : Cert :=
  .split 15 2 (.leaf [2,12,13,5,15] [8,14,0,1,3,4,10,11] [1,3,12,4,10,15,0,0,14,0,11,8,13,5,0,2]) (.split 15 3 (.leaf [2,12,13,5,15,3] [8,14,0,1,4,10,11] [1,4,12,2,10,15,0,0,14,0,11,8,13,5,0,3]) (.split 15 4 (.leaf [2,12,13,1,3] [8,5,15,4,10,11] [0,3,12,2,10,15,0,0,5,0,11,8,13,1,0,4]) (.split 15 5 (.leaf [2,12,13,5,15] [8,14,0,1,3,4,10,11] [1,3,12,4,10,15,0,0,14,0,11,8,13,5,0,5]) (.split 15 6 (.leaf [2,12,13,5,15,6,7,3] [8,14,0,1,4,10,11] [1,4,12,2,10,15,7,3,14,0,11,8,13,5,0,6]) (.split 15 7 (.leaf [2,12,13,5,15,7,3] [8,14,0,1,4,10,11] [1,4,12,2,10,15,0,3,14,0,11,8,13,5,0,7]) (.split 15 8 (.leaf [2,12,13,1,3] [8,5,15] [0,3,12,2,0,15,0,0,5,0,0,0,13,1,0,8]) (.split 15 9 (.leaf [2,12,13,5,15,9,3] [8,14,0,1,4,10,11] [1,4,12,2,10,15,0,0,14,3,11,8,13,5,0,9]) (.split 15 10 (.leaf [2,12,13,1,3] [8,5,15,10,11] [0,3,12,2,0,15,0,0,5,0,11,8,13,1,0,10]) (.split 15 11 (.leaf [2,12,13,1,3] [8,5,15,11] [0,3,12,2,0,15,0,0,5,0,0,8,13,1,0,11]) (.split 15 12 (.leaf [2,12,13,5,15] [8,14,0,1,3,4,10,11] [1,3,12,4,10,15,0,0,14,0,11,8,13,5,0,12]) (.split 15 13 (.leaf [2,12,13,5,15] [8,14,0,1,3,4,10,11] [1,3,12,4,10,15,0,0,14,0,11,8,13,5,0,13]) (.split 15 14 (.leaf [2,12,13,1,3] [8,5,15,14] [0,3,12,2,0,15,0,0,5,0,0,0,13,1,5,14]) (.dead 15)))))))))))))

def c2 : Cert :=
  .leaf [2,12,13] [8,5,0,1,3,4,10,11] [1,3,12,4,10,0,0,0,5,0,11,8,13,2]

def c3 : Cert :=
  .leaf [2,12,13,3] [8,5,0,1,4,10,11] [1,4,12,2,10,0,0,0,5,0,11,8,13,3]

def c4 : Cert :=
  .leaf [2,12,13,6,7,3] [8,5,0,1,4,10,11] [1,4,12,2,10,0,7,3,5,0,11,8,13,6]

def c5 : Cert :=
  .leaf [2,12,13,7,3] [8,5,0,1,4,10,11] [1,4,12,2,10,0,0,3,5,0,11,8,13,7]

def c6 : Cert :=
  .leaf [2,12,13,9,3] [8,5,0,1,4,10,11] [1,4,12,2,10,0,0,0,5,3,11,8,13,9]

def c7 : Cert :=
  .leaf [2,12,13] [8,5,0,1,3,4,10,11] [1,3,12,4,10,0,0,0,5,0,11,8,13,12]

def c8 : Cert :=
  .leaf [2,12,13,14,0,6,7,3] [8,5,15,1,4,10,11] [6,4,12,2,10,15,7,3,5,0,11,8,13,14,0,1]

def c9 : Cert :=
  .leaf [2,12,13,15,0,6,7,3] [8,5,1,4,10,11] [6,4,12,2,10,1,7,3,5,0,11,8,13,15]

def cA : Cert :=
  .leaf [2,12,13,5] [8,14,0,1,3,4,10,11] [1,3,12,4,10,2,0,0,14,0,11,8,13,5]

def cB : Cert :=
  .leaf [2,12,13,5,3] [8,14,0,1,4,10,11] [1,4,12,2,10,3,0,0,14,0,11,8,13,5]

def cC : Cert :=
  .leaf [2,12,13,5,6,7,3] [8,14,0,1,4,10,11] [1,4,12,2,10,6,7,3,14,0,11,8,13,5]

def cD : Cert :=
  .leaf [2,12,13,5,7,3] [8,14,0,1,4,10,11] [1,4,12,2,10,7,0,3,14,0,11,8,13,5]

def cE : Cert :=
  .leaf [2,12,13,15,0,1,3] [8,5] [1,3,12,2,0,8,0,0,5,0,0,0,13,15]

def cF : Cert :=
  .leaf [2,12,13,5,9,3] [8,14,0,1,4,10,11] [1,4,12,2,10,9,0,0,14,3,11,8,13,5]

def cG : Cert :=
  .leaf [2,12,13,5] [8,14,0,1,3,4,10,11] [1,3,12,4,10,12,0,0,14,0,11,8,13,5]

def cH : Cert :=
  .leaf [2,12,13,5] [8,14,0,1,3,4,10,11] [1,3,12,4,10,13,0,0,14,0,11,8,13,5]

def cI : Cert :=
  .leaf [2,12,13,15,0,1,3] [8,5,14] [1,3,12,2,0,14,0,0,5,0,0,0,13,15,5]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cJ : Cert :=
  .split 3 10 (.leaf [2,12,13,5,15,1,4] [8,14,0,6,7,3,10,11] [6,4,12,10,2,15,7,3,14,0,11,8,13,5,0,1]) (.split 3 11 (.leaf [2,12,13,5,15,1,4] [8,14,0,6,7,3,11] [6,4,12,11,2,15,7,3,14,0,0,8,13,5,0,1]) (.split 3 12 (.split 2 0 (.leaf [2,0,6,7,3] [8,5,15,1,4,10,11] [6,4,0,2,10,15,7,3,5,0,11,8,0,0,0,1]) (.split 2 1 (.leaf [2,1,4] [8,5,0,6,7,3,12] [6,4,1,12,2,0,7,3,5,0,0,0,8]) (.split 2 3 (.leaf [2,3] [8,5,0,1,4,10,11] [1,4,3,2,10,0,0,0,5,0,11,8]) (.split 2 4 (.leaf [2,4] [8,5,0,1,3,12] [1,3,4,12,2,0,0,0,5,0,0,0,8]) (.split 2 5 (.leaf [2,5,15,1,4] [8,14,0,6,7,3,12] [6,4,5,12,2,15,7,3,14,0,0,0,8,0,0,1]) (.split 2 6 (.leaf [2,6,7,3] [8,5,0,1,4,10,11] [1,4,6,2,10,0,7,3,5,0,11,8]) (.split 2 7 (.leaf [2,7,3] [8,5,0,1,4,10,11] [1,4,7,2,10,0,0,3,5,0,11,8]) (.split 2 9 (.leaf [2,9,3] [8,5,0,1,4,10,11] [1,4,9,2,10,0,0,0,5,3,11,8]) (.split 2 10 (.leaf [2,10] [8,5,0,1,3,12] [1,3,10,12,0,0,0,0,5,0,2,0,8]) (.split 2 11 (.leaf [2,11] [8,5,0,1,3,12] [1,3,11,12,0,0,0,0,5,0,0,2,8]) (.split 2 13 (.leaf [2,13,5,15,1,4] [8,14,0,6,7,3,12] [6,4,13,12,2,15,7,3,14,0,0,0,8,5,0,1]) (.split 2 14 (.leaf [2,14,0,6,7,3] [8,5,15,1,4,10,11] [6,4,14,2,10,15,7,3,5,0,11,8,0,0,0,1]) (.split 2 15 (.leaf [2,15,1,4] [8,5,0,6,7,3,12] [6,4,15,12,2,0,7,3,5,0,0,0,8,0,0,1]) (.dead 2)))))))))))))) (.split 3 13 (.split 12 0 (.leaf [2,12,0,6,7,3] [8,5,15,1,4,10,11] [6,4,12,2,10,15,7,3,5,0,11,8,0,0,0,1]) (.split 12 1 (.leaf [2,12,1,4] [8,5,0,6,7,3,13] [6,4,12,13,2,0,7,3,5,0,0,0,1,5]) (.split 12 2 (.leaf [2,12] [8,5,0,1,3,4,10,11] [1,3,12,4,10,0,0,0,5,0,11,8,2]) (.split 12 3 (.leaf [2,12,3] [8,5,0,1,4,10,11] [1,4,12,2,10,0,0,0,5,0,11,8,3]) (.split 12 4 (.leaf [2,12,4] [8,5,0,1,3,13] [1,3,12,13,2,0,0,0,5,0,0,0,4,5]) (.split 12 5 (.leaf [2,12,5,15,1,4] [8,14,0,6,7,3,13] [6,4,12,13,2,15,7,3,14,0,0,0,5,8,0,1]) (.split 12 6 (.leaf [2,12,6,7,3] [8,5,0,1,4,10,11] [1,4,12,2,10,0,7,3,5,0,11,8,6]) (.split 12 7 (.leaf [2,12,7,3] [8,5,0,1,4,10,11] [1,4,12,2,10,0,0,3,5,0,11,8,7]) (.split 12 9 (.leaf [2,12,9,3] [8,5,0,1,4,10,11] [1,4,12,2,10,0,0,0,5,3,11,8,9]) (.split 12 10 (.leaf [2,12,10] [8,5,0,1,3,13] [1,3,12,13,0,0,0,0,5,0,2,0,10,5]) (.split 12 11 (.leaf [2,12,11] [8,5,0,1,3,13] [1,3,12,13,0,0,0,0,5,0,0,2,11,5]) (.split 12 14 (.leaf [2,12,14,0,6,7,3] [8,5,15,1,4,10,11] [6,4,12,2,10,15,7,3,5,0,11,8,14,0,0,1]) (.split 12 15 (.leaf [2,12,15,1,4] [8,5,0,6,7,3,13] [6,4,12,13,2,0,7,3,5,0,0,0,15,5,0,1]) (.dead 12)))))))))))))) (.split 3 14 (.leaf [2,12,13,5,15,1,4] [8,14,0,6,7,3] [6,4,12,14,2,15,7,3,14,0,0,0,13,5,0,1]) (.split 3 15 (f13 c0 c1 c2 c3 (.leaf [2,12,13,4] [8,5,0,1,3,15] [1,3,12,15,2,0,0,0,5,0,0,0,13,4]) c4 c5 c6 (.leaf [2,12,13,10] [8,5,0,1,3,15] [1,3,12,15,0,0,0,0,5,0,2,0,13,10]) (.leaf [2,12,13,11] [8,5,0,1,3,15] [1,3,12,15,0,0,0,0,5,0,0,2,13,11]) c7 c8 (f5 c9 cA cB (.leaf [2,12,13,5,4] [8,14,0,1,3,15] [1,3,12,15,2,4,0,0,14,0,0,0,13,5]) cC cD cE cF (.leaf [2,12,13,5,10] [8,14,0,1,3,15] [1,3,12,15,0,10,0,0,14,0,2,0,13,5]) (.leaf [2,12,13,5,11] [8,14,0,1,3,15] [1,3,12,15,0,11,0,0,14,0,0,2,13,5]) cG cH cI)) (.dead 3))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert : Cert :=
  .split 3 0 (.leaf [2,12,13,5,15,1,4] [8,14,0,6,7,3] [6,4,12,0,2,15,7,3,14,0,0,0,13,5,0,1]) (.split 3 1 (f13 c0 c1 c2 c3 (.leaf [2,12,13,4] [8,5,0,1,3] [1,3,12,1,2,0,0,0,5,0,0,0,13,4]) c4 c5 c6 (.leaf [2,12,13,10] [8,5,0,1,3] [1,3,12,1,0,0,0,0,5,0,2,0,13,10]) (.leaf [2,12,13,11] [8,5,0,1,3] [1,3,12,1,0,0,0,0,5,0,0,2,13,11]) c7 c8 (f5 c9 cA cB (.leaf [2,12,13,5,4] [8,14,0,1,3] [1,3,12,1,2,4,0,0,14,0,0,0,13,5]) cC cD cE cF (.leaf [2,12,13,5,10] [8,14,0,1,3] [1,3,12,1,0,10,0,0,14,0,2,0,13,5]) (.leaf [2,12,13,5,11] [8,14,0,1,3] [1,3,12,1,0,11,0,0,14,0,0,2,13,5]) cG cH cI)) (.split 3 5 (f13 c0 c1 c2 c3 (.leaf [2,12,13,4] [8,5,0,1,3] [1,3,12,5,2,0,0,0,5,0,0,0,13,4]) c4 c5 c6 (.leaf [2,12,13,10] [8,5,0,1,3] [1,3,12,5,0,0,0,0,5,0,2,0,13,10]) (.leaf [2,12,13,11] [8,5,0,1,3] [1,3,12,5,0,0,0,0,5,0,0,2,13,11]) c7 c8 (.leaf [2,12,13,15,1,4] [8,5,0,6,7,3] [6,4,12,5,2,0,7,3,5,0,0,0,13,15,0,1])) (.split 3 6 (.leaf [2,12,13,5,15,1,4] [8,14,0,6,7,3] [6,4,12,6,2,15,7,3,14,0,0,0,13,5,0,1]) (.split 3 7 (.leaf [2,12,13,5,15,1,4] [8,14,0,6,7,3] [6,4,12,7,2,15,7,3,14,0,0,0,13,5,0,1]) (.split 3 8 (.leaf [2,12,13,5,15,1,4] [8,14,0,6,7,3] [6,4,12,8,2,15,7,3,14,0,0,0,13,5,0,1]) (.split 3 9 (.leaf [2,12,13,5,15,1,4] [8,14,0,6,7,3,9] [6,4,12,9,2,15,7,3,14,3,0,0,13,5,0,1]) cJ))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0 : Q cert [] [] = true := by decide +kernel

theorem ok : chk 16 NN 2 8 cert [] [] = true := p0

end PEqualNP.Outside.L_lib_30914

theorem PEqualNP.Outside.L_lib_30914 : let N : List (List ℕ) := [[1, 6], [3, 4], [8, 12], [2, 4], [2, 10], [0, 15], [1, 7], [3, 9], [5, 14], [1, 3], [2, 11], [2, 8], [8, 13], [5, 8], [0, 5], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 8 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  exact PEqualNP.Outside.L_lib_30914.sound 16 PEqualNP.Outside.L_lib_30914.NN 2 8 PEqualNP.Outside.L_lib_30914.cert PEqualNP.Outside.L_lib_30914.ok
