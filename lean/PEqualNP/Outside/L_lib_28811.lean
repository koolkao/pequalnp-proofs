import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28811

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

def NN : List (List ℕ) := [[1, 7], [2, 8], [3, 4], [4, 9], [5, 10], [0, 6], [0, 1], [1, 2], [2, 3], [4, 5], [5, 6]]

def cert : Cert :=
  .split 0 2 (.split 9 0 (.split 5 1 (.leaf [5,1,8,3,9] [7,2,4,10,6,0] [2,8,4,9,10,1,0,2,3,5,6]) (.split 5 2 (.leaf [5,2,4] [7,1,8,3,9,0] [1,8,4,9,5,2,0,1,3]) (.split 5 3 (.leaf [5,3,9] [7,1,2,4,10,6] [0,2,4,9,10,3,1,1,0,5,6]) (.split 5 4 (.leaf [5,4] [7,1,2,3,9,0] [1,2,3,9,5,4,0,1]) (.split 5 7 (.split 8 0 (.split 6 2 (.leaf [5,0,1,8] [7,2,3,4,10,6] [1,8,3,4,10,0,2,2,0,0,6]) (.split 6 3 (.leaf [5,0,1,8] [7,2,3,4,10,6] [1,8,3,4,10,0,3,2,0,0,6]) (.split 6 4 (.leaf [5,0,1,8] [7,2,3,4,10,6] [1,8,3,4,10,0,4,2,0,0,6]) (.split 6 5 (.leaf [5,6] [7,1,2,3,9,0] [1,2,3,9,0,6,5,1]) (.split 6 7 (.leaf [5,0,1,8] [7,2,3,4,10,6] [1,8,3,4,10,0,7,2,0,0,6]) (.split 6 8 (.split 1 0 (.leaf [5,0,1] [7,2,3,4,10,6,8] [1,0,3,4,10,0,8,2,2,0,6]) (.split 1 3 (.leaf [5,0,1,3,9] [7,2,4,10,6,8] [1,3,4,9,10,0,8,2,2,0,6]) (.split 1 4 (.leaf [5,0,2,3,9] [7,1,4,10,6] [2,4,3,9,10,0,1,1,0,0,6]) (.split 1 5 (.leaf [5,0,1] [7,2,3,4,10,6,8] [1,5,3,4,10,0,8,2,2,0,6]) (.split 1 6 (.leaf [5,0,2,3,4] [7,1,6] [2,6,3,4,5,0,1,1]) (.split 1 7 (.leaf [5,0,2,3,4] [7,1] [2,7,3,4,5,0,0,1]) (.split 1 9 (.leaf [5,0,1,9] [7,2,3,4,10,6,8] [1,9,3,4,10,0,8,2,2,0,6]) (.split 1 10 (.leaf [5,0,2,3,4] [7,1,10,6] [2,10,3,4,5,0,1,1,0,0,6]) (.dead 1))))))))) (.split 6 9 (.leaf [5,0,1,8] [7,2,3,4,10,6,9] [1,8,3,4,10,0,9,2,0,4,6]) (.split 6 10 (.leaf [5,0,1,8] [7,2,3,4,10,6] [1,8,3,4,10,0,10,2,0,0,6]) (.dead 6))))))))) (.split 8 1 (.leaf [5,0,2,3,4] [7,1,8] [2,8,3,4,5,0,0,1,1]) (.split 8 4 (.leaf [5,0,2,3,9] [7,1,8,4,10,6] [2,8,3,9,10,0,1,1,4,0,6]) (.split 8 5 (.leaf [5,6,1,8] [7,2,3,9,0] [2,8,3,9,0,6,1,2,5]) (.split 8 6 (.leaf [5,0,2,3,4] [7,1,8,6] [2,8,3,4,5,0,1,1,6]) (.split 8 7 (.leaf [5,0,2,3,4] [7,1,8] [2,8,3,4,5,0,0,1,7]) (.split 8 9 (.split 3 0 (.leaf [5,0,2,3] [7,1,8,9,4,10,6] [2,8,3,0,10,0,1,1,9,4,6]) (.split 3 1 (.leaf [5,0,2,4] [7,1,8,3] [2,8,4,1,5,0,0,1,3]) (.split 3 2 (.leaf [5,0,1,8,9] [7,2,3] [1,8,3,2,0,0,0,2,9]) (.split 3 5 (.leaf [5,0,2,3] [7,1,8,9,4,10,6] [2,8,3,5,10,0,1,1,9,4,6]) (.split 3 6 (.leaf [5,0,2,4] [7,1,8,3,6] [2,8,4,6,5,0,1,1,3]) (.split 3 7 (.leaf [5,0,1,8,9] [7,2,3] [1,8,3,7,0,0,0,2,9]) (.split 3 8 (.leaf [5,0,2,4] [7,1,8,3] [2,8,4,8,5,0,0,1,3]) (.split 3 10 (.leaf [5,0,2,4] [7,1,8,3,10,6] [2,8,4,10,5,0,1,1,3,0,6]) (.dead 3))))))))) (.split 8 10 (.leaf [5,0,2,3,4] [7,1,8,10,6] [2,8,3,4,5,0,1,1,10,0,6]) (.dead 8))))))))) (.split 5 8 (.leaf [5,8,3,9] [7,1,2,4,10,6] [0,2,4,9,10,8,1,1,3,5,6]) (.split 5 9 (.leaf [5,9] [7,1,2,3,4,10,6] [0,2,3,4,10,9,1,1,0,5,6]) (.split 5 10 (.leaf [5,10] [7,1,2,3,9,0] [1,2,3,9,0,10,0,1,0,0,5]) (.dead 5))))))))) (.split 9 1 (.leaf [5,0,2,4] [7,1,8,3,9] [2,8,4,9,5,0,0,1,3,1]) (.split 9 2 (.split 8 0 (.leaf [5,0,1,8] [7,2,3,9] [1,8,3,9,0,0,0,2,0,2]) (.split 8 1 (.leaf [5,0,1,8] [7,2,3,9] [1,8,3,9,0,0,0,2,1,2]) (.split 8 4 (.leaf [5,0,1,8,4] [7,2,3,9] [1,8,3,9,5,0,0,2,4,2]) (.split 8 5 (.leaf [5,0,1,8] [7,2,3,9] [1,8,3,9,0,0,0,2,5,2]) (.split 8 6 (.leaf [5,0,1,8,6] [7,2,3,9] [1,8,3,9,0,0,0,2,6,2]) (.split 8 7 (.leaf [5,0,2,3,4] [7,1,8] [2,8,3,4,5,0,0,1,7]) (.split 8 9 (.split 3 0 (.leaf [5,0,2,3] [7,1,8,9,4,10,6] [2,8,3,0,10,0,1,1,9,4,6]) (.split 3 1 (.leaf [5,0,2,4] [7,1,8,3] [2,8,4,1,5,0,0,1,3]) (.split 3 2 (.leaf [5,0,1,8,9,4] [7,2,3] [1,8,3,2,5,0,0,2,9,4]) (.split 3 5 (.leaf [5,0,2,3] [7,1,8,9,4,10,6] [2,8,3,5,10,0,1,1,9,4,6]) (.split 3 6 (.leaf [5,0,2,4] [7,1,8,3,6] [2,8,4,6,5,0,1,1,3]) (.split 3 7 (.leaf [5,0,1,8,9,4] [7,2,3] [1,8,3,7,5,0,0,2,9,4]) (.split 3 8 (.leaf [5,0,2,4] [7,1,8,3] [2,8,4,8,5,0,0,1,3]) (.split 3 10 (.leaf [5,0,2,4] [7,1,8,3,10,6] [2,8,4,10,5,0,1,1,3,0,6]) (.dead 3))))))))) (.split 8 10 (.leaf [5,0,1,8,10] [7,2,3,9] [1,8,3,9,0,0,0,2,10,2,5]) (.dead 8))))))))) (.split 9 3 (.leaf [5,0,2,4] [7,1,8,3,9] [2,8,4,9,5,0,0,1,3,3]) (.split 9 6 (.leaf [5,0,2,4] [7,1,8,3,9,6] [2,8,4,9,5,0,1,1,3,6]) (.split 9 7 (.leaf [5,0,2,4] [7,1,8,3,9] [2,8,4,9,5,0,0,1,3,7]) (.split 9 8 (.leaf [5,0,2,4] [7,1,8,3,9] [2,8,4,9,5,0,0,1,3,8]) (.split 9 10 (.leaf [5,0,2,4] [7,1,8,3,9,10,6] [2,8,4,9,5,0,1,1,3,10,6]) (.dead 9))))))))) (.split 0 3 (.leaf [5,0,3,9] [7,1,2,4,10,6] [3,2,4,9,10,0,1,1,0,5,6]) (.split 0 4 (.split 9 0 (.split 2 0 (.leaf [5,6,1,8,3,4] [7,2,0] [7,8,0,4,5,6,1,2,3]) (.split 2 1 (.leaf [5,0,4] [7,1,2] [4,2,1,0,5,0,0,1]) (.split 2 5 (.split 5 1 (.leaf [5,1,8,3,9] [7,2,4,10,6,0] [4,8,4,9,10,1,0,2,3,5,6]) (.split 5 2 (.leaf [5,2,4] [7,1,8,3,9,0] [1,8,4,9,5,2,0,1,3]) (.split 5 3 (.leaf [5,3,9] [7,1,2,4,10,6] [0,2,4,9,10,3,1,1,0,5,6]) (.split 5 4 (.leaf [5,4] [7,1,2,3,9,0] [1,2,3,9,5,4,0,1]) (.split 5 7 (.split 3 0 (.split 8 0 (.split 6 2 (.leaf [5,0,1,8] [7,2,3,4,10,6] [1,8,3,4,10,0,2,2,0,0,6]) (.split 6 3 (.leaf [5,0,1,8] [7,2,3,4,10,6] [1,8,3,4,10,0,3,2,0,0,6]) (.split 6 4 (.leaf [5,0,1,8] [7,2,3,4,10,6] [1,8,3,4,10,0,4,2,0,0,6]) (.split 6 5 (.leaf [5,6] [7,1,2,3,0] [1,2,3,0,0,6,5,1]) (.split 6 7 (.leaf [5,0,1,8] [7,2,3,4,10,6] [1,8,3,4,10,0,7,2,0,0,6]) (.split 6 8 (.split 1 0 (.leaf [5,0,1] [7,2,3,4,10,6,8] [1,0,3,4,10,0,8,2,2,0,6]) (.split 1 3 (.leaf [5,0,1,3] [7,2,4,10,6,8] [1,3,4,0,10,0,8,2,2,0,6]) (.split 1 4 (.leaf [5,6,1,4] [7,2,3,0] [7,4,3,0,5,6,1,2]) (.split 1 5 (.leaf [5,0,1] [7,2,3,4,10,6,8] [1,5,3,4,10,0,8,2,2,0,6]) (.split 1 6 (.leaf [5,0,4] [7,1,6] [4,6,0,0,5,0,1,1]) (.split 1 7 (.leaf [5,0,4] [7,1] [4,7,0,0,5,0,0,1]) (.split 1 9 (.leaf [5,0,1,9] [7,2,3,4,10,6,8] [1,9,3,4,10,0,8,2,2,0,6]) (.split 1 10 (.leaf [5,0,4] [7,1,10,6] [4,10,0,0,5,0,1,1,0,0,6]) (.dead 1))))))))) (.split 6 9 (.leaf [5,0,1,8] [7,2,3,4,10,6,9] [1,8,3,4,10,0,9,2,0,4,6]) (.split 6 10 (.leaf [5,0,1,8] [7,2,3,4,10,6] [1,8,3,4,10,0,10,2,0,0,6]) (.dead 6))))))))) (.split 8 1 (.leaf [5,0,4] [7,1,8] [4,8,0,0,5,0,0,1,1]) (.split 8 4 (.leaf [5,6,1,8,4] [7,2,3,0] [7,8,3,0,5,6,1,2,4]) (.split 8 5 (.leaf [5,6,1,8] [7,2,3,0] [7,8,3,0,0,6,1,2,5]) (.split 8 6 (.leaf [5,0,4] [7,1,8,6] [4,8,0,0,5,0,1,1,6]) (.split 8 7 (.leaf [5,0,4] [7,1,8] [4,8,0,0,5,0,0,1,7]) (.split 8 9 (.leaf [5,6,1,8,9,4] [7,2,3,0] [7,8,3,0,5,6,1,2,9,4]) (.split 8 10 (.leaf [5,0,4] [7,1,8,10,6] [4,8,0,0,5,0,1,1,10,0,6]) (.dead 8))))))))) (.split 3 1 (.leaf [5,0,4] [7,1,2,3] [4,2,3,1,5,0,0,1]) (.split 3 2 (.leaf [5,0,4] [7,1,2,3] [4,2,3,2,5,0,0,1]) (.split 3 5 (.split 6 2 (.leaf [5,0,1,8,3] [7,2,4,10,6] [1,8,4,5,10,0,2,2,3,0,6]) (.split 6 3 (.split 8 0 (.leaf [5,0,1,8] [7,2,3,4,10,6] [1,8,3,4,10,0,3,2,0,0,6]) (.split 8 1 (.leaf [5,0,1,8] [7,2,3,4,10,6] [1,8,3,4,10,0,3,2,1,0,6]) (.split 8 4 (.leaf [5,6,1,8,4] [7,2,3,9,0] [7,8,3,9,5,6,1,2,4]) (.split 8 5 (.leaf [5,0,1,8] [7,2,3,4,10,6] [1,8,3,4,10,0,3,2,5,0,6]) (.split 8 6 (.leaf [5,0,4] [7,1,8,6] [4,8,0,0,5,0,1,1,6]) (.split 8 7 (.leaf [5,0,4] [7,1,8] [4,8,0,0,5,0,0,1,7]) (.split 8 9 (.leaf [5,0,1,8,9] [7,2,3,4,10,6] [1,8,3,4,10,0,3,2,9,0,6]) (.split 8 10 (.leaf [5,0,4] [7,1,8,10,6] [4,8,0,0,5,0,1,1,10,0,6]) (.dead 8))))))))) (.split 6 4 (.leaf [5,0,1,8,3] [7,2,4,10,6] [1,8,4,5,10,0,4,2,3,0,6]) (.split 6 5 (.leaf [5,6] [7,1,2,3,9,0] [1,2,3,9,0,6,5,1]) (.split 6 7 (.leaf [5,0,1,8,3] [7,2,4,10,6] [1,8,4,5,10,0,7,2,3,0,6]) (.split 6 8 (.split 1 0 (.leaf [5,0,1] [7,2,3,4,10,6,8] [1,0,3,4,10,0,8,2,2,0,6]) (.split 1 3 (.leaf [5,0,1,3] [7,2,4,10,6,8] [1,3,4,5,10,0,8,2,2,0,6]) (.split 1 4 (.leaf [5,6,1,4] [7,2,3,9,0] [7,4,3,9,5,6,1,2]) (.split 1 5 (.leaf [5,0,1] [7,2,3,4,10,6,8] [1,5,3,4,10,0,8,2,2,0,6]) (.split 1 6 (.leaf [5,0,4] [7,1,6] [4,6,0,0,5,0,1,1]) (.split 1 7 (.leaf [5,0,4] [7,1] [4,7,0,0,5,0,0,1]) (.split 1 9 (.leaf [5,0,1,9] [7,2,3,4,10,6,8] [1,9,3,4,10,0,8,2,2,0,6]) (.split 1 10 (.leaf [5,0,4] [7,1,10,6] [4,10,0,0,5,0,1,1,0,0,6]) (.dead 1))))))))) (.split 6 9 (.leaf [5,0,1,8,3] [7,2,4,10,6,9] [1,8,4,5,10,0,9,2,3,4,6]) (.split 6 10 (.leaf [5,0,1,8,3] [7,2,4,10,6] [1,8,4,5,10,0,10,2,3,0,6]) (.dead 6))))))))) (.split 3 6 (.leaf [5,0,4] [7,1,2,3,6] [4,2,3,6,5,0,1,1]) (.split 3 7 (.leaf [5,0,4] [7,1,2,3] [4,2,3,7,5,0,0,1]) (.split 3 8 (.leaf [5,0,4] [7,1,2,3,8] [4,2,3,8,5,0,0,1,2]) (.split 3 10 (.leaf [5,0,4] [7,1,2,3,10,6] [4,2,3,10,5,0,1,1,0,0,6]) (.dead 3))))))))) (.split 5 8 (.leaf [5,8,3,9] [7,1,2,4,10,6] [0,2,4,9,10,8,1,1,3,5,6]) (.split 5 9 (.leaf [5,9] [7,1,2,3,4,10,6] [0,2,3,4,10,9,1,1,0,5,6]) (.split 5 10 (.leaf [5,10] [7,1,2,3,9,0] [1,2,3,9,0,10,0,1,0,0,5]) (.dead 5))))))))) (.split 2 6 (.leaf [5,0,4] [7,1,2,6] [4,2,6,0,5,0,1,1]) (.split 2 7 (.leaf [5,0,1,8,3,4] [7,2] [1,8,7,4,5,0,0,2,3]) (.split 2 8 (.leaf [5,0,4] [7,1,2,8] [4,2,8,0,5,0,0,1,2]) (.split 2 9 (.leaf [5,6,1,8,3,4] [7,2,9,0] [7,8,9,4,5,6,1,2,3]) (.split 2 10 (.leaf [5,0,4] [7,1,2,10,6] [4,2,10,0,5,0,1,1,0,0,6]) (.dead 2))))))))) (.split 9 1 (.leaf [5,0,4] [7,1,2,3,9] [4,2,3,9,5,0,0,1,0,1]) (.split 9 2 (.leaf [5,0,4] [7,1,2,3,9] [4,2,3,9,5,0,0,1,0,2]) (.split 9 3 (.leaf [5,0,4] [7,1,2,3,9] [4,2,3,9,5,0,0,1,0,3]) (.split 9 6 (.leaf [5,0,4] [7,1,2,3,9,6] [4,2,3,9,5,0,1,1,0,6]) (.split 9 7 (.leaf [5,0,4] [7,1,2,3,9] [4,2,3,9,5,0,0,1,0,7]) (.split 9 8 (.leaf [5,0,4] [7,1,2,3,9,8] [4,2,3,9,5,0,0,1,2,8]) (.split 9 10 (.leaf [5,0,4] [7,1,2,3,9,10,6] [4,2,3,9,5,0,1,1,0,10,6]) (.dead 9))))))))) (.split 0 5 (.leaf [5,0] [7,1,2,3,4,10,6] [5,2,3,4,10,0,1,1,0,0,6]) (.split 0 6 (.split 10 0 (.leaf [5,6,1,8,3,9] [7,2,4,10,0] [7,8,4,9,10,6,1,2,3,5]) (.split 10 1 (.leaf [5,0,6] [7,1,2,3,4,10] [6,2,3,4,10,0,0,1,0,0,1]) (.split 10 2 (.leaf [5,0,1,8,3,9] [7,2,4,10] [1,8,4,9,10,0,0,2,3,5,2]) (.split 10 3 (.leaf [5,0,6] [7,1,2,3,4,10] [6,2,3,4,10,0,0,1,0,0,3]) (.split 10 4 (.leaf [5,0,1,8,3,9] [7,2,4,10] [1,8,4,9,10,0,0,2,3,5,4]) (.split 10 7 (.leaf [5,0,1,8,3,9] [7,2,4,10] [1,8,4,9,10,0,0,2,3,5,7]) (.split 10 8 (.leaf [5,0,6] [7,1,2,3,4,10,8] [6,2,3,4,10,0,0,1,2,0,8]) (.split 10 9 (.leaf [5,0,6] [7,1,2,3,4,10,9] [6,2,3,4,10,0,0,1,0,4,9]) (.dead 10))))))))) (.split 0 8 (.leaf [5,0,8,3,9] [7,1,2,4,10,6] [8,2,4,9,10,0,1,1,3,5,6]) (.split 0 9 (.leaf [5,0,9] [7,1,2,3,4,10,6] [9,2,3,4,10,0,1,1,0,5,6]) (.split 0 10 (.split 4 0 (.leaf [5,6,1,8,3,9] [7,2,4,0] [7,8,4,9,0,6,1,2,3,5]) (.split 4 1 (.leaf [5,0,10] [7,1,2,3,4] [10,2,3,4,1,0,0,1,0,0,5]) (.split 4 2 (.leaf [5,0,1,8,3,9] [7,2,4] [1,8,4,9,2,0,0,2,3,5]) (.split 4 3 (.leaf [5,0,10] [7,1,2,3,4] [10,2,3,4,3,0,0,1,0,0,5]) (.split 4 6 (.leaf [5,0,10] [7,1,2,3,4,6] [10,2,3,4,6,0,1,1,0,0,5]) (.split 4 7 (.leaf [5,0,1,8,3,9] [7,2,4] [1,8,4,9,7,0,0,2,3,5]) (.split 4 8 (.leaf [5,0,10] [7,1,2,3,4,8] [10,2,3,4,8,0,0,1,2,0,5]) (.split 4 9 (.leaf [5,0,10] [7,1,2,3,4,9] [10,2,3,4,9,0,0,1,0,4,5]) (.dead 4))))))))) (.dead 0))))))))

set_option maxRecDepth 100000 in
theorem ok : chk 11 NN 5 7 cert [] [] = true := by decide +kernel

end PEqualNP.Outside.L_lib_28811

theorem PEqualNP.Outside.L_lib_28811 : let N : List (List ℕ) := [[1, 7], [2, 8], [3, 4], [4, 9], [5, 10], [0, 6], [0, 1], [1, 2], [2, 3], [4, 5], [5, 6]]
∀ M : List (List ℕ), M.length = 11 →
  (∀ v : ℕ, v < 11 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 7 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  exact PEqualNP.Outside.L_lib_28811.sound 11 PEqualNP.Outside.L_lib_28811.NN 5 7 PEqualNP.Outside.L_lib_28811.cert PEqualNP.Outside.L_lib_28811.ok
