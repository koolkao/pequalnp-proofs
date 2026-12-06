import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26498

def G : List (List ℕ) := [[1, 5], [2, 5], [3, 5], [0, 5], [1, 2, 3, 5], [0, 2, 3, 4]]
def sp : List ℕ := [1, 2, 3, 0]
def sq : List ℕ := [0, 0, 0, 0, 5, 4]
def S : List ℕ := [0, 1, 2, 3]
def T : List ℕ := [4, 5]

def p : ℕ → ℕ
  | 0 => 0
  | i + 1 => sp.getD (p i) 0

def q : ℕ → ℕ
  | 0 => 4
  | i + 1 => sq.getD (q i) 0

theorem p_mem : ∀ i, p i ∈ S := by
  have h0 : (0 : ℕ) ∈ S := by decide
  have hc : ∀ v ∈ S, sp.getD v 0 ∈ S := by decide
  intro i
  induction i with
  | zero => exact h0
  | succ k ih => exact hc _ ih

theorem q_mem : ∀ i, q i ∈ T := by
  have h0 : (4 : ℕ) ∈ T := by decide
  have hc : ∀ v ∈ T, sq.getD v 0 ∈ T := by decide
  intro i
  induction i with
  | zero => exact h0
  | succ k ih => exact hc _ ih

theorem p_arc (i : ℕ) : p (i + 1) ∈ G.getD (p i) [] := by
  have hc : ∀ v ∈ S, sp.getD v 0 ∈ G.getD v [] := by decide
  exact hc _ (p_mem i)

theorem q_arc (i : ℕ) : q (i + 1) ∈ G.getD (q i) [] := by
  have hc : ∀ v ∈ T, sq.getD v 0 ∈ G.getD v [] := by decide
  exact hc _ (q_mem i)

theorem disj (i j : ℕ) : p i ≠ q j := by
  have hc : ∀ v ∈ S, ∀ w ∈ T, v ≠ w := by decide
  exact hc _ (p_mem i) _ (q_mem j)

end PEqualNP.Outside.L_lib_26498

theorem PEqualNP.Outside.L_lib_26498 : let N : List (List ℕ) := [[1, 5], [2, 5], [3, 5], [0, 5], [1, 2, 3, 5], [0, 2, 3, 4]]
∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 4 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  exact ⟨PEqualNP.Outside.L_lib_26498.p, PEqualNP.Outside.L_lib_26498.q, rfl, rfl,
    fun i => ⟨PEqualNP.Outside.L_lib_26498.p_arc i, PEqualNP.Outside.L_lib_26498.q_arc i⟩, PEqualNP.Outside.L_lib_26498.disj⟩
