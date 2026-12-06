import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29697

theorem splice {N : List (List ℕ)} {r s : ℕ → ℕ} {k l i j : ℕ}
    (hr : ∀ t, t < k → r (t + 1) ∈ N.getD (r t) [])
    (hs : ∀ t, t < l → s (t + 1) ∈ N.getD (s t) [])
    (hi : i ≤ k) (hj : j ≤ l) (meet : r i = s j) :
    ∃ (w : ℕ → ℕ) (m : ℕ), w 0 = r 0 ∧ w m = s l ∧
      ∀ t, t < m → w (t + 1) ∈ N.getD (w t) [] := by
  let w := fun t => if t < i then r t else s (j + (t - i))
  have left (t : ℕ) (ht : t ≤ i) : w t = r t := by
    rcases lt_or_eq_of_le ht with h | h
    · simp [w, h]
    · subst t
      simp [w, meet]
  have right (t : ℕ) (ht : i ≤ t) : w t = s (j + (t - i)) := by
    simp [w, Nat.not_lt_of_ge ht]
  refine ⟨w, i + (l - j), left 0 (Nat.zero_le _), ?_, ?_⟩
  · rw [right _ (by omega)]
    congr 1
    omega
  · intro t ht
    by_cases h : t < i
    · rw [left (t + 1) (by omega), left t (by omega)]
      exact hr t (by omega)
    · rw [right (t + 1) (by omega), right t (by omega)]
      rw [show j + (t + 1 - i) = (j + (t - i)) + 1 by omega]
      exact hs _ (by omega)

end PEqualNP.Outside.L_lib_29697

theorem PEqualNP.Outside.L_lib_29697 : ∀ (N : List (List ℕ)) (a a2 b b2 : ℕ),
  let Walk : ℕ → ℕ → (ℕ → ℕ) → ℕ → Prop := fun u v r k =>
    r 0 = u ∧ r k = v ∧ ∀ i : ℕ, i < k → r (i + 1) ∈ N.getD (r i) []
  (∃ (r : ℕ → ℕ) (k : ℕ), Walk a a2 r k) →
  (∃ (r : ℕ → ℕ) (k : ℕ), Walk b b2 r k) →
  (∀ (r : ℕ → ℕ) (k : ℕ) (r2 : ℕ → ℕ) (k2 : ℕ), Walk a a2 r k → Walk b b2 r2 k2 →
     ∃ i j : ℕ, i ≤ k ∧ j ≤ k2 ∧ r i = r2 j) →
  (∃ (r : ℕ → ℕ) (k : ℕ), Walk a b2 r k) ∧ (∃ (r : ℕ → ℕ) (k : ℕ), Walk b a2 r k) := by
  intro N a a2 b b2
  dsimp only
  rintro ⟨r, k, hr0, hrk, hr⟩ ⟨s, l, hs0, hsl, hs⟩ hinter
  obtain ⟨i, j, hi, hj, meet⟩ := hinter r k s l ⟨hr0, hrk, hr⟩ ⟨hs0, hsl, hs⟩
  constructor
  · simpa only [hr0, hsl] using PEqualNP.Outside.L_lib_29697.splice hr hs hi hj meet
  · simpa only [hs0, hrk] using PEqualNP.Outside.L_lib_29697.splice hs hr hj hi meet.symm
