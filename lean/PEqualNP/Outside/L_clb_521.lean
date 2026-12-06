import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_521

end PEqualNP.Outside.L_clb_521

theorem PEqualNP.Outside.L_clb_521 : ∀ (n l : ℕ) (f g : (Fin n → Bool) → Bool),
  (∀ x y : Fin n → Bool, (∀ i : Fin n, x i ≤ y i) → g x ≤ g y) →
  (∀ x : Fin n → Bool, f x = true → ∃ y : Fin n → Bool, (∀ i : Fin n, y i ≤ x i) ∧
    (Finset.univ.filter (fun i : Fin n => y i = true)).card = l ∧ f y = true) →
  (∀ x : Fin n → Bool, (Finset.univ.filter (fun i : Fin n => x i = true)).card = l → g x = f x) →
  (∀ x : Fin n → Bool,
    (decide (l ≤ (Finset.univ.filter (fun i : Fin n => x i = true)).card) && g x) ≤ f x) →
  ∀ x : Fin n → Bool,
    (decide (l ≤ (Finset.univ.filter (fun i : Fin n => x i = true)).card) && g x) = f x := by
  intro n l f g hm hw he hb x
  apply le_antisymm (hb x)
  cases hx : f x with
  | false => simp
  | true =>
    obtain ⟨y, hy, hcard, hfy⟩ := hw x hx
    have hg := hm y x hy
    rw [he y hcard, hfy] at hg
    have hle : l ≤ (Finset.univ.filter (fun i : Fin n => x i = true)).card := by
      rw [← hcard]
      apply Finset.card_le_card
      intro i hi
      have h := hy i
      rw [(Finset.mem_filter.mp hi).2] at h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa only [Bool.le_iff_imp, true_implies, eq_self] using h⟩
    simpa [hle] using hg
