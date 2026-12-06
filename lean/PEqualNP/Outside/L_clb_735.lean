import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_735

end PEqualNP.Outside.L_clb_735

theorem PEqualNP.Outside.L_clb_735 : ∀ (n l g : ℕ) (f : Finset (Fin n) → Prop) (P N x y : Finset (Fin n)), 1 ≤ g →
  (∀ s s' : Finset (Fin n), s ⊆ s' → l ≤ s.card → s'.card ≤ l + g → f s → f s') →
  P ⊆ x → Disjoint N x →
  (∀ u : Finset (Fin n), l ≤ u.card → u.card ≤ l + g → P ⊆ u → Disjoint N u → f u) →
  x.card = l → y.card = l + g → f x → ¬ f y → (x \ y).card = 1 → (y ∩ N).card ≤ g →
  P \ y = x \ y := by
  intro n l g f P N x y _ hm hPx hNx ht _ hy _ hfy hdiff hN
  classical
  have hnot : ¬ P ⊆ y := by
    intro hPy
    have hsub : y \ N ⊆ y := Finset.sdiff_subset
    have hcount := Finset.card_sdiff_add_card_inter y N
    have hlo : l ≤ (y \ N).card := by omega
    have hhi := Finset.card_le_card hsub
    have hP : P ⊆ y \ N := by
      intro a ha
      exact Finset.mem_sdiff.mpr ⟨hPy ha, fun hn => Finset.disjoint_left.mp hNx hn (hPx ha)⟩
    have hd : Disjoint N (y \ N) := Finset.disjoint_left.mpr fun _ hn ha =>
      (Finset.mem_sdiff.mp ha).2 hn
    exact hfy (hm _ _ hsub hlo hy.le (ht _ hlo (hhi.trans hy.le) hP hd))
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hdiff
  have hex : ∃ b ∈ P, b ∉ y := by
    by_contra! h
    exact hnot (fun _ hb => h _ hb)
  obtain ⟨b, hb, hby⟩ := hex
  have hb' : b ∈ x \ y := Finset.mem_sdiff.mpr ⟨hPx hb, hby⟩
  have hba : b = a := Finset.mem_singleton.mp (ha ▸ hb')
  apply Finset.Subset.antisymm
  · intro c hc
    obtain ⟨hp, hn⟩ := Finset.mem_sdiff.mp hc
    exact Finset.mem_sdiff.mpr ⟨hPx hp, hn⟩
  · intro c hc
    have hca : c = a := Finset.mem_singleton.mp (ha ▸ hc)
    exact hca.symm ▸ hba ▸ Finset.mem_sdiff.mpr ⟨hb, hby⟩
