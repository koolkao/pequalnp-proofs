import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_667

end PEqualNP.Outside.L_clb_667

theorem PEqualNP.Outside.L_clb_667 : ∀ (n l g g₀ L : ℕ) (A B : Fin L → Finset (Finset (Fin n))) (i : Fin L → Fin n),
  1 ≤ g₀ → g₀ ≤ g → l + g ≤ n →
  (∀ x y : Finset (Fin n), x.card = l → y.card = l + g → ∃ k : Fin L, x ∈ A k ∧ y ∈ B k) →
  (∀ k : Fin L, ∀ x ∈ A k, ∀ y ∈ B k, x.card = l → y.card = l + g → (x \ y).card = 1 →
    i k ∈ x ∧ i k ∉ y) →
  ∃ (A' B' : Fin L → Finset (Finset (Fin (n - (g - g₀))))) (i' : Fin L → Fin (n - (g - g₀))),
    (∀ x y : Finset (Fin (n - (g - g₀))), x.card = l → y.card = l + g₀ →
      ∃ k : Fin L, x ∈ A' k ∧ y ∈ B' k) ∧
    (∀ k : Fin L, ∀ x ∈ A' k, ∀ y ∈ B' k, x.card = l → y.card = l + g₀ → (x \ y).card = 1 →
      i' k ∈ x ∧ i' k ∉ y) := by
  classical
  intro n l g g₀ L A B i hpos hle hbound cover label
  let m := n - (g - g₀)
  have hm : m ≤ n := Nat.sub_le _ _
  have hsize : m + (g - g₀) = n := by dsimp [m]; omega
  let e : Fin m ↪ Fin n := Fin.castLEEmb hm
  let r (b : Fin n) : Fin m :=
    if h : b.val < m then ⟨b.val, h⟩ else ⟨0, by omega⟩
  have hr (a : Fin m) : r (e a) = a := by
    change (if h : a.val < m then (⟨a.val, h⟩ : Fin m) else _) = a
    simp only [a.isLt, dite_true]
  let pad (y : Finset (Fin m)) := (yᶜ.map e)ᶜ
  have hpad (y : Finset (Fin m)) (hy : y.card = l + g₀) :
      (pad y).card = l + g := by
    simp only [pad, Finset.card_compl, Fintype.card_fin, Finset.card_map, hy]
    omega
  refine ⟨fun k => Finset.univ.filter (fun x => x.map e ∈ A k),
    fun k => Finset.univ.filter (fun y => pad y ∈ B k), fun k => r (i k), ?_, ?_⟩
  · intro x y hx hy
    obtain ⟨k, hkx, hky⟩ := cover (x.map e) (pad y) (by simpa using hx) (hpad y hy)
    exact ⟨k, by simpa using hkx, by simpa using hky⟩
  · intro k x hx y hy hxc hyc hd
    have hd' : (x.map e \ pad y).card = 1 := by
      simpa only [pad, Finset.sdiff_eq_inter_compl, compl_compl, ← Finset.map_inter,
        Finset.card_map] using hd
    obtain ⟨hi, hj⟩ := label k (x.map e) (Finset.mem_filter.mp hx).2 (pad y)
      (Finset.mem_filter.mp hy).2 (by simpa using hxc) (hpad y hyc) hd'
    obtain ⟨a, ha, he⟩ := Finset.mem_map.mp hi
    change r (i k) ∈ x ∧ r (i k) ∉ y
    rw [← he, hr]
    refine ⟨ha, ?_⟩
    simpa only [← he, pad, Finset.mem_compl, Finset.mem_map', not_not] using hj
