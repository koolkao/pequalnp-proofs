import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_632 : ∀ (n l g : ℕ) (A B : Finset (Finset (Fin n))) (i : Fin n),
  (∀ x ∈ A, ∀ y ∈ B, x.card = l → y.card = l + g → (x \ y).card = 1 → i ∈ x ∧ i ∉ y) →
  (∀ x ∈ A.filter (fun x : Finset (Fin n) => i ∉ x), ∀ y ∈ B,
    x.card = l → y.card = l + g → (x \ y).card ≠ 1) ∧
  (∀ x ∈ A.filter (fun x : Finset (Fin n) => i ∈ x), ∀ y ∈ B.filter (fun y : Finset (Fin n) => i ∈ y),
    x.card = l → y.card = l + g → (x \ y).card ≠ 1) ∧
  (∀ x ∈ A, ∀ y ∈ B, x ⊆ y →
    x ∈ A.filter (fun x : Finset (Fin n) => i ∉ x) ∨
    (x ∈ A.filter (fun x : Finset (Fin n) => i ∈ x) ∧ y ∈ B.filter (fun y : Finset (Fin n) => i ∈ y))) := by
  intro n l g A B i h
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy hxl hyl hone
    obtain ⟨hxA, hi⟩ := Finset.mem_filter.mp hx
    exact hi (h x hxA y hy hxl hyl hone).1
  · intro x hx y hy hxl hyl hone
    obtain ⟨hyB, hi⟩ := Finset.mem_filter.mp hy
    exact (h x (Finset.mem_filter.mp hx).1 y hyB hxl hyl hone).2 hi
  · intro x hx y hy hsub
    by_cases hi : i ∈ x
    · exact Or.inr ⟨Finset.mem_filter.mpr ⟨hx, hi⟩, Finset.mem_filter.mpr ⟨hy, hsub hi⟩⟩
    · exact Or.inl (Finset.mem_filter.mpr ⟨hx, hi⟩)
