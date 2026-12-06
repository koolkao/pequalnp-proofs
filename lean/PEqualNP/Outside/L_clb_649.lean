import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_649

private theorem binary (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem sum_rep {α : Type} {d : ℕ} (v : α → Fin d → ZMod 2) (s : Set α)
    (t : Fin d → ZMod 2) (ht : t ∈ Submodule.span (ZMod 2) (v '' s)) :
    ∃ A : Finset α, (∀ e ∈ A, e ∈ s) ∧ ∑ e ∈ A, v e = t := by
  classical
  obtain ⟨B, hB, a, ha⟩ := (Submodule.mem_span_image_iff_exists_fun (ZMod 2)).mp ht
  let C := Finset.univ.filter (fun i : B => a i = 1)
  refine ⟨C.map (Function.Embedding.subtype _), ?_, ?_⟩
  · intro e he
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp he
    exact hB i.property
  · rw [Finset.sum_map]
    change ∑ i ∈ C, v i.val = t
    rw [← ha, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    rcases binary (a i) with h | h <;> simp [h]

private theorem count_inter {α : Type} [DecidableEq α] (A B : Finset α) :
    (∑ i ∈ A, if i ∈ B then (1 : ZMod 2) else 0) = (A ∩ B).card := by
  rw [Finset.sum_ite_mem A B (fun _ => (1 : ZMod 2))]
  simp

end PEqualNP.Outside.L_clb_649

theorem PEqualNP.Outside.L_clb_649 : ∀ (q c : ℕ) (U : Set (Finset (Fin q))) (X : Set (Fin q → Fin c)),
  (∃ (d : ℕ) (v : Fin q × Fin q → (Fin d → ZMod 2)) (t : Fin d → ZMod 2),
      (∀ K ∈ U, t ∈ Submodule.span (ZMod 2)
        (Set.image v {e : Fin q × Fin q | e.1 < e.2 ∧ e.1 ∈ K ∧ e.2 ∈ K})) ∧
      ∀ χ ∈ X, t ∉ Submodule.span (ZMod 2)
        (Set.image v {e : Fin q × Fin q | e.1 < e.2 ∧ χ e.1 ≠ χ e.2})) ↔
    (∃ (S : Finset (Fin q) → Finset (Fin q × Fin q)) (E : (Fin q → Fin c) → Finset (Fin q × Fin q)),
      (∀ K ∈ U, ∀ e ∈ S K, e.1 < e.2 ∧ e.1 ∈ K ∧ e.2 ∈ K) ∧
      (∀ χ ∈ X, ∀ e ∈ E χ, e.1 < e.2 ∧ χ e.1 = χ e.2) ∧
      ∀ K ∈ U, ∀ χ ∈ X, Odd (S K ∩ E χ).card) := by
  classical
  intro q c U X
  constructor
  · rintro ⟨d, v, t, hU, hX⟩
    have hs := fun K (hK : K ∈ U) => L_clb_649.sum_rep v _ t (hU K hK)
    choose! S hS hsum using hs
    have hf := fun χ (hχ : χ ∈ X) => Submodule.exists_le_ker_of_notMem (hX χ hχ)
    choose! f hft hker using hf
    let E := fun χ => Finset.univ.filter (fun e : Fin q × Fin q => e.1 < e.2 ∧ f χ (v e) = 1)
    refine ⟨S, E, hS, ?_, ?_⟩
    · intro χ hχ e he
      obtain ⟨hlt, hone⟩ := (Finset.mem_filter.mp he).2
      refine ⟨hlt, ?_⟩
      by_contra hne
      have hz : f χ (v e) = 0 := hker χ hχ (Submodule.subset_span ⟨e, ⟨hlt, hne⟩, rfl⟩)
      exact one_ne_zero (hone.symm.trans hz)
    · intro K hK χ hχ
      apply ZMod.natCast_eq_one_iff_odd.mp
      rw [← L_clb_649.count_inter]
      calc
        _ = ∑ e ∈ S K, f χ (v e) := by
          apply Finset.sum_congr rfl
          intro e he
          have hlt := (hS K hK e he).1
          rcases L_clb_649.binary (f χ (v e)) with h | h <;> simp [E, h, hlt]
        _ = f χ t := by rw [← hsum K hK, map_sum]
        _ = 1 := (L_clb_649.binary _).resolve_left (hft χ hχ)
  · rintro ⟨S, E, hS, hE, ho⟩
    let n := Fintype.card (Fin q → Fin c)
    let b : (Fin q → Fin c) ≃ Fin n := Fintype.equivFin _
    let t := fun i : Fin n => if b.symm i ∈ X then (1 : ZMod 2) else 0
    let v := fun (e : Fin q × Fin q) (i : Fin n) =>
      if b.symm i ∈ X then (if e ∈ E (b.symm i) then (1 : ZMod 2) else 0) else 0
    refine ⟨n, v, t, ?_, ?_⟩
    · intro K hK
      have ht : ∑ e ∈ S K, v e = t := by
        funext i
        rw [Finset.sum_apply]
        by_cases hx : b.symm i ∈ X
        · simpa [v, t, hx, L_clb_649.count_inter] using
            (ZMod.natCast_eq_one_iff_odd.mpr (ho K hK _ hx))
        · simp [v, t, hx]
      rw [← ht]
      exact Submodule.sum_mem _ fun e he => Submodule.subset_span ⟨e, hS K hK e he, rfl⟩
    · intro χ hχ ht
      let p : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 := LinearMap.proj (b χ)
      have hz : t ∈ p.ker := by
        apply Submodule.span_le.mpr _ ht
        rintro _ ⟨e, he, rfl⟩
        have hm : e ∉ E χ := fun h => he.2 (hE χ hχ e h).2
        change v e (b χ) = 0
        simp [v, hχ, hm]
      change t (b χ) = 0 at hz
      simp [t, hχ] at hz
