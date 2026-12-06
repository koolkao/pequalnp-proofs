import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_515

theorem coeff {F I E : Type} [Field F] [Fintype I] [AddCommGroup E] [Module F E]
    (v : I → E) (S : Set I) (τ : E) (h : τ ∈ Submodule.span F (v '' S)) :
    ∃ a : I → F, (∀ i, i ∉ S → a i = 0) ∧ ∑ i, a i • v i = τ := by
  classical
  obtain ⟨u, hu, c, hc⟩ := (Submodule.mem_span_image_iff_exists_fun F).mp h
  let a (i : I) : F := if hi : i ∈ u then c ⟨i, hi⟩ else 0
  refine ⟨a, fun i hi => by
    show (if hi : i ∈ u then c ⟨i, hi⟩ else 0) = 0
    rw [dite_eq_right_iff]
    intro h
    exact absurd (hu h) hi, ?_⟩
  calc
    ∑ i, a i • v i = ∑ i ∈ u, a i • v i := (Finset.sum_subset (Finset.subset_univ _) (by
      intro i _ hi
      simp [a, hi])).symm
    _ = ∑ i : u, a i • v i := (Finset.sum_coe_sort u _).symm
    _ = τ := by simpa [a] using hc

theorem separate {F I E : Type} [Field F] [AddCommGroup E] [Module F E]
    (v : I → E) (S : Set I) (τ : E) (h : τ ∉ Submodule.span F (v '' S)) :
    ∃ f : E →ₗ[F] F, f τ = 1 ∧ ∀ i ∈ S, f (v i) = 0 := by
  obtain ⟨f, hf, hτ⟩ := LinearMap.exists_extend_of_notMem 0 h (1 : F)
  refine ⟨f, hτ, fun i hi => ?_⟩
  exact LinearMap.congr_fun hf ⟨v i, Submodule.subset_span ⟨i, hi, rfl⟩⟩

theorem rankAdd {F m n : Type} [Field F] [Fintype m] [Fintype n] (A B : Matrix m n F) :
    (A+B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  have h := Submodule.finrank_mono (LinearMap.range_add_le A.mulVecLin B.mulVecLin)
  have h' := Submodule.finrank_sup_add_finrank_inf_eq A.mulVecLin.range B.mulVecLin.range
  omega

theorem rankSum {F m n I : Type} [Field F] [Fintype m] [Fintype n] (T : I → Matrix m n F)
    (ρ : ℕ) (h : ∀ j, (T j).rank ≤ ρ) (u : Finset I) :
    (∑ j ∈ u, T j).rank ≤ u.card * ρ := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | @insert i u hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.succ_mul]
    exact (rankAdd _ _).trans (by simpa [Nat.add_comm] using Nat.add_le_add (h i) ih)

end PEqualNP.Outside.L_clb_515

theorem PEqualNP.Outside.L_clb_515 : ∀ (F : Type) [Field F] (k b s d ρ : ℕ) (v : Fin s → (Fin d → F)) (τ : Fin d → F)
  (ℓ : Fin s → (Fin k × Fin (b * (k - 1))) × (Fin k × Fin (b * (k - 1))))
  (U : Finset (Fin k → Fin (b * (k - 1)))) (V : Finset (Fin k × Fin (b * (k - 1)) → Fin (k - 1)))
  (A : (Fin k → Fin (b * (k - 1))) → (Fin k × Fin (b * (k - 1)) → Fin (k - 1)) → F),
  (∀ j : Fin s, (ℓ j).1.1 ≠ (ℓ j).2.1) →
  (∀ c ∈ U, τ ∈ Submodule.span F (Set.image v {j : Fin s |
      c (ℓ j).1.1 = (ℓ j).1.2 ∧ c (ℓ j).2.1 = (ℓ j).2.2})) →
  (∀ χ ∈ V, τ ∉ Submodule.span F (Set.image v {j : Fin s | χ (ℓ j).1 ≠ χ (ℓ j).2})) →
  (∀ e : (Fin k × Fin (b * (k - 1))) × (Fin k × Fin (b * (k - 1))), e.1.1 ≠ e.2.1 →
    (Matrix.of (fun (c : U) (χ : V) =>
      if c.1 e.1.1 = e.1.2 ∧ c.1 e.2.1 = e.2.2 ∧ χ.1 e.1 = χ.1 e.2 then A c.1 χ.1 else 0)).rank ≤ ρ) →
  (Matrix.of (fun (c : U) (χ : V) => A c.1 χ.1)).rank ≤ s * ρ := by
  classical
  intro F _ k b s d ρ v τ ℓ U V A hℓ hU hV hR
  choose a ha hsum using fun c : U =>
    PEqualNP.Outside.L_clb_515.coeff v _ τ (hU c c.property)
  choose f hf hz using fun χ : V =>
    PEqualNP.Outside.L_clb_515.separate v _ τ (hV χ χ.property)
  let R (j : Fin s) := Matrix.of (fun (c : U) (χ : V) =>
    if c.1 (ℓ j).1.1 = (ℓ j).1.2 ∧ c.1 (ℓ j).2.1 = (ℓ j).2.2 ∧ χ.1 (ℓ j).1 = χ.1 (ℓ j).2
    then A c χ else 0)
  let T (j : Fin s) := Matrix.diagonal (fun c => a c j) * R j *
    Matrix.diagonal (fun χ => f χ (v j))
  have hT (j : Fin s) : (T j).rank ≤ ρ :=
    (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans (hR (ℓ j) (hℓ j)))
  have heq : Matrix.of (fun (c : U) (χ : V) => A c χ) = ∑ j, T j := by
    ext c χ
    have he := congrArg (f χ) (hsum c)
    simp only [map_sum, map_smul, smul_eq_mul, hf] at he
    rw [Matrix.of_apply, Matrix.sum_apply]
    calc
      A c χ = (∑ j, a c j * f χ (v j)) * A c χ := by rw [he, one_mul]
      _ = _ := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        simp only [T, R, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply]
        by_cases hc : c.1 (ℓ j).1.1 = (ℓ j).1.2 ∧ c.1 (ℓ j).2.1 = (ℓ j).2.2
        · by_cases hχ : χ.1 (ℓ j).1 = χ.1 (ℓ j).2
          · simp [hc.1, hc.2, hχ, mul_right_comm]
          · simp [hz χ j hχ]
        · simp [ha c j hc]
  rw [heq]
  simpa using PEqualNP.Outside.L_clb_515.rankSum T ρ hT Finset.univ
