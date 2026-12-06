import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_663

private def foldPos {b n : ℕ} (u : Fin (b * n)) : Fin n :=
  (finProdFinEquiv.symm u).2

private theorem countFold {b n : ℕ} (p : Fin n → Prop) [DecidablePred p] :
    (Finset.univ.filter (fun u : Fin (b * n) => p (foldPos u))).card =
      b * (Finset.univ.filter p).card := by
  calc
    _ = ((Finset.univ : Finset (Fin b)) ×ˢ (Finset.univ.filter p)).card := by
      apply Finset.card_equiv finProdFinEquiv.symm
      intro u
      simp [foldPos]
    _ = _ := by simp

end PEqualNP.Outside.L_clb_663

theorem PEqualNP.Outside.L_clb_663 : ∀ (k b s d : ℕ) (v : Fin s → (Fin d → ZMod 2)) (τ : Fin d → ZMod 2)
  (ℓ : Fin s → (Fin k × Fin (b * (k - 1))) × (Fin k × Fin (b * (k - 1)))),
  1 ≤ b →
  (∀ j : Fin s, (ℓ j).1.1 ≠ (ℓ j).2.1) →
  (∀ c : Fin k → Fin (b * (k - 1)),
    τ ∈ Submodule.span (ZMod 2) (Set.image v {j : Fin s |
      c (ℓ j).1.1 = (ℓ j).1.2 ∧ c (ℓ j).2.1 = (ℓ j).2.2})) →
  (∀ χ : Fin k × Fin (b * (k - 1)) → Fin (k - 1),
    (∀ (i : Fin k) (col : Fin (k - 1)),
      (Finset.univ.filter (fun u : Fin (b * (k - 1)) => χ (i, u) = col)).card = b) →
    τ ∉ Submodule.span (ZMod 2) (Set.image v {j : Fin s | χ (ℓ j).1 ≠ χ (ℓ j).2})) →
  ∃ (s' d' : ℕ) (v' : Fin s' → (Fin d' → ZMod 2)) (τ' : Fin d' → ZMod 2)
    (ℓ' : Fin s' → (Fin k × Fin (k - 1)) × (Fin k × Fin (k - 1))),
    s' ≤ s ∧ τ' ≠ 0 ∧
    (∀ j : Fin s', (ℓ' j).1.1 ≠ (ℓ' j).2.1) ∧
    (∀ c : Fin k → Fin (k - 1),
      τ' ∈ Submodule.span (ZMod 2) (Set.image v' {j : Fin s' |
        c (ℓ' j).1.1 = (ℓ' j).1.2 ∧ c (ℓ' j).2.1 = (ℓ' j).2.2})) ∧
    (∀ χ : Fin k × Fin (k - 1) → Fin (k - 1),
      (∀ (i : Fin k) (col : Fin (k - 1)),
        (Finset.univ.filter (fun u : Fin (k - 1) => χ (i, u) = col)).card = 1) →
      τ' ∉ Submodule.span (ZMod 2) (Set.image v' {j : Fin s' | χ (ℓ' j).1 ≠ χ (ℓ' j).2})) := by
  classical
  intro k b s d v τ ℓ hb hd ha hr
  let pr (x : Fin k × Fin (b * (k - 1))) := (x.1, PEqualNP.Outside.L_clb_663.foldPos x.2)
  let emb (u : Fin (k - 1)) := finProdFinEquiv ((⟨0, hb⟩ : Fin b), u)
  have hfold (u : Fin (k - 1)) : PEqualNP.Outside.L_clb_663.foldPos (emb u) = u := by
    simp [PEqualNP.Outside.L_clb_663.foldPos, emb]
  refine ⟨s, d, v, τ, fun j => (pr (ℓ j).1, pr (ℓ j).2), le_rfl, ?_, hd, ?_, ?_⟩
  · intro hz
    apply hr (fun x => PEqualNP.Outside.L_clb_663.foldPos x.2) ?_
    · rw [hz]
      exact Submodule.zero_mem _
    · intro i col
      have h : Finset.univ.filter (fun u : Fin (k - 1) => u = col) = {col} := by
        ext u
        simp
      exact (PEqualNP.Outside.L_clb_663.countFold (b := b) (fun u => u = col)).trans
        (by rw [h, Finset.card_singleton, Nat.mul_one])
  · intro c
    apply Submodule.span_mono (Set.image_mono ?_) (ha (fun i => emb (c i)))
    intro j hj
    obtain ⟨h₁, h₂⟩ := hj
    change c (ℓ j).1.1 = PEqualNP.Outside.L_clb_663.foldPos (ℓ j).1.2 ∧ c (ℓ j).2.1 = PEqualNP.Outside.L_clb_663.foldPos (ℓ j).2.2
    rw [← h₁, ← h₂]
    exact ⟨(hfold _).symm, (hfold _).symm⟩
  · intro χ hχ
    apply hr (fun x => χ (pr x))
    intro i col
    calc
      _ = b * (Finset.univ.filter (fun u => χ (i, u) = col)).card :=
        PEqualNP.Outside.L_clb_663.countFold (fun u => χ (i, u) = col)
      _ = _ := by rw [hχ, Nat.mul_one]
