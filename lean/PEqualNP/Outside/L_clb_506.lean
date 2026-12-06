import PEqualNP.Defs


namespace PEqualNP.Outside.L_clb_506

private theorem product_span {A B D : Type*}
    [AddCommGroup A] [Module (ZMod 2) A] [AddCommGroup B] [Module (ZMod 2) B]
    [AddCommGroup D] [Module (ZMod 2) D] (L : A × B →ₗ[ZMod 2] D) (X : Set A) (Y : Set B) :
    Submodule.span (ZMod 2) ((fun a => L (a, 0)) '' X ∪ (fun b => L (0, b)) '' Y) =
      ((Submodule.span (ZMod 2) X).prod (Submodule.span (ZMod 2) Y)).map L := by
  let p := LinearMap.inl (ZMod 2) A B
  let q := LinearMap.inr (ZMod 2) A B
  change Submodule.span (ZMod 2) ((L.comp p) '' X ∪ (L.comp q) '' Y) = _
  rw [Submodule.span_union, ← Submodule.map_span, ← Submodule.map_span]
  apply le_antisymm
  · apply sup_le
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨(x, 0), ⟨hx, Submodule.zero_mem _⟩, rfl⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨(0, y), ⟨Submodule.zero_mem _, hy⟩, rfl⟩
  · rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    apply Submodule.mem_sup.mpr
    exact ⟨L (p x), ⟨x, hx, rfl⟩, L (q y), ⟨y, hy, rfl⟩, by rw [← L.map_add]; simp [p, q]⟩

end PEqualNP.Outside.L_clb_506

theorem PEqualNP.Outside.L_clb_506 : ∀ (a a' d₁ d₂ : ℕ) (v : Fin a → (Fin d₁ → ZMod 2)) (v₀ t : Fin d₁ → ZMod 2)
  (u : Fin a' → (Fin d₂ → ZMod 2)) (s : Fin d₂ → ZMod 2),
  ∃ (d : ℕ) (w : Fin a → (Fin d → ZMod 2)) (w' : Fin a' → (Fin d → ZMod 2)) (τ : Fin d → ZMod 2),
    ∀ (z : Fin a → Bool) (z' : Fin a' → Bool),
      τ ∈ Submodule.span (ZMod 2)
          (Set.image w {j : Fin a | z j = true} ∪ Set.image w' {j : Fin a' | z' j = true}) ↔
        t ∈ Submodule.span (ZMod 2)
          (Set.image v {j : Fin a | z j = true} ∪
            {y : Fin d₁ → ZMod 2 | y = v₀ ∧
              s ∈ Submodule.span (ZMod 2) (Set.image u {j : Fin a' | z' j = true})}) := by
  classical
  intro a a' d₁ d₂ v v₀ t u s
  let A := Fin d₁ → ZMod 2
  let B := Fin d₂ → ZMod 2
  let K := Submodule.span (ZMod 2) ({(v₀, s)} : Set (A × B))
  let b := Module.finBasis (ZMod 2) ((A × B) ⧸ K)
  let L := b.equivFun.toLinearMap.comp K.mkQ
  refine ⟨_, fun j => L (v j, 0), fun j => L (0, u j), L (t, 0), ?_⟩
  intro z z'
  let X := Set.image v {j | z j = true}
  let Y := Set.image u {j | z' j = true}
  let P := Submodule.span (ZMod 2) X
  let Q := Submodule.span (ZMod 2) Y
  let T := Submodule.span (ZMod 2) (X ∪ {y | y = v₀ ∧ s ∈ Q})
  have hspan := PEqualNP.Outside.L_clb_506.product_span L X Y
  simp only [X, Y, Set.image_image] at hspan
  rw [hspan]
  change L (t, 0) ∈ (P.prod Q).map L ↔ t ∈ T
  constructor
  · rintro ⟨⟨p, q⟩, ⟨hp, hq⟩, he⟩
    have he' : K.mkQ (p, q) = K.mkQ (t, 0) := b.equivFun.injective he
    have hmem : (p, q) - (t, 0) ∈ K := (Submodule.Quotient.eq K).mp he'
    obtain ⟨e, heq⟩ := Submodule.mem_span_singleton.mp hmem
    have h₁ : e • v₀ = p - t := congrArg Prod.fst heq
    have h₂ : e • s = q := by simpa using congrArg Prod.snd heq
    have hP : P ≤ T := Submodule.span_mono Set.subset_union_left
    by_cases hz : e = 0
    · subst e
      rw [zero_smul] at h₁
      exact sub_eq_zero.mp h₁.symm ▸ hP hp
    · have hs : s ∈ Q := by
        have h := Q.smul_mem e⁻¹ (h₂ ▸ hq : e • s ∈ Q)
        simpa [smul_smul, hz] using h
      have hv : v₀ ∈ T := Submodule.subset_span (Or.inr ⟨rfl, hs⟩)
      have ht := T.sub_mem (hP hp) (T.smul_mem e hv)
      rwa [h₁, sub_sub_cancel] at ht
  · intro ht
    let N := (P.prod Q).map L
    let l := L.comp (LinearMap.inl (ZMod 2) A B)
    have hle : T ≤ N.comap l := by
      apply Submodule.span_le.mpr
      rintro y (hy | ⟨hy, hs⟩)
      · exact ⟨(y, 0), ⟨Submodule.subset_span hy, Q.zero_mem⟩, rfl⟩
      · subst y
        refine ⟨(0, -s), ⟨P.zero_mem, Q.neg_mem hs⟩, ?_⟩
        apply congrArg b.equivFun
        apply (Submodule.Quotient.eq K).mpr
        change ((0 : A), -s) - (v₀, 0) ∈ K
        have hg : (v₀, s) ∈ K := Submodule.subset_span (Set.mem_singleton _)
        simpa [Prod.mk_sub_mk] using K.neg_mem hg
    exact hle ht
