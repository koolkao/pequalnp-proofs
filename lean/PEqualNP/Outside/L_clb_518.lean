import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_518

private theorem binary (c : ZMod 2) : c = 0 ∨ c = 1 := by
  revert c
  decide

private def form {d : ℕ} (w : Fin d → ZMod 2) :=
  dotProductBilin (ZMod 2) (ZMod 2) w

private theorem coords {d : ℕ} (p : Module.Dual (ZMod 2) (Fin d → ZMod 2))
    (u : Fin d → ZMod 2) :
    ∑ i, p (Pi.basisFun (ZMod 2) (Fin d) i) * u i = p u := by
  have h := congrArg p ((Pi.basisFun (ZMod 2) (Fin d)).sum_repr u)
  simpa [map_sum, Pi.basisFun_repr, mul_comm] using h

private theorem fibreBound {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    [Module.Finite (ZMod 2) V] [Fintype (Module.Dual (ZMod 2) V)] (t : V) :
    (Finset.univ.filter (fun p : Module.Dual (ZMod 2) V => p t = 1)).card ≤
      2 ^ (Module.finrank (ZMod 2) V - 1) := by
  classical
  let E := Module.Dual.eval (ZMod 2) V t
  let F := Finset.univ.filter (fun p : Module.Dual (ZMod 2) V => p t = 1)
  change F.card ≤ _
  by_cases h : F.Nonempty
  · obtain ⟨p, hp⟩ := h
    have hp' : E p = 1 := (Finset.mem_filter.mp hp).2
    have hr : E.range = ⊤ := LinearMap.range_eq_top.mpr (by
      intro c
      rcases binary c with rfl | rfl
      · exact ⟨0, map_zero E⟩
      · exact ⟨p, hp'⟩)
    have dim := E.finrank_range_add_finrank_ker
    rw [hr] at dim
    simp [Subspace.dual_finrank_eq] at dim
    let inj (q : F) : E.ker := ⟨q.val - p, by
      have hq : E q.val = 1 := (Finset.mem_filter.mp q.property).2
      exact LinearMap.mem_ker.mpr (by rw [map_sub, hq, hp', sub_self])⟩
    have hinj : Function.Injective inj := by
      intro q r he
      exact Subtype.ext (sub_left_inj.mp (congrArg Subtype.val he))
    let _ := Fintype.ofFinite E.ker
    have hc := Fintype.card_le_of_injective inj hinj
    rw [Fintype.card_coe, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card] at hc
    have hd : Module.finrank (ZMod 2) E.ker = Module.finrank (ZMod 2) V - 1 := by omega
    simpa [hd] using hc
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

end PEqualNP.Outside.L_clb_518

theorem PEqualNP.Outside.L_clb_518 : ∀ (a d : ℕ) (v : Fin a → (Fin d → ZMod 2)) (t : Fin d → ZMod 2),
  (∀ z : Fin a → Bool,
    t ∈ Submodule.span (ZMod 2) (Set.image v {j : Fin a | z j = true}) ↔
      ∀ w : Fin d → ZMod 2, ∑ i : Fin d, w i * t i = 1 →
        ∃ j : Fin a, z j = true ∧ ∑ i : Fin d, w i * v j i = 1) ∧
  (t ∈ Submodule.span (ZMod 2) (Set.range v) →
    ((Finset.univ.filter (fun w : Fin d → ZMod 2 => ∑ i : Fin d, w i * t i = 1)).image
        (fun w : Fin d → ZMod 2 => Finset.univ.filter (fun j : Fin a => ∑ i : Fin d, w i * v j i = 1))).card ≤
      2 ^ (Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range v)) - 1)) := by
  open PEqualNP.Outside.L_clb_518 in
  classical
  intro a d v t
  constructor
  · intro z
    constructor
    · intro ht w hw
      by_contra hn
      have hk : Submodule.span (ZMod 2) (Set.image v {j | z j = true}) ≤
          (form w).ker := by
        apply Submodule.span_le.mpr
        rintro _ ⟨j, hj, rfl⟩
        apply LinearMap.mem_ker.mpr
        exact (binary _).resolve_right (fun hv => hn ⟨j, hj, hv⟩)
      have hz := LinearMap.mem_ker.mp (hk ht)
      change ∑ i, w i * t i = 0 at hz
      exact zero_ne_one (hz.symm.trans hw)
    · intro hall
      by_contra hn
      obtain ⟨p, hp, hk⟩ := Submodule.exists_le_ker_of_notMem hn
      obtain ⟨j, hj, he⟩ := hall (fun i => p (Pi.basisFun (ZMod 2) (Fin d) i))
        ((coords p t).trans ((binary _).resolve_left hp))
      have hz : p (v j) = 0 := LinearMap.mem_ker.mp (hk
        (Submodule.subset_span ⟨j, hj, rfl⟩))
      rw [coords, hz] at he
      exact zero_ne_one he
  · intro ht
    let U := Submodule.span (ZMod 2) (Set.range v)
    let u : U := ⟨t, ht⟩
    let b (j : Fin a) : U := ⟨v j, Submodule.subset_span ⟨j, rfl⟩⟩
    let _ : Finite (Module.Dual (ZMod 2) U) :=
      Finite.of_injective (fun p : Module.Dual (ZMod 2) U => (p : U → ZMod 2))
        DFunLike.coe_injective
    let _ := Fintype.ofFinite (Module.Dual (ZMod 2) U)
    let F := Finset.univ.filter (fun p : Module.Dual (ZMod 2) U => p u = 1)
    let clause (p : Module.Dual (ZMod 2) U) := Finset.univ.filter (fun j => p (b j) = 1)
    apply le_trans (Finset.card_le_card (t := F.image clause) ?_)
    · exact Finset.card_image_le.trans (fibreBound u)
    · intro c hc
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hc
      exact Finset.mem_image.mpr ⟨(form w).domRestrict U,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩, rfl⟩
