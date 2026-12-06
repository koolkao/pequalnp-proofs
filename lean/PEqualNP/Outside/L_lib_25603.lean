import Mathlib.Tactic
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25603

abbrev Edge (k : ℕ) := Finset (Fin k)

noncomputable def beh {k : ℕ} (q s : ℕ) (G : Finset (Edge k)) :
    Finset (Edge k × (Fin k → Fin q)) := by
  classical
  exact Finset.univ.filter fun t =>
    t.1.card ≤ s ∧ ∀ U ∈ G, ((U \ t.1).image t.2) ≠ Finset.univ

abbrev edges (k q : ℕ) := (Finset.univ : Edge k).powersetCard q

theorem mem_edges {k q : ℕ} {A : Edge k} : A ∈ edges k q ↔ A.card = q := by
  simp [edges]

theorem witness {k q : ℕ} {U E : Edge k} {c : Fin k → Fin q}
    (h : (U \ E).image c = Finset.univ) :
    ∃ A ⊆ U, A.card = q ∧ (A \ E).image c = Finset.univ := by
  classical
  have hv (i : Fin q) : ∃ x ∈ U \ E, c x = i := by
    apply Finset.mem_image.mp
    simp [h]
  choose f hf hcf using hv
  let A := Finset.univ.image f
  have hi : Function.Injective f := fun i j hij => by simpa [hcf] using congrArg c hij
  have ha {x} (hx : x ∈ A) : x ∈ U \ E := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact hf i
  refine ⟨A, fun x hx => (Finset.mem_sdiff.mp (ha hx)).1, ?_, ?_⟩
  · simp [A, Finset.card_image_of_injective _ hi]
  · apply Finset.eq_univ_of_forall
    intro i
    exact Finset.mem_image.mpr ⟨f i, Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ (by simp),
      (Finset.mem_sdiff.mp (hf i)).2⟩, hcf i⟩

theorem rainbow_mono {k q : ℕ} {A U E : Edge k} {c : Fin k → Fin q}
    (h : A ⊆ U) (ha : (A \ E).image c = Finset.univ) :
    (U \ E).image c = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro i
  have hi : i ∈ (A \ E).image c := by simp [ha]
  exact Finset.image_subset_image (Finset.sdiff_subset_sdiff_left _ h) hi

theorem normalize {k q s : ℕ} (G : Finset (Edge k)) :
    ∃ H ∈ (edges k q).powerset, beh q s G = beh q s H := by
  classical
  let H := (edges k q).filter fun A => ∃ U ∈ G, A ⊆ U
  refine ⟨H, Finset.mem_powerset.mpr (Finset.filter_subset ..), ?_⟩
  ext ⟨E,c⟩
  simp only [beh, Finset.mem_filter, Finset.mem_univ, true_and]
  apply and_congr_right
  intro _
  constructor
  · intro hg A ha hr
    obtain ⟨U, hu, hs⟩ := (Finset.mem_filter.mp ha).2
    exact hg U hu (rainbow_mono hs hr)
  · intro hh U hu hr
    obtain ⟨A, hA, hcard, hcov⟩ := witness hr
    exact hh A (Finset.mem_filter.mpr ⟨mem_edges.mpr hcard, U, hu, hA⟩) hcov

theorem image_eq {k q s : ℕ} :
    Finset.univ.image (beh (k := k) q s) = (edges k q).powerset.image (beh q s) := by
  classical
  apply Finset.Subset.antisymm _ (Finset.image_subset_image (Finset.subset_univ _))
  intro a ha
  obtain ⟨G, _, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨H, hH, h⟩ := normalize (q := q) (s := s) G
  exact Finset.mem_image.mpr ⟨H, hH, h.symm⟩

theorem isolate {k q s : ℕ} (hq : 0 < q) (hs : k ≤ s + q)
    (A : Edge k) (hA : A.card = q) :
    ∃ t : Edge k × (Fin k → Fin q), ∀ H ∈ (edges k q).powerset,
      t ∈ beh q s H ↔ A ∉ H := by
  classical
  let e : A ≃ Fin q := Fintype.equivFinOfCardEq (by simpa using hA)
  let c (x : Fin k) : Fin q := if h : x ∈ A then e ⟨x, h⟩ else ⟨0, hq⟩
  have hc : A.image c = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    exact Finset.mem_image.mpr ⟨(e.symm i).val, (e.symm i).property, by simp [c]⟩
  have hE : Aᶜ.card ≤ s := by rw [Finset.card_compl, Fintype.card_fin, hA]; omega
  refine ⟨(Aᶜ,c), ?_⟩
  intro H hH
  simp only [beh, Finset.mem_filter, Finset.mem_univ, true_and, hE]
  constructor
  · intro h ha
    apply h A ha
    simpa using hc
  · intro ha U hu hr
    have hU := mem_edges.mp (Finset.mem_powerset.mp hH hu)
    have hsub : U \ Aᶜ ⊆ A := by simp
    have hqle : q ≤ (U \ Aᶜ).card := by
      have h := Finset.card_image_le (s := U \ Aᶜ) (f := c)
      rwa [hr, Finset.card_univ, Fintype.card_fin] at h
    have he := Finset.eq_of_subset_of_card_le hsub (by omega)
    have he' : A ⊆ U := he ▸ Finset.sdiff_subset
    exact ha ((Finset.eq_of_subset_of_card_le he' (by omega)).symm ▸ hu)

theorem full_of_small {k q s : ℕ} (hq : 0 < q) (hs : k ≤ s + q) :
    (Finset.univ.image (beh (k := k) q s)).card = 2 ^ k.choose q := by
  classical
  rw [image_eq, Finset.card_image_of_injOn]
  · simp [edges]
  intro G hG H hH he
  apply Finset.ext
  intro A
  by_cases hA : A.card = q
  · obtain ⟨t, ht⟩ := isolate hq hs A hA
    have hh := (ht G hG).symm.trans ((he ▸ Iff.rfl : t ∈ beh q s G ↔ t ∈ beh q s H).trans (ht H hH))
    tauto
  · have hg (J : Finset (Edge k)) (hj : J ∈ (edges k q).powerset) : A ∉ J :=
      fun ha => hA (mem_edges.mp (Finset.mem_powerset.mp hj ha))
    simp [hg G hG, hg H hH]

abbrev Vec (k : ℕ) := Fin k → ℚ
noncomputable abbrev bvec (k : ℕ) := Pi.basisFun ℚ (Fin k)

def wt {k : ℕ} (E : Finset (Fin k)) (x : Fin k) : ℚ :=
  ∏ e ∈ E, ((x.val : ℚ) - (e.val : ℚ))

theorem wt_ne {k} {E : Finset (Fin k)} {x : Fin k} : wt E x ≠ 0 ↔ x ∉ E := by
  simp only [wt, Finset.prod_ne_zero_iff, sub_ne_zero]
  exact ⟨fun h hx => h x hx rfl, fun h e he hex => h ((show x = e from Fin.ext (by exact_mod_cast hex)).symm ▸ he)⟩

noncomputable def moment {k : ℕ} (E : Finset (Fin k)) (j : ℕ) : Vec k →ₗ[ℚ] ℚ :=
  (bvec k).constr ℚ fun x => wt E x * (x.val : ℚ)^j

noncomputable def moments (k s : ℕ) : Vec k →ₗ[ℚ] Vec (s+1) :=
  LinearMap.pi fun j => moment ∅ j.val

theorem moment_vanish {k s : ℕ} {v : Vec k} (hv : v ∈ (moments k s).ker)
    (E : Finset (Fin k)) (j : ℕ) (hj : E.card + j ≤ s) : moment E j v = 0 := by
  induction E using Finset.induction_on generalizing j with
  | empty =>
    have h := congrFun (LinearMap.mem_ker.mp hv) (⟨j, by simpa using Nat.lt_succ_of_le (by simpa using hj : j ≤ s)⟩ : Fin (s+1))
    exact h
  | @insert a E ha ih =>
    rw [Finset.card_insert_of_notMem ha] at hj
    have he : moment (insert a E) j = moment E (j+1) - (a.val : ℚ) • moment E j := by
      apply (bvec k).ext
      intro i
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, moment, Module.Basis.constr_basis,
        wt, Finset.prod_insert ha, smul_eq_mul, pow_succ]
      ring
    simp [he, ih (j+1) (by omega), ih j (by omega)]

noncomputable def paint {k q : ℕ} (E : Finset (Fin k)) (c : Fin k → Fin q) : Vec k →ₗ[ℚ] Vec q :=
  (bvec k).constr ℚ fun x => wt E x • bvec q (c x)

noncomputable def total (q : ℕ) : Vec q →ₗ[ℚ] ℚ :=
  (bvec q).constr ℚ fun _ => 1

theorem total_paint {k q : ℕ} (E : Finset (Fin k)) (c : Fin k → Fin q) :
    (total q).comp (paint E c) = moment E 0 := by
  apply (bvec k).ext
  intro i
  simp only [LinearMap.comp_apply, paint, moment, Module.Basis.constr_basis, map_smul,
    total, smul_eq_mul, pow_zero, mul_one]

noncomputable abbrev hidden (k q s : ℕ) :=
  (exteriorPower.map q (moments k s).ker.subtype).range

theorem hidden_dim (k q s : ℕ) :
    Module.finrank ℚ (↥(⋀[ℚ]^q (Vec k)) ⧸ hidden k q s) ≤
      k.choose q - (k-(s+1)).choose q := by
  have h := (hidden k q s).finrank_quotient_add_finrank
  have hi := exteriorPower.map_injective_field (n := q) (moments k s).ker.subtype_injective
  rw [show Module.finrank ℚ (hidden k q s) = _ from LinearMap.finrank_range_of_inj hi,
    exteriorPower.finrank_eq, exteriorPower.finrank_eq, Module.finrank_pi, Fintype.card_fin] at h
  have h1 := (moments k s).finrank_range_add_finrank_ker
  have h2 := (moments k s).range.finrank_le
  have hd (n : ℕ) : Module.finrank ℚ (Vec n) = n := by simp [Vec]
  rw [hd] at h1 h2
  have := Nat.choose_le_choose q (show k - (s+1) ≤ Module.finrank ℚ (moments k s).ker by omega)
  omega

theorem kills {k q s : ℕ} (hq : 0 < q) (E : Finset (Fin k)) (hc : E.card ≤ s) (c : Fin k → Fin q) :
    hidden k q s ≤ (exteriorPower.map q (paint E c)).ker := by
  let K := (moments k s).ker
  let T := (total q).ker
  let f : K →ₗ[ℚ] T := ((paint E c).comp K.subtype).codRestrict T fun v => by
    change ((total q).comp (paint E c)) v.val = 0
    rw [total_paint]
    exact moment_vanish v.property E 0 (by omega)
  have ht : T ≠ ⊤ := by
    intro ht
    have hh : bvec q ⟨0, hq⟩ ∈ T := ht ▸ Submodule.mem_top
    have := LinearMap.mem_ker.mp hh
    simp [total] at this
  have hd := Submodule.finrank_lt ht
  simp only [Vec, Module.finrank_pi, Fintype.card_fin] at hd
  have hz : Module.finrank ℚ (↥(⋀[ℚ]^q T)) = 0 := by
    rw [exteriorPower.finrank_eq, Nat.choose_eq_zero_of_lt hd]
  have : Subsingleton (↥(⋀[ℚ]^q T)) := Module.finrank_zero_iff.mp hz
  rintro _ ⟨v, rfl⟩
  change ((exteriorPower.map q (paint E c)).comp (exteriorPower.map q K.subtype)) v = 0
  rw [← exteriorPower.map_comp, show (paint E c).comp K.subtype = T.subtype.comp f from rfl,
    exteriorPower.map_comp, LinearMap.comp_apply, Subsingleton.elim ((exteriorPower.map q f) v) 0, map_zero]

theorem wedge_test {q : ℕ} (d : Fin q → Fin q) :
    (exteriorPower.ιMulti ℚ q) (bvec q ∘ d) ≠ 0 ↔ Function.Surjective d := by
  classical
  rw [← Finite.injective_iff_surjective]
  constructor
  · intro h
    by_contra hn
    apply h
    apply AlternatingMap.map_eq_zero_of_not_injective
    exact fun hi => hn (fun i j hij => hi (congrArg (bvec q) hij))
  · intro hi
    let e := Equiv.ofBijective d ⟨hi, Finite.injective_iff_surjective.mp hi⟩
    intro hz
    have hh := congrArg (exteriorPower.alternatingMapLinearEquiv (bvec q).det) hz
    rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, map_zero] at hh
    change (bvec q).det (bvec q ∘ e) = 0 at hh
    rw [AlternatingMap.map_perm, Module.Basis.det_self] at hh
    exact one_ne_zero ((smul_eq_zero_iff_eq _).mp hh)

noncomputable def edgeVec {k q : ℕ} (A : Finset (Fin k)) : ↥(⋀[ℚ]^q (Vec k)) :=
  if h : A.card = q then
    (exteriorPower.ιMulti ℚ q) fun i => bvec k ((A.equivFinOfCardEq h).symm i).val
  else 0

theorem edge_test {k q : ℕ} (A : Finset (Fin k)) (hA : A.card = q)
    (E : Finset (Fin k)) (c : Fin k → Fin q) :
    (exteriorPower.map q (paint E c)) (edgeVec A) ≠ 0 ↔
      (A \ E).image c = Finset.univ := by
  classical
  let e := (A.equivFinOfCardEq hA).symm
  let g (i : Fin q) := (e i).val
  have hmap : (exteriorPower.map q (paint E c)) (edgeVec A) =
      (∏ i, wt E (g i)) • (exteriorPower.ιMulti ℚ q) (bvec q ∘ (c ∘ g)) := by
    rw [edgeVec, dite_eq_left hA, exteriorPower.map_apply_ιMulti, ← AlternatingMap.map_smul_univ]
    congr 1
    funext i
    exact (bvec k).constr_basis ℚ _ _
  rw [hmap, smul_ne_zero_iff, Finset.prod_ne_zero_iff, wedge_test]
  simp only [Finset.mem_univ, forall_const, wt_ne]
  constructor
  · rintro ⟨hn, hs⟩
    apply Finset.eq_univ_of_forall
    intro a
    obtain ⟨i, hi⟩ := hs a
    exact Finset.mem_image.mpr ⟨g i, Finset.mem_sdiff.mpr ⟨(e i).property, hn i⟩, hi⟩
  · intro hr
    have hcard := Finset.card_image_le (s := A \ E) (f := c)
    rw [hr, Finset.card_univ, Fintype.card_fin] at hcard
    have heq := Finset.eq_of_subset_of_card_le (Finset.sdiff_subset : A \ E ⊆ A) (by omega)
    constructor
    · intro i
      have hh : g i ∈ A \ E := heq.symm ▸ (e i).property
      exact (Finset.mem_sdiff.mp hh).2
    · intro a
      have ha : a ∈ (A \ E).image c := by simp [hr]
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      refine ⟨e.symm ⟨x, Finset.sdiff_subset hx⟩, ?_⟩
      simp [g]

theorem compress {α V : Type} [DecidableEq α] [AddCommGroup V] [Module ℚ V]
    [Module.Finite ℚ V] (H : Finset α) (v : α → V) :
    ∃ J ⊆ H, J.card ≤ Module.finrank ℚ V ∧
      ∀ P : Submodule ℚ V, (∀ a ∈ H, v a ∈ P) ↔ (∀ a ∈ J, v a ∈ P) := by
  classical
  obtain ⟨b, hb, hs, hi⟩ := exists_linearIndependent ℚ (v '' (H : Set α))
  have hf : b.Finite := (H.finite_toSet.image v).subset hb
  let := hf.fintype
  have hr (x : b) : ∃ a ∈ H, v a = x.val := hb x.property
  choose r hrh hrv using hr
  refine ⟨Finset.univ.image r, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
    exact hrh x
  · exact Finset.card_image_le.trans (by simpa using hi.fintype_card_le_finrank)
  · intro P
    constructor
    · intro h a ha
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
      exact h _ (hrh x)
    · intro h a ha
      have incl : Submodule.span ℚ b ≤ P := by
        apply Submodule.span_le.mpr
        intro x hx
        rw [← show v (r ⟨x,hx⟩) = x from hrv _]
        exact h _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      rw [hs] at incl
      exact incl (Submodule.subset_span ⟨a, ha, rfl⟩)

theorem sparse {k q s : ℕ} (hq : 0 < q) (H : Finset (Edge k)) (hh : H ⊆ edges k q) :
    ∃ J ⊆ H, J.card ≤ k.choose q - (k-(s+1)).choose q ∧ beh q s H = beh q s J := by
  classical
  let N := hidden k q s
  let v (A : Edge k) := N.mkQ (edgeVec A)
  obtain ⟨J, hJ, hj, he⟩ := compress H v
  refine ⟨J, hJ, hj.trans (hidden_dim ..), ?_⟩
  ext ⟨E,c⟩
  simp only [beh, Finset.mem_filter, Finset.mem_univ, true_and]
  apply and_congr_right
  intro hc
  let L := N.liftQ (exteriorPower.map q (paint E c)) (kills hq E hc c)
  have hp (A : Edge k) (ha : A ∈ edges k q) :
      v A ∈ L.ker ↔ (A \ E).image c ≠ Finset.univ := by
    change (exteriorPower.map q (paint E c)) (edgeVec A) = 0 ↔ _
    simpa using not_congr (edge_test A (mem_edges.mp ha) E c)
  constructor
  · intro h A ha
    exact h A (hJ ha)
  · intro h A ha
    exact (hp A (hh ha)).mp ((he L.ker).mpr (fun a ha' => (hp a (hh (hJ ha'))).mpr (h a ha')) A ha)

theorem card_trunc {α : Type} [DecidableEq α] (S : Finset α) (r : ℕ) :
    (S.powerset.filter fun A => A.card ≤ r).card =
      ∑ j ∈ Finset.range (r+1), S.card.choose j := by
  classical
  have h := Finset.sum_card_fiberwise_eq_card_filter S.powerset (Finset.range (r+1)) Finset.card
  simpa [← Finset.powersetCard_eq_filter, Nat.lt_succ_iff] using h.symm

noncomputable def pool (k q s : ℕ) :=
  (edges k q).powerset.filter fun A => A.card ≤ k.choose q - (k-(s+1)).choose q

theorem pool_bound {k q s : ℕ} (hq : 0 < q) :
    (Finset.univ.image (beh (k := k) q s)).card ≤ (pool k q s).card := by
  classical
  rw [image_eq]
  apply le_trans (b := ((pool k q s).image (beh q s)).card) _ Finset.card_image_le
  apply Finset.card_le_card
  intro a ha
  obtain ⟨H, hH, rfl⟩ := Finset.mem_image.mp ha
  have hh := Finset.mem_powerset.mp hH
  obtain ⟨J, hJ, hcard, he⟩ := sparse hq (s := s) H hh
  exact Finset.mem_image.mpr ⟨J, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hJ.trans hh), hcard⟩, he.symm⟩

theorem small_of_full {k q s : ℕ} (hq : 0 < q)
    (h : (Finset.univ.image (beh (k := k) q s)).card = 2 ^ k.choose q) : k ≤ s + q := by
  classical
  by_contra! hlt
  have hp := Nat.choose_pos (show q ≤ k-(s+1) by omega)
  have hp' := Nat.choose_pos (show q ≤ k by omega)
  have hs : pool k q s ⊂ (edges k q).powerset := by
    apply Finset.ssubset_iff_of_subset (Finset.filter_subset ..) |>.mpr
    refine ⟨edges k q, by simp, ?_⟩
    simp only [Finset.mem_filter, not_and]
    intro _
    simp [edges]
    omega
  have hh := lt_of_le_of_lt (pool_bound (s := s) hq) (Finset.card_lt_card hs)
  simp [h, edges] at hh

def rich {V C : Type} (U E : Finset V) (c : V → C) :=
  ∀ i, ∃ x ∈ U, x ∉ E ∧ c x = i

def hit {V C : Type} (G : Finset (Finset V)) (E : Finset V) (c : V → C) :=
  ∃ U ∈ G, rich U E c

theorem rich_iff {V C : Type} [DecidableEq V] [DecidableEq C] [Fintype C]
    (U E : Finset V) (c : V → C) : rich U E c ↔ (U \ E).image c = Finset.univ := by
  constructor
  · intro h
    apply Finset.eq_univ_of_forall
    intro i
    obtain ⟨x, hx, he, hc⟩ := h i
    exact Finset.mem_image.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hx, he⟩, hc⟩
  · intro h i
    have hi : i ∈ (U \ E).image c := by simp [h]
    obtain ⟨x, hx, hc⟩ := Finset.mem_image.mp hi
    exact ⟨x, (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2, hc⟩

theorem beh_hit {k q s : ℕ} (G : Finset (Edge k)) (E : Edge k) (c : Fin k → Fin q)
    (hs : E.card ≤ s) : (E,c) ∈ beh q s G ↔ ¬hit G E c := by
  classical
  simp [beh, hs, hit, rich_iff]

theorem embed_bound {V C D : Type} [Fintype D] {k q s : ℕ} (e : V ↪ Fin k) (f : C ≃ Fin q)
    (d : C) (G : D → Finset (Finset V))
    (sep : ∀ a b, (∀ E : Finset V, E.card ≤ s → ∀ c : V → C,
      hit (G a) E c ↔ hit (G b) E c) → a = b) :
    Fintype.card D ≤ (Finset.univ.image (beh (k := k) q s)).card := by
  classical
  let H a := (G a).image (Finset.map e)
  let F (a : D) : Finset.univ.image (beh (k := k) q s) :=
    ⟨beh q s (H a), Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩
  suffices Function.Injective F by simpa only [Fintype.card_coe] using Fintype.card_le_of_injective F this
  intro a b hab
  apply sep a b
  intro E hs c
  let p := Function.extend e (f ∘ c) (fun _ => f d)
  have htest (a : D) : hit (H a) (E.map e) p ↔ hit (G a) E c := by
    constructor
    · rintro ⟨_, hU, hu⟩
      obtain ⟨U, huG, rfl⟩ := Finset.mem_image.mp hU
      refine ⟨U, huG, fun i => ?_⟩
      obtain ⟨x, hx, he, hc⟩ := hu (f i)
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hx
      exact ⟨v, hv, fun h => he (Finset.mem_map_of_mem _ h), f.injective
        ((e.injective.extend_apply _ _ v).symm.trans hc)⟩
    · rintro ⟨U, hu, hr⟩
      refine ⟨U.map e, Finset.mem_image_of_mem _ hu, fun i => ?_⟩
      obtain ⟨x, hx, he, hc⟩ := hr (f.symm i)
      exact ⟨e x, Finset.mem_map_of_mem _ hx, by simpa using he, by
        simp [p, e.injective.extend_apply, hc]⟩
  have hse : (E.map e).card ≤ s := by simpa using hs
  have he : beh q s (H a) = beh q s (H b) := congrArg Subtype.val hab
  have hh : (E.map e,p) ∈ beh q s (H a) ↔ (E.map e,p) ∈ beh q s (H b) := by rw [he]
  rw [beh_hit _ _ _ hse, beh_hit _ _ _ hse, htest, htest] at hh
  exact not_iff_not.mp hh

noncomputable def tag {n m : ℕ} {V : Type} [DecidableEq V] (t : Fin n → Fin m) (U : Finset V) :
    Finset ((Fin n × Fin m) ⊕ V) := by
  classical
  exact (Finset.univ.image fun i => Sum.inl (i, t i)) ∪ U.image Sum.inr

noncomputable def joined {n m : ℕ} {V D : Type} [DecidableEq V] (G : D → Finset (Finset V))
    (a : (Fin n → Fin m) → D) := by
  classical
  exact Finset.univ.biUnion fun t => (G (a t)).image (tag t)

def dye {n m : ℕ} {V C : Type} (d : C) (t : Fin n → Fin m) (c : V → C) :
    ((Fin n × Fin m) ⊕ V) → Fin n ⊕ C :=
  Sum.elim (fun p => if p.2 = t p.1 then Sum.inl p.1 else Sum.inr d) (Sum.inr ∘ c)

theorem tag_rich {n m : ℕ} {V C : Type} [DecidableEq V]
    (d : C) (a t : Fin n → Fin m) (U E : Finset V) (c : V → C) :
    rich (tag a U) (E.image Sum.inr) (dye d t c) ↔ a = t ∧ rich U E c := by
  classical
  constructor
  · intro h
    have hat : a = t := by
      funext i
      obtain ⟨z, hz, _, hc⟩ := h (.inl i)
      rcases Finset.mem_union.mp hz with hz | hz
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
        simp only [dye, Sum.elim_inl] at hc
        split at hc
        · cases hc
          assumption
        · contradiction
      · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hz
        contradiction
    subst a
    refine ⟨rfl, fun i => ?_⟩
    obtain ⟨z, hz, he, hc⟩ := h (.inr i)
    rcases Finset.mem_union.mp hz with hz | hz
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
      simp [dye] at hc
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
      exact ⟨v, hv, fun h => he (Finset.mem_image_of_mem _ h), Sum.inr.inj hc⟩
  · rintro ⟨rfl, hr⟩ (i | i)
    · exact ⟨.inl (i,a i), by simp [tag], by simp, by simp [dye]⟩
    · obtain ⟨v, hv, he, hc⟩ := hr i
      exact ⟨.inr v, by simp [tag, hv], by simpa using he, by simp [dye, hc]⟩

theorem joined_hit {n m : ℕ} {V C D : Type} [DecidableEq V]
    (d : C) (a : (Fin n → Fin m) → D) (G : D → Finset (Finset V))
    (t : Fin n → Fin m) (E : Finset V) (c : V → C) :
    hit (joined G a) (E.image Sum.inr) (dye d t c) ↔ hit (G (a t)) E c := by
  classical
  simp [hit, joined, tag_rich]

theorem block_bound {n m k q s : ℕ} {V C D : Type} [Fintype V] [Fintype C] [Fintype D]
    (hk : n*m + Fintype.card V ≤ k) (hq : n + Fintype.card C = q) (d : C)
    (G : D → Finset (Finset V))
    (sep : ∀ a b, (∀ E : Finset V, E.card ≤ s → ∀ c : V → C,
      hit (G a) E c ↔ hit (G b) E c) → a = b) :
    (Fintype.card D)^(m^n) ≤ (Finset.univ.image (beh (k := k) q s)).card := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ((Fin n × Fin m) ⊕ V) ≤ Fintype.card (Fin k) by simpa using hk)
  let f : (Fin n ⊕ C) ≃ Fin q := Fintype.equivFinOfCardEq (by simpa using hq)
  have hh := embed_bound (s := s) e f (.inr d) (joined (n := n) (m := m) G) (by
    intro a b h
    funext t
    apply sep
    intro E hs c
    have he : (E.image (Sum.inr : V → (Fin n × Fin m) ⊕ V)).card ≤ s := Finset.card_image_le.trans hs
    simpa only [joined_hit] using h _ he (dye d t c))
  simpa using hh

theorem choices_bound {k q s : ℕ} (hq : 2 ≤ q) :
    (∑ j ∈ Finset.range (min s (k/q) + 1), (k/q).choose j)^((k/q)^(q-1)) ≤
      (Finset.univ.image (beh (k := k) q s)).card := by
  classical
  let m := k/q
  let S := ((Finset.univ : Finset (Fin m)).powerset.filter fun A => A.card ≤ min s m)
  let G (A : S) : Finset (Finset (Fin m)) := {A.val}
  have hk : (q-1)*m + Fintype.card (Fin m) ≤ k := by
    rw [Fintype.card_fin, ← Nat.succ_mul]
    simpa [m, Nat.sub_add_cancel (show 1 ≤ q by omega)] using Nat.mul_div_le k q
  have hh := block_bound (s := s) (C := Unit) hk
    (show q-1 + Fintype.card Unit = q by simp; omega) () G (by
      intro A B h
      have hd (X : S) : X.val.card ≤ s := (Finset.mem_filter.mp X.property).2.trans (min_le_left ..)
      have ht (X Y : S) : hit (G X) Y.val (fun _ => ()) ↔ ¬X.val ⊆ Y.val := by
        simp [hit, G, rich]
        exact Finset.not_subset.symm
      have ha := h A.val (hd A) (fun _ => ())
      have hb := h B.val (hd B) (fun _ => ())
      rw [ht, ht] at ha hb
      exact Subtype.ext (Finset.Subset.antisymm (by simpa using hb) (by simpa using ha.symm)))
  have hc : Fintype.card S = ∑ j ∈ Finset.range (min s m + 1), m.choose j := by
    rw [Fintype.card_coe, card_trunc]
    simp
  rwa [hc] at hh

noncomputable def pairs {m : ℕ} (p : Equiv.Perm (Fin m)) : Finset (Finset (Fin m ⊕ Fin m)) :=
  Finset.univ.image fun i => {Sum.inl i, Sum.inr (p i)}

theorem pair_sep {m s : ℕ} (p r : Equiv.Perm (Fin m))
    (h : ∀ E : Finset (Fin m ⊕ Fin m), E.card ≤ s → ∀ c : (Fin m ⊕ Fin m) → Bool,
      hit (pairs p) E c ↔ hit (pairs r) E c) : p = r := by
  classical
  apply Equiv.Perm.ext
  intro x
  let c : (Fin m ⊕ Fin m) → Bool := Sum.elim (fun i => decide (i = x)) (fun j => decide (j = p x))
  have hp : ¬hit (pairs p) ∅ c := by
    rintro ⟨A, ha, hr⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    have hsame (v : Fin m ⊕ Fin m) (hv : v ∈ ({Sum.inl i, Sum.inr (p i)} : Finset _)) :
        c v = decide (i = x) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> simp [c]
    obtain ⟨u, hu, _, hc⟩ := hr (!(decide (i = x)))
    rw [hsame u hu] at hc
    cases hh : (decide (i = x)) <;> simp [hh] at hc
  by_contra hne
  apply hp
  apply (h ∅ (by simp) c).mpr
  refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ x), ?_⟩
  intro b
  cases b with
  | true => exact ⟨.inl x, by simp, by simp, by simp [c]⟩
  | false => exact ⟨.inr (r x), by simp, by simp, by simp [c, Ne.symm hne]⟩

theorem factorial_bound {k q s : ℕ} (hq : 2 ≤ q) :
    (k/q).factorial^((k/q)^(q-2)) ≤ (Finset.univ.image (beh (k := k) q s)).card := by
  classical
  let m := k/q
  have hk : (q-2)*m + Fintype.card (Fin m ⊕ Fin m) ≤ k := by
    have h1 : (q-2)*m + (m+m) = q*m := by
      rw [← two_mul, ← Nat.add_mul, Nat.sub_add_cancel hq]
    simpa only [Fintype.card_sum, Fintype.card_fin, h1] using (show q*m ≤ k from Nat.mul_div_le k q)
  have hh := block_bound (s := s) hk (show q-2 + Fintype.card Bool = q by simp; omega)
    false pairs (pair_sep (s := s))
  simpa [Fintype.card_perm] using hh

end PEqualNP.Outside.L_lib_25603

theorem PEqualNP.Outside.L_lib_25603 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (k q s : Nat), 2 ≤ q →
let T := Finset (Fin k)
let behavior := fun (G : Finset T) =>
  (Finset.univ : Finset (T × (Fin k → Fin q))).filter (fun test =>
    test.1.card ≤ s ∧ ∀ U ∈ G, ((U \ test.1).image test.2) ≠ Finset.univ)
let count := ((Finset.univ : Finset (Finset T)).image behavior).card
let m := k/q
let B := Nat.choose k q
let R := B - Nat.choose (k-(s+1)) q
let choices := ∑ j ∈ Finset.range (min s m + 1), Nat.choose m j
max ((Nat.factorial m)^(m^(q-2))) (choices^(m^(q-1))) ≤ count ∧
  count ≤ (∑ j ∈ Finset.range (R+1), Nat.choose B j) ∧
  (count = 2^B ↔ k ≤ s+q) := by
  classical
  intro k q s hq T behavior count m B R choices
  have he : count = (Finset.univ.image (PEqualNP.Outside.L_lib_25603.beh (k := k) q s)).card := by
    unfold count behavior PEqualNP.Outside.L_lib_25603.beh
    congr!
  rw [he]
  have hp := PEqualNP.Outside.L_lib_25603.pool_bound (k := k) (s := s) (show 0 < q by omega)
  rw [PEqualNP.Outside.L_lib_25603.pool, PEqualNP.Outside.L_lib_25603.card_trunc] at hp
  simp only [PEqualNP.Outside.L_lib_25603.edges, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hp
  exact ⟨max_le (PEqualNP.Outside.L_lib_25603.factorial_bound hq) (PEqualNP.Outside.L_lib_25603.choices_bound hq), hp,
    PEqualNP.Outside.L_lib_25603.small_of_full (k := k) (q := q) (s := s) (by omega), PEqualNP.Outside.L_lib_25603.full_of_small (k := k) (q := q) (s := s) (by omega)⟩
