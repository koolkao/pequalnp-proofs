import PEqualNP.Defs
import Mathlib.LinearAlgebra.ExteriorPower.Basis

namespace PEqualNP.Outside.L_lib_1603_aux

theorem select_pairs {ι M : Type} [Fintype ι] [AddCommGroup M] [Module ℚ M] [Module.Finite ℚ M]
    (v : ι → M) : ∃ B : Finset ι, B.card ≤ Module.finrank ℚ M ∧
      ∀ {N : Type} [AddCommGroup N] [Module ℚ N] (f : M →ₗ[ℚ] N),
        (∀ i ∈ B, f (v i) = 0) → ∀ i, f (v i) = 0 := by
  classical
  obtain ⟨b,hb,span,ind⟩ := exists_linearIndependent ℚ (Set.range v)
  choose src hs using fun j : b => hb j.prop
  have inj : Function.Injective src := fun i j hij => Subtype.ext ((hs i).symm.trans ((congrArg v hij).trans (hs j)))
  let : Fintype b := Fintype.ofInjective src inj
  refine ⟨Finset.univ.image src,?_,?_⟩
  · rw [Finset.card_image_of_injective _ inj,Finset.card_univ]
    exact ind.fintype_card_le_finrank
  · intro N _ _ f h i
    have hle : Submodule.span ℚ b ≤ LinearMap.ker f := by
      apply Submodule.span_le.mpr
      intro x hx
      change f (⟨x,hx⟩ : b).val = 0
      rw [← hs ⟨x,hx⟩]
      exact h _ (Finset.mem_image.mpr ⟨⟨x,hx⟩,Finset.mem_univ _,rfl⟩)
    rw [span] at hle
    exact hle (Submodule.subset_span (Set.mem_range_self i))

def coeffEval {s k} (a : Fin s → ℚ) (i : Fin k) := ∑ j, a j * (i.val : ℚ)^j.val

noncomputable def moments (k s : Nat) : (Fin k → ℚ) →ₗ[ℚ] (Fin s → ℚ) :=
  { toFun := fun x j => ∑ i, x i * (i.val : ℚ)^j.val
    map_add' := by intro x y; ext j; simp [add_mul,Finset.sum_add_distrib]
    map_smul' := by intro a x; ext j; simp [Finset.mul_sum,mul_assoc] }

theorem weight_kernel {s k} (a : Fin s → ℚ) {x : Fin k → ℚ}
    (hx : x ∈ LinearMap.ker (moments k s)) : ∑ i, x i * coeffEval a i = 0 := by
  simp only [coeffEval,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  have h := congrFun (LinearMap.mem_ker.mp hx) j
  change (∑ i, x i * (i.val : ℚ)^j.val) = 0 at h
  convert congrArg (a j * ·) h using 1
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · simp

theorem roots {s k} (D : Finset (Fin k)) (hd : D.card < s) :
    ∃ a : Fin s → ℚ, ∀ i : Fin k, coeffEval a i = 0 ↔ i ∈ D := by
  classical
  let P : Polynomial ℚ := ∏ d ∈ D, (Polynomial.X - Polynomial.C (d.val : ℚ))
  have hdeg : P.natDegree < s := by
    have h := Polynomial.natDegree_prod_le D (fun d : Fin k => Polynomial.X - Polynomial.C (d.val : ℚ))
    apply lt_of_le_of_lt h
    simpa only [Polynomial.natDegree_X_sub_C,Finset.sum_const,smul_eq_mul,mul_one] using hd
  refine ⟨fun j => P.coeff j.val,fun i => ?_⟩
  rw [coeffEval,Fin.sum_univ_eq_sum_range (fun j => P.coeff j * (i.val : ℚ)^j) s,← Polynomial.eval_eq_sum_range' hdeg]
  simp [P,Polynomial.eval_prod,Finset.prod_eq_zero_iff,sub_eq_zero,← Fin.ext_iff]

abbrev Space (k q : Nat) := ⋀[ℚ]^q (Fin k → ℚ)

noncomputable def invisible (k q s : Nat) : Submodule ℚ (Space k q) :=
  LinearMap.range (exteriorPower.map q (moments k s).ker.subtype)

abbrev Visible (k q s : Nat) := Space k q ⧸ invisible k q s

theorem dimension (k q s : Nat) : Module.finrank ℚ (Visible k q s) ≤ k.choose q - (k-s).choose q := by
  have hv := (invisible k q s).finrank_quotient_add_finrank
  have hr := (moments k s).finrank_range_add_finrank_ker
  have hu := (moments k s).range.finrank_le
  have hi : Module.finrank ℚ (invisible k q s) = (Module.finrank ℚ (moments k s).ker).choose q := by
    rw [invisible,LinearMap.finrank_range_of_inj (exteriorPower.map_injective_field (Submodule.subtype_injective _)),
      exteriorPower.finrank_eq]
  change Module.finrank ℚ (Visible k q s) + _ = _ at hv
  rw [hi] at hv
  simp only [Space,exteriorPower.finrank_eq,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hr hu hv
  have hle : k-s ≤ Module.finrank ℚ (moments k s).ker := by omega
  have hc := Nat.choose_le_choose q hle
  omega

noncomputable def colors {k q s} (c : Fin k → Fin q) (a : Fin s → ℚ) :
    (Fin k → ℚ) →ₗ[ℚ] (Fin q → ℚ) :=
  { toFun := fun x j => ∑ i, if c i = j then x i * coeffEval a i else 0
    map_add' := by
      intro x y
      ext j
      simp [add_mul,ite_add_zero,Finset.sum_add_distrib]
    map_smul' := by
      intro b x
      ext j
      simp [Finset.mul_sum,mul_ite,mul_assoc] }

theorem colors_single {k q s} (c : Fin k → Fin q) (a : Fin s → ℚ) (i : Fin k) (j : Fin q) :
    colors c a (Pi.single i 1) j = if c i = j then coeffEval a i else 0 := by
  change (∑ z : Fin k, if c z = j then (Pi.single i 1 : Fin k → ℚ) z * coeffEval a z else 0) = _
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ h
    simp [Pi.single_eq_of_ne h]
  · simp

noncomputable def detTest {k q s} (c : Fin k → Fin q) (a : Fin s → ℚ) : Space k q →ₗ[ℚ] ℚ :=
  exteriorPower.alternatingMapLinearEquiv (Matrix.detRowAlternating.compLinearMap (colors c a))

theorem invisible_zero {k q s} (hq : 0 < q) (c : Fin k → Fin q) (a : Fin s → ℚ) :
    invisible k q s ≤ LinearMap.ker (detTest c a) := by
  have he : (detTest c a).comp (exteriorPower.map q (moments k s).ker.subtype) = 0 := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro x
    change detTest c a (exteriorPower.map q _ (exteriorPower.ιMulti ℚ q x)) = 0
    rw [exteriorPower.map_apply_ιMulti,detTest,exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    let B : Matrix (Fin q) (Fin q) ℚ := fun j => colors c a (x j).val
    change B.det = 0
    refine Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors (v := fun _ => 1) (i := ⟨0,hq⟩) ?_ (one_mem _)
    · ext j
      change (∑ l, colors c a (x j).val l * 1) = 0
      simp only [mul_one,colors,LinearMap.coe_mk,AddHom.coe_mk]
      rw [Finset.sum_comm]
      simpa using weight_kernel a (x j).prop
  rintro _ ⟨w,rfl⟩
  exact LinearMap.congr_fun he w

noncomputable def piece {k q} (s : Nat) (u : Fin q → Fin k) : Visible k q s :=
  (invisible k q s).mkQ (exteriorPower.ιMulti ℚ q (fun j => Pi.single (u j) 1))

noncomputable def tester {k q s} (hq : 0 < q) (c : Fin k → Fin q) (a : Fin s → ℚ) :
    Visible k q s →ₗ[ℚ] ℚ := (invisible k q s).liftQ (detTest c a) (invisible_zero hq c a)

theorem tester_piece {k q s} (hq : 0 < q) (c : Fin k → Fin q) (a : Fin s → ℚ) (u : Fin q → Fin k) :
    tester hq c a (piece s u) = (Matrix.of fun j l => if c (u j) = l then coeffEval a (u j) else 0).det := by
  unfold tester piece
  change detTest c a (exteriorPower.ιMulti ℚ q (fun j => Pi.single (u j) 1)) = _
  rw [detTest,exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  change Matrix.det (Matrix.of fun j l => colors c a (Pi.single (u j) 1) l) = _
  simp only [colors_single]

def verts {q k} (u : Fin q → Fin k) := Finset.univ.image u

theorem test_sound {k q s} {D : Finset (Fin k)} {a : Fin s → ℚ}
    (ha : ∀ i, coeffEval a i = 0 ↔ i ∈ D) {hq : 0 < q}
    {c : Fin k → Fin q} {u : Fin q → Fin k} (hh : tester hq c a (piece s u) ≠ 0) :
    Disjoint (verts u) D ∧ (verts u).image c = Finset.univ := by
  rw [tester_piece] at hh
  constructor
  · apply Finset.disjoint_left.mpr
    intro i hi hd
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    apply hh (Matrix.det_eq_zero_of_row_eq_zero j ?_)
    intro l
    simp [(ha _).mpr hd]
  · apply Finset.eq_univ_of_forall
    intro l
    by_contra hl
    apply hh (Matrix.det_eq_zero_of_column_eq_zero l ?_)
    intro j
    have he : c (u j) ≠ l := by
      rintro rfl
      exact hl (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    simp [he]

theorem test_found {k q s} {D : Finset (Fin k)} {a : Fin s → ℚ}
    (ha : ∀ i, coeffEval a i = 0 ↔ i ∈ D) {hq : 0 < q}
    {c : Fin k → Fin q} {u : Fin q → Fin k} (hc : ∀ j, c (u j) = j) (hd : ∀ j, u j ∉ D) :
    tester hq c a (piece s u) ≠ 0 := by
  rw [tester_piece]
  have he : (Matrix.of fun j l => if c (u j) = l then coeffEval a (u j) else 0) =
      Matrix.diagonal (fun j => coeffEval a (u j)) := by
    ext j l
    simp [hc,Matrix.diagonal_apply]
  rw [he,Matrix.det_diagonal]
  apply Finset.prod_ne_zero_iff.mpr
  exact fun j _ hz => hd j ((ha _).mp hz)

noncomputable def code {k q m} (s L : Nat) (i : Fin m) (u : Fin q → Fin k) :
    Fin L → Visible k q s := fun j => (i.val : ℚ)^j.val • piece s u

noncomputable def query {k q s L} (hq : 0 < q) (c : Fin k → Fin q) (a : Fin s → ℚ)
    (b : Fin L → ℚ) : (Fin L → Visible k q s) →ₗ[ℚ] ℚ :=
  ∑ j, b j • ((tester hq c a).comp (LinearMap.proj j))

theorem ask {k q s L m} (hq : 0 < q) (c : Fin k → Fin q) (a : Fin s → ℚ)
    (b : Fin L → ℚ) (i : Fin m) (u : Fin q → Fin k) :
    query hq c a b (code s L i u) = coeffEval b i * tester hq c a (piece s u) := by
  simp [query,code,coeffEval,LinearMap.sum_apply,Finset.sum_mul,mul_assoc]

noncomputable def orig {k q m} (nb : Fin m → Finset (Fin k)) (c : Fin k → Fin q)
    (D : Finset (Fin k)) (E : Finset (Fin m)) :=
  Finset.univ.filter (fun i : Fin m => i ∉ E ∧ ((nb i \ D).image c) = Finset.univ)

noncomputable def stored {k q m} (H : Finset (Fin m × Finset (Fin k))) (c : Fin k → Fin q)
    (D : Finset (Fin k)) (E : Finset (Fin m)) := by
  classical
  exact Finset.univ.filter (fun i : Fin m => i ∉ E ∧
      ∃ U, (i,U) ∈ H ∧ Disjoint U D ∧ U.image c = Finset.univ)

def faithful {k m} (q L : Nat) (nb : Fin m → Finset (Fin k)) (s : Nat) (H : Finset (Fin m × Finset (Fin k))) :=
  (∀ p ∈ H, p.2.card = q ∧ p.2 ⊆ nb p.1) ∧
  ∀ (c : Fin k → Fin q) D E, D.card ≤ s →
    min (L-E.card) (orig nb c D E).card = min (L-E.card) (stored H c D E).card

theorem stored_sub {k q m} {nb : Fin m → Finset (Fin k)} {H : Finset (Fin m × Finset (Fin k))}
    (hs : ∀ p ∈ H, p.2 ⊆ nb p.1) (c : Fin k → Fin q) (D E) :
    stored H c D E ⊆ orig nb c D E := by
  classical
  intro i hi
  obtain ⟨hE,U,hU,hd,hu⟩ := (Finset.mem_filter.mp hi).2
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,hE,Finset.eq_univ_of_forall fun j => ?_⟩
  have hj : j ∈ U.image c := hu ▸ Finset.mem_univ _
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hj
  exact Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hs _ hU hv,Finset.disjoint_left.mp hd hv⟩)

theorem upper {k q} (hq : 0 < q) (L m s : Nat) (nb : Fin m → Finset (Fin k)) :
    ∃ H, faithful q L nb s H ∧ H.card ≤ L*(k.choose q-(k-(s+1)).choose q) := by
  classical
  let Cand := {w : Fin m × (Fin q → Fin k) // Function.Injective w.2 ∧ ∀ j, w.2 j ∈ nb w.1}
  let enc (w : Cand) := code (s+1) L w.val.1 w.val.2
  let lab (w : Cand) := (w.val.1,verts w.val.2)
  obtain ⟨B,bnd,sp⟩ := select_pairs enc
  let H := B.image lab
  have sound (p) (hp : p ∈ H) : p.2.card = q ∧ p.2 ⊆ nb p.1 := by
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hp
    constructor
    · change (Finset.univ.image w.val.2).card = q
      rw [Finset.card_image_of_injective _ w.prop.1]
      simp
    · rintro z hz
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
      exact w.prop.2 j
  refine ⟨H,⟨sound,?_⟩,?_⟩
  · intro c D E hd
    let O := orig nb c D E
    let S := stored H c D E
    change min _ O.card = min _ S.card
    have sub : S ⊆ O := stored_sub (fun p h => (sound p h).2) c D E
    apply le_antisymm _ (min_le_min_left _ (Finset.card_le_card sub))
    by_contra! gap
    have sl : S.card < L-E.card := by omega
    have so : S.card < O.card := by omega
    obtain ⟨i,hi,hni⟩ := Finset.not_subset.mp (show ¬O ⊆ S from fun h => (Nat.not_le_of_lt so) (Finset.card_le_card h))
    obtain ⟨hne,im⟩ := (Finset.mem_filter.mp hi).2
    have pick (j : Fin q) : ∃ z ∈ nb i \ D, c z = j :=
      Finset.mem_image.mp (im ▸ Finset.mem_univ j)
    choose u hu huc using pick
    let w : Cand := ⟨(i,u),fun j l he => (huc j).symm.trans ((congrArg c he).trans (huc l)),fun j => (Finset.mem_sdiff.mp (hu j)).1⟩
    obtain ⟨a,ha⟩ := roots D (s := s+1) (by omega)
    obtain ⟨b,hb⟩ := roots (S ∪ E) (s := L) (by have := Finset.card_union_le S E; omega)
    have vanish (t : Cand) (ht : t ∈ B) : query hq c a b (enc t) = 0 := by
      dsimp only [enc]
      rw [ask]
      by_cases hb' : t.val.1 ∈ S ∪ E
      · rw [(hb _).mpr hb',zero_mul]
      · by_cases hval : tester hq c a (piece (s+1) t.val.2) = 0
        · rw [hval,mul_zero]
        · obtain ⟨dis,im'⟩ := test_sound ha hval
          exfalso
          apply hb' (Finset.mem_union_left E ?_)
          apply Finset.mem_filter.mpr
          exact ⟨Finset.mem_univ _,fun he => hb' (Finset.mem_union_right _ he),verts t.val.2,
            Finset.mem_image_of_mem lab ht,dis,im'⟩
    have hx := sp (query hq c a b) vanish w
    change query hq c a b (code (s+1) L i u) = 0 at hx
    rw [ask] at hx
    exact (mul_ne_zero (fun hz => (Finset.mem_union.mp ((hb i).mp hz)).elim hni hne)
      (test_found ha huc (fun j => (Finset.mem_sdiff.mp (hu j)).2))) hx
  · apply Finset.card_image_le.trans (bnd.trans ?_)
    simpa [Module.finrank_pi_fintype,Finset.sum_const] using Nat.mul_le_mul_left L (dimension k q (s+1))

theorem isolate {k q} (U : Finset (Fin k)) (hu : U.card = q) (w : Fin k) (hw : w ∈ U) :
    ∃ c : Fin k → Fin q, ∀ T : Finset (Fin k), T.card = q → w ∈ T →
      (T.image c = Finset.univ ↔ T = U) := by
  classical
  let e : ↥U ≃ Fin q := Fintype.equivFinOfCardEq (by simpa using hu)
  let c (v : Fin k) := if h : v ∈ U then e ⟨v,h⟩ else e ⟨w,hw⟩
  have image : U.image c = Finset.univ := Finset.eq_univ_of_forall fun j =>
    Finset.mem_image.mpr ⟨(e.symm j).val,(e.symm j).prop,by simp [c,(e.symm j).prop]⟩
  refine ⟨c,fun T ht hwt => ⟨fun he => ?_,fun h => h ▸ image⟩⟩
  apply Eq.symm
  apply Finset.eq_of_subset_of_card_le _ (by omega)
  intro z hz
  have hcz : c z ∈ T.image c := he ▸ Finset.mem_univ _
  obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp hcz
  by_cases h : v ∈ U
  · simp only [c,h,hz,↓reduceDIte] at eq
    exact (show v = z from congrArg Subtype.val (e.injective eq)) ▸ hv
  · simp only [c,h,hz,↓reduceDIte] at eq
    exact (show w = z from congrArg Subtype.val (e.injective eq)) ▸ hwt

def star {k} (t : Finset (Fin k)) : Finset (Fin (k+1)) := insert 0 (t.map (Fin.succEmb k))

theorem star_card {k} (t : Finset (Fin k)) : (star t).card = t.card+1 := by
  have h : (0 : Fin (k+1)) ∉ t.map (Fin.succEmb k) := by simp [Finset.mem_map]
  rw [star,Finset.card_insert_of_notMem h,Finset.card_map]

theorem star_inj {k} : Function.Injective (@star k) := by
  intro S T h
  ext i
  have he : i.succ ∈ star S ↔ i.succ ∈ star T := h ▸ Iff.rfl
  simpa [star,Finset.mem_map] using he

theorem lower_succ (k d L : Nat) :
    let b := L*k.choose d
    ∃ nb : Fin b → Finset (Fin (k+1)), (∀ i, (nb i).card = d+1) ∧
      ∀ H, faithful (d+1) L nb 0 H → b ≤ H.card := by
  classical
  let Fam := {S : Finset (Fin k) // S.card = d}
  let b := L*k.choose d
  let e : Fin b ≃ Fin L × Fam := Fintype.equivOfCardEq (by simp [b,Fam,Fintype.card_finset_len])
  let nb (i : Fin b) := star (e i).2.val
  have sz (i : Fin b) : (nb i).card = d+1 := (star_card _).trans (congrArg (·+1) (e i).2.prop)
  have wmem (i : Fin b) : 0 ∈ nb i := Finset.mem_insert_self ..
  refine ⟨nb,sz,fun H hH => ?_⟩
  have allmem (i : Fin b) : (i,nb i) ∈ H := by
    obtain ⟨c,hc⟩ := isolate (nb i) (sz i) 0 (wmem i)
    let O := orig nb c ∅ ∅
    let S := stored H c ∅ ∅
    have hO (j : Fin b) : j ∈ O ↔ (e j).2 = (e i).2 := by
      simp only [O,orig,Finset.mem_filter,Finset.mem_univ,true_and,Finset.sdiff_empty,Finset.notMem_empty,not_false_eq_true]
      rw [hc (nb j) (sz j) (wmem j)]
      exact ⟨fun h => Subtype.ext (star_inj h), fun h => congrArg (fun t : Fam => star t.val) h⟩
    let idx (l : Fin L) := e.symm (l,(e i).2)
    have ho : O = Finset.univ.image idx := by
      ext j
      rw [hO,Finset.mem_image]
      constructor
      · intro h
        exact ⟨(e j).1,Finset.mem_univ _,e.symm_apply_eq.mpr (Prod.ext rfl h.symm)⟩
      · rintro ⟨l,_,rfl⟩
        simp [idx]
    have cardO : O.card = L := by
      have hin : Function.Injective idx := fun _ _ h => congrArg Prod.fst (e.symm.injective h)
      rw [ho,Finset.card_image_of_injective _ hin]
      simp
    have sub : S ⊆ O := stored_sub (fun p h => (hH.1 p h).2) c ∅ ∅
    have eqc := hH.2 c ∅ ∅ (by simp)
    change min (L-(∅ : Finset (Fin b)).card) O.card = min _ S.card at eqc
    simp only [Finset.card_empty,Nat.sub_zero,cardO,min_self] at eqc
    have he : O = S := (Finset.eq_of_subset_of_card_le sub (by omega)).symm
    have hi : i ∈ S := he ▸ (hO i).mpr rfl
    obtain ⟨_,U,hm,_,_⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨cs,hs⟩ := hH.1 _ hm
    have eU : U = nb i := Finset.eq_of_subset_of_card_le hs (by rw [sz i]; exact cs.ge)
    exact eU ▸ hm
  have hs : (Finset.univ.image fun i : Fin b => (i,nb i)) ⊆ H := by
    rintro p hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    exact allmem i
  have hh := Finset.card_le_card hs
  rwa [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),Finset.card_univ,Fintype.card_fin] at hh

theorem lower (k q L : Nat) (hq : 2 ≤ q) :
    let b := L*(k-1).choose (q-1)
    ∃ nb : Fin b → Finset (Fin k), (∀ i, (nb i).card = q) ∧
      ∀ H, faithful q L nb 0 H → b ≤ H.card := by
  cases k with
  | zero =>
    simp [Nat.choose_eq_zero_of_lt (show 0 < q-1 by omega)]
  | succ k =>
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
    exact lower_succ k d L

end PEqualNP.Outside.L_lib_1603_aux

theorem PEqualNP.Outside.L_lib_1603 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (k q L : Nat), 2 ≤ q →
let T := Finset (Fin k)
let faithful := fun {m : Nat} (nb : Fin m → T) (s : Nat)
    (H : Finset (Fin m × T)) =>
  (∀ p ∈ H, p.2.card = q ∧ p.2 ⊆ nb p.1) ∧
  ∀ (c : Fin k → Fin q) (D : T) (E : Finset (Fin m)), D.card ≤ s →
    let original := Finset.univ.filter (fun i : Fin m => i ∉ E ∧
      ((nb i \ D).image c) = Finset.univ)
    let stored := Finset.univ.filter (fun i : Fin m => i ∉ E ∧
      ∃ U : T, (i,U) ∈ H ∧ Disjoint U D ∧ U.image c = Finset.univ)
    min (L - E.card) original.card = min (L - E.card) stored.card
(∀ (m s : Nat) (nb : Fin m → T), ∃ H : Finset (Fin m × T), faithful nb s H ∧
  H.card ≤ L * (Nat.choose k q - Nat.choose (k-(s+1)) q)) ∧
let b := L * Nat.choose (k-1) (q-1)
∃ nb : Fin b → T, (∀ i, (nb i).card = q) ∧
  ∀ H : Finset (Fin b × T), faithful nb 0 H → b ≤ H.card := by
  intro k q L hq
  dsimp only
  constructor
  · intro m s nb
    convert! L_lib_1603_aux.upper (by omega : 0 < q) L m s nb using 0
    simp only [L_lib_1603_aux.faithful,L_lib_1603_aux.orig,L_lib_1603_aux.stored]
    congr!
  · convert! L_lib_1603_aux.lower k q L hq using 0
    simp only [L_lib_1603_aux.faithful,L_lib_1603_aux.orig,L_lib_1603_aux.stored]
    congr!
