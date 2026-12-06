import Mathlib.Tactic
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalities
import Mathlib.Combinatorics.SetFamily.KruskalKatona
import Mathlib.Combinatorics.SetFamily.Compression.Down
import Mathlib.Combinatorics.SetFamily.Shadow
import Mathlib.LinearAlgebra.Dimension.Finrank
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25611

open Finset

section

variable {ι : Type*} [DecidableEq ι]

private def axes (A : Finset (Finset ι)) (x : Finset ι) :=
  x \ (A.filter (fun y => y.card < x.card)).biUnion id
private def base (A : Finset (Finset ι)) (x : Finset ι) := x \ axes A x
private def face (A : Finset (Finset ι)) (x : Finset ι) :=
  x.powerset.filter (fun z => base A x ⊆ z)
private def part (A : Finset (Finset ι)) (x : Finset ι) :=
  (face A x).erase (base A x)
private def bank (A : Finset (Finset ι)) := insert ∅ (A.biUnion (face A))
private def edges (V : Finset (Finset ι)) (i : ι) :=
  V.filter (fun x => i ∉ x ∧ insert i x ∈ V)
private def lowers (V : Finset (Finset ι)) (x : Finset ι) :=
  x.filter (fun i => x.erase i ∈ V)
private def Legal (A : Finset (Finset ι)) (b t : ℕ) :=
  A.card = b ∧ (∀ x ∈ A, (axes A x).card = t) ∧
  (∀ x ∈ A, ∀ y ∈ A, x ≠ y → Disjoint (axes A x) (axes A y)) ∧
  ∀ x ∈ A, base A x = ∅ ∨ ∃ y ∈ A, y.card < x.card ∧ base A x ∈ face A y

variable {A : Finset (Finset ι)} {x y z : Finset ι} {i : ι} {b t : ℕ}

private theorem face_spec : z ∈ face A x ↔ base A x ⊆ z ∧ z ⊆ x := by
  simp [face, and_comm]
private theorem base_sub : base A x ⊆ x := sdiff_subset
private theorem axes_sub : axes A x ⊆ x := sdiff_subset
private theorem diff_base : x \ base A x = axes A x := by
  ext j
  simp only [base, mem_sdiff]
  constructor
  · tauto
  · intro h
    exact ⟨axes_sub h, by tauto⟩

private theorem earlier (hx : x ∈ A) (hlt : x.card < y.card) (hi : i ∈ x) :
    i ∉ axes A y := by
  intro h
  exact (mem_sdiff.mp h).2 (mem_biUnion.mpr ⟨x, mem_filter.mpr ⟨hx,hlt⟩,hi⟩)

private theorem owner (h : Legal A b t) (hx : x ∈ A) (hy : y ∈ A)
    (hi : i ∈ axes A x) (hj : i ∈ y) : x = y ∨ x.card < y.card := by
  by_contra! hn
  have hxy : x.card = y.card := by
    by_contra hne
    exact earlier hy (by omega) hj hi
  have hh := (disjoint_left.mp (h.2.2.1 x hx y hy hn.1)) hi
  have hb : i ∈ base A y := mem_sdiff.mpr ⟨hj, hh⟩
  rcases h.2.2.2 y hy with he | ⟨w,hw,hwlt,hwf⟩
  · simp [he] at hb
  · exact earlier hw (by omega) ((face_spec.mp hwf).2 hb) hi

private theorem in_part (hz : z ∈ part A x) :
    ∃ j ∈ z, j ∈ axes A x := by
  obtain ⟨hne,hf⟩ := mem_erase.mp hz
  obtain ⟨h₁,h₂⟩ := face_spec.mp hf
  by_contra! hn
  exact hne (Subset.antisymm (fun j hj => mem_sdiff.mpr ⟨h₂ hj, hn j hj⟩) h₁)

private theorem to_bank (hx : x ∈ A) (hz : z ∈ face A x) : z ∈ bank A :=
  mem_insert_of_mem (mem_biUnion.mpr ⟨x,hx,hz⟩)

private theorem locate_face (h : Legal A b t) {x : Finset ι} (hx : x ∈ A) (hz : z ∈ face A x) :
    z = ∅ ∨ ∃ y ∈ A, z ∈ part A y := by
  by_cases he : z = base A x
  · rcases h.2.2.2 x hx with hb | ⟨w,hw,hl,hf⟩
    · exact Or.inl (he.trans hb)
    · exact locate_face h hw (he ▸ hf)
  · exact Or.inr ⟨x,hx,mem_erase.mpr ⟨he,hz⟩⟩
termination_by x.card

private theorem locate (h : Legal A b t) (hz : z ∈ bank A) :
    z = ∅ ∨ ∃ y ∈ A, z ∈ part A y := by
  rcases mem_insert.mp hz with he | hm
  · exact Or.inl he
  · obtain ⟨x,hx,hf⟩ := mem_biUnion.mp hm
    exact locate_face h hx hf

private theorem parts_disjoint (h : Legal A b t) :
    (↑A : Set (Finset ι)).PairwiseDisjoint (part A) := by
  intro x hx y hy hne
  apply disjoint_left.mpr
  intro z hp hq
  obtain ⟨i,hi,hit⟩ := in_part hp
  obtain ⟨j,hj,hjt⟩ := in_part hq
  have h₁ := owner h hx hy hit ((face_spec.mp (mem_erase.mp hq).2).2 hi)
  have h₂ := owner h hy hx hjt ((face_spec.mp (mem_erase.mp hp).2).2 hj)
  rcases h₁ with e | e
  · exact hne e
  rcases h₂ with f | f
  · exact hne f.symm
  omega

private theorem face_Icc : face A x = Icc (base A x) x := by
  ext z
  exact face_spec.trans mem_Icc.symm

private theorem card_bank (h : Legal A b t) : (bank A).card = 1+b*(2^t-1) := by
  have H : bank A = insert ∅ (A.biUnion (part A)) := by
    ext z
    constructor
    · intro hz
      simpa only [mem_insert, mem_biUnion] using locate h hz
    · intro hz
      rcases mem_insert.mp hz with rfl | hp
      · exact mem_insert_self ..
      · obtain ⟨x,hx,hz'⟩ := mem_biUnion.mp hp
        exact to_bank hx (mem_erase.mp hz').2
  have he : ∅ ∉ A.biUnion (part A) := by
    intro hp
    obtain ⟨x,_,hz⟩ := mem_biUnion.mp hp
    obtain ⟨i,hi,_⟩ := in_part hz
    exact notMem_empty i hi
  rw [H, card_insert_of_notMem he, card_biUnion (parts_disjoint h)]
  have hp (x) (hx : x ∈ A) : (part A x).card = 2^t-1 := by
    have hm : base A x ∈ face A x := face_spec.mpr ⟨Subset.rfl,base_sub⟩
    rw [part,card_erase_of_mem hm,face_Icc,card_Icc_finset base_sub,
      ← card_sdiff_of_subset base_sub, diff_base, h.2.1 x hx]
  rw [sum_congr rfl hp]
  simp [h.1, Nat.add_comm]

private theorem lowers_part (h : Legal A b t) (hx : x ∈ A) (hz : z ∈ part A x) :
    lowers (bank A) z = z ∩ axes A x := by
  obtain ⟨hb,hs⟩ := face_spec.mp (mem_erase.mp hz).2
  ext k
  simp only [lowers, mem_filter, mem_inter, and_congr_right_iff]
  intro hk
  constructor
  · intro hm
    by_contra hn
    have hkb : k ∈ base A x := mem_sdiff.mpr ⟨hs hk,hn⟩
    obtain ⟨j,hj,ha⟩ := in_part hz
    have hj' : j ∈ z.erase k := mem_erase.mpr ⟨by rintro rfl; exact hn ha,hj⟩
    rcases locate h hm with hem | ⟨y,hy,hw⟩
    · simp [hem] at hj'
    obtain ⟨l,hl,hl'⟩ := in_part hw
    obtain ⟨hby,hsy⟩ := face_spec.mp (mem_erase.mp hw).2
    rcases owner h hx hy ha (hsy hj') with rfl | hlt
    · exact notMem_erase k z (hby hkb)
    rcases owner h hy hx hl' (hs (mem_of_mem_erase hl)) with rfl | hlt'
    · omega
    omega
  · intro ha
    apply to_bank hx (face_spec.mpr ⟨?_, (erase_subset k z).trans hs⟩)
    intro j hj
    exact mem_erase.mpr ⟨by rintro rfl; exact (mem_sdiff.mp hj).2 ha, hb hj⟩

private theorem tips_bank (h : Legal A b t) (ht : 0 < t) :
    (bank A).filter (fun z => (lowers (bank A) z).card = t) = A := by
  ext z
  simp only [mem_filter]
  constructor
  · rintro ⟨hz,hc⟩
    rcases locate h hz with rfl | ⟨x,hx,hp⟩
    · simp [lowers] at hc
      omega
    rw [lowers_part h hx hp] at hc
    have he := eq_of_subset_of_card_le (inter_subset_right (s₁ := z) (s₂ := axes A x))
      (show (axes A x).card ≤ (z ∩ axes A x).card by rw [hc,h.2.1 x hx])
    obtain ⟨hb,hs⟩ := face_spec.mp (mem_erase.mp hp).2
    have hz' : x ⊆ z := by
      intro j hj
      by_cases hm : j ∈ axes A x
      · exact (mem_inter.mp (he.symm ▸ hm : j ∈ z ∩ axes A x)).1
      · exact hb (mem_sdiff.mpr ⟨hj,hm⟩)
    rwa [Subset.antisymm hs hz']
  · intro hz
    have hf : z ∈ face A z := face_spec.mpr ⟨base_sub,Subset.rfl⟩
    have hn : z ≠ base A z := by
      intro he
      have ha := diff_base (A := A) (x := z)
      rw [← he, sdiff_self] at ha
      have hc := h.2.1 z hz
      rw [← ha] at hc
      change 0 = t at hc
      omega
    refine ⟨to_bank hz hf,?_⟩
    rw [lowers_part h hz (mem_erase.mpr ⟨hn,hf⟩ : z ∈ part A z),
      inter_eq_right.mpr axes_sub, h.2.1 z hz]

private theorem edges_bank (h : Legal A b t) (hx : x ∈ A) (hi : i ∈ axes A x) :
    2^(t-1) ≤ (edges (bank A) i).card := by
  have hib : i ∉ base A x := fun hm => (mem_sdiff.mp hm).2 hi
  have hs : base A x ⊆ x.erase i := by
    intro j hj
    exact mem_erase.mpr ⟨by rintro rfl; exact hib hj,base_sub hj⟩
  have sub : Icc (base A x) (x.erase i) ⊆ edges (bank A) i := by
    intro z hz
    obtain ⟨hb,ht⟩ := mem_Icc.mp hz
    have hm : z ⊆ x := ht.trans (erase_subset i x)
    exact mem_filter.mpr ⟨to_bank hx (face_spec.mpr ⟨hb,hm⟩),
      (fun hz' => notMem_erase i x (ht hz')),to_bank hx (face_spec.mpr
        ⟨hb.trans (subset_insert i z),insert_subset (axes_sub hi) hm⟩)⟩
  have hc := card_le_card sub
  rw [card_Icc_finset hs,card_erase_of_mem (axes_sub hi)] at hc
  have eqt := h.2.1 x hx
  rw [← diff_base, card_sdiff_of_subset base_sub] at eqt
  convert hc using 2; omega

private theorem legal_gives {b t : ℕ} {A : Finset (Finset (Fin (b*t)))}
    (h : Legal A b t) (ht : 0 < t) :
    (∅ ∈ bank A ∧ (bank A).card = 1+b*(2^t-1) ∧
      ∀ i, 2^(t-1) ≤ (edges (bank A) i).card) ∧
      (bank A).filter (fun z => (lowers (bank A) z).card = t) = A := by
  refine ⟨⟨mem_insert_self ..,card_bank h,?_⟩,tips_bank h ht⟩
  have hp : (↑A : Set (Finset (Fin (b*t)))).PairwiseDisjoint (axes A) := h.2.2.1
  have hc : (A.biUnion (axes A)).card = b*t := by
    rw [card_biUnion hp, sum_congr rfl h.2.1]
    simp [h.1]
  have he : A.biUnion (axes A) = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by simp [hc])
  intro i
  obtain ⟨x,hx,hi⟩ := mem_biUnion.mp (he ▸ mem_univ i : i ∈ A.biUnion (axes A))
  exact edges_bank h hx hi

end

section

private def weight (k : ℕ) : ℚ := 1 / (k+1)
private def load {α : Type*} (D : Finset (Finset α)) := ∑ x ∈ D, weight x.card
private def target (s : ℕ) : ℚ := (2^(s+1)-1)/(s+1)

private theorem total_weight (s : ℕ) :
    ∑ k ∈ range (s+1), (s.choose k : ℚ)*weight k = target s := by
  have H (k : ℕ) : (s.choose k : ℚ)*weight k = ((s+1).choose (k+1) : ℚ)/(s+1) := by
    unfold weight
    have h := Nat.add_one_mul_choose_eq s k
    have h' : ((s:ℚ)+1)*s.choose k = ((s+1).choose (k+1):ℚ)*(k+1) := by exact_mod_cast h
    field_simp
    linarith
  simp_rw [H]
  rw [← sum_div, target]
  congr 1
  have h := Nat.sum_range_choose (s+1)
  rw [sum_range_succ' _ (s+1)] at h
  simp only [Nat.choose_zero_right] at h
  have hh : (∑ k ∈ range (s+1), ((s+1).choose (k+1):ℚ)) + 1 = 2^(s+1) := by exact_mod_cast h
  linarith

private theorem load_layers {α : Type*} (D : Finset (Finset α)) (s : ℕ)
    (hs : ∀ x ∈ D, x.card ≤ s) :
    load D = ∑ k ∈ range (s+1), ((D.filter (fun x => x.card = k)).card : ℚ)*weight k := by
  have hm : ∀ x ∈ D, x.card ∈ range (s+1) := fun x hx => mem_range.mpr (by have := hs x hx; omega)
  rw [load, ← sum_fiberwise_of_maps_to hm]
  apply sum_congr rfl
  intro k _
  calc
    _ = ∑ _x ∈ D.filter (fun x => x.card = k), weight k := by
      apply sum_congr rfl
      intro x hx
      rw [(mem_filter.mp hx).2]
    _ = _ := by simp

private theorem load_cube {α : Type*} [DecidableEq α] (u : Finset α) :
    load u.powerset = target u.card := by
  rw [load_layers u.powerset u.card (fun _ hx => card_le_card (mem_powerset.mp hx)), ← total_weight]
  apply sum_congr rfl
  intro k _
  rw [← powersetCard_eq_filter,card_powersetCard]

private theorem kk_layers {n s r k : ℕ} {D : Finset (Finset (Fin n))}
    (hd : ∀ x ∈ D, ∀ y ⊆ x, y ∈ D)
    (hkr : k ≤ r) (hrs : r ≤ s) (hsn : s ≤ n)
    (h : s.choose r ≤ (D.filter (fun x => x.card = r)).card) :
    s.choose k ≤ (D.filter (fun x => x.card = k)).card := by
  have Hsize : Set.Sized r (↑(D.filter (fun x => x.card = r)) : Set (Finset (Fin n))) := fun x hx => (mem_filter.mp hx).2
  have hh := kruskal_katona_lovasz_form (i := r-k) (Nat.sub_le _ _) hrs hsn
    Hsize h
  rw [Nat.sub_sub_self hkr] at hh
  apply hh.trans (card_le_card ?_)
  intro y hy
  obtain ⟨x,hx,hyx,hc⟩ := mem_shadow_iterate_iff_exists_sdiff.mp hy
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  rw [card_sdiff_of_subset hyx,he] at hc
  have hl := card_le_card hyx
  exact mem_filter.mpr ⟨hd x hx y hyx,by omega⟩

private theorem down_load {n s : ℕ} {D : Finset (Finset (Fin n))}
    (hd : ∀ x ∈ D, ∀ y ⊆ x, y ∈ D) (hsn : s ≤ n) (hc : 2^s ≤ D.card) :
    (∃ u : Finset (Fin n), u.card = s ∧ D = u.powerset) ∨ target s < load D := by
  classical
  by_cases hu : ∃ u ∈ D, u.card = s
  · obtain ⟨u,hu,hc'⟩ := hu
    have hs : u.powerset ⊆ D := fun _ hz => hd u hu _ (mem_powerset.mp hz)
    by_cases he : D = u.powerset
    · exact Or.inl ⟨u,hc',he⟩
    right
    rw [← hc', ← load_cube]
    obtain ⟨x,hx,hn⟩ := (ssubset_iff_of_subset hs).mp (Finset.ssubset_iff_subset_ne.mpr ⟨hs,Ne.symm he⟩)
    exact sum_lt_sum_of_subset hs hx hn (by unfold weight; positivity) (fun _ _ _ => by unfold weight; positivity)
  right
  have small (x) (hx : x ∈ D) : x.card < s := by
    by_contra! hn
    obtain ⟨y,hy,hcard⟩ := exists_subset_card_eq hn
    exact hu ⟨y, hd x hx y hy,hcard⟩
  let a := fun k => (D.filter (fun x => x.card = k)).card
  have hex : ∃ k, a k < s.choose k := by
    refine ⟨s,?_⟩
    have he : D.filter (fun x => x.card = s) = ∅ :=
      filter_eq_empty_iff.mpr (fun x hx => (small x hx).ne)
    simp [a,he]
  let k := Nat.find hex
  have hk : a k < s.choose k := Nat.find_spec hex
  have hks : k ≤ s := by
    by_contra! hn
    rw [Nat.choose_eq_zero_of_lt hn] at hk
    omega
  have sign (r) (hr : r ≤ s) (hrk : k ≤ r) : a r < s.choose r := by
    by_contra! hn
    exact hk.not_ge (kk_layers hd hrk hr hsn hn)
  have sumA : ∑ r ∈ range (s+1), a r = D.card :=
    (card_eq_sum_card_fiberwise (fun x (hx : x ∈ D) => mem_range.mpr
      (show x.card < s+1 by have := small x hx; omega))).symm
  let c : ℚ := 1/((k:ℚ)+1/2)
  have cp : 0 < c := by dsimp [c]; positivity
  let d := fun r => (a r : ℚ) - s.choose r
  have nonneg (r) (hr : r ∈ range (s+1)) : 0 ≤ d r * (weight r - c) := by
    by_cases hlt : r < k
    · have hge : s.choose r ≤ a r := le_of_not_gt (Nat.find_min hex hlt)
      refine mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hge)) (sub_nonneg.mpr ?_)
      have he : (r:ℚ)+1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt hlt
      exact one_div_le_one_div_of_le (by positivity) (by dsimp [c,weight] at *; linarith)
    · have hlt' := sign r (by simpa only [mem_range,Nat.lt_succ_iff] using hr) (by omega)
      refine mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hlt'.le)) (sub_nonpos.mpr ?_)
      have he : (k:ℚ) ≤ r := by exact_mod_cast (le_of_not_gt hlt)
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have strict : 0 < d k * (weight k - c) := by
    refine mul_pos_of_neg_of_neg (sub_neg.mpr (by exact_mod_cast hk)) (sub_neg.mpr ?_)
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have g := sum_pos' nonneg ⟨k,mem_range.mpr (by omega),strict⟩
  have ds : 0 ≤ ∑ r ∈ range (s+1), d r := by
    simp only [d,sum_sub_distrib, ← Nat.cast_sum, sumA, Nat.sum_range_choose]
    apply sub_nonneg.mpr
    exact_mod_cast hc
  have dc := mul_nonneg ds cp.le
  simp only [d,mul_sub,sub_mul,sum_sub_distrib, ← sum_mul] at g
  simp only [d,sum_sub_distrib,sub_mul] at dc
  rw [load_layers D s (fun x hx => (small x hx).le), ← total_weight]
  change (∑ r ∈ range (s+1), (s.choose r : ℚ)*weight r) < ∑ r ∈ range (s+1), (a r : ℚ)*weight r
  linarith

end

section

variable {ι : Type*} [DecidableEq ι]
private def proj (V : Finset (Finset ι)) (S : Finset ι) := V.image (fun x => x ∩ S)
variable {V D : Finset (Finset ι)} {S x : Finset ι} {i j : ι}
private theorem shift_hi (hi : j ∈ x) :
    x ∈ Down.compression j V ↔ x ∈ V ∧ x.erase j ∈ V := by
  rw [Down.mem_compression, insert_eq_of_mem hi]
  tauto
private theorem shift_lo (hi : j ∉ x) :
    x ∈ Down.compression j V ↔ x ∈ V ∨ insert j x ∈ V := by
  rw [Down.mem_compression, erase_eq_of_notMem hi]
  tauto
private theorem shift_sub (h : D ⊆ V) : Down.compression j D ⊆ Down.compression j V := by
  intro x hx
  by_cases hj : j ∈ x
  · exact (shift_hi hj).mpr ((shift_hi hj).mp hx |>.imp (fun H => h H) (fun H => h H))
  · exact (shift_lo hj).mpr ((shift_lo hj).mp hx |>.imp (fun H => h H) (fun H => h H))

private theorem shift_erase (h : ∀ x ∈ V, x.erase i ∈ V) :
    ∀ x ∈ Down.compression j V, x.erase i ∈ Down.compression j V := by
  intro x hx
  by_cases he : i = j
  · subst j
    exact Down.erase_mem_compression_of_mem_compression hx
  by_cases hj : j ∈ x
  · obtain ⟨hm,hm'⟩ := (shift_hi hj).mp hx
    exact (shift_hi (mem_erase.mpr ⟨Ne.symm he,hj⟩)).mpr
      ⟨h x hm,by rw [show (x.erase i).erase j = (x.erase j).erase i by ext k; simp [and_left_comm]]; exact h _ hm'⟩
  · apply (shift_lo (fun H => hj (mem_of_mem_erase H))).mpr
    rcases (shift_lo hj).mp hx with hm | hm
    · exact Or.inl (h x hm)
    · exact Or.inr (by rw [← erase_insert_of_ne (Ne.symm he)]; exact h _ hm)

private theorem shift_edge : Down.compression j (edges V i) ⊆ edges (Down.compression j V) i := by
  intro x hx
  by_cases hj : j ∈ x
  · obtain ⟨he,he'⟩ := (shift_hi hj).mp hx
    obtain ⟨hm,hn,hp⟩ := mem_filter.mp he
    obtain ⟨hm',_,hp'⟩ := mem_filter.mp he'
    have hne : j ≠ i := by rintro rfl; exact hn hj
    exact mem_filter.mpr ⟨(shift_hi hj).mpr ⟨hm,hm'⟩,hn,
      (shift_hi (mem_insert_of_mem hj)).mpr ⟨hp,by rwa [erase_insert_of_ne hne.symm]⟩⟩
  · rcases (shift_lo hj).mp hx with he | he
    · obtain ⟨hm,hn,hp⟩ := mem_filter.mp he
      refine mem_filter.mpr ⟨(shift_lo hj).mpr (Or.inl hm),hn,?_⟩
      by_cases hij : j = i
      · subst j
        exact (shift_hi (mem_insert_self i x)).mpr ⟨hp,by rwa [erase_insert hn]⟩
      · exact (shift_lo (by simp [hij,hj])).mpr (Or.inl hp)
    · obtain ⟨hm,hn,hp⟩ := mem_filter.mp he
      have hne : j ≠ i := by rintro rfl; exact hn (mem_insert_self _ _)
      exact mem_filter.mpr ⟨(shift_lo hj).mpr (Or.inr hm),fun H => hn (mem_insert_of_mem H),
        (shift_lo (by simp [hne,hj])).mpr (Or.inr (by rwa [insert_comm]))⟩

private theorem proj_shift (S : Finset ι) :
    (proj (Down.compression j V) S).card ≤ (proj V S).card := by
  by_cases hj : j ∈ S
  · rw [← Down.card_compression j (proj V S)]
    apply card_le_card
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    by_cases hm : j ∈ x
    · obtain ⟨h₁,h₂⟩ := (shift_hi hm).mp hx
      exact (shift_hi (mem_inter.mpr ⟨hm,hj⟩)).mpr
        ⟨mem_image.mpr ⟨x,h₁,rfl⟩,mem_image.mpr ⟨_,h₂,erase_inter ..⟩⟩
    · apply (shift_lo (fun H => hm (mem_inter.mp H).1)).mpr
      rcases (shift_lo hm).mp hx with h | h
      · exact Or.inl (mem_image.mpr ⟨x,h,rfl⟩)
      · exact Or.inr (mem_image.mpr ⟨_,h,insert_inter_of_mem hj⟩)
  · apply card_le_card
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    rcases Down.mem_compression.mp hx with h | h
    · exact mem_image.mpr ⟨_,h.1,rfl⟩
    · exact mem_image.mpr ⟨_,h.2,insert_inter_of_notMem hj⟩

private theorem compress_all (V : Finset (Finset ι)) (U : Finset ι) :
    ∃ D : Finset (Finset ι), ∃ F : ι → Finset (Finset ι),
      D.card = V.card ∧ (∀ i, (F i).card = (edges V i).card) ∧
      (∀ i, F i ⊆ edges D i) ∧ (∀ i ∈ U, ∀ x ∈ D, x.erase i ∈ D) ∧
      (∀ i ∈ U, ∀ j, ∀ x ∈ F j, x.erase i ∈ F j) ∧
      (∀ S, (proj D S).card ≤ (proj V S).card) ∧
      ∀ i S, (proj (F i) S).card ≤ (proj (edges V i) S).card := by
  induction U using Finset.induction with
  | empty => exact ⟨V, edges V,rfl,fun _ => rfl,fun _ => Subset.rfl,by simp,by simp,
      fun _ => le_rfl, fun _ _ => le_rfl⟩
  | insert j U _ ih =>
    obtain ⟨D,F,hD,hF,hsub,hd,hf,hm,hm'⟩ := ih
    refine ⟨Down.compression j D,fun i => Down.compression j (F i),by simpa using hD,
      fun i => by simpa using hF i,fun i => (shift_sub (hsub i)).trans shift_edge,?_,?_,
      fun S => (proj_shift S).trans (hm S),fun i S => (proj_shift S).trans (hm' i S)⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · exact fun _ => Down.erase_mem_compression_of_mem_compression
      · exact shift_erase (hd i hi)
    · intro i hi k
      rcases mem_insert.mp hi with rfl | hi
      · exact fun _ => Down.erase_mem_compression_of_mem_compression
      · exact shift_erase (hf i hi k)

private theorem closed_subsets (h : ∀ i, ∀ x ∈ D, x.erase i ∈ D)
    (x) (hx : x ∈ D) (y) (hy : y ⊆ x) : y ∈ D := by
  by_cases he : x = y
  · rwa [← he]
  obtain ⟨i,hi,hn⟩ := (ssubset_iff_of_subset hy).mp (Finset.ssubset_iff_subset_ne.mpr ⟨hy,Ne.symm he⟩)
  exact closed_subsets h (x.erase i) (h i x hx) y (by
    intro j hj
    exact mem_erase.mpr ⟨by rintro rfl; exact hn hj,hy hj⟩)
termination_by x.card
decreasing_by exact card_lt_card (erase_ssubset hi)

end

section

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
private def closed (V : Finset (Finset ι)) := ∀ x ∈ V, ∀ y ⊆ x, y ∈ V
private theorem load_all {D : Finset (Finset ι)} (hd : closed D) (he : ∅ ∈ D) :
    (∑ i, load (edges D i)) = D.card-1 := by
  classical
  have H (i : ι) : load (edges D i) = ∑ x ∈ D, if i ∈ x then weight (x.card-1) else 0 := by
    rw [← sum_filter]
    refine sum_bij' (fun x _ => insert i x) (fun x _ => x.erase i) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      exact mem_filter.mpr ⟨(mem_filter.mp hx).2.2,mem_insert_self ..⟩
    · intro x hx
      obtain ⟨hm,hi⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hd x hm _ (erase_subset ..),notMem_erase i x,by rwa [insert_erase hi]⟩
    · intro x hx
      exact erase_insert (mem_filter.mp hx).2.1
    · intro x hx
      exact insert_erase (mem_filter.mp hx).2
    · intro x hx
      rw [card_insert_of_notMem (mem_filter.mp hx).2.1, Nat.add_sub_cancel]
  simp_rw [H]
  rw [sum_comm]
  have HH (x : Finset ι) : (∑ i, if i ∈ x then weight (x.card-1) else 0) =
      if x = ∅ then 0 else 1 := by
    rw [← sum_filter]
    simp only [filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
    by_cases hx : x = ∅
    · simp [hx]
    have hp : 0 < x.card := card_pos.mpr (nonempty_iff_ne_empty.mpr hx)
    simp [hx,weight,Nat.cast_sub hp,ne_of_gt hp]
  simp_rw [HH]
  rw [← sum_erase_add _ _ he]
  simp only [ite_true,add_zero]
  calc
    _ = ∑ _x ∈ D.erase ∅, (1:ℚ) := sum_congr rfl (fun x hx => by simp [(mem_erase.mp hx).1])
    _ = _ := by
      simp only [sum_const,nsmul_eq_mul,mul_one,card_erase_of_mem he]
      rw [Nat.cast_sub (card_pos.mpr ⟨_,he⟩)]
      norm_num

private theorem tight_down {b s : ℕ} (hb : 0 < b) {V : Finset (Finset (Fin (b*(s+1))))}
    (hc : V.card = 1+b*(2^(s+1)-1)) (he : ∀ i, 2^s ≤ (edges V i).card) :
    ∃ D : Finset (Finset (Fin (b*(s+1)))), ∃ U : Fin (b*(s+1)) → Finset (Fin (b*(s+1))),
      closed D ∧ D.card = V.card ∧ (∀ i, (U i).card = s ∧ edges D i = (U i).powerset) ∧
      (∀ S, (proj D S).card ≤ (proj V S).card) ∧
      (∀ i, (edges V i).card = 2^s) ∧
      ∀ i S, (proj (edges D i) S).card ≤ (proj (edges V i) S).card := by
  classical
  obtain ⟨D,F,hd,hf,hs,hdc,hfc,hp,hq⟩ := compress_all V univ
  have hd' : closed D := closed_subsets (fun i => hdc i (mem_univ _))
  have hf' i : closed (F i) := closed_subsets (fun j => hfc j (mem_univ _) i)
  have heD : ∅ ∈ D := by
    have hn : 0 < D.card := by rw [hd,hc]; omega
    obtain ⟨x,hx⟩ := card_pos.mp hn
    exact hd' x hx _ (empty_subset _)
  have hsn : s ≤ b*(s+1) := by nlinarith
  have alt i := down_load (hf' i) hsn ((he i).trans_eq (hf i).symm)
  have low (i) : target s ≤ load (F i) := by
    rcases alt i with ⟨u,hu,hu'⟩ | h
    · rw [hu',load_cube,hu]
    · exact h.le
  have mono (i) : load (F i) ≤ load (edges D i) :=
    sum_le_sum_of_subset_of_nonneg (hs i) (fun _ _ _ => by unfold weight; positivity)
  have tot := load_all hd' heD
  have eqtot : (∑ _i : Fin (b*(s+1)), target s) = ∑ i, load (edges D i) := by
    rw [tot,hd,hc]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,target]
    push_cast [Nat.cast_sub ((show 1 ≤ 2^(s+1) from Nat.one_le_iff_ne_zero.mpr (by positivity)))]
    field_simp
    ring
  have each i : target s = load (edges D i) := by
    by_contra hn
    have hh := sum_lt_sum (s := (univ : Finset (Fin (b*(s+1)))))
      (fun j _ => (low j).trans (mono j)) ⟨i,mem_univ _,lt_of_le_of_ne ((low i).trans (mono i)) hn⟩
    linarith
  have eqF i : F i = edges D i := by
    by_contra hn
    obtain ⟨x,hx,hx'⟩ := (ssubset_iff_of_subset (hs i)).mp
      (Finset.ssubset_iff_subset_ne.mpr ⟨hs i,hn⟩)
    have hlt : load (F i) < load (edges D i) :=
      sum_lt_sum_of_subset (hs i) hx hx' (by unfold weight; positivity)
        (fun _ _ _ => by unfold weight; positivity)
    linarith [low i,each i]
  have cubes i : ∃ u : Finset (Fin (b*(s+1))), u.card = s ∧ F i = u.powerset := by
    rcases alt i with h | h
    · exact h
    · linarith [mono i,each i]
  choose U hu hu' using cubes
  exact ⟨D,U,hd',hd,fun i => ⟨hu i,(eqF i).symm.trans (hu' i)⟩,hp,
    fun i => by rw [← hf,hu',card_powerset,hu],fun i => eqF i ▸ hq i⟩

omit [Fintype ι] in
private theorem marginal {V : Finset (Finset ι)} (S : Finset ι) (i : ι) (hi : i ∉ S) :
    (proj V S).card + (proj (edges V i) S).card ≤ (proj V (insert i S)).card := by
  let P := proj V (insert i S)
  have eqU : P.memberSubfamily i ∪ P.nonMemberSubfamily i = proj V S := by
    rw [memberSubfamily_union_nonMemberSubfamily]
    unfold P proj
    rw [image_image]
    congr 1
    funext x
    ext k
    simp only [mem_inter]
    grind
  have hs : proj (edges V i) S ⊆ P.memberSubfamily i ∩ P.nonMemberSubfamily i := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨hm,hn,hh⟩ := mem_filter.mp hx
    have hnot : i ∉ x ∩ S := fun H => hi (mem_inter.mp H).2
    refine mem_inter.mpr ⟨mem_memberSubfamily.mpr ⟨mem_image.mpr ⟨_,hh,?_⟩,hnot⟩,
      mem_nonMemberSubfamily.mpr ⟨mem_image.mpr ⟨_,hm,?_⟩,hnot⟩⟩
    · ext k
      simp only [mem_inter,mem_insert]
      tauto
    · ext k
      simp only [mem_inter,mem_insert]
      grind
  have H := card_union_add_card_inter (P.memberSubfamily i) (P.nonMemberSubfamily i)
  rw [eqU,card_memberSubfamily_add_card_nonMemberSubfamily] at H
  exact (Nat.add_le_add_left (card_le_card hs) _).trans_eq H

omit [Fintype ι] in
private theorem proj_down {D : Finset (Finset ι)} (h : closed D) (S : Finset ι) :
    proj D S = D.filter (fun x => x ⊆ S) := by
  ext x
  constructor
  · rintro hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨h y hy _ inter_subset_left,inter_subset_right⟩
  · intro hx
    obtain ⟨hm,hs⟩ := mem_filter.mp hx
    exact mem_image.mpr ⟨x,hm,inter_eq_left.mpr hs⟩

omit [Fintype ι] in
private theorem marginal_down {D : Finset (Finset ι)} (h : closed D) (S : Finset ι)
    (i : ι) (hi : i ∉ S) :
    (proj D S).card + (proj (edges D i) S).card = (proj D (insert i S)).card := by
  have hE : closed (edges D i) := by
    intro x hx y hy
    obtain ⟨hm,hn,hp⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨h x hm _ hy,fun H => hn (hy H),h _ hp _ (insert_subset_insert _ hy)⟩
  rw [proj_down h,proj_down hE,proj_down h]
  let P := D.filter (fun x => x ⊆ insert i S)
  have h1 : P.nonMemberSubfamily i = D.filter (fun x => x ⊆ S) := by
    ext x
    simp only [P,mem_nonMemberSubfamily,mem_filter]
    exact ⟨fun ⟨⟨hm,hs⟩,hn⟩ => ⟨hm,(subset_insert_iff_of_notMem hn).mp hs⟩,
      fun ⟨hm,hs⟩ => ⟨⟨hm,hs.trans (subset_insert ..)⟩,fun H => hi (hs H)⟩⟩
  have h2 : P.memberSubfamily i = (edges D i).filter (fun x => x ⊆ S) := by
    ext x
    simp only [P,edges,mem_memberSubfamily,mem_filter]
    exact ⟨fun ⟨⟨hm,hs⟩,hn⟩ => ⟨⟨h _ hm _ (subset_insert ..),hn,hm⟩,
      (insert_subset_insert_iff hn).mp hs⟩,
      fun ⟨⟨_,hn,hm⟩,hs⟩ => ⟨⟨hm,insert_subset_insert _ hs⟩,hn⟩⟩
  rw [← h1,← h2, Nat.add_comm,card_memberSubfamily_add_card_nonMemberSubfamily]

private theorem same_proj {V D : Finset (Finset ι)} (hd : closed D) (hc : D.card = V.card)
    (hp : ∀ S, (proj D S).card ≤ (proj V S).card)
    (he : ∀ i S, (proj (edges D i) S).card ≤ (proj (edges V i) S).card)
    (S : Finset ι) : (proj V S).card = (proj D S).card := by
  classical
  by_cases hS : S = univ
  · subst S
    simpa [proj] using hc.symm
  obtain ⟨i,_,hi⟩ := (ssubset_iff_of_subset (subset_univ S)).mp
    (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,hS⟩)
  have hnext := same_proj hd hc hp he (insert i S)
  have hm := marginal (V := V) S i hi
  have hn := marginal_down hd S i hi
  have h₁ := hp S
  have h₂ := he i S
  omega
termination_by Fintype.card ι - S.card
decreasing_by
  have hh := card_le_univ (insert i S)
  rw [card_insert_of_notMem hi] at *
  omega

end

section

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

omit [Fintype ι] in
private theorem patterns {D V : Finset (Finset ι)} (hd : closed D)
    (hp : ∀ S, (proj V S).card = (proj D S).card) {i j : ι} (hn : ({i,j} : Finset ι) ∉ D)
    (hall : ∀ p q : Prop, ∃ x ∈ V, (i ∈ x ↔ p) ∧ (j ∈ x ↔ q)) : False := by
  let S : Finset ι := {i,j}
  have hv : proj V S = S.powerset := by
    ext z
    constructor
    · intro hz
      obtain ⟨x,_,rfl⟩ := mem_image.mp hz
      exact mem_powerset.mpr inter_subset_right
    · intro hz
      obtain ⟨x,hx,hi,hj⟩ := hall (i ∈ z) (j ∈ z)
      have hs := mem_powerset.mp hz
      apply mem_image.mpr ⟨x,hx,?_⟩
      ext k
      constructor
      · intro h
        obtain ⟨h₁,h₂⟩ := mem_inter.mp h
        simp only [S,mem_insert,mem_singleton] at h₂
        rcases h₂ with rfl | rfl
        · exact hi.mp h₁
        · exact hj.mp h₁
      · intro h
        have hk := hs h
        refine mem_inter.mpr ⟨?_,hk⟩
        simp only [S,mem_insert,mem_singleton] at hk
        rcases hk with rfl | rfl
        · exact hi.mpr h
        · exact hj.mpr h
  have sub : proj D S ⊆ S.powerset := by
    intro z hz
    obtain ⟨_,_,rfl⟩ := mem_image.mp hz
    exact mem_powerset.mpr inter_subset_right
  have eqD := eq_of_subset_of_card_le sub (by rw [← hv,hp])
  have hm : S ∈ proj D S := eqD ▸ mem_powerset_self _
  rw [proj_down hd] at hm
  exact hn (mem_filter.mp hm).1

private theorem geometry {b s : ℕ} (hb : 0 < b) {V : Finset (Finset (Fin (b*(s+1))))}
    (h0 : ∅ ∈ V) (hc : V.card = 1+b*(2^(s+1)-1)) (he : ∀ i, 2^s ≤ (edges V i).card) :
    ∃ B a : Fin (b*(s+1)) → Finset (Fin (b*(s+1))),
    (∀ i, i ∈ B i ∧ (B i).card = s+1 ∧ Disjoint (a i) (B i)) ∧
    (∀ i j, j ∈ B i → B j = B i ∧ a j = a i) ∧
    (∀ i, Icc (a i) (a i ∪ B i) ⊆ V) ∧
    (∀ x ∈ V, ∀ i ∈ x, a i ⊆ x) ∧
    ∀ x ∈ V, ∀ i ∈ x, ∀ j ∈ x, j ∈ B i ∨ j ∈ a i ∨ i ∈ a j := by
  classical
  obtain ⟨D,U,hd,hcD,hU,hproj,hec,heproj⟩ := tight_down hb hc he
  have same := same_proj hd hcD hproj heproj
  have hD i : U i ∈ edges D i := (hU i).2 ▸ mem_powerset_self _
  have ni i : i ∉ U i := (mem_filter.mp (hD i)).2.1
  let B := fun i => insert i (U i)
  have selfB i : i ∈ B i := mem_insert_self ..
  have cardB i : (B i).card = s+1 := by simp only [B,card_insert_of_notMem (ni i),(hU i).1]
  have memD i : B i ∈ D := (mem_filter.mp (hD i)).2.2
  have field (x) (hx : x ∈ D) (i) (hi : i ∈ x) : x ⊆ B i := by
    have hm : x.erase i ∈ edges D i := mem_filter.mpr
      ⟨hd x hx _ (erase_subset ..),notMem_erase i x,by rwa [insert_erase hi]⟩
    rw [(hU i).2] at hm
    exact insert_erase hi ▸ insert_subset_insert i (mem_powerset.mp hm)
  have agree i j (hj : j ∈ B i) : B j = B i :=
    (eq_of_subset_of_card_le (field _ (memD i) _ hj) (by rw [cardB,cardB])).symm
  have ex i : (edges V i).Nonempty := card_pos.mp (by rw [hec]; positivity)
  choose q hq using ex
  let a := fun i => q i \ B i
  have disj i : Disjoint (a i) (B i) := disjoint_sdiff_self_left
  have fixed (i) (x) (hx : x ∈ edges V i) : x \ B i = a i := by
    let S := (B i)ᶜ
    have hi : i ∉ S := by simpa [S] using selfB i
    have eq1 : (proj (edges D i) S).card = 1 := by
      rw [(hU i).2]
      have hh : proj (U i).powerset S = {∅} := by
        ext z
        constructor
        · intro hz
          obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
          apply mem_singleton.mpr
          apply eq_empty_iff_forall_notMem.mpr
          intro k hk
          obtain ⟨hk₁,hk₂⟩ := mem_inter.mp hk
          exact (mem_compl.mp hk₂) (mem_insert_of_mem (mem_powerset.mp hw hk₁))
        · rintro hz
          obtain rfl := mem_singleton.mp hz
          exact mem_image.mpr ⟨∅,empty_mem_powerset _,empty_inter _⟩
      rw [hh,card_singleton]
    have hm := marginal (V := V) S i hi
    rw [same S,same (insert i S),← marginal_down hd S i hi,eq1] at hm
    have hcard : (proj (edges V i) S).card = 1 := by have := heproj i S; omega
    obtain ⟨v,hv⟩ := card_eq_one.mp hcard
    have eqx (z) (hz : z ∈ edges V i) : z ∩ S = v :=
      mem_singleton.mp (hv ▸ mem_image.mpr ⟨z,hz,rfl⟩ : z ∩ S ∈ ({v} : Finset _))
    simpa [S,a,sdiff_eq_inter_compl] using (eqx x hx).trans (eqx _ (hq i)).symm
  have fiber (i) : edges V i = Icc (a i) (a i ∪ U i) := by
    apply eq_of_subset_of_card_le
    · intro x hx
      have hf := fixed i x hx
      apply mem_Icc.mpr
      refine ⟨hf ▸ sdiff_subset,?_⟩
      intro k hk
      by_cases h : k ∈ B i
      · rcases mem_insert.mp h with rfl | hu
        · exact ((mem_filter.mp hx).2.1 hk).elim
        · exact mem_union_right _ hu
      · exact mem_union_left _ (hf ▸ mem_sdiff.mpr ⟨hk,h⟩)
    · have dd : Disjoint (a i) (U i) := (disj i).mono_right (subset_insert ..)
      rw [card_Icc_finset subset_union_left,card_union_of_disjoint dd,Nat.add_sub_cancel_left,
        (hU i).1,hec]
  have cube (i) : Icc (a i) (a i ∪ B i) ⊆ V := by
    intro z hz
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hz
    have hn : i ∉ a i := fun H => disjoint_left.mp (disj i) H (selfB i)
    have lift (w : Finset _) (hm : a i ⊆ w) (hs : w ⊆ z) (hw : i ∉ w) : w ∈ edges V i := by
      rw [fiber]
      apply mem_Icc.mpr ⟨hm,?_⟩
      intro k hk
      rcases mem_union.mp (h₂ (hs hk)) with ha | hb'
      · exact mem_union_left _ ha
      rcases mem_insert.mp hb' with rfl | hu
      · exact (hw hk).elim
      · exact mem_union_right _ hu
    by_cases hi : i ∈ z
    · have hm := lift (z.erase i) (by
        intro k hk
        exact mem_erase.mpr ⟨by rintro rfl; exact hn hk,h₁ hk⟩) (erase_subset ..) (notMem_erase i z)
      simpa [insert_erase hi] using (mem_filter.mp hm).2.2
    · exact (mem_filter.mp (lift z h₁ Subset.rfl hi)).1
  have baseV (i) : a i ∈ V := cube i (mem_Icc.mpr ⟨Subset.rfl,subset_union_left⟩)
  have upV (i) (j) (hj : j ∈ B i) : insert j (a i) ∈ V :=
    cube i (mem_Icc.mpr ⟨subset_insert ..,insert_subset (mem_union_right _ hj) subset_union_left⟩)
  have agreeA i j (hj : j ∈ B i) : a j = a i := by
    have hn : j ∉ a i := fun h => disjoint_left.mp (disj i) h hj
    have hh := fixed j (a i) (mem_filter.mpr ⟨baseV i,hn,upV i j hj⟩)
    rwa [agree i j hj,sdiff_eq_self_of_disjoint (disj i),eq_comm] at hh
  have miss (i j) (hj : j ∉ B i) : ({i,j} : Finset _) ∉ D := by
    intro h
    exact hj (field _ h i (mem_insert_self ..) (mem_insert_of_mem (mem_singleton_self j)))
  refine ⟨B,a,fun i => ⟨selfB i,cardB i,disj i⟩,fun i j hj => ⟨agree i j hj,agreeA i j hj⟩,cube,?_,?_⟩
  · intro x hx i hi j hj
    by_contra hn
    have hb' := disjoint_left.mp (disj i) hj
    have ne : j ≠ i := by rintro rfl; exact hb' (selfB _)
    have nia : i ∉ a i := fun H => disjoint_left.mp (disj i) H (selfB i)
    apply patterns hd same (miss i j hb')
    intro p r
    by_cases hp : p <;> by_cases hr : r
    · exact ⟨_,upV i i (selfB i),by simp [hp],by simp [hr,hj]⟩
    · exact ⟨x,hx,by simp [hi,hp],by simp [hn,hr]⟩
    · exact ⟨_,baseV i,by simp [hp,nia],by simp [hr,hj]⟩
    · exact ⟨∅,h0,by simp [hp],by simp [hr]⟩
  · intro x hx i hi j hj
    by_contra! hn
    obtain ⟨hB,hA,hA'⟩ := hn
    have ne : j ≠ i := by rintro rfl; exact hB (selfB _)
    apply patterns hd same (miss i j hB)
    intro p r
    by_cases hp : p <;> by_cases hr : r
    · exact ⟨x,hx,by simp [hi,hp],by simp [hj,hr]⟩
    · exact ⟨_,upV i i (selfB i),by simp [hp],by simp [hr,ne,hA]⟩
    · exact ⟨_,upV j j (selfB j),by simp [hp,Ne.symm ne,hA'],by simp [hr]⟩
    · exact ⟨∅,h0,by simp [hp],by simp [hr]⟩

end

section

private theorem recover {b s : ℕ} (hb : 0 < b) {V : Finset (Finset (Fin (b*(s+1))))}
    (h0 : ∅ ∈ V) (hc : V.card = 1+b*(2^(s+1)-1)) (he : ∀ i, 2^s ≤ (edges V i).card) :
    ∃ A, Legal A b (s+1) ∧ V = bank A := by
  classical
  obtain ⟨B,a,hB,hagree,hcube,hbase,hpair⟩ := geometry hb h0 hc he
  let tip := fun i => a i ∪ B i
  let A := univ.image tip
  have tipA i : tip i ∈ A := mem_image_of_mem _ (mem_univ _)
  have tipcard i : (tip i).card = (a i).card + (s+1) := by
    dsimp only [tip]
    rw [card_union_of_disjoint (hB i).2.2,(hB i).2.1]
  have selfTip i : i ∈ tip i := mem_union_right _ (hB i).1
  have notA i : i ∉ a i := fun h => disjoint_left.mp (hB i).2.2 h (hB i).1
  have baseV i : a i ∈ V := hcube i (mem_Icc.mpr ⟨Subset.rfl,subset_union_left⟩)
  have before i j (hi : i ∈ a j) : (a i).card < (a j).card := by
    have hs := hbase _ (baseV j) i hi
    apply card_lt_card ((ssubset_iff_of_subset hs).mpr ⟨i,hi,notA i⟩)
  have grows i j (hi : i ∈ a j) : (tip i).card < (tip j).card := by
    rw [tipcard, tipcard]
    exact Nat.add_lt_add_right (before i j hi) _
  have eqtip i j (hi : i ∈ B j) : tip i = tip j := by
    obtain ⟨h₁,h₂⟩ := hagree j i hi
    simp only [tip,h₁,h₂]
  have axesB i : axes A (tip i) = B i := by
    ext k
    constructor
    · intro hk
      obtain ⟨hm,hn⟩ := mem_sdiff.mp hk
      rcases mem_union.mp hm with ha | hh
      · exact (hn (mem_biUnion.mpr ⟨tip k,mem_filter.mpr ⟨tipA _,grows k i ha⟩,selfTip k⟩)).elim
      · exact hh
    · intro hk
      refine mem_sdiff.mpr ⟨mem_union_right _ hk,?_⟩
      intro hf
      obtain ⟨y,hy,hy'⟩ := mem_biUnion.mp hf
      obtain ⟨hy,hl⟩ := mem_filter.mp hy
      obtain ⟨j,_,rfl⟩ := mem_image.mp hy
      change k ∈ tip j at hy'
      have hki := eqtip k i hk
      rcases mem_union.mp hy' with ha | hh
      · have hg := grows k j ha
        rw [hki] at hg
        omega
      · have heq := (eqtip k j hh).symm.trans hki
        rw [heq] at hl
        omega
  have baseA i : base A (tip i) = a i := by
    rw [base,axesB]
    ext j
    simp only [tip,mem_sdiff,mem_union]
    have H : j ∈ a i → j ∉ B i := fun hj => disjoint_left.mp (hB i).2.2 hj
    tauto
  have pairwise : (↑A : Set _).PairwiseDisjoint (axes A) := by
    intro x hx y hy hn
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    change Disjoint (axes A (tip i)) (axes A (tip j))
    rw [axesB,axesB]
    exact disjoint_left.mpr (fun k hk₁ hk₂ => hn ((eqtip k i hk₁).symm.trans (eqtip k j hk₂)))
  have size (x) (hx : x ∈ A) : (axes A x).card = s+1 := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    rw [axesB,(hB i).2.1]
  have coverB : A.biUnion (axes A) = univ := by
    apply eq_univ_of_forall
    intro i
    exact mem_biUnion.mpr ⟨tip i,tipA i,by rw [axesB]; exact (hB i).1⟩
  have cnt := congrArg card coverB
  rw [card_biUnion pairwise,sum_congr rfl size] at cnt
  simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at cnt
  have ac : A.card = b := Nat.eq_of_mul_eq_mul_right (by omega : 0 < s+1) cnt
  have cover (z) (hz : z ∈ V) (hne : z ≠ ∅) :
      ∃ i ∈ z, z ∈ face A (tip i) := by
    obtain ⟨i,hi,hmax⟩ := exists_max_image z (fun k => (a k).card) (nonempty_iff_ne_empty.mpr hne)
    refine ⟨i,hi,face_spec.mpr ⟨baseA i ▸ hbase z hz i hi,?_⟩⟩
    intro j hj
    rcases hpair z hz i hi j hj with h | h | h
    · exact mem_union_right _ h
    · exact mem_union_left _ h
    · exact ((hmax j hj).not_gt (before i j h)).elim
  have legal : Legal A b (s+1) := by
    refine ⟨ac,size,pairwise,?_⟩
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    rw [baseA]
    by_cases h : a i = ∅
    · exact Or.inl h
    obtain ⟨j,hj,hf⟩ := cover _ (baseV i) h
    exact Or.inr ⟨tip j,tipA j,grows j i hj,hf⟩
  refine ⟨A,legal,Finset.Subset.antisymm ?_ ?_⟩
  · intro z hz
    by_cases hn : z = ∅
    · exact hn ▸ mem_insert_self ..
    obtain ⟨i,_,hf⟩ := cover z hz hn
    exact to_bank (tipA i) hf
  · intro z hz
    rcases mem_insert.mp hz with rfl | hm
    · exact h0
    obtain ⟨x,hx,hf⟩ := mem_biUnion.mp hm
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    apply hcube i
    rw [face_Icc,baseA] at hf
    exact hf

private theorem solution {b t : ℕ} (hb : 0 < b) (ht : 0 < t)
    (A : Finset (Finset (Fin (b*t)))) :
    let sharp := fun V => ∅ ∈ V ∧ V.card = 1+b*(2^t-1) ∧ ∀ i, 2^(t-1) ≤ (edges V i).card
    let tips := fun V => V.filter (fun z => (lowers V z).card = t)
    ((∃ V, sharp V ∧ tips V = A) ↔ Legal A b t) ∧
      (Legal A b t → sharp (bank A) ∧ tips (bank A) = A) ∧
      ∀ V, sharp V → tips V = A → V = bank A := by
  intro sharp tips
  have nec (V) (h : sharp V) (heq : tips V = A) : Legal A b t ∧ V = bank A := by
    cases t with
    | zero => omega
    | succ s =>
      obtain ⟨D,hD,he⟩ := recover hb h.1 h.2.1 h.2.2
      have htip := (legal_gives hD (Nat.zero_lt_succ s)).2
      have eqD : D = A := htip.symm.trans (he ▸ heq)
      exact eqD ▸ And.intro hD he
  have suff := fun h => legal_gives (A := A) h ht
  exact ⟨⟨fun ⟨V,h,e⟩ => (nec V h e).1,fun h => ⟨bank A,suff h⟩⟩,
    suff,fun V h e => (nec V h e).2⟩

end

private theorem compare_filter {α : Type*} {p q : α → Prop} {dp : DecidablePred p}
    {dq : DecidablePred q} {v w : Finset α} (h : v = w) (hp : ∀ x, p x ↔ q x) :
    @Finset.filter α p dp v = @Finset.filter α q dq w := by
  subst w
  exact Finset.filter_congr (fun x _ => hp x)

end PEqualNP.Outside.L_lib_25611

theorem PEqualNP.Outside.L_lib_25611 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ b t : Nat, 0 < b → 0 < t →
    let I := Fin (b*t)
    let W := Finset I
    let sharp := fun (V : Finset W) => ∅ ∈ V ∧ V.card = 1+b*(2^t-1) ∧
      ∀ i : I, 2^(t-1) ≤ (V.filter (fun x => i ∉ x ∧ insert i x ∈ V)).card
    let tips := fun (V : Finset W) =>
      V.filter (fun x => (x.filter (fun i => x.erase i ∈ V)).card = t)
    ∀ A : Finset W,
      let fresh := fun (x : W) => x \ ((A.filter (fun y => y.card < x.card)).biUnion id)
      let entry := fun (x : W) => x \ fresh x
      let face := fun (x : W) => x.powerset.filter (fun z => entry x ⊆ z)
      let decode := insert (∅ : W) (A.biUnion face)
      let legal := A.card = b ∧
        (∀ x ∈ A, (fresh x).card = t) ∧
        (∀ x ∈ A, ∀ y ∈ A, x ≠ y → Disjoint (fresh x) (fresh y)) ∧
        ∀ x ∈ A, entry x = ∅ ∨ ∃ y ∈ A, y.card < x.card ∧ entry x ∈ face y
      ((∃ V : Finset W, sharp V ∧ tips V = A) ↔ legal) ∧
      (legal → sharp decode ∧ tips decode = A) ∧
      ∀ V : Finset W, sharp V → tips V = A → V = decode := by
  classical
  intro b t hb ht I W sharp tips A fresh entry face decode legal
  have hf : fresh = PEqualNP.Outside.L_lib_25611.axes A := by
    funext x
    dsimp only [fresh, PEqualNP.Outside.L_lib_25611.axes]
    congr! (config := {partialApp := false})
  have he : entry = PEqualNP.Outside.L_lib_25611.base A := by
    funext x
    dsimp only [entry, PEqualNP.Outside.L_lib_25611.base]
    rw [hf]
    congr! (config := {partialApp := false})
  have hface : face = PEqualNP.Outside.L_lib_25611.face A := by
    funext x
    ext z
    simp only [face, he, PEqualNP.Outside.L_lib_25611.face, Finset.mem_filter]
  have hd : decode = PEqualNP.Outside.L_lib_25611.bank A := by
    dsimp only [decode, PEqualNP.Outside.L_lib_25611.bank]
    rw [hface]
    congr! (config := {partialApp := false})
  have hl : legal = PEqualNP.Outside.L_lib_25611.Legal A b t := by
    simp only [legal, hf, he, hface, PEqualNP.Outside.L_lib_25611.Legal]
    congr! (config := {partialApp := false})
  rw [hl, hd]
  have h := PEqualNP.Outside.L_lib_25611.solution hb ht A
  dsimp only [PEqualNP.Outside.L_lib_25611.edges, PEqualNP.Outside.L_lib_25611.lowers] at h
  dsimp only [sharp,tips]
  convert! h using 0
  congr! (config := {partialApp := false})
  all_goals
    refine PEqualNP.Outside.L_lib_25611.compare_filter ?_ ?_
    · congr!
    intro z
    apply iff_of_eq
    apply congrArg (fun n : ℕ => n = t)
    apply congrArg Finset.card
    refine PEqualNP.Outside.L_lib_25611.compare_filter rfl ?_
    intro i
    congr! (config := {partialApp := false})
