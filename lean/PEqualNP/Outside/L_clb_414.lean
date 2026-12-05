import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_414

section

namespace G234_aux

open scoped BigOperators

private theorem blocksCardOfPairs {α : Type*} [Fintype α]
    (F : Finset (Finset α)) {q : ℕ}
    (hsize : ∀ A ∈ F, A.card = q)
    (hpair : ∀ x y : α, x ≠ y → ∃! A, A ∈ F ∧ x ∈ A ∧ y ∈ A)
    (hq : 0 < q * (q - 1)) :
    F.card = Fintype.card α * (Fintype.card α - 1) / (q * (q - 1)) := by
  classical
  have hd : (F : Set (Finset α)).PairwiseDisjoint Finset.offDiag := by
    intro A hA B hB hne
    apply Finset.disjoint_left.mpr
    intro p hpA hpB
    obtain ⟨hxA, hyA, hxy⟩ := Finset.mem_offDiag.mp hpA
    obtain ⟨hxB, hyB, _⟩ := Finset.mem_offDiag.mp hpB
    obtain ⟨C, _, hC⟩ := hpair p.1 p.2 hxy
    exact hne ((hC A ⟨hA, hxA, hyA⟩).trans (hC B ⟨hB, hxB, hyB⟩).symm)
  have hu : F.biUnion Finset.offDiag = (Finset.univ : Finset α).offDiag := by
    ext p
    constructor
    · intro hp
      obtain ⟨A, _, hpA⟩ := Finset.mem_biUnion.mp hp
      exact Finset.offDiag_mono (Finset.subset_univ A) hpA
    · intro hp
      have hxy := (Finset.mem_offDiag.mp hp).2.2
      obtain ⟨A, ⟨hA, hxA, hyA⟩, _⟩ := hpair p.1 p.2 hxy
      exact Finset.mem_biUnion.mpr ⟨A, hA, Finset.mem_offDiag.mpr ⟨hxA, hyA, hxy⟩⟩
  have hc : F.card * (q * (q - 1)) = Fintype.card α * (Fintype.card α - 1) := calc
    F.card * (q * (q - 1)) = ∑ A ∈ F, A.offDiag.card := by
      symm
      apply Finset.sum_const_nat
      intro A hA
      rw [Finset.offDiag_card, hsize A hA, Nat.mul_sub, Nat.mul_one]
    _ = (F.biUnion Finset.offDiag).card := (Finset.card_biUnion hd).symm
    _ = Fintype.card α * (Fintype.card α - 1) := by
      rw [hu, Finset.offDiag_card, Finset.card_univ, Nat.mul_sub, Nat.mul_one]
  rw [← hc, Nat.mul_comm F.card, Nat.mul_div_cancel_left _ hq]

theorem lineKey {q d : ℕ} (a v : Fin d → ZMod q) (s t c : ZMod q) :
    (a + s • v) + c • ((a + t • v) - (a + s • v)) = a + (s + c * (t - s)) • v := by
  rw [show (a + t • v) - (a + s • v) = (t - s) • v by rw [sub_smul]; abel, smul_smul, add_assoc,
    ← add_smul]

theorem affineBlocks (q d : ℕ) (hp : Nat.Prime q) :
    ∃ F : Finset (Finset (Fin (q ^ d))),
      (∀ A ∈ F, A.card = q) ∧
      (∀ x y : Fin (q ^ d), x ≠ y → ∃! A, A ∈ F ∧ x ∈ A ∧ y ∈ A) ∧
      F.card = q ^ d * (q ^ d - 1) / (q * (q - 1)) := by
  classical
  letI : Fact (Nat.Prime q) := ⟨hp⟩
  letI : NeZero q := ⟨hp.ne_zero⟩
  let e : (Fin d → ZMod q) ≃ Fin (q ^ d) :=
    Fintype.equivFinOfCardEq (by simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card])
  let lm (u w : Fin d → ZMod q) (a : ZMod q) : Fin d → ZMod q := u + a • (w - u)
  have lm_inj : ∀ u w : Fin d → ZMod q, u ≠ w → Function.Injective (lm u w) := by
    intro u w huw a b hab
    have h1 : (a - b) • (w - u) = 0 := by
      simp only [lm] at hab
      rw [sub_smul, sub_eq_zero]; exact add_left_cancel hab
    rcases smul_eq_zero.mp h1 with h | h
    · exact sub_eq_zero.mp h
    · exact absurd (sub_eq_zero.mp h).symm huw
  let B (x y : Fin (q ^ d)) : Finset (Fin (q ^ d)) :=
    Finset.univ.image fun a : ZMod q => e (lm (e.symm x) (e.symm y) a)
  have hBmem {x y z : Fin (q ^ d)} :
      z ∈ B x y ↔ ∃ a : ZMod q, lm (e.symm x) (e.symm y) a = e.symm z := by
    constructor
    · intro hz
      obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hz
      refine ⟨a, e.injective ?_⟩
      simpa only [Equiv.apply_symm_apply] using ha
    · rintro ⟨a, ha⟩
      exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, by rw [ha, Equiv.apply_symm_apply]⟩
  let F : Finset (Finset (Fin (q ^ d))) :=
    (Finset.univ : Finset (Fin (q ^ d))).offDiag.image fun p => B p.1 p.2
  have hsize : ∀ A ∈ F, A.card = q := by
    intro A hA
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hA
    have hn : x ≠ y := (Finset.mem_offDiag.mp hxy).2.2
    have hi : Function.Injective (fun a : ZMod q => e (lm (e.symm x) (e.symm y) a)) :=
      e.injective.comp (lm_inj _ _ (show e.symm x ≠ e.symm y from fun he => hn (e.symm.injective he)))
    simpa only [B, Finset.card_univ, ZMod.card] using
      (Finset.card_image_of_injective (Finset.univ : Finset (ZMod q)) hi)
  have hline : ∀ a b x y : Fin (q ^ d), x ≠ y → x ∈ B a b → y ∈ B a b → B a b = B x y := by
    intro a b x y hxy hx hy
    obtain ⟨s, hs⟩ := hBmem.mp hx
    obtain ⟨t, ht⟩ := hBmem.mp hy
    have hst : t - s ≠ 0 := by
      intro h0
      apply hxy
      apply e.symm.injective
      rw [← hs, ← ht, sub_eq_zero.mp h0]
    ext z
    rw [hBmem, hBmem, ← hs, ← ht]
    simp only [lm]
    simp only [lineKey]
    constructor
    · rintro ⟨u, hu⟩
      refine ⟨(u - s) / (t - s), ?_⟩
      rw [div_mul_cancel₀ _ hst, add_sub_cancel]; exact hu
    · rintro ⟨c, hc⟩
      exact ⟨_, hc⟩
  have hpair : ∀ x y : Fin (q ^ d), x ≠ y → ∃! A, A ∈ F ∧ x ∈ A ∧ y ∈ A := by
    intro x y hxy
    refine ⟨B x y, ⟨?_, ?_, ?_⟩, ?_⟩
    · exact Finset.mem_image.mpr ⟨(x, y),
        Finset.mem_offDiag.mpr ⟨Finset.mem_univ x, Finset.mem_univ y, hxy⟩, rfl⟩
    · exact hBmem.mpr ⟨0, by simp [lm]⟩
    · exact hBmem.mpr ⟨1, by simp [lm]⟩
    · rintro A ⟨hA, hxA, hyA⟩
      obtain ⟨⟨a, b⟩, _, rfl⟩ := Finset.mem_image.mp hA
      exact hline a b x y hxy hxA hyA
  refine ⟨F, hsize, hpair, ?_⟩
  simpa only [Fintype.card_fin] using
    blocksCardOfPairs F hsize hpair (Nat.mul_pos hp.pos (Nat.sub_pos_of_lt hp.one_lt))


private def selectionRow {α : Type*} {L m : ℕ}
    (e : Fin L × Fin m ↪ α) (c : Fin L → Fin m) : Fin L ↪ α :=
  ⟨fun i => e (i, c i), fun _ _ h => congrArg Prod.fst (e.injective h)⟩

private def selectionSet {α : Type*} {L m : ℕ}
    (e : Fin L × Fin m ↪ α) (c : Fin L → Fin m) : Finset α :=
  Finset.univ.map (selectionRow e c)

private def selectionBad {α : Type*} [DecidableEq α] {L m : ℕ}
    (e : Fin L × Fin m ↪ α) (A : Finset α) : Finset (Fin L → Fin m) :=
  Finset.univ.filter (fun c => A ⊆ selectionSet e c)

private theorem mem_selectionBad {α : Type*} [DecidableEq α] {L m : ℕ}
    (e : Fin L × Fin m ↪ α) (A : Finset α) (c : Fin L → Fin m) :
    c ∈ selectionBad e A ↔ A ⊆ selectionSet e c := by
  simp only [selectionBad, Finset.mem_filter, Finset.mem_univ, true_and]

-- A bad coloring prescribes the colors of the rows occupied by A. Overwriting
-- those colors with arbitrary ones encodes both the bad coloring and the new colors.
private theorem selectionBad_card_mul {α : Type*} [DecidableEq α] {L m : ℕ}
    (e : Fin L × Fin m ↪ α) (hm : 1 ≤ m) (A : Finset α) (k : ℕ) (hk : k ≤ A.card) :
    (selectionBad e A).card * m ^ k ≤ m ^ L := by
  classical
  let E := selectionBad e A
  change E.card * m ^ k ≤ m ^ L
  by_cases hE : E.Nonempty
  · obtain ⟨c₀, hc₀⟩ := hE
    let D : Finset (Fin L) := Finset.univ.filter (fun i => e (i, c₀ i) ∈ A)
    have hmap : D.map (selectionRow e c₀) = A := by
      ext a
      constructor
      · intro ha
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ha
        exact (Finset.mem_filter.mp hi).2
      · intro ha
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ((mem_selectionBad e A c₀).mp hc₀ ha)
        exact Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, ha⟩, rfl⟩
    have hD : D.card = A.card :=
      (Finset.card_map (selectionRow e c₀)).symm.trans (congrArg Finset.card hmap)
    have hfixed (c : ↥E) (i : Fin L) (hi : i ∈ D) : c.val i = c₀ i := by
      have ha : e (i, c₀ i) ∈ A := (Finset.mem_filter.mp hi).2
      obtain ⟨j, _, hj⟩ := Finset.mem_map.mp ((mem_selectionBad e A c.val).mp c.property ha)
      have heq : (j, c.val j) = (i, c₀ i) := e.injective hj
      have hij : j = i := congrArg Prod.fst heq
      subst j
      exact congrArg Prod.snd heq
    let encode : ↥E × (↥D → Fin m) → (Fin L → Fin m) :=
      fun p i => if hi : i ∈ D then p.2 ⟨i, hi⟩ else p.1.val i
    have hinj : Function.Injective encode := by
      intro p q hpq
      apply Prod.ext
      · apply Subtype.ext
        funext i
        by_cases hi : i ∈ D
        · exact (hfixed p.1 i hi).trans (hfixed q.1 i hi).symm
        · simpa only [encode, dite_eq_right hi] using congrFun hpq i
      · funext i
        simpa only [encode, dite_eq_left i.property] using congrFun hpq i.val
    have hcard := Fintype.card_le_of_injective encode hinj
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe,
      Fintype.card_fin] at hcard
    have hkD : k ≤ D.card := by simpa only [hD] using hk
    exact (Nat.mul_le_mul_left _ (pow_le_pow_right' hm hkD)).trans hcard
  · have hzero : E = ∅ := Finset.not_nonempty_iff_eq_empty.mp hE
    simp [hzero]

private theorem selectionFamilyBound {α : Type*} [DecidableEq α] {L m : ℕ}
    (e : Fin L × Fin m ↪ α) (hm : 1 ≤ m) (C : Finset (Finset α)) (k : ℕ)
    (hc : 4 * C.card < m ^ k) (hk : ∀ A ∈ C, k ≤ A.card) :
    4 * (C.biUnion (selectionBad e)).card < m ^ L := by
  let B := C.biUnion (selectionBad e)
  change 4 * B.card < m ^ L
  have hcard : B.card * m ^ k ≤ C.card * m ^ L := calc
    B.card * m ^ k ≤ (∑ A ∈ C, (selectionBad e A).card) * m ^ k :=
      Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ = ∑ A ∈ C, (selectionBad e A).card * m ^ k := Finset.sum_mul _ _ _
    _ ≤ ∑ _A ∈ C, m ^ L := Finset.sum_le_sum fun A hA =>
      selectionBad_card_mul e hm A k (hk A hA)
    _ = C.card * m ^ L := by simp
  by_contra! h
  have hle : m ^ L * m ^ k ≤ (4 * C.card) * m ^ L := calc
    m ^ L * m ^ k ≤ (4 * B.card) * m ^ k := Nat.mul_le_mul_right _ h
    _ = 4 * (B.card * m ^ k) := Nat.mul_assoc _ _ _
    _ ≤ 4 * (C.card * m ^ L) := Nat.mul_le_mul_left _ hcard
    _ = (4 * C.card) * m ^ L := (Nat.mul_assoc _ _ _).symm
  have hmpos : 0 < m := by omega
  have hlt : (4 * C.card) * m ^ L < m ^ k * m ^ L :=
    mul_lt_mul_of_pos_right hc (pow_pos hmpos L)
  rw [Nat.mul_comm (m ^ L) (m ^ k)] at hle
  exact (not_lt_of_ge hle) hlt

-- Partition a portion of F into L disjoint rows of m choices each. Each coloring
-- selects one point per row, so a separate lower-tail estimate is unnecessary.
theorem randomSelection {α : Type*} [DecidableEq α] (F : Finset α) (L m : ℕ)
    (hm : 2 ≤ m) (hL : 2 * m * L ≤ F.card) (_hN : 16 * m < F.card)
    (C₁ C₂ C₃ : Finset (Finset α)) (k₁ k₂ k₃ : ℕ)
    (hc₁ : 4 * C₁.card < m ^ k₁) (hc₂ : 4 * C₂.card < m ^ k₂)
    (hc₃ : 4 * C₃.card < m ^ k₃)
    (hk₁ : ∀ A ∈ C₁, A ⊆ F ∧ k₁ ≤ A.card)
    (hk₂ : ∀ A ∈ C₂, A ⊆ F ∧ k₂ ≤ A.card)
    (hk₃ : ∀ A ∈ C₃, A ⊆ F ∧ k₃ ≤ A.card) :
    ∃ R : Finset α, R ⊆ F ∧ L ≤ R.card ∧ (∀ A ∈ C₁, ¬ A ⊆ R) ∧
      (∀ A ∈ C₂, ¬ A ⊆ R) ∧ (∀ A ∈ C₃, ¬ A ⊆ R) := by
  have hP : L * m ≤ F.card := calc
    L * m = m * L := Nat.mul_comm _ _
    _ ≤ 2 * (m * L) := by omega
    _ = 2 * m * L := (Nat.mul_assoc _ _ _).symm
    _ ≤ F.card := hL
  let toF : Fin L × Fin m ↪ ↥F :=
    (finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb hP)).trans F.equivFin.symm.toEmbedding
  let e : Fin L × Fin m ↪ α :=
    ⟨fun p => (toF p).val, fun _ _ h => toF.injective (Subtype.ext h)⟩
  let B₁ := C₁.biUnion (selectionBad e)
  let B₂ := C₂.biUnion (selectionBad e)
  let B₃ := C₃.biUnion (selectionBad e)
  let B := (B₁ ∪ B₂) ∪ B₃
  have hm' : 1 ≤ m := by omega
  have h₁ : 4 * B₁.card < m ^ L := selectionFamilyBound e hm' C₁ k₁ hc₁ fun A hA => (hk₁ A hA).2
  have h₂ : 4 * B₂.card < m ^ L := selectionFamilyBound e hm' C₂ k₂ hc₂ fun A hA => (hk₂ A hA).2
  have h₃ : 4 * B₃.card < m ^ L := selectionFamilyBound e hm' C₃ k₃ hc₃ fun A hA => (hk₃ A hA).2
  have hB : B.card ≤ B₁.card + B₂.card + B₃.card :=
    (Finset.card_union_le (B₁ ∪ B₂) B₃).trans
      (Nat.add_le_add_right (Finset.card_union_le B₁ B₂) _)
  have hlt : B.card < (Finset.univ : Finset (Fin L → Fin m)).card := by
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    omega
  obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have avoid (C : Finset (Finset α)) (hC : c ∉ C.biUnion (selectionBad e)) :
      ∀ A ∈ C, ¬ A ⊆ selectionSet e c := by
    intro A hA h
    exact hC (Finset.mem_biUnion.mpr ⟨A, hA, (mem_selectionBad e A c).mpr h⟩)
  refine ⟨selectionSet e c, ?_, ?_, avoid C₁ ?_, avoid C₂ ?_, avoid C₃ ?_⟩
  · intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ha
    exact (toF (i, c i)).property
  · simp only [selectionSet, Finset.card_map, Finset.card_univ, Fintype.card_fin, le_refl]
  · intro h
    exact hc (Finset.mem_union_left B₃ (Finset.mem_union_left B₂ h))
  · intro h
    exact hc (Finset.mem_union_left B₃ (Finset.mem_union_right B₁ h))
  · intro h
    exact hc (Finset.mem_union_right (B₁ ∪ B₂) h)

open Finset

def pairBlock {V : Type} [DecidableEq V] {F : Finset (Finset V)}
    (hF : ∀ x y : V, x ≠ y → ∃! A, A ∈ F ∧ x ∈ A ∧ y ∈ A) (x y : V) : Finset V :=
  if h : x ≠ y then F.choose (fun A => x ∈ A ∧ y ∈ A) (hF x y h) else ∅

lemma pairBlock_spec {V : Type} [DecidableEq V] {F : Finset (Finset V)}
    (hF : ∀ x y : V, x ≠ y → ∃! A, A ∈ F ∧ x ∈ A ∧ y ∈ A)
    {x y : V} (h : x ≠ y) : pairBlock hF x y ∈ F ∧ x ∈ pairBlock hF x y ∧
      y ∈ pairBlock hF x y := by
  rw [pairBlock, dif_pos h]
  exact Finset.choose_spec _ _ _

lemma pairBlock_eq {V : Type} [DecidableEq V] {F : Finset (Finset V)}
    (hF : ∀ x y : V, x ≠ y → ∃! A, A ∈ F ∧ x ∈ A ∧ y ∈ A)
    {x y : V} (h : x ≠ y) {A : Finset V} (hA : A ∈ F) (hx : x ∈ A) (hy : y ∈ A) :
    pairBlock hF x y = A := by
  obtain ⟨B, _, hB⟩ := hF x y h
  exact (hB _ (pairBlock_spec hF h)).trans (hB _ ⟨hA, hx, hy⟩).symm

lemma blocks_through_card {V : Type} [Fintype V] [DecidableEq V]
    {F : Finset (Finset V)} {q : ℕ} (hq : 2 ≤ q)
    (hc : ∀ A ∈ F, (A : Finset V).card = q)
    (hF : ∀ x y : V, x ≠ y → ∃! A, A ∈ F ∧ x ∈ A ∧ y ∈ A) (x : V) :
    (F.filter (x ∈ ·)).card = (Fintype.card V - 1) / (q - 1) := by
  classical
  let G := F.filter (x ∈ ·)
  have hdisj : (G : Set (Finset V)).PairwiseDisjoint (fun A => A.erase x) := by
    intro A hA B hB hne
    apply Finset.disjoint_left.mpr
    intro y hyA hyB
    obtain ⟨hyx, hyA⟩ := Finset.mem_erase.mp hyA
    obtain ⟨_, hyB⟩ := Finset.mem_erase.mp hyB
    obtain ⟨hAF, hxA⟩ := Finset.mem_filter.mp hA
    obtain ⟨hBF, hxB⟩ := Finset.mem_filter.mp hB
    exact hne ((pairBlock_eq hF hyx.symm hAF hxA hyA).symm.trans
      (pairBlock_eq hF hyx.symm hBF hxB hyB))
  have heq : G.biUnion (fun A => A.erase x) = Finset.univ.erase x := by
    ext y
    simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨A, _, hyx, _⟩
      exact hyx
    · intro hyx
      have hs := pairBlock_spec hF hyx.symm
      exact ⟨pairBlock hF x y, Finset.mem_filter.mpr ⟨hs.1, hs.2.1⟩, hyx, hs.2.2⟩
  have hsum := Finset.card_biUnion hdisj
  rw [heq, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ] at hsum
  have hone (A) (hA : A ∈ G) : (A.erase x).card = q - 1 := by
    obtain ⟨hAF, hxA⟩ := Finset.mem_filter.mp hA
    rw [Finset.card_erase_of_mem hxA, hc A hAF]
  rw [Finset.sum_congr rfl hone, Finset.sum_const, nsmul_eq_mul] at hsum
  change G.card = _
  rw [hsum, Nat.mul_div_cancel _ (by omega : 0 < q - 1)]
  simp

lemma card_biUnion_bound {α β : Type} [DecidableEq β] (I : Finset α) (K : α → Finset β)
    (k : ℕ) (h : ∀ i ∈ I, (K i).card ≤ k) : (I.biUnion K).card ≤ I.card * k := by
  calc
    _ ≤ ∑ i ∈ I, (K i).card := Finset.card_biUnion_le
    _ ≤ ∑ i ∈ I, k := Finset.sum_le_sum h
    _ = _ := by simp

lemma pairBlock_image_card {V : Type} [DecidableEq V] {F : Finset (Finset V)}
    (hF : ∀ x y : V, x ≠ y → ∃! A, A ∈ F ∧ x ∈ A ∧ y ∈ A)
    {x : V} {A T : Finset V} (hA : A ∈ F) (hxA : x ∉ A) (hT : T ⊆ A) :
    (T.image (pairBlock hF x)).card = T.card := by
  apply Finset.card_image_of_injOn
  intro z hzt w hwt he
  by_contra hne
  have hzA := hT hzt
  have hwA := hT hwt
  have hxz : x ≠ z := fun h => hxA (h.symm ▸ hzA)
  have hxw : x ≠ w := fun h => hxA (h.symm ▸ hwA)
  have hz := pairBlock_spec hF hxz
  have hw := pairBlock_spec hF hxw
  have he' := (pairBlock_eq hF hne hz.1 hz.2.2 (he.symm ▸ hw.2.2)).symm.trans
    (pairBlock_eq hF hne hA hzA hwA)
  exact hxA (he' ▸ hz.2.1)

lemma pairBlock_images_disjoint {V : Type} [DecidableEq V] {F : Finset (Finset V)}
    (hF : ∀ x y : V, x ≠ y → ∃! A, A ∈ F ∧ x ∈ A ∧ y ∈ A)
    {x y : V} {T : Finset V} (hxy : x ≠ y)
    (hT : ∀ z ∈ T, z ∉ pairBlock hF x y) :
    Disjoint (T.image (pairBlock hF x)) (T.image (pairBlock hF y)) := by
  have hxy' := pairBlock_spec hF hxy
  refine Finset.disjoint_left.mpr ?_
  intro A hxA hyA
  obtain ⟨z, hzT, rfl⟩ := Finset.mem_image.mp hxA
  obtain ⟨w, hwT, he⟩ := Finset.mem_image.mp hyA
  have hxz : x ≠ z := fun h => hT z hzT (h ▸ hxy'.2.1)
  have hyw : y ≠ w := fun h => hT w hwT (h ▸ hxy'.2.2)
  have hz := pairBlock_spec hF hxz
  have hw := pairBlock_spec hF hyw
  have he' := pairBlock_eq hF hxy hz.1 hz.2.1 (he ▸ hw.2.1)
  exact hT z hzT (he'.symm ▸ hz.2.2)

def throughCerts {V : Type} [Fintype V] [DecidableEq V]
    {F : Finset (Finset V)}
    (hF : ∀ x y : V, x ≠ y → ∃! A, A ∈ F ∧ x ∈ A ∧ y ∈ A) (r : ℕ) :
    Finset (Finset (Finset V)) :=
  Finset.univ.biUnion fun x : V =>
    Finset.univ.biUnion fun y : V =>
      (F.filter (x ∈ ·)).biUnion fun A =>
        ((A.powersetCard r).filter (fun _ => x ≠ y ∧ y ∉ A)).image fun T =>
          T.image (pairBlock hF y)

def awayCerts {V : Type} [Fintype V] [DecidableEq V]
    {F : Finset (Finset V)}
    (hF : ∀ x y : V, x ≠ y → ∃! A, A ∈ F ∧ x ∈ A ∧ y ∈ A) (t : ℕ) :
    Finset (Finset (Finset V)) :=
  Finset.univ.biUnion fun x : V =>
    Finset.univ.biUnion fun y : V =>
      F.biUnion fun A =>
        ((A.powersetCard t).filter fun T =>
          x ≠ y ∧ x ∉ A ∧ y ∉ A ∧ ∀ z ∈ T, z ∉ pairBlock hF x y).image fun T =>
            T.image (pairBlock hF x) ∪ T.image (pairBlock hF y)

def coveredBlocks {V : Type} [DecidableEq V] (F : Finset (Finset V))
    (x y : V) (S : Finset V) : Finset (Finset V) :=
  F.filter fun A => x ∉ A ∧ y ∉ A ∧ 2 ≤ (S ∩ A).card

def manyCerts {V : Type} [Fintype V] [DecidableEq V] (F : Finset (Finset V)) (s M : ℕ) :
    Finset (Finset (Finset V)) :=
  Finset.univ.biUnion fun x : V =>
    Finset.univ.biUnion fun y : V =>
      (((Finset.univ : Finset V).powersetCard s).filter
        fun S => M ≤ (coveredBlocks F x y S).card).image (coveredBlocks F x y)

lemma throughCerts_card {V : Type} [Fintype V] [DecidableEq V]
    {F : Finset (Finset V)} {q r : ℕ}
    (hq : 2 ≤ q) (hc : ∀ A ∈ F, (A : Finset V).card = q)
    (hF : ∀ x y : V, x ≠ y → ∃! A, A ∈ F ∧ x ∈ A ∧ y ∈ A) :
    (throughCerts hF r).card ≤ (Fintype.card V)^2 *
      ((Fintype.card V - 1) / (q - 1)) * q.choose r := by
  classical
  unfold throughCerts
  rw [pow_two, mul_assoc, mul_assoc]
  rw [← Finset.card_univ (α := V)]
  apply card_biUnion_bound
  intro x _
  apply card_biUnion_bound
  intro y _
  change _ ≤ ((Fintype.card V - 1) / (q - 1)) * q.choose r
  rw [← blocks_through_card hq hc hF x]
  apply card_biUnion_bound
  intro A hA
  refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
  rw [Finset.card_powersetCard, hc A (Finset.mem_filter.mp hA).1]

lemma awayCerts_card {V : Type} [Fintype V] [DecidableEq V]
    {F : Finset (Finset V)} {q t : ℕ}
    (hc : ∀ A ∈ F, (A : Finset V).card = q)
    (hF : ∀ x y : V, x ≠ y → ∃! A, A ∈ F ∧ x ∈ A ∧ y ∈ A) :
    (awayCerts hF t).card ≤ (Fintype.card V)^2 * F.card * q.choose t := by
  classical
  unfold awayCerts
  rw [pow_two, mul_assoc, mul_assoc]
  rw [← Finset.card_univ (α := V)]
  apply card_biUnion_bound
  intro x _
  apply card_biUnion_bound
  intro y _
  apply card_biUnion_bound
  intro A hA
  refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
  rw [Finset.card_powersetCard, hc A hA]

lemma manyCerts_card {V : Type} [Fintype V] [DecidableEq V]
    (F : Finset (Finset V)) (s M : ℕ) :
    (manyCerts F s M).card ≤ (Fintype.card V)^2 * (Fintype.card V).choose s := by
  unfold manyCerts
  rw [pow_two, mul_assoc, ← Finset.card_univ (α := V)]
  apply card_biUnion_bound
  intro x _
  apply card_biUnion_bound
  intro y _
  exact Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans_eq
    (Finset.card_powersetCard _ _))

lemma throughCerts_spec {V : Type} [Fintype V] [DecidableEq V]
    {F : Finset (Finset V)}
    (hF : ∀ x y : V, x ≠ y → ∃! A, A ∈ F ∧ x ∈ A ∧ y ∈ A) (r : ℕ) :
    ∀ K ∈ throughCerts hF r, K ⊆ F ∧ r ≤ K.card := by
  intro K hK
  obtain ⟨x, _, h⟩ := Finset.mem_biUnion.mp hK
  obtain ⟨y, _, h⟩ := Finset.mem_biUnion.mp h
  obtain ⟨A, hA, h⟩ := Finset.mem_biUnion.mp h
  obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp h
  obtain ⟨hTF, _, hyA⟩ := Finset.mem_filter.mp hT
  obtain ⟨hTA, hTr⟩ := Finset.mem_powersetCard.mp hTF
  refine ⟨?_, ((pairBlock_image_card hF (Finset.mem_filter.mp hA).1 hyA hTA).trans hTr).ge⟩
  intro B hB
  obtain ⟨z, hzT, rfl⟩ := Finset.mem_image.mp hB
  exact (pairBlock_spec hF (show y ≠ z from fun e => hyA (e.symm ▸ hTA hzT))).1

lemma awayCerts_spec {V : Type} [Fintype V] [DecidableEq V]
    {F : Finset (Finset V)}
    (hF : ∀ x y : V, x ≠ y → ∃! A, A ∈ F ∧ x ∈ A ∧ y ∈ A) (t : ℕ) :
    ∀ K ∈ awayCerts hF t, K ⊆ F ∧ 2*t ≤ K.card := by
  classical
  intro K hK
  obtain ⟨x, _, h⟩ := Finset.mem_biUnion.mp hK
  obtain ⟨y, _, h⟩ := Finset.mem_biUnion.mp h
  obtain ⟨A, hA, h⟩ := Finset.mem_biUnion.mp h
  obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp h
  obtain ⟨hTF, hxy, hxA, hyA, hout⟩ := Finset.mem_filter.mp hT
  obtain ⟨hTA, hTt⟩ := Finset.mem_powersetCard.mp hTF
  constructor
  · intro B hB
    rcases Finset.mem_union.mp hB with hB | hB
    · obtain ⟨z, hzT, rfl⟩ := Finset.mem_image.mp hB
      exact (pairBlock_spec hF (show x ≠ z from fun e => hxA (e.symm ▸ hTA hzT))).1
    · obtain ⟨z, hzT, rfl⟩ := Finset.mem_image.mp hB
      exact (pairBlock_spec hF (show y ≠ z from fun e => hyA (e.symm ▸ hTA hzT))).1
  · rw [Finset.card_union_of_disjoint (pairBlock_images_disjoint hF hxy hout),
      pairBlock_image_card hF hA hxA hTA, pairBlock_image_card hF hA hyA hTA, hTt]
    omega

lemma manyCerts_spec {V : Type} [Fintype V] [DecidableEq V]
    (F : Finset (Finset V)) (s M : ℕ) :
    ∀ K ∈ manyCerts F s M, K ⊆ F ∧ M ≤ K.card := by
  intro K hK
  obtain ⟨x, _, h⟩ := Finset.mem_biUnion.mp hK
  obtain ⟨y, _, h⟩ := Finset.mem_biUnion.mp h
  obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp h
  exact ⟨Finset.filter_subset _ _, (Finset.mem_filter.mp hS).2⟩


lemma noThrough {V : Type} [Fintype V] [DecidableEq V]
    {F R : Finset (Finset V)} {r : ℕ}
    (hF : ∀ x y : V, x ≠ y → ∃! A, A ∈ F ∧ x ∈ A ∧ y ∈ A)
    (hR : ∀ K ∈ throughCerts hF r, ¬ K ⊆ R)
    {x y : V} (hxy : x ≠ y) {S A : Finset V}
    (hout : ∀ z ∈ S, z ∉ pairBlock hF x y)
    (hy : ∀ z ∈ S, pairBlock hF y z ∈ R)
    (hA : A ∈ F) (hxA : x ∈ A) (hr : 1 ≤ r) :
    (S ∩ A).card ≤ r-1 := by
  by_contra hbad
  have hrA : r ≤ (S ∩ A).card := by omega
  obtain ⟨T, hT, hTr⟩ := Finset.exists_subset_card_eq hrA
  have hTA : T ⊆ A := fun z hz => (Finset.mem_inter.mp (hT hz)).2
  have hTS : T ⊆ S := fun z hz => (Finset.mem_inter.mp (hT hz)).1
  have hyA : y ∉ A := by
    intro hyA
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
    exact hout z (hTS hz) ((pairBlock_eq hF hxy hA hxA hyA).symm ▸ hTA hz)
  apply hR (T.image (pairBlock hF y))
  · unfold throughCerts
    exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x,
      Finset.mem_biUnion.mpr ⟨y, Finset.mem_univ y,
        Finset.mem_biUnion.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, hxA⟩,
          Finset.mem_image.mpr ⟨T, Finset.mem_filter.mpr
            ⟨Finset.mem_powersetCard.mpr ⟨hTA, hTr⟩, hxy, hyA⟩, rfl⟩⟩⟩⟩
  · intro B hB
    obtain ⟨z, hzT, rfl⟩ := Finset.mem_image.mp hB
    exact hy z (hTS hzT)

lemma noAway {V : Type} [Fintype V] [DecidableEq V]
    {F R : Finset (Finset V)} {t : ℕ}
    (hF : ∀ x y : V, x ≠ y → ∃! A, A ∈ F ∧ x ∈ A ∧ y ∈ A)
    (hR : ∀ K ∈ awayCerts hF t, ¬ K ⊆ R)
    {x y : V} (hxy : x ≠ y) {S A : Finset V}
    (hout : ∀ z ∈ S, z ∉ pairBlock hF x y)
    (hx : ∀ z ∈ S, pairBlock hF x z ∈ R)
    (hy : ∀ z ∈ S, pairBlock hF y z ∈ R)
    (hA : A ∈ F) (hxA : x ∉ A) (hyA : y ∉ A) (ht : 1 ≤ t) :
    (S ∩ A).card ≤ t-1 := by
  classical
  by_contra hbad
  have htA : t ≤ (S ∩ A).card := by omega
  obtain ⟨T, hT, hTt⟩ := Finset.exists_subset_card_eq htA
  have hTA : T ⊆ A := fun z hz => (Finset.mem_inter.mp (hT hz)).2
  have hTS : T ⊆ S := fun z hz => (Finset.mem_inter.mp (hT hz)).1
  apply hR (T.image (pairBlock hF x) ∪ T.image (pairBlock hF y))
  · unfold awayCerts
    exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x,
      Finset.mem_biUnion.mpr ⟨y, Finset.mem_univ y,
        Finset.mem_biUnion.mpr ⟨A, hA, Finset.mem_image.mpr
          ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hTA, hTt⟩,
            hxy, hxA, hyA, fun z hz => hout z (hTS hz)⟩, rfl⟩⟩⟩⟩
  · intro B hB
    rcases Finset.mem_union.mp hB with hB | hB
    · obtain ⟨z, hzT, rfl⟩ := Finset.mem_image.mp hB
      exact hx z (hTS hzT)
    · obtain ⟨z, hzT, rfl⟩ := Finset.mem_image.mp hB
      exact hy z (hTS hzT)

lemma triangular_double (n : ℕ) : 2 * (n * (n-1) / 2) = n * (n-1) := by
  have hd : 2 ∣ n * (n-1) := by
    by_cases h : n % 2 = 0
    · exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h) _
    · exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero
        (show (n-1) % 2 = 0 by omega)) _
  rw [Nat.mul_comm, Nat.div_mul_cancel hd]

set_option maxHeartbeats 800000 in
lemma noObstruction {V : Type} [Fintype V] [DecidableEq V]
    {F R : Finset (Finset V)} {r t s M : ℕ}
    (hF : ∀ x y : V, x ≠ y → ∃! A, A ∈ F ∧ x ∈ A ∧ y ∈ A)
    (hr : 2 ≤ r) (ht : 3 ≤ t) (hM : 1 ≤ M)
    (hgap : M * ((t-1)*(t-2)/2) ≤ s*(s-1)/2 - s*(r-1))
    (hR₁ : ∀ K ∈ throughCerts hF r, ¬ K ⊆ R)
    (hR₂ : ∀ K ∈ awayCerts hF t, ¬ K ⊆ R)
    (hR₃ : ∀ K ∈ manyCerts F s M, ¬ K ⊆ R)
    {x y : V} (hxy : x ≠ y) {S : Finset V} (hS : S.card = s)
    (hout : ∀ z ∈ S, z ∉ pairBlock hF x y)
    (hx : ∀ z ∈ S, pairBlock hF x z ∈ R)
    (hy : ∀ z ∈ S, pairBlock hF y z ∈ R)
    (hp : ∀ z ∈ S, ∀ w ∈ S, z ≠ w → pairBlock hF z w ∈ R) : False := by
  classical
  let H := coveredBlocks F x y S
  let through (z : V) := ({z} : Finset V) ×ˢ
    ((S ∩ pairBlock hF x z) ∪ (S ∩ pairBlock hF y z))
  let away (A : Finset V) := (S ∩ A).offDiag
  have hxy' := pairBlock_spec hF hxy
  have hyx' : pairBlock hF y x = pairBlock hF x y :=
    pairBlock_eq hF hxy.symm hxy'.1 hxy'.2.2 hxy'.2.1
  have hthrough : (S.biUnion through).card ≤ s * (2*(r-1)) := by
    rw [← hS]
    apply card_biUnion_bound
    intro z hz
    have hxz := pairBlock_spec hF
      (show x ≠ z from fun e => hout z hz (e ▸ hxy'.2.1))
    have hyz := pairBlock_spec hF
      (show y ≠ z from fun e => hout z hz (e ▸ hxy'.2.2))
    have h1 := noThrough hF hR₁ hxy hout hy hxz.1 hxz.2.1 (by omega)
    have h2 := noThrough hF hR₁ hxy.symm (by simpa only [hyx'] using hout)
      hx hyz.1 hyz.2.1 (by omega)
    simp only [through, Finset.card_product, Finset.card_singleton, one_mul]
    exact (Finset.card_union_le _ _).trans (by omega)
  have haway : (H.biUnion away).card ≤ H.card * ((t-1)*(t-2)) := by
    apply card_biUnion_bound
    intro A hA
    obtain ⟨hAF, hxA, hyA, _⟩ := Finset.mem_filter.mp hA
    have ha := noAway hF hR₂ hxy hout hx hy hAF hxA hyA (by omega)
    rw [show (t-2) = (t-1)-1 by omega]
    simpa only [away, Finset.offDiag_card, Nat.mul_sub_left_distrib, Nat.mul_one] using
      Nat.mul_le_mul ha (Nat.sub_le_sub_right ha 1)
  have hcover : S.offDiag ⊆ S.biUnion through ∪ H.biUnion away := by
    rintro ⟨z, w⟩ hzw
    obtain ⟨hz, hw, hne⟩ := Finset.mem_offDiag.mp hzw
    have hA := pairBlock_spec hF hne
    by_cases hAx : x ∈ pairBlock hF z w
    · have hxz : x ≠ z := fun e => hout z hz (e ▸ hxy'.2.1)
      have he := pairBlock_eq hF hxz hA.1 hAx hA.2.1
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr ⟨z, hz,
        Finset.mem_product.mpr ⟨Finset.mem_singleton_self z,
          Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨hw, he.symm ▸ hA.2.2⟩))⟩⟩))
    by_cases hAy : y ∈ pairBlock hF z w
    · have hyz : y ≠ z := fun e => hout z hz (e ▸ hxy'.2.2)
      have he := pairBlock_eq hF hyz hA.1 hAy hA.2.1
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr ⟨z, hz,
        Finset.mem_product.mpr ⟨Finset.mem_singleton_self z,
          Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨hw, he.symm ▸ hA.2.2⟩))⟩⟩))
    have hz' := Finset.mem_inter.mpr ⟨hz, hA.2.1⟩
    have hw' := Finset.mem_inter.mpr ⟨hw, hA.2.2⟩
    have h2 := Finset.one_lt_card.mpr ⟨z, hz', w, hw', hne⟩
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨pairBlock hF z w,
      Finset.mem_filter.mpr ⟨hA.1, hAx, hAy, h2⟩, Finset.mem_offDiag.mpr ⟨hz', hw', hne⟩⟩))
  have hcount : s*(s-1) ≤ s*(2*(r-1)) + H.card*((t-1)*(t-2)) := by
    have hc := (Finset.card_le_card hcover).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add hthrough haway))
    simpa only [Finset.offDiag_card, hS, Nat.mul_sub_left_distrib, Nat.mul_one] using hc
  let D := (t-1)*(t-2)/2
  have hD : 0 < D := by
    have h := Nat.mul_le_mul (show 2 ≤ t-1 by omega) (show 1 ≤ t-2 by omega)
    change 0 < (t-1)*(t-2)/2
    omega
  have hpos : 0 < M*D := Nat.mul_pos (by omega) hD
  change M*D ≤ _ at hgap
  have hs2 := (triangular_double s).symm
  have ht2 : (t-1)*(t-2) = 2*D := by
    simpa only [show t-1-1 = t-2 by omega, D] using (triangular_double (t-1)).symm
  rw [hs2, ht2, ← mul_left_comm 2 s, ← mul_left_comm 2 H.card] at hcount
  have hMH : M ≤ H.card := by
    have hmul : M*D ≤ H.card*D := by omega
    exact Nat.le_of_mul_le_mul_right hmul hD
  have hHR : H ⊆ R := by
    intro A hA
    obtain ⟨hAF, _, _, h2⟩ := Finset.mem_filter.mp hA
    obtain ⟨z, hz, w, hw, hne⟩ := Finset.one_lt_card.mp h2
    obtain ⟨hzS, hzA⟩ := Finset.mem_inter.mp hz
    obtain ⟨hwS, hwA⟩ := Finset.mem_inter.mp hw
    exact pairBlock_eq hF hne hAF hzA hwA ▸ hp z hzS w hwS hne
  apply hR₃ H ?_ hHR
  unfold manyCerts
  exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x,
    Finset.mem_biUnion.mpr ⟨y, Finset.mem_univ y, Finset.mem_image.mpr
      ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ S, hS⟩, hMH⟩, rfl⟩⟩⟩

set_option maxHeartbeats 800000 in
lemma extractBlocks {q d L r t s M : ℕ}
    {F R : Finset (Finset (Fin (q^d)))}
    (hc : ∀ A ∈ F, (A : Finset (Fin (q^d))).card = q)
    (hF : ∀ x y : Fin (q^d), x ≠ y → ∃! A, A ∈ F ∧ x ∈ A ∧ y ∈ A)
    (hRF : R ⊆ F) (hRL : L ≤ R.card) (hr : 2 ≤ r) (ht : 3 ≤ t) (hM : 1 ≤ M)
    (hgap : M * ((t-1)*(t-2)/2) ≤ s*(s-1)/2 - s*(r-1))
    (hR₁ : ∀ K ∈ throughCerts hF r, ¬ K ⊆ R)
    (hR₂ : ∀ K ∈ awayCerts hF t, ¬ K ⊆ R)
    (hR₃ : ∀ K ∈ manyCerts F s M, ¬ K ⊆ R) :
    ∃ B : Fin L → Fin q → Fin (q ^ d),
      (∀ u : Fin L, ∀ a b : Fin q, (a : ℕ) < (b : ℕ) → (B u a : ℕ) < (B u b : ℕ)) ∧
      (∀ u₁ u₂ : Fin L, u₁ ≠ u₂ → ∀ a₁ b₁ a₂ b₂ : Fin q, a₁ ≠ b₁ →
        B u₁ a₁ = B u₂ a₂ → B u₁ b₁ = B u₂ b₂ → False) ∧
      (∀ u : Fin L, ∀ a b : Fin q, a ≠ b → ∀ S : Finset (Fin (q ^ d)), S.card = s →
        (∀ z ∈ S, ∀ c : Fin q, B u c ≠ z) →
        (∀ z ∈ S, ∃ u₁ : Fin L, (u₁ : ℕ) < (u : ℕ) ∧
          (∃ c₁ c₂ : Fin q, B u₁ c₁ = B u a ∧ B u₁ c₂ = z)) →
        (∀ z ∈ S, ∃ u₂ : Fin L, (u₂ : ℕ) < (u : ℕ) ∧
          (∃ c₁ c₂ : Fin q, B u₂ c₁ = B u b ∧ B u₂ c₂ = z)) →
        (∀ z₁ ∈ S, ∀ z₂ ∈ S, z₁ ≠ z₂ → ∃ u₃ : Fin L, (u₃ : ℕ) < (u : ℕ) ∧
          (∃ c₁ c₂ : Fin q, B u₃ c₁ = z₁ ∧ B u₃ c₂ = z₂)) → False) := by
  classical
  let W := Fin (q^d)
  let E : Fin R.card ≃ (R : Type) := R.equivFin.symm
  let A (u : Fin L) : Finset W := E (Fin.castLE hRL u)
  have hAR (u : Fin L) : A u ∈ R := (E (Fin.castLE hRL u)).2
  have hAF (u : Fin L) : A u ∈ F := hRF (hAR u)
  have hAinj : Function.Injective A := by
    intro u v huv
    have he := E.injective (Subtype.ext (show ((E (Fin.castLE hRL u)) : Finset W) =
      ((E (Fin.castLE hRL v)) : Finset W) from huv))
    exact Fin.ext (congrArg (fun i : Fin R.card => i.val) he)
  let O (u : Fin L) : Fin q ≃o (A u : Type) := (A u).orderIsoOfFin (hc (A u) (hAF u))
  let B (u : Fin L) (a : Fin q) : W := O u a
  have hB (u : Fin L) (a : Fin q) : B u a ∈ A u := (O u a).2
  have hBi (u : Fin L) : Function.Injective (B u) := fun _ _ he =>
    (O u).injective (Subtype.ext he)
  have hPair {x y : W} (hne : x ≠ y) (u : Fin L) (hx : x ∈ A u) (hy : y ∈ A u) :
      pairBlock hF x y ∈ R := by
    rw [pairBlock_eq hF hne (hAF u) hx hy]
    exact hAR u
  refine ⟨B, ?_, ?_, ?_⟩
  · intro u a b hab
    exact (O u).strictMono hab
  · intro u v huv a b c e hab hac hbe
    have hne := fun he => hab (hBi u he)
    have h1 := pairBlock_eq hF hne (hAF u) (hB u a) (hB u b)
    have h2 := pairBlock_eq hF hne (hAF v) (hac.symm ▸ hB v c) (hbe.symm ▸ hB v e)
    exact huv (hAinj (h1.symm.trans h2))
  · intro u a b hab S hS hOutside hx hy hp
    let x := B u a
    let y := B u b
    have hxy : x ≠ y := fun he => hab (hBi u he)
    have hout (z : W) (hzS : z ∈ S) : z ∉ pairBlock hF x y := by
      rw [pairBlock_eq hF hxy (hAF u) (hB u a) (hB u b)]
      intro hz
      let c := (O u).symm ⟨z, hz⟩
      exact hOutside z hzS c (congrArg Subtype.val ((O u).apply_symm_apply ⟨z, hz⟩))
    have hxR (z : W) (hz : z ∈ S) : pairBlock hF x z ∈ R := by
      obtain ⟨v, _, a', c', ha', hc'⟩ := hx z hz
      exact hPair (hOutside z hz a) v (show B u a ∈ A v from ha' ▸ hB v a') (hc' ▸ hB v c')
    have hyR (z : W) (hz : z ∈ S) : pairBlock hF y z ∈ R := by
      obtain ⟨v, _, b', c', hb', hc'⟩ := hy z hz
      exact hPair (hOutside z hz b) v (show B u b ∈ A v from hb' ▸ hB v b') (hc' ▸ hB v c')
    have hpR (z : W) (hz : z ∈ S) (w : W) (hw : w ∈ S) (hne : z ≠ w) :
        pairBlock hF z w ∈ R := by
      obtain ⟨v, _, c', d', hc', hd'⟩ := hp z hz w hw hne
      exact hPair hne v (hc' ▸ hB v c') (hd' ▸ hB v d')
    exact noObstruction hF hr ht hM hgap hR₁ hR₂ hR₃ hxy hS hout hxR hyR hpR

end G234_aux

open G234_aux

set_option maxHeartbeats 1000000 in
theorem G234 :
    ∀ (q d L m r t s M : ℕ), Nat.Prime q → 2 ≤ d → 2 ≤ m → 2 ≤ r → 3 ≤ t → 2 ≤ s → 1 ≤ M → 2 * m * L ≤ q ^ d * (q ^ d - 1) / (q * (q - 1)) → 16 * m < q ^ d * (q ^ d - 1) / (q * (q - 1)) → 4 * (q ^ d) ^ 2 * ((q ^ d - 1) / (q - 1)) * q.choose r < m ^ r → 4 * (q ^ d) ^ 2 * (q ^ d * (q ^ d - 1) / (q * (q - 1))) * q.choose t < m ^ (2 * t) → M * ((t - 1) * (t - 2) / 2) ≤ s * (s - 1) / 2 - s * (r - 1) → 4 * (q ^ d) ^ 2 * (q ^ d).choose s < m ^ M → ∃ B : Fin L → Fin q → Fin (q ^ d), (∀ u : Fin L, ∀ a b : Fin q, (a : ℕ) < (b : ℕ) → (B u a : ℕ) < (B u b : ℕ)) ∧ (∀ u₁ u₂ : Fin L, u₁ ≠ u₂ → ∀ a₁ b₁ a₂ b₂ : Fin q, a₁ ≠ b₁ → B u₁ a₁ = B u₂ a₂ → B u₁ b₁ = B u₂ b₂ → False) ∧ (∀ u : Fin L, ∀ a b : Fin q, a ≠ b → ∀ S : Finset (Fin (q ^ d)), S.card = s → (∀ z ∈ S, ∀ c : Fin q, B u c ≠ z) → (∀ z ∈ S, ∃ u₁ : Fin L, (u₁ : ℕ) < (u : ℕ) ∧ (∃ c₁ c₂ : Fin q, B u₁ c₁ = B u a ∧ B u₁ c₂ = z)) → (∀ z ∈ S, ∃ u₂ : Fin L, (u₂ : ℕ) < (u : ℕ) ∧ (∃ c₁ c₂ : Fin q, B u₂ c₁ = B u b ∧ B u₂ c₂ = z)) → (∀ z₁ ∈ S, ∀ z₂ ∈ S, z₁ ≠ z₂ → ∃ u₃ : Fin L, (u₃ : ℕ) < (u : ℕ) ∧ (∃ c₁ c₂ : Fin q, B u₃ c₁ = z₁ ∧ B u₃ c₂ = z₂)) → False) := by
  classical
  intro q d L m r t s M hp _ hm hr ht _ hM hL hN h₁ h₂ hgap h₃
  obtain ⟨F, hc, hF, hFc⟩ := affineBlocks q d hp
  have b₁ : 4 * (throughCerts hF r).card < m^r := by
    apply lt_of_le_of_lt (Nat.mul_le_mul_left 4 (throughCerts_card hp.two_le hc hF))
    simpa only [Fintype.card_fin, mul_assoc] using h₁
  have b₂ : 4 * (awayCerts hF t).card < m^(2*t) := by
    apply lt_of_le_of_lt (Nat.mul_le_mul_left 4 (awayCerts_card hc hF))
    simpa only [Fintype.card_fin, hFc, mul_assoc] using h₂
  have b₃ : 4 * (manyCerts F s M).card < m^M := by
    apply lt_of_le_of_lt (Nat.mul_le_mul_left 4 (manyCerts_card F s M))
    simpa only [Fintype.card_fin, mul_assoc] using h₃
  obtain ⟨R, hRF, hRL, hR₁, hR₂, hR₃⟩ :=
    randomSelection F L m hm (hFc.symm ▸ hL) (hFc.symm ▸ hN)
      (throughCerts hF r) (awayCerts hF t) (manyCerts F s M) r (2*t) M
      b₁ b₂ b₃ (throughCerts_spec hF r) (awayCerts_spec hF t) (manyCerts_spec F s M)
  exact extractBlocks hc hF hRF hRL hr ht hM hgap hR₁ hR₂ hR₃

end

section

theorem G239 : ∀ (v w L k s : ℕ) (B : Fin L → Fin w → Fin v) (t : Fin L) (h x : Fin (v * (v - 1) / 2) → Bool) (y : Fin (w * (w - 1) / 2) → Bool), 1 ≤ s → s < k → (∀ u : Fin L, ∀ a b : Fin w, (a : ℕ) < (b : ℕ) → (B u a : ℕ) < (B u b : ℕ)) → (∀ u₁ u₂ : Fin L, u₁ ≠ u₂ → ∀ a₁ b₁ a₂ b₂ : Fin w, a₁ ≠ b₁ → B u₁ a₁ = B u₂ a₂ → B u₁ b₁ = B u₂ b₂ → False) → (∀ a b : Fin w, a ≠ b → ∀ S : Finset (Fin v), S.card = s → (∀ z ∈ S, ∀ c : Fin w, B t c ≠ z) → (∀ z ∈ S, ∃ u₁ : Fin L, (u₁ : ℕ) < (t : ℕ) ∧ (∃ c₁ c₂ : Fin w, B u₁ c₁ = B t a ∧ B u₁ c₂ = z)) → (∀ z ∈ S, ∃ u₂ : Fin L, (u₂ : ℕ) < (t : ℕ) ∧ (∃ c₁ c₂ : Fin w, B u₂ c₁ = B t b ∧ B u₂ c₂ = z)) → (∀ z₁ ∈ S, ∀ z₂ ∈ S, z₁ ≠ z₂ → ∃ u₃ : Fin L, (u₃ : ℕ) < (t : ℕ) ∧ (∃ c₁ c₂ : Fin w, B u₃ c₁ = z₁ ∧ B u₃ c₂ = z₂)) → False) → (∀ i j : Fin v, (i : ℕ) < (j : ℕ) → (List.ofFn h).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true → ∃ u : Fin L, (u : ℕ) < (t : ℕ) ∧ (∃ c₁ c₂ : Fin w, B u c₁ = i ∧ B u c₂ = j)) → (¬ ∃ K : Finset (Fin v), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) → (List.ofFn h).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) → (∀ a b : Fin w, (a : ℕ) < (b : ℕ) → (List.ofFn y).getD ((b : ℕ) * ((b : ℕ) - 1) / 2 + (a : ℕ)) false = true → (List.ofFn x).getD ((B t b : ℕ) * ((B t b : ℕ) - 1) / 2 + (B t a : ℕ)) false = true) → (∀ i j : Fin v, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true → (List.ofFn h).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true ∨ ∃ a b : Fin w, (a : ℕ) < (b : ℕ) ∧ B t a = i ∧ B t b = j ∧ (List.ofFn y).getD ((b : ℕ) * ((b : ℕ) - 1) / 2 + (a : ℕ)) false = true) → ((∃ K : Finset (Fin w), K.card = k ∧ ∀ a ∈ K, ∀ b ∈ K, (a : ℕ) < (b : ℕ) → (List.ofFn y).getD ((b : ℕ) * ((b : ℕ) - 1) / 2 + (a : ℕ)) false = true) → ∃ K : Finset (Fin v), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) ∧ ((∃ K : Finset (Fin v), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) → ∃ K : Finset (Fin w), K.card = k - s + 1 ∧ ∀ a ∈ K, ∀ b ∈ K, (a : ℕ) < (b : ℕ) → (List.ofFn y).getD ((b : ℕ) * ((b : ℕ) - 1) / 2 + (a : ℕ)) false = true) := by
  classical
  intro v w L k s B t h x y hs hsk hmono hdis hlocal hsupp hfree hyx hx
  have hm : StrictMono (B t) := fun _ _ hab => hmono t _ _ hab
  constructor
  · rintro ⟨K,hcard,hK⟩
    refine ⟨K.image (B t), (Finset.card_image_of_injective _ hm.injective).trans hcard, ?_⟩
    intro i hi j hj hij
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hj
    exact hyx a b (hm.lt_iff_lt.mp hij) (hK a ha b hb (hm.lt_iff_lt.mp hij))
  · rintro ⟨K,hcard,hK⟩
    let P := Finset.univ.filter (fun a : Fin w => B t a ∈ K)
    let Q := K \ P.image (B t)
    have hp (a : Fin w) : a ∈ P ↔ B t a ∈ K := by simp [P]
    have hQ (z : Fin v) (hz : z ∈ Q) (c : Fin w) : B t c ≠ z := by
      rintro rfl
      exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_image.mpr ⟨c,(hp c).mpr (Finset.mem_sdiff.mp hz).1,rfl⟩)
    have hprev (i : Fin v) (hi : i ∈ K) (j : Fin v) (hj : j ∈ K) (hne : i ≠ j)
        (hout : i ∈ Q ∨ j ∈ Q) : ∃ u : Fin L, u.val < t.val ∧ ∃ c d, B u c = i ∧ B u d = j := by
      have aux (a b : Fin v) (ha : a ∈ K) (hb : b ∈ K) (hab : a < b) (ho : a ∈ Q ∨ b ∈ Q) : ∃ u : Fin L, u.val < t.val ∧ ∃ c d, B u c = a ∧ B u d = b := by
        rcases hx a b hab (hK a ha b hb hab) with hh | ⟨c,d,_,hc,hd,_⟩
        · exact hsupp a b hab hh
        · rcases ho with ho | ho
          · exact False.elim (hQ _ ho c hc)
          · exact False.elim (hQ _ ho d hd)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact aux i j hi hj hlt hout
      · obtain ⟨u,hu,c,d,hc,hd⟩ := aux j i hj hi hgt hout.symm
        exact ⟨u,hu,d,c,hd,hc⟩
    have hpair : ∃ a ∈ P, ∃ b ∈ P, a ≠ b := by
      by_contra! hn
      apply hfree
      refine ⟨K,hcard,?_⟩
      intro i hi j hj hij
      rcases hx i j hij (hK i hi j hj hij) with hh | ⟨a,b,hab,rfl,rfl,_⟩
      · exact hh
      · exact False.elim ((Fin.ne_of_lt hab) (hn a ((hp _).mpr hi) b ((hp _).mpr hj)))
    have hsmall : Q.card < s := by
      by_contra! hlarge
      obtain ⟨S,hSQ,hSc⟩ := Finset.exists_subset_card_eq hlarge
      obtain ⟨a,ha,b,hb,hab⟩ := hpair
      apply hlocal a b hab S hSc (fun z hz => hQ z (hSQ hz))
      · intro z hz
        exact hprev _ ((hp _).mp ha) _ (Finset.mem_sdiff.mp (hSQ hz)).1 (hQ _ (hSQ hz) a) (.inr (hSQ hz))
      · intro z hz
        exact hprev _ ((hp _).mp hb) _ (Finset.mem_sdiff.mp (hSQ hz)).1 (hQ _ (hSQ hz) b) (.inr (hSQ hz))
      · intro i hi j hj hne
        exact hprev _ (Finset.mem_sdiff.mp (hSQ hi)).1 _ (Finset.mem_sdiff.mp (hSQ hj)).1 hne (.inl (hSQ hi))
    have hsub : P.image (B t) ⊆ K := by
      intro i hi
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi
      exact (hp _).mp ha
    have hcount : Q.card = k - P.card := by
      rw [show Q = K \ P.image (B t) from rfl, Finset.card_sdiff_of_subset hsub, Finset.card_image_of_injective _ hm.injective,hcard]
    obtain ⟨R,hRP,hR⟩ := Finset.exists_subset_card_eq (show k-s+1 ≤ P.card by omega)
    refine ⟨R,hR,?_⟩
    intro a ha b hb hab
    have hg := hm (show a < b from hab)
    rcases hx _ _ hg (hK _ ((hp _).mp (hRP ha)) _ ((hp _).mp (hRP hb)) hg) with hh | ⟨c,d,_,hc,hd,he⟩
    · obtain ⟨u,hu,c,d,hc,hd⟩ := hsupp _ _ hg hh
      exact False.elim (hdis t u (Ne.symm (Fin.ne_of_lt hu)) a b c d (Fin.ne_of_lt hab) hc.symm hd.symm)
    · simpa [hm.injective hc, hm.injective hd] using he

end

section

namespace G241

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def stp (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = C.gates.foldl stp x := rfl

theorem len_foldl : ∀ (gs : List Gate) (w : List Bool), (gs.foldl stp w).length = w.length + gs.length
  | [], w => by simp
  | g :: gs, w => by
    rw [List.foldl_cons, len_foldl gs]; simp [stp]; omega

theorem getD_snoc_lt (w : List Bool) (v : Bool) (i : ℕ) (h : i < w.length) :
    (w ++ [v]).getD i false = w.getD i false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_snoc_eq (w : List Bool) (v : Bool) :
    (w ++ [v]).getD w.length false = v := by
  simp [List.getD_eq_getElem?_getD]

theorem getD_ge (w : List Bool) (i : ℕ) (h : w.length ≤ i) : w.getD i false = false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem getD_foldl_lt : ∀ (gs : List Gate) (w : List Bool) (i : ℕ), i < w.length →
    (gs.foldl stp w).getD i false = w.getD i false
  | [], w, i, _ => rfl
  | g :: gs, w, i, h => by
    rw [List.foldl_cons, getD_foldl_lt gs (stp w g) i (by simp [stp]; omega)]
    exact getD_snoc_lt _ _ _ h

def MonoGate (g : Gate) : Prop := g.op = GateOp.and ∨ g.op = GateOp.or

def LeW (w1 w2 : List Bool) : Prop := ∀ i, w1.getD i false = true → w2.getD i false = true

theorem eval_mono (g : Gate) (hg : MonoGate g) (w1 w2 : List Bool) (h : LeW w1 w2) :
    g.op.eval (g.inputs.map fun i => w1.getD i false) = true →
    g.op.eval (g.inputs.map fun i => w2.getD i false) = true := by
  rcases hg with hg | hg <;> rw [hg] <;> simp only [GateOp.eval]
  · simp only [List.all_eq_true, List.mem_map]
    rintro H b ⟨i, hi, rfl⟩
    have := H _ ⟨i, hi, rfl⟩
    simpa using h i (by simpa using this)
  · simp only [List.any_eq_true, List.mem_map]
    rintro ⟨b, ⟨i, hi, rfl⟩, hb⟩
    exact ⟨_, ⟨i, hi, rfl⟩, by simpa using h i (by simpa using hb)⟩

theorem foldl_mono : ∀ (gs : List Gate), (∀ g ∈ gs, MonoGate g) → ∀ (w1 w2 : List Bool),
    w1.length = w2.length → LeW w1 w2 → LeW (gs.foldl stp w1) (gs.foldl stp w2)
  | [], _, w1, w2, _, h => h
  | g :: gs, hm, w1, w2, hl, h => by
    simp only [List.foldl_cons]
    apply foldl_mono gs (fun g' hg' => hm g' (List.mem_cons_of_mem _ hg')) _ _ (by simp [stp, hl])
    intro i hi
    simp only [stp] at hi ⊢
    rcases lt_trichotomy i w1.length with h1 | h1 | h1
    · rw [getD_snoc_lt _ _ _ h1] at hi; rw [getD_snoc_lt _ _ _ (hl ▸ h1)]; exact h i hi
    · subst h1; rw [getD_snoc_eq] at hi; rw [hl, getD_snoc_eq]
      exact eval_mono g (hm g (List.mem_cons_self ..)) w1 w2 h hi
    · rw [getD_ge _ _ (by simp; omega)] at hi; exact absurd hi (by simp)

theorem leW_ofFn (n : ℕ) (x y : Fin n → Bool) (h : ∀ i : Fin n, x i = true → y i = true) :
    LeW (List.ofFn x) (List.ofFn y) := by
  intro i hi
  by_cases hin : i < n
  · simp [List.getD_eq_getElem?_getD, hin] at hi ⊢
    exact h ⟨i, hin⟩ hi
  · rw [getD_ge _ _ (by simp; omega)] at hi; exact absurd hi (by simp)

theorem foldl_replace (pre post : List Gate) (g g' : Gate) (w : List Bool)
    (h : g'.op.eval (g'.inputs.map fun i => (pre.foldl stp w).getD i false) =
      g.op.eval (g.inputs.map fun i => (pre.foldl stp w).getD i false)) :
    (pre ++ g' :: post).foldl stp w = (pre ++ g :: post).foldl stp w := by
  simp only [List.foldl_append, List.foldl_cons, stp, h]

theorem exists_first {α : Type*} (p : α → Prop) [DecidablePred p] : ∀ (l : List α), (∃ a ∈ l, p a) →
    ∃ pre a post, l = pre ++ a :: post ∧ p a ∧ ∀ b ∈ pre, ¬ p b
  | [], ⟨a, ha, _⟩ => by simp at ha
  | c :: l, ⟨a, ha, hpa⟩ => by
    by_cases hc : p c
    · exact ⟨[], c, l, rfl, hc, by simp⟩
    · have : ∃ a ∈ l, p a := by
        rcases List.mem_cons.1 ha with rfl | h
        · exact absurd hpa hc
        · exact ⟨a, h, hpa⟩
      obtain ⟨pre, b, post, rfl, hb, hpre⟩ := exists_first p l this
      refine ⟨c :: pre, b, post, rfl, hb, ?_⟩
      intro d hd
      rcases List.mem_cons.1 hd with rfl | h
      · exact hc
      · exact hpre d h

def notCount (C : Circuit) : ℕ := (C.gates.filter (fun g => g.op.eval [true] = false)).length

def LeF {n : ℕ} (x y : Fin n → Bool) : Prop := ∀ i : Fin n, x i = true → y i = true

theorem not_val (g : Gate) (hg : g.op = GateOp.not) (W : List Bool) :
    g.op.eval (g.inputs.map fun i => W.getD i false) = !(W.getD (g.inputs.headD W.length) false) := by
  rw [hg]; simp only [GateOp.eval]
  cases g.inputs with
  | nil => simp
  | cons i l => simp

theorem split (n : ℕ) (C : Circuit) (hC : FanInTwo C) (hc : 0 < notCount C) :
    ∃ (Bv : (Fin n → Bool) → Bool) (C0 D : Circuit),
      (∀ x y : Fin n → Bool, LeF x y → Bv x = true → Bv y = true) ∧
      FanInTwo C0 ∧ C0.size = C.size ∧ notCount C0 + 1 = notCount C ∧
      (∀ x, Bv x = true → C0.eval (List.ofFn x) = C.eval (List.ofFn x)) ∧
      FanInTwo D ∧ D.size = C.size + 1 ∧ notCount D + 1 = notCount C ∧
      (∀ x, Bv x = false → D.eval (List.ofFn x) = C.eval (List.ofFn x)) ∧
      (∀ x, Bv x = true → D.eval (List.ofFn x) = true) := by
  classical
  have hex : ∃ g ∈ C.gates, g.op = GateOp.not := by
    unfold notCount at hc
    obtain ⟨g, hg⟩ := List.exists_mem_of_length_pos hc
    rw [List.mem_filter] at hg
    refine ⟨g, hg.1, ?_⟩
    rcases hC g hg.1 with ⟨hop, -⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    rcases hop with h | h | h <;> simp [h, GateOp.eval] at hg ⊢
  obtain ⟨pre, g, post, hgs, hgn, hpre⟩ := exists_first (fun g : Gate => g.op = GateOp.not) _ hex
  have hpreM : ∀ b ∈ pre, MonoGate b := by
    intro b hb
    rcases hC b (by rw [hgs]; simp [hb]) with ⟨hop, -⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    have := hpre b hb
    unfold MonoGate; tauto
  let m := n + pre.length
  let k := g.inputs.headD m
  let W : (Fin n → Bool) → List Bool := fun x => pre.foldl stp (List.ofFn x)
  have hWl : ∀ x, (W x).length = m := by intro x; simp [W, m, len_foldl]
  let Bv : (Fin n → Bool) → Bool := fun x => (W x).getD k false
  let g0 : Gate := ⟨GateOp.or, []⟩
  let g1 : Gate := ⟨GateOp.and, []⟩
  let C0 : Circuit := ⟨pre ++ g0 :: post, C.output⟩
  let C1 : Circuit := ⟨pre ++ g1 :: post, C.output⟩
  let gor : Gate := ⟨GateOp.or, (if k < m then [k] else []) ++ [C.output]⟩
  let D : Circuit := ⟨C1.gates ++ [gor], n + C.size⟩
  have hnv : ∀ x, g.op.eval (g.inputs.map fun i => (W x).getD i false) = !(Bv x) := by
    intro x; rw [not_val g hgn, hWl]
  have hcount : notCount C = notCount C0 + 1 := by
    simp [notCount, C0, g0, hgs, List.filter_append, List.filter_cons, hgn, GateOp.eval]; omega
  have hcount1 : notCount D = notCount C0 := by
    simp [notCount, C0, g0, D, C1, g1, gor, List.filter_append, List.filter_cons, GateOp.eval]
  have hC0w : ∀ x, Bv x = true → C0.wires (List.ofFn x) = C.wires (List.ofFn x) := by
    intro x hx
    rw [wires_eq, wires_eq, hgs]
    apply foldl_replace
    rw [hnv x, hx]; simp [g0, GateOp.eval]
  have hC1w : ∀ x, Bv x = false → C1.wires (List.ofFn x) = C.wires (List.ofFn x) := by
    intro x hx
    rw [wires_eq, wires_eq, hgs]
    apply foldl_replace
    rw [hnv x, hx]; simp [g1, GateOp.eval]
  have hC1l : ∀ x : Fin n → Bool, (C1.wires (List.ofFn x)).length = n + C.size := by
    intro x; rw [wires_eq, len_foldl]; simp [C1, Circuit.size, hgs]
  have hDe : ∀ x : Fin n → Bool, D.eval (List.ofFn x) = (Bv x || C1.eval (List.ofFn x)) := by
    intro x
    have hpref : k < m → (C1.wires (List.ofFn x)).getD k false = Bv x := by
      intro hk
      rw [wires_eq]
      simp only [C1, List.foldl_append]
      exact getD_foldl_lt _ _ _ (by rw [hWl]; exact hk)
    have hB : ¬ k < m → Bv x = false := fun hk => getD_ge _ _ (by rw [hWl]; omega)
    unfold Circuit.eval
    rw [wires_eq]
    simp only [D, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [← wires_eq]
    have := getD_snoc_eq (C1.wires (List.ofFn x))
      (gor.op.eval (gor.inputs.map fun i => (C1.wires (List.ofFn x)).getD i false))
    rw [hC1l] at this
    simp only [stp]
    rw [this]
    simp only [gor, GateOp.eval]
    by_cases hk : k < m
    · simp only [hk, ite_true, List.singleton_append, List.map_cons, List.map_nil, List.any_cons,
        List.any_nil, id, Bool.or_false]
      rw [hpref hk]
    · simp only [hk, ite_false, List.nil_append, List.map_cons, List.map_nil, List.any_cons,
        List.any_nil, id, Bool.or_false]
      rw [hB hk]; rfl
  refine ⟨Bv, C0, D, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hxy hx
    exact foldl_mono pre hpreM _ _ (by simp) (leW_ofFn n x y hxy) k hx
  · intro b hb
    simp only [C0, List.mem_append, List.mem_cons] at hb
    rcases hb with hb | rfl | hb
    · exact hC b (by rw [hgs]; simp [hb])
    · simp [g0]
    · exact hC b (by rw [hgs]; simp [hb])
  · simp [C0, Circuit.size, hgs]
  · omega
  · intro x hx; unfold Circuit.eval; rw [hC0w x hx]
  · intro b hb
    simp only [D, C1, List.mem_append, List.mem_cons, List.mem_singleton] at hb
    rcases hb with (hb | rfl | hb) | hb
    · exact hC b (by rw [hgs]; simp [hb])
    · simp [g1]
    · exact hC b (by rw [hgs]; simp [hb])
    · simp at hb; subst hb
      refine ⟨by simp [gor], ?_⟩
      simp only [gor, List.length_append]; split_ifs <;> simp
  · simp [D, C1, Circuit.size, hgs]; omega
  · omega
  · intro x hx; rw [hDe, hx]; unfold Circuit.eval; rw [hC1w x hx]; rfl
  · intro x hx; rw [hDe, hx]; rfl

theorem mono2_of (C : Circuit) (hC : FanInTwo C) (h0 : notCount C = 0) : Monotone2 C := by
  intro g hg
  refine ⟨?_, (hC g hg).2⟩
  have hop := (hC g hg).1
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop ⊢
  rcases hop with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exfalso
    unfold notCount at h0
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff] at h0
    exact h0 g hg (by simp [h, GateOp.eval])

theorem main (n : ℕ) (P : (Fin n → Bool) → Prop) (F : ℕ → Fin n → Bool)
    (hF : ∀ k k', k ≤ k' → LeF (F k) (F k')) :
    ∀ (T s a b : ℕ) (h0 : Fin n → Bool) (C : Circuit), a + 2 ^ T ≤ b → LeF h0 (F a) → ¬ P h0 →
      FanInTwo C → C.size ≤ s → notCount C ≤ T →
      (∀ x, LeF h0 x → P x → C.eval (List.ofFn x) = true) →
      (∀ x, LeF h0 x → LeF x (F b) → ¬ P x → C.eval (List.ofFn x) = false) →
      ∃ (t : ℕ) (h : Fin n → Bool) (M : Circuit), a ≤ t ∧ t < b ∧ LeF h (F t) ∧ ¬ P h ∧
        Monotone2 M ∧ M.size ≤ s + T ∧
        (∀ x, LeF h x → P x → M.eval (List.ofFn x) = true) ∧
        (∀ x, LeF h x → LeF x (F (t + 1)) → ¬ P x → M.eval (List.ofFn x) = false) := by
  intro T
  induction T with
  | zero =>
    intro s a b h0 C hab hh0 hP0 hC hs hc hyes hno
    refine ⟨a, h0, C, le_rfl, by simp at hab; omega, hh0, hP0, mono2_of C hC (by omega),
      by omega, hyes, ?_⟩
    intro x hx hxF hPx
    exact hno x hx (fun i hi => hF (a + 1) b (by simp at hab; omega) i (hxF i hi)) hPx
  | succ T ih =>
    intro s a b h0 C hab hh0 hP0 hC hs hc hyes hno
    have hpow : 2 ^ (T + 1) = 2 ^ T + 2 ^ T := by rw [pow_succ]; ring
    rw [hpow] at hab
    have hp1 : 1 ≤ 2 ^ T := Nat.one_le_two_pow
    generalize 2 ^ T = p at *
    by_cases hcT : notCount C ≤ T
    · obtain ⟨t, h, M, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
        ih s a (a + p) h0 C le_rfl hh0 hP0 hC hs hcT hyes
          (fun x hx hxF hPx => hno x hx (fun i hi => hF (a + p) b (by omega) i (hxF i hi)) hPx)
      exact ⟨t, h, M, h1, by omega, h3, h4, h5, by omega, h7, h8⟩
    · obtain ⟨Bv, C0, D, hBm, hC0, hC0s, hC0c, hC0e, hD, hDs, hDc, hDe, hDt⟩ :=
        split n C hC (by omega)
      classical
      by_cases hz : ∃ z, LeF h0 z ∧ LeF z (F (a + p)) ∧ ¬ P z ∧ Bv z = true
      · obtain ⟨z, hz1, hz2, hz3, hz4⟩ := hz
        obtain ⟨t, h, M, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
          ih s (a + p) b z C0 (by omega) hz2 hz3 hC0 (by omega) (by omega)
            (fun x hx hPx => by
              rw [hC0e x (hBm z x hx hz4)]
              exact hyes x (fun i hi => hx i (hz1 i hi)) hPx)
            (fun x hx hxF hPx => by
              rw [hC0e x (hBm z x hx hz4)]
              exact hno x (fun i hi => hx i (hz1 i hi)) hxF hPx)
        exact ⟨t, h, M, by omega, h2, h3, h4, h5, by omega, h7, h8⟩
      · obtain ⟨t, h, M, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
          ih (s + 1) a (a + p) h0 D le_rfl hh0 hP0 hD (by omega) (by omega)
            (fun x hx hPx => by
              cases hb : Bv x
              · rw [hDe x hb]; exact hyes x hx hPx
              · exact hDt x hb)
            (fun x hx hxF hPx => by
              have hb : Bv x = false := by
                cases hb : Bv x
                · rfl
                · exact absurd ⟨x, hx, hxF, hPx, hb⟩ hz
              rw [hDe x hb]
              exact hno x hx (fun i hi => hF _ _ (by omega) i (hxF i hi)) hPx)
        exact ⟨t, h, M, h1, by omega, h3, h4, h5, by omega, h7, h8⟩

theorem chain (n L : ℕ) (E : Fin (L + 1) → Fin n → Bool)
    (hE : ∀ (t : Fin L) (i : Fin n), E ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩ i = true →
      E ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩ i = true) :
    ∀ k k', k ≤ k' → LeF (E ⟨min k L, by omega⟩) (E ⟨min k' L, by omega⟩) := by
  intro k k' hkk'
  induction k', hkk' using Nat.le_induction with
  | base => exact fun i hi => hi
  | succ k' hk ih =>
    intro i hi
    have := ih i hi
    by_cases hL : k' < L
    · have e1 : min k' L = k' := by omega
      have e2 : min (k' + 1) L = k' + 1 := by omega
      have h2 := hE ⟨k', hL⟩ i (by simpa only [e1] using this)
      simpa only [e2] using h2
    · have e1 : min k' L = min (k' + 1) L := by omega
      simpa only [e1] using this

end G241

theorem G241 : (∀ (n L s T : ℕ) (E : Fin (L + 1) → Fin n → Bool) (P : (Fin n → Bool) → Prop) (C : PEqualNP.CircuitLowerBounds.Circuit), 2 ^ T ≤ L → (∀ (t : Fin L) (i : Fin n), E ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩ i = true → E ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩ i = true) → (∀ x y : Fin n → Bool, (∀ i : Fin n, x i = true → y i = true) → P x → P y) → ¬ P (fun _ => false) → PEqualNP.MetaComplexity.FanInTwo C → C.size ≤ s → (C.gates.filter (fun g => g.op.eval [true] = false)).length ≤ T → (∀ x : Fin n → Bool, C.eval (List.ofFn x) = true ↔ P x) → ∃ (t : Fin L) (h : Fin n → Bool) (M : PEqualNP.CircuitLowerBounds.Circuit), (∀ i : Fin n, h i = true → E ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩ i = true) ∧ ¬ P h ∧ PEqualNP.MetaComplexity.Monotone2 M ∧ M.size ≤ s + T ∧ (∀ x : Fin n → Bool, (∀ i : Fin n, h i = true → x i = true) → P x → M.eval (List.ofFn x) = true) ∧ (∀ x : Fin n → Bool, (∀ i : Fin n, h i = true → x i = true) → (∀ i : Fin n, x i = true → E ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩ i = true) → ¬ P x → M.eval (List.ofFn x) = false)) := by
  intro n L s T E P C hTL hE _hPm hP0 hC hs hc hCP
  let F : ℕ → Fin n → Bool := fun k => E ⟨min k L, by omega⟩
  obtain ⟨t, h, M, -, htL, h3, h4, h5, h6, h7, h8⟩ :=
    G241.main n P F (G241.chain n L E hE) T s 0 L
      (fun _ => false) C (by omega) (fun i hi => by simp at hi) hP0 hC hs hc
      (fun x _ hPx => (hCP x).2 hPx)
      (fun x _ _ hPx => by
        cases hb : C.eval (List.ofFn x)
        · rfl
        · exact absurd ((hCP x).1 hb) hPx)
  have e1 : min t L = t := by omega
  have e2 : min (t + 1) L = t + 1 := by omega
  refine ⟨⟨t, htL⟩, h, M, ?_, h4, h5, h6, h7, ?_⟩
  · intro i hi
    have := h3 i hi
    simpa only [F, e1] using this
  · intro x hx hxF hPx
    exact h8 x hx (fun i hi => by simpa only [F, e2] using hxF i hi) hPx

end

section

namespace G237_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private lemma factorial_le_pow (l : ℕ) : l.factorial ≤ l ^ l := by
  induction l with
  | zero => simp
  | succ r ih =>
    rw [Nat.factorial_succ, pow_succ']
    calc (r + 1) * r.factorial
      _ ≤ (r + 1) * r ^ r := Nat.mul_le_mul_left _ ih
      _ ≤ (r + 1) * (r + 1) ^ r := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ r) r)

private lemma two_le_mul_pred {l : ℕ} (hl2 : 2 ≤ l) : 2 ≤ l * (l - 1) := by
  have h1 : 1 ≤ l - 1 := by omega
  exact (by omega : 2 ≤ 2 * 1).trans (Nat.mul_le_mul hl2 h1)

private lemma le_mul_pred_of_two_le {l : ℕ} (hl2 : 2 ≤ l) : l ≤ l * (l - 1) := by
  have h1 : 1 ≤ l - 1 := by omega
  calc l = l * 1 := (Nat.mul_one l).symm
    _ ≤ l * (l - 1) := Nat.mul_le_mul_left l h1

private lemma choose_mul_step : ∀ (a b : ℕ), (a + 1) * Nat.choose a b = Nat.choose (a + 1) (b + 1) * (b + 1) := by
  intro a
  induction a with
  | zero =>
    intro b
    cases b with
    | zero => simp
    | succ b =>
      simp only [Nat.choose_zero_succ, Nat.mul_zero]
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.zero_mul]
  | succ r ih =>
    intro b
    cases b with
    | zero =>
      simp [Nat.choose_one_right]
    | succ b =>
      have h1 := ih b
      have h2 := ih (b + 1)
      have hc1 : Nat.choose (r + 1) (b + 1) = Nat.choose r b + Nat.choose r (b + 1) :=
        Nat.choose_succ_succ r b
      have hc2 : Nat.choose (r + 1 + 1) (b + 1 + 1) = Nat.choose (r + 1) (b + 1) + Nat.choose (r + 1) (b + 1 + 1) :=
        Nat.choose_succ_succ (r + 1) (b + 1)
      calc (r + 1 + 1) * Nat.choose (r + 1) (b + 1)
        _ = (r + 1) * (Nat.choose r b + Nat.choose r (b + 1)) + Nat.choose (r + 1) (b + 1) := by
          rw [hc1]; ring
        _ = (r + 1) * Nat.choose r b + (r + 1) * Nat.choose r (b + 1) + Nat.choose (r + 1) (b + 1) := by ring
        _ = Nat.choose (r + 1) (b + 1) * (b + 1) + Nat.choose (r + 1) (b + 1 + 1) * (b + 1 + 1) + Nat.choose (r + 1) (b + 1) := by
          rw [h1, h2]
        _ = (Nat.choose (r + 1) (b + 1) + Nat.choose (r + 1) (b + 1 + 1)) * (b + 1 + 1) := by ring
        _ = Nat.choose (r + 1 + 1) (b + 1 + 1) * (b + 1 + 1) := by rw [hc2]

private lemma choose_drop_one_le {a b : ℕ} (hba : b ≤ a) (hb : 1 ≤ b) :
    Nat.choose (a - 1) (b - 1) ≤ Nat.choose a b := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  simp only [Nat.add_sub_cancel, Nat.choose_succ_succ]
  exact Nat.le_add_right _ _

private lemma choose_drop_le {n k r s : ℕ} (hkn : k ≤ n) (hrs : r ≤ s) (hsk : s ≤ k) :
    Nat.choose (n - s) (k - s) ≤ Nat.choose (n - r) (k - r) := by
  induction hrs with
  | refl => exact le_rfl
  | @step m hrm ih =>
    have h1 : Nat.choose (n - (m + 1)) (k - (m + 1)) ≤ Nat.choose (n - m) (k - m) := by
      have hm1 : n - (m + 1) = (n - m) - 1 := by omega
      have hm2 : k - (m + 1) = (k - m) - 1 := by omega
      rw [hm1, hm2]
      exact choose_drop_one_le (by omega) (by omega)
    exact h1.trans (ih (by omega))

private lemma choose_drop_mul_le (n k r : ℕ) (hkn : k ≤ n) (hrk : r ≤ k) :
    Nat.choose (n - r) (k - r) * n ^ r ≤ Nat.choose n k * k ^ r := by
  induction r with
  | zero => simp
  | succ m ih =>
    have hm : m ≤ k := by omega
    have hstep : Nat.choose (n - (m + 1)) (k - (m + 1)) * n ≤ Nat.choose (n - m) (k - m) * k := by
      have ha : n - m = (n - (m + 1)) + 1 := by omega
      have hb : k - m = (k - (m + 1)) + 1 := by omega
      have hsucc : (n - m) * Nat.choose (n - (m + 1)) (k - (m + 1)) =
          Nat.choose (n - m) (k - m) * (k - m) := by
        conv_lhs => rw [ha]
        conv_rhs => rw [ha, hb]
        exact choose_mul_step (n - (m + 1)) (k - (m + 1))
      have hlin : (k - m) * n ≤ k * (n - m) := by
        have h1 : (k - m) * n + m * n = k * n := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        have h2 : k * (n - m) + k * m = k * n := by
          rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
        have h3 : k * m ≤ m * n := by
          rw [Nat.mul_comm k m]
          exact Nat.mul_le_mul_left m hkn
        omega
      have hmul : (n - m) * (Nat.choose (n - (m + 1)) (k - (m + 1)) * n) ≤
          (n - m) * (Nat.choose (n - m) (k - m) * k) := by
        calc (n - m) * (Nat.choose (n - (m + 1)) (k - (m + 1)) * n)
          _ = ((n - m) * Nat.choose (n - (m + 1)) (k - (m + 1))) * n := by ring
          _ = (Nat.choose (n - m) (k - m) * (k - m)) * n := by rw [hsucc]
          _ = Nat.choose (n - m) (k - m) * ((k - m) * n) := by ring
          _ ≤ Nat.choose (n - m) (k - m) * (k * (n - m)) := Nat.mul_le_mul_left _ hlin
          _ = (n - m) * (Nat.choose (n - m) (k - m) * k) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (by omega)
    calc Nat.choose (n - (m + 1)) (k - (m + 1)) * n ^ (m + 1)
      _ = (Nat.choose (n - (m + 1)) (k - (m + 1)) * n) * n ^ m := by rw [pow_succ']; ring
      _ ≤ (Nat.choose (n - m) (k - m) * k) * n ^ m := Nat.mul_le_mul_right _ hstep
      _ = (Nat.choose (n - m) (k - m) * n ^ m) * k := by ring
      _ ≤ (Nat.choose n k * k ^ m) * k := Nat.mul_le_mul_right _ (ih hm)
      _ = Nat.choose n k * k ^ (m + 1) := by rw [pow_succ]; ring

private def IsSunflower {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (K : Finset α) : Prop :=
  (∀ A ∈ F, K ⊆ A) ∧ ∀ A ∈ F, ∀ B ∈ F, A ≠ B → A ∩ B = K

private lemma exists_sunflower {α : Type*} [DecidableEq α] :
    ∀ (l p : ℕ) (M : Finset (Finset α)),
      2 ≤ p →
      (∀ A ∈ M, A.card ≤ l) →
      l.factorial * (p - 1) ^ l < M.card →
      ∃ F ⊆ M, ∃ K : Finset α, F.card = p ∧ IsSunflower F K := by
  intro l
  induction l with
  | zero =>
    intro p M _ hcard hlt
    have hsub : M ⊆ {∅} := by
      intro A hA
      rw [Finset.mem_singleton]
      exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hcard A hA))
    have hle : M.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
    simp at hlt
    omega
  | succ r ih =>
    intro p M hp hcard hlt
    let disjFams := M.powerset.filter (fun D => ∀ A ∈ D, ∀ B ∈ D, A ≠ B → Disjoint A B)
    have hne : disjFams.Nonempty := by
      refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset M), ?_⟩⟩
      intro A hA; exact (Finset.notMem_empty A hA).elim
    obtain ⟨D, hDmem, hDmax⟩ := Finset.exists_max_image disjFams Finset.card hne
    have hDsub : D ⊆ M := Finset.mem_powerset.mp (Finset.mem_filter.mp hDmem).1
    have hDdisj : ∀ A ∈ D, ∀ B ∈ D, A ≠ B → Disjoint A B := (Finset.mem_filter.mp hDmem).2
    by_cases hDp : p ≤ D.card
    · obtain ⟨F, hFD, hFcard⟩ := Finset.exists_subset_card_eq hDp
      refine ⟨F, hFD.trans hDsub, ∅, hFcard, fun _ _ => Finset.empty_subset _, ?_⟩
      intro A hA B hB hneAB
      exact Finset.disjoint_iff_inter_eq_empty.mp (hDdisj A (hFD hA) B (hFD hB) hneAB)
    · have hDlt : D.card ≤ p - 1 := by omega
      let U := D.biUnion id
      have hcov : ∀ B ∈ M, B.Nonempty → ∃ v ∈ U, v ∈ B := by
        intro B hBM hBne
        by_contra hno
        push Not at hno
        have hBnotD : B ∉ D := by
          intro hBD
          obtain ⟨v, hvB⟩ := hBne
          exact hno v (Finset.mem_biUnion.mpr ⟨B, hBD, hvB⟩) hvB
        have hdisjB : ∀ A ∈ D, Disjoint A B := by
          intro A hAD
          rw [Finset.disjoint_left]
          intro v hvA hvB
          exact hno v (Finset.mem_biUnion.mpr ⟨A, hAD, hvA⟩) hvB
        have hins : insert B D ∈ disjFams := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hBM hDsub), ?_⟩
          intro X hX Y hY hXY
          rcases Finset.mem_insert.mp hX with rfl | hXD <;> rcases Finset.mem_insert.mp hY with rfl | hYD
          · exact (hXY rfl).elim
          · exact (hdisjB Y hYD).symm
          · exact hdisjB X hXD
          · exact hDdisj X hXD Y hYD hXY
        have hge := hDmax (insert B D) hins
        rw [Finset.card_insert_of_notMem hBnotD] at hge
        omega
      let Mv (v : α) := (M.filter (fun B => v ∈ B)).image (fun B => B.erase v)
      have hMv_card : ∀ v : α, (Mv v).card = (M.filter (fun B => v ∈ B)).card := by
        intro v
        refine Finset.card_image_of_injOn ?_
        intro A hA B hB hEq
        have hvA : v ∈ A := (Finset.mem_filter.mp hA).2
        have hvB : v ∈ B := (Finset.mem_filter.mp hB).2
        have := congrArg (insert v) hEq
        rwa [Finset.insert_erase hvA, Finset.insert_erase hvB] at this
      have hsum_ge : (M.erase ∅).card ≤ ∑ v ∈ U, (Mv v).card := by
        have hsubU : M.erase ∅ ⊆ U.biUnion (fun v => M.filter (fun B => v ∈ B)) := by
          intro B hB
          have hBM : B ∈ M := Finset.mem_of_mem_erase hB
          have hBne : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hB)
          obtain ⟨v, hvU, hvB⟩ := hcov B hBM hBne
          exact Finset.mem_biUnion.mpr ⟨v, hvU, Finset.mem_filter.mpr ⟨hBM, hvB⟩⟩
        calc (M.erase ∅).card
          _ ≤ (U.biUnion (fun v => M.filter (fun B => v ∈ B))).card := Finset.card_le_card hsubU
          _ ≤ ∑ v ∈ U, (M.filter (fun B => v ∈ B)).card := Finset.card_biUnion_le
          _ = ∑ v ∈ U, (Mv v).card := Finset.sum_congr rfl (fun v _ => (hMv_card v).symm)
      have hexV : ∃ v ∈ U, r.factorial * (p - 1) ^ r < (Mv v).card := by
        by_contra hall
        push Not at hall
        have hsum_le : ∑ v ∈ U, (Mv v).card ≤ U.card * (r.factorial * (p - 1) ^ r) := by
          calc ∑ v ∈ U, (Mv v).card
            _ ≤ ∑ _v ∈ U, (r.factorial * (p - 1) ^ r) := Finset.sum_le_sum hall
            _ = U.card * (r.factorial * (p - 1) ^ r) := by simp
        have hfact : (r + 1).factorial * (p - 1) ^ (r + 1) =
            ((p - 1) * (r + 1)) * (r.factorial * (p - 1) ^ r) := by
          rw [Nat.factorial_succ, pow_succ']; ring
        by_cases hem : ∅ ∈ M
        · have hemD : ∅ ∈ D := by
            by_contra hnot
            have hins : insert ∅ D ∈ disjFams := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hem hDsub), ?_⟩
              intro X hX Y hY hXY
              rcases Finset.mem_insert.mp hX with rfl | hXD <;> rcases Finset.mem_insert.mp hY with rfl | hYD
              · exact (hXY rfl).elim
              · exact Finset.disjoint_empty_left Y
              · exact Finset.disjoint_empty_right X
              · exact hDdisj X hXD Y hYD hXY
            have hge := hDmax (insert ∅ D) hins
            rw [Finset.card_insert_of_notMem hnot] at hge
            omega
          have hUeq : U = (D.erase ∅).biUnion id := by
            ext x
            simp only [U, Finset.mem_biUnion, id_eq, Finset.mem_erase]
            constructor
            · rintro ⟨A, hAD, hxA⟩
              exact ⟨A, ⟨fun h => by subst h; exact Finset.notMem_empty x hxA, hAD⟩, hxA⟩
            · rintro ⟨A, ⟨_, hAD⟩, hxA⟩
              exact ⟨A, hAD, hxA⟩
          have hUcard : U.card ≤ (p - 2) * (r + 1) := by
            rw [hUeq]
            calc ((D.erase ∅).biUnion id).card
              _ ≤ ∑ A ∈ D.erase ∅, A.card := Finset.card_biUnion_le
              _ ≤ ∑ _A ∈ D.erase ∅, (r + 1) := Finset.sum_le_sum (fun A hA => hcard A (hDsub (Finset.mem_of_mem_erase hA)))
              _ = (D.erase ∅).card * (r + 1) := by simp
              _ ≤ (p - 2) * (r + 1) := by
                have hcD : (D.erase ∅).card = D.card - 1 := Finset.card_erase_of_mem hemD
                exact Nat.mul_le_mul_right _ (by omega)
          have hMcard : M.card = (M.erase ∅).card + 1 := (Finset.card_erase_add_one hem).symm
          have hpos : 1 ≤ (r + 1) * (r.factorial * (p - 1) ^ r) := by
            have h1 : 1 ≤ r.factorial := Nat.factorial_pos r
            have h2 : 1 ≤ (p - 1) ^ r := Nat.one_le_pow r (p - 1) (by omega)
            have h3 : 1 ≤ r + 1 := by omega
            have h12 : 1 ≤ r.factorial * (p - 1) ^ r := (by omega : 1 ≤ 1 * 1).trans (Nat.mul_le_mul h1 h2)
            exact (by omega : 1 ≤ 1 * 1).trans (Nat.mul_le_mul h3 h12)
          have hbound : M.card ≤ (r + 1).factorial * (p - 1) ^ (r + 1) := by
            rw [hMcard, hfact]
            have hstep1 : (M.erase ∅).card ≤ (p - 2) * (r + 1) * (r.factorial * (p - 1) ^ r) :=
              hsum_ge.trans (hsum_le.trans (Nat.mul_le_mul_right _ hUcard))
            have hpm : p - 1 = (p - 2) + 1 := by omega
            rw [hpm]
            nlinarith
          omega
        · have hUcard : U.card ≤ (p - 1) * (r + 1) := by
            calc U.card
              _ ≤ ∑ A ∈ D, A.card := Finset.card_biUnion_le
              _ ≤ ∑ _A ∈ D, (r + 1) := Finset.sum_le_sum (fun A hA => hcard A (hDsub hA))
              _ = D.card * (r + 1) := by simp
              _ ≤ (p - 1) * (r + 1) := Nat.mul_le_mul_right _ hDlt
          have hMeq : M.erase ∅ = M := Finset.erase_eq_of_notMem hem
          rw [hMeq] at hsum_ge
          have hbound : M.card ≤ (r + 1).factorial * (p - 1) ^ (r + 1) := by
            rw [hfact]
            exact hsum_ge.trans (hsum_le.trans (Nat.mul_le_mul_right _ hUcard))
          omega
      obtain ⟨v, _, hvgt⟩ := hexV
      have hMv_sz : ∀ C ∈ Mv v, C.card ≤ r := by
        intro C hC
        obtain ⟨B, hBf, rfl⟩ := Finset.mem_image.mp hC
        have hBM : B ∈ M := (Finset.mem_filter.mp hBf).1
        have hvB : v ∈ B := (Finset.mem_filter.mp hBf).2
        have hBc := hcard B hBM
        have her := Finset.card_erase_of_mem hvB
        omega
      obtain ⟨F', hF'sub, K', hF'card, hF'sf⟩ := ih p (Mv v) hp hMv_sz hvgt
      have hvNotF' : ∀ C ∈ F', v ∉ C := by
        intro C hC
        obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp (hF'sub hC)
        exact Finset.notMem_erase v B
      let F := F'.image (insert v)
      have hFsub : F ⊆ M := by
        intro A hA
        obtain ⟨C, hCF', rfl⟩ := Finset.mem_image.mp hA
        obtain ⟨B, hBf, rfl⟩ := Finset.mem_image.mp (hF'sub hCF')
        rw [Finset.insert_erase (Finset.mem_filter.mp hBf).2]
        exact (Finset.mem_filter.mp hBf).1
      have hFcard : F.card = p := by
        rw [← hF'card]
        refine Finset.card_image_of_injOn ?_
        intro C1 hC1 C2 hC2 hEq
        have := congrArg (fun S => S.erase v) hEq
        simpa [Finset.erase_insert (hvNotF' C1 hC1), Finset.erase_insert (hvNotF' C2 hC2)] using this
      refine ⟨F, hFsub, insert v K', hFcard, ?_, ?_⟩
      · intro A hA
        obtain ⟨C, hCF', rfl⟩ := Finset.mem_image.mp hA
        exact Finset.insert_subset_insert v (hF'sf.1 C hCF')
      · intro A hA B hB hAB
        obtain ⟨C1, hC1, rfl⟩ := Finset.mem_image.mp hA
        obtain ⟨C2, hC2, rfl⟩ := Finset.mem_image.mp hB
        have hneC : C1 ≠ C2 := fun h => hAB (by rw [h])
        have hinter_ins : insert v C1 ∩ insert v C2 = insert v (C1 ∩ C2) := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert]; tauto
        rw [hinter_ins, hF'sf.2 C1 hC1 C2 hC2 hneC]

private def IsRainbow {n c : ℕ} (f : Fin n → Fin c) (A : Finset (Fin n)) : Prop :=
  ∀ u ∈ A, ∀ v ∈ A, u ≠ v → f u ≠ f v

private instance {n c : ℕ} (f : Fin n → Fin c) (A : Finset (Fin n)) : Decidable (IsRainbow f A) := by
  unfold IsRainbow; infer_instance

private def patch {n c : ℕ} (P : Finset (Fin n)) (g : Fin n → Fin c) (h : P → Fin c) (x : Fin n) : Fin c :=
  if hx : x ∈ P then h ⟨x, hx⟩ else g x

private lemma patch_of_mem {n c : ℕ} {P : Finset (Fin n)} {g : Fin n → Fin c} {h : P → Fin c}
    {x : Fin n} (hx : x ∈ P) : patch P g h x = h ⟨x, hx⟩ := by
  simp [patch, hx]

private lemma patch_of_notMem {n c : ℕ} {P : Finset (Fin n)} {g : Fin n → Fin c} {h : P → Fin c}
    {x : Fin n} (hx : x ∉ P) : patch P g h x = g x := by
  simp [patch, hx]

private lemma card_pair_collide {n c : ℕ} (P : Finset (Fin n)) (g : Fin n → Fin c)
    (w z : Fin n) (hw : w ∈ P) (hwz : w ≠ z) :
    c * (Finset.univ.filter (fun h : P → Fin c => patch P g h w = patch P g h z)).card ≤ c ^ P.card := by
  by_cases hc0 : c = 0
  · subst hc0; simp
  · have hpos : 0 < c := Nat.pos_of_ne_zero hc0
    let Q := P.erase w
    let phi : (P → Fin c) → (Q → Fin c) := fun h q => h ⟨q.1, Finset.mem_of_mem_erase q.2⟩
    have hinj : Set.InjOn phi ↑(Finset.univ.filter (fun h : P → Fin c => patch P g h w = patch P g h z)) := by
      intro h1 hh1 h2 hh2 hEq
      have he1 : patch P g h1 w = patch P g h1 z := (Finset.mem_filter.mp hh1).2
      have he2 : patch P g h2 w = patch P g h2 z := (Finset.mem_filter.mp hh2).2
      funext ⟨x, hxP⟩
      by_cases hxw : x = w
      · subst hxw
        rw [← patch_of_mem (g := g) (h := h1) hw, ← patch_of_mem (g := g) (h := h2) hw, he1, he2]
        by_cases hzP : z ∈ P
        · have hzQ : z ∈ Q := Finset.mem_erase.mpr ⟨hwz.symm, hzP⟩
          rw [patch_of_mem hzP, patch_of_mem hzP]
          exact congrFun hEq ⟨z, hzQ⟩
        · rw [patch_of_notMem hzP, patch_of_notMem hzP]
      · have hxQ : x ∈ Q := Finset.mem_erase.mpr ⟨hxw, hxP⟩
        exact congrFun hEq ⟨x, hxQ⟩
    have hle : (Finset.univ.filter (fun h : P → Fin c => patch P g h w = patch P g h z)).card ≤
        Fintype.card (Q → Fin c) := by
      calc (Finset.univ.filter (fun h : P → Fin c => patch P g h w = patch P g h z)).card
        _ = ((Finset.univ.filter (fun h : P → Fin c => patch P g h w = patch P g h z)).image phi).card :=
          (Finset.card_image_of_injOn hinj).symm
        _ ≤ Finset.univ.card := Finset.card_le_univ _
        _ = Fintype.card (Q → Fin c) := rfl
    have hcardQ : Fintype.card (Q → Fin c) = c ^ (P.card - 1) := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Finset.card_erase_of_mem hw]
    rw [hcardQ] at hle
    have hPpos : 1 ≤ P.card := Finset.one_le_card.mpr ⟨w, hw⟩
    calc c * (Finset.univ.filter (fun h : P → Fin c => patch P g h w = patch P g h z)).card
      _ ≤ c * c ^ (P.card - 1) := Nat.mul_le_mul_left c hle
      _ = c ^ (P.card - 1 + 1) := by rw [pow_succ']
      _ = c ^ P.card := by rw [Nat.sub_add_cancel hPpos]

private lemma card_lt_pairs {n : ℕ} (A : Finset (Fin n)) :
    2 * ((A ×ˢ A).filter (fun p => (p.1 : ℕ) < (p.2 : ℕ))).card = A.card * (A.card - 1) := by
  let S1 := (A ×ˢ A).filter (fun p => (p.1 : ℕ) < (p.2 : ℕ))
  let S2 := (A ×ˢ A).filter (fun p => (p.2 : ℕ) < (p.1 : ℕ))
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_filter.mp hp1).2
    have h2 := (Finset.mem_filter.mp hp2).2
    omega
  have hunion : S1 ∪ S2 = A.offDiag := by
    ext ⟨u, v⟩
    simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag]
    constructor
    · rintro (⟨⟨hu, hv⟩, hlt⟩ | ⟨⟨hu, hv⟩, hlt⟩)
      · exact ⟨hu, hv, fun h => by subst h; omega⟩
      · exact ⟨hu, hv, fun h => by subst h; omega⟩
    · rintro ⟨hu, hv, hne⟩
      have hne' : (u : ℕ) ≠ (v : ℕ) := fun h => hne (Fin.ext h)
      rcases Nat.lt_or_gt_of_ne hne' with hlt | hgt
      · exact Or.inl ⟨⟨hu, hv⟩, hlt⟩
      · exact Or.inr ⟨⟨hu, hv⟩, hgt⟩
  have hswap : S2.card = S1.card := by
    have hbij : S2 = S1.image Prod.swap := by
      ext ⟨u, v⟩
      simp only [S1, S2, Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hu, hv⟩, hlt⟩; exact ⟨v, u, ⟨⟨hv, hu⟩, hlt⟩, rfl, rfl⟩
      · rintro ⟨a, b, ⟨⟨ha, hb⟩, hlt⟩, rfl, rfl⟩; exact ⟨⟨hb, ha⟩, hlt⟩
    rw [hbij]
    exact Finset.card_image_of_injective _ Prod.swap_injective
  have htot : S1.card + S2.card = A.offDiag.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hoff : A.offDiag.card = A.card * (A.card - 1) := by
    rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, Nat.mul_one]
  change 2 * S1.card = A.card * (A.card - 1)
  omega

private lemma bad_ext_bound {n c l : ℕ} (hl2 : 2 ≤ l) (hlc : l * (l - 1) ≤ c)
    (A K : Finset (Fin n)) (_hKA : K ⊆ A) (hAl : A.card ≤ l)
    (g : Fin n → Fin c) (hgK : IsRainbow g K) :
    2 * (Finset.univ.filter (fun h : ↑(A \ K) → Fin c => ¬ IsRainbow (patch (A \ K) g h) A)).card ≤
      c ^ (A \ K).card := by
  let P := A \ K
  let bad := Finset.univ.filter (fun h : P → Fin c => ¬ IsRainbow (patch P g h) A)
  let pairs := (A ×ˢ A).filter (fun p => (p.1 : ℕ) < (p.2 : ℕ))
  have hsub : bad ⊆ pairs.biUnion (fun p => Finset.univ.filter (fun h : P → Fin c => patch P g h p.1 = patch P g h p.2)) := by
    intro h hh
    have hnr := (Finset.mem_filter.mp hh).2
    unfold IsRainbow at hnr
    push Not at hnr
    obtain ⟨u, huA, v, hvA, huv, heq⟩ := hnr
    have hne' : (u : ℕ) ≠ (v : ℕ) := fun he => huv (Fin.ext he)
    rcases Nat.lt_or_gt_of_ne hne' with hlt | hgt
    · exact Finset.mem_biUnion.mpr ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huA, hvA⟩, hlt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ h, heq⟩⟩
    · exact Finset.mem_biUnion.mpr ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hvA, huA⟩, hgt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ h, heq.symm⟩⟩
  have hpair_le : ∀ p ∈ pairs,
      c * (Finset.univ.filter (fun h : P → Fin c => patch P g h p.1 = patch P g h p.2)).card ≤ c ^ P.card := by
    rintro ⟨u, v⟩ hp
    have huA : u ∈ A := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    have hvA : v ∈ A := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
    have hlt : (u : ℕ) < (v : ℕ) := (Finset.mem_filter.mp hp).2
    have huv : u ≠ v := fun h => by subst h; omega
    by_cases huP : u ∈ P
    · exact card_pair_collide P g u v huP huv
    · by_cases hvP : v ∈ P
      · have hcomm : Finset.univ.filter (fun h : P → Fin c => patch P g h u = patch P g h v) =
            Finset.univ.filter (fun h : P → Fin c => patch P g h v = patch P g h u) := by
          ext h; simp [eq_comm]
        rw [hcomm]
        exact card_pair_collide P g v u hvP huv.symm
      · have huK : u ∈ K := by
          by_contra h; exact huP (Finset.mem_sdiff.mpr ⟨huA, h⟩)
        have hvK : v ∈ K := by
          by_contra h; exact hvP (Finset.mem_sdiff.mpr ⟨hvA, h⟩)
        have hne : g u ≠ g v := hgK u huK v hvK huv
        have hempty : Finset.univ.filter (fun h : P → Fin c => patch P g h u = patch P g h v) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro h _
          rw [patch_of_notMem huP, patch_of_notMem hvP]
          exact hne
        rw [hempty, Finset.card_empty, Nat.mul_zero]
        exact Nat.zero_le _
  have hsum : c * bad.card ≤ pairs.card * c ^ P.card := by
    calc c * bad.card
      _ ≤ c * (pairs.biUnion (fun p => Finset.univ.filter (fun h : P → Fin c => patch P g h p.1 = patch P g h p.2))).card :=
        Nat.mul_le_mul_left c (Finset.card_le_card hsub)
      _ ≤ c * ∑ p ∈ pairs, (Finset.univ.filter (fun h : P → Fin c => patch P g h p.1 = patch P g h p.2)).card :=
        Nat.mul_le_mul_left c Finset.card_biUnion_le
      _ = ∑ p ∈ pairs, c * (Finset.univ.filter (fun h : P → Fin c => patch P g h p.1 = patch P g h p.2)).card :=
        Finset.mul_sum _ _ _
      _ ≤ ∑ _p ∈ pairs, c ^ P.card := Finset.sum_le_sum hpair_le
      _ = pairs.card * c ^ P.card := by simp
  have h2pairs : 2 * pairs.card ≤ c := by
    rw [card_lt_pairs A]
    have hmul : A.card * (A.card - 1) ≤ l * (l - 1) :=
      Nat.mul_le_mul hAl (Nat.sub_le_sub_right hAl 1)
    exact hmul.trans hlc
  have hcpos : 0 < c := by
    have := two_le_mul_pred hl2
    omega
  have h2c : c * (2 * bad.card) ≤ c * c ^ P.card := by
    calc c * (2 * bad.card)
      _ = 2 * (c * bad.card) := by ring
      _ ≤ 2 * (pairs.card * c ^ P.card) := Nat.mul_le_mul_left 2 hsum
      _ = (2 * pairs.card) * c ^ P.card := by ring
      _ ≤ c * c ^ P.card := Nat.mul_le_mul_right _ h2pairs
  exact Nat.le_of_mul_le_mul_left h2c hcpos

private lemma sunflower_bad_colorings_aux {n c l : ℕ} (hl2 : 2 ≤ l) (hlc : l * (l - 1) ≤ c)
    (K : Finset (Fin n)) (F : Finset (Finset (Fin n))) :
    ∀ (S : Finset (Fin n)),
      K ⊆ S →
      (∀ A ∈ F, A ⊆ S ∧ A.card ≤ l) →
      IsSunflower F K →
      2 ^ F.card *
        (Finset.univ.filter (fun f : S → Fin c =>
          let ext : Fin n → Fin c := fun x => if hx : x ∈ S then f ⟨x, hx⟩ else ⟨0, by
            have := two_le_mul_pred hl2
            omega⟩
          IsRainbow ext K ∧ ∀ A ∈ F, ¬ IsRainbow ext A)).card ≤
        c ^ S.card := by
  have hcpos : 0 < c := by
    have := two_le_mul_pred hl2
    omega
  let dflt : Fin c := ⟨0, hcpos⟩
  induction F using Finset.induction with
  | empty =>
    intro S _ _ _
    simp only [Finset.card_empty, pow_zero, one_mul]
    calc (Finset.univ.filter _).card
      _ ≤ (Finset.univ : Finset (S → Fin c)).card := Finset.card_le_univ _
      _ = c ^ S.card := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  | @insert A F' hAF' ih =>
    intro S hKS hsub hsf
    let P := A \ K
    let S' := S \ P
    have hKA : K ⊆ A := hsf.1 A (Finset.mem_insert_self A F')
    have hAS : A ⊆ S := (hsub A (Finset.mem_insert_self A F')).1
    have hAl : A.card ≤ l := (hsub A (Finset.mem_insert_self A F')).2
    have hPS : P ⊆ S := Finset.sdiff_subset.trans hAS
    have hKS' : K ⊆ S' := by
      intro x hxK
      exact Finset.mem_sdiff.mpr ⟨hKS hxK, fun hxP => (Finset.mem_sdiff.mp hxP).2 hxK⟩
    have hF'sub : ∀ B ∈ F', B ⊆ S' ∧ B.card ≤ l := by
      intro B hBF'
      have hBinfo := hsub B (Finset.mem_insert_of_mem hBF')
      refine ⟨?_, hBinfo.2⟩
      intro x hxB
      refine Finset.mem_sdiff.mpr ⟨hBinfo.1 hxB, fun hxP => ?_⟩
      have hxA : x ∈ A := (Finset.mem_sdiff.mp hxP).1
      have hxNotK : x ∉ K := (Finset.mem_sdiff.mp hxP).2
      have hBA : B ≠ A := fun h => hAF' (h ▸ hBF')
      have hinter := hsf.2 B (Finset.mem_insert_of_mem hBF') A (Finset.mem_insert_self A F') hBA
      have hxBA : x ∈ B ∩ A := Finset.mem_inter.mpr ⟨hxB, hxA⟩
      rw [hinter] at hxBA
      exact hxNotK hxBA
    have hsf' : IsSunflower F' K := by
      refine ⟨fun B hB => hsf.1 B (Finset.mem_insert_of_mem hB),
        fun B1 hB1 B2 hB2 hne => hsf.2 B1 (Finset.mem_insert_of_mem hB1) B2 (Finset.mem_insert_of_mem hB2) hne⟩
    let extS (f : S → Fin c) : Fin n → Fin c := fun x => if hx : x ∈ S then f ⟨x, hx⟩ else dflt
    let extS' (f' : S' → Fin c) : Fin n → Fin c := fun x => if hx : x ∈ S' then f' ⟨x, hx⟩ else dflt
    let GoodS' := Finset.univ.filter (fun f' : S' → Fin c => IsRainbow (extS' f') K ∧ ∀ B ∈ F', ¬ IsRainbow (extS' f') B)
    let BadS := Finset.univ.filter (fun f : S → Fin c => IsRainbow (extS f) K ∧ ∀ B ∈ insert A F', ¬ IsRainbow (extS f) B)
    let split : (S → Fin c) → (S' → Fin c) × (P → Fin c) :=
      fun f => (fun x => f ⟨x.1, Finset.sdiff_subset x.2⟩, fun y => f ⟨y.1, hPS y.2⟩)
    have hsplit_inj : Function.Injective split := by
      intro f1 f2 hEq
      have h1 : (split f1).1 = (split f2).1 := congrArg Prod.fst hEq
      have h2 : (split f1).2 = (split f2).2 := congrArg Prod.snd hEq
      funext ⟨x, hxS⟩
      by_cases hxP : x ∈ P
      · exact congrFun h2 ⟨x, hxP⟩
      · exact congrFun h1 ⟨x, Finset.mem_sdiff.mpr ⟨hxS, hxP⟩⟩
    have hpatch_eq : ∀ (f : S → Fin c) (x : Fin n), x ∈ S →
        patch P (extS' (split f).1) (split f).2 x = extS f x := by
      intro f x hxS
      by_cases hxP : x ∈ P
      · simp [patch, hxP, split, extS, hxS]
      · have hxS' : x ∈ S' := Finset.mem_sdiff.mpr ⟨hxS, hxP⟩
        simp [patch, hxP, split, extS, extS', hxS, hxS']
    have himg_sub : BadS.image split ⊆
        (GoodS'.sigma (fun f' => Finset.univ.filter (fun h : P → Fin c => ¬ IsRainbow (patch P (extS' f') h) A))).map
          ⟨fun p => (p.1, p.2), fun p1 p2 h => by cases p1; cases p2; cases h; rfl⟩ := by
      intro pair hpair
      obtain ⟨f, hfBad, rfl⟩ := Finset.mem_image.mp hpair
      have hfK : IsRainbow (extS f) K := (Finset.mem_filter.mp hfBad).2.1
      have hfAll : ∀ B ∈ insert A F', ¬ IsRainbow (extS f) B := (Finset.mem_filter.mp hfBad).2.2
      have hagreeS' : ∀ x ∈ S', extS' (split f).1 x = extS f x := by
        intro x hxS'
        have hxS : x ∈ S := Finset.sdiff_subset hxS'
        simp [extS', extS, split, hxS', hxS]
      have hf'K : IsRainbow (extS' (split f).1) K := by
        intro u hu v hv huv
        rw [hagreeS' u (hKS' hu), hagreeS' v (hKS' hv)]
        exact hfK u hu v hv huv
      have hf'F' : ∀ B ∈ F', ¬ IsRainbow (extS' (split f).1) B := by
        intro B hBF' hrb
        apply hfAll B (Finset.mem_insert_of_mem hBF')
        intro u hu v hv huv
        rw [← hagreeS' u ((hF'sub B hBF').1 hu), ← hagreeS' v ((hF'sub B hBF').1 hv)]
        exact hrb u hu v hv huv
      have hbadA : ¬ IsRainbow (patch P (extS' (split f).1) (split f).2) A := by
        intro hrb
        apply hfAll A (Finset.mem_insert_self A F')
        intro u hu v hv huv
        rw [← hpatch_eq f u (hAS hu), ← hpatch_eq f v (hAS hv)]
        exact hrb u hu v hv huv
      rw [Finset.mem_map]
      refine ⟨⟨(split f).1, (split f).2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf'K, hf'F'⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbadA⟩⟩, rfl⟩
    have h2bad : 2 * BadS.card ≤ GoodS'.card * c ^ P.card := by
      calc 2 * BadS.card
        _ = 2 * (BadS.image split).card := by rw [Finset.card_image_of_injective _ hsplit_inj]
        _ ≤ 2 * (GoodS'.sigma (fun f' => Finset.univ.filter (fun h : P → Fin c => ¬ IsRainbow (patch P (extS' f') h) A))).card := by
          have := Finset.card_le_card himg_sub
          rw [Finset.card_map] at this
          exact Nat.mul_le_mul_left 2 this
        _ = 2 * ∑ f' ∈ GoodS', (Finset.univ.filter (fun h : P → Fin c => ¬ IsRainbow (patch P (extS' f') h) A)).card := by
          rw [Finset.card_sigma]
        _ = ∑ f' ∈ GoodS', 2 * (Finset.univ.filter (fun h : P → Fin c => ¬ IsRainbow (patch P (extS' f') h) A)).card :=
          Finset.mul_sum _ _ _
        _ ≤ ∑ _f' ∈ GoodS', c ^ P.card := by
          refine Finset.sum_le_sum (fun f' hf' => ?_)
          exact bad_ext_bound hl2 hlc A K hKA hAl (extS' f') (Finset.mem_filter.mp hf').2.1
        _ = GoodS'.card * c ^ P.card := by simp
    have hih := ih S' hKS' hF'sub hsf'
    have hcardS : S'.card + P.card = S.card := Finset.card_sdiff_add_card_eq_card hPS
    rw [Finset.card_insert_of_notMem hAF', pow_succ]
    calc 2 ^ F'.card * 2 * BadS.card
      _ = 2 ^ F'.card * (2 * BadS.card) := by ring
      _ ≤ 2 ^ F'.card * (GoodS'.card * c ^ P.card) := Nat.mul_le_mul_left _ h2bad
      _ = (2 ^ F'.card * GoodS'.card) * c ^ P.card := by ring
      _ ≤ c ^ S'.card * c ^ P.card := Nat.mul_le_mul_right _ hih
      _ = c ^ (S'.card + P.card) := (pow_add c S'.card P.card).symm
      _ = c ^ S.card := by rw [hcardS]

private lemma sunflower_bad_colorings {n c l : ℕ} (hl2 : 2 ≤ l) (hlc : l * (l - 1) ≤ c)
    (K : Finset (Fin n)) (F : Finset (Finset (Fin n)))
    (hcard : ∀ A ∈ F, A.card ≤ l) (hsf : IsSunflower F K) :
    2 ^ F.card *
      (Finset.univ.filter (fun f : Fin n → Fin c => IsRainbow f K ∧ ∀ A ∈ F, ¬ IsRainbow f A)).card ≤
      c ^ n := by
  have haux := sunflower_bad_colorings_aux hl2 hlc K F Finset.univ (Finset.subset_univ K)
    (fun A hA => ⟨Finset.subset_univ A, hcard A hA⟩) hsf
  let U : Finset (Fin n) := Finset.univ
  let e : (Fin n → Fin c) → (U → Fin c) := fun f x => f x.1
  have he_inj : Function.Injective e := by
    intro f1 f2 hEq
    funext x
    exact congrFun hEq ⟨x, Finset.mem_univ x⟩
  have hsub : (Finset.univ.filter (fun f : Fin n → Fin c => IsRainbow f K ∧ ∀ A ∈ F, ¬ IsRainbow f A)).image e ⊆
      Finset.univ.filter (fun f : U → Fin c =>
        let ext : Fin n → Fin c := fun x => if hx : x ∈ U then f ⟨x, hx⟩ else ⟨0, by
          have := two_le_mul_pred hl2
          omega⟩
        IsRainbow ext K ∧ ∀ A ∈ F, ¬ IsRainbow ext A) := by
    intro g hg
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hg
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    simpa [e, U] using (Finset.mem_filter.mp hf).2
  have hle : (Finset.univ.filter (fun f : Fin n → Fin c => IsRainbow f K ∧ ∀ A ∈ F, ¬ IsRainbow f A)).card ≤
      (Finset.univ.filter (fun f : U → Fin c =>
        let ext : Fin n → Fin c := fun x => if hx : x ∈ U then f ⟨x, hx⟩ else ⟨0, by
          have := two_le_mul_pred hl2
          omega⟩
        IsRainbow ext K ∧ ∀ A ∈ F, ¬ IsRainbow ext A)).card := by
    rw [← Finset.card_image_of_injective _ he_inj]
    exact Finset.card_le_card hsub
  have hcardU : (Finset.univ : Finset (Fin n)).card = n := Fintype.card_fin n
  rw [hcardU] at haux
  exact (Nat.mul_le_mul_left _ hle).trans haux

private lemma single_set_rainbow_ge {n c l : ℕ} (hl2 : 2 ≤ l) (hlc : l * (l - 1) ≤ c)
    (A : Finset (Fin n)) (hAl : A.card ≤ l) :
    c ^ n ≤ 2 * (Finset.univ.filter (fun f : Fin n → Fin c => IsRainbow f A)).card := by
  have hsf : IsSunflower ({A} : Finset (Finset (Fin n))) ∅ := by
    refine ⟨fun _ _ => Finset.empty_subset _, ?_⟩
    intro X hX Y hY hne
    rw [Finset.mem_singleton.mp hX, Finset.mem_singleton.mp hY] at hne
    exact (hne rfl).elim
  have hbad := sunflower_bad_colorings hl2 hlc ∅ {A} (fun X hX => by rw [Finset.mem_singleton.mp hX]; exact hAl) hsf
  simp only [Finset.card_singleton, pow_one, Finset.mem_singleton, forall_eq] at hbad
  have htriv : ∀ f : Fin n → Fin c, IsRainbow f ∅ := by
    intro f u hu; exact (Finset.notMem_empty u hu).elim
  have hfilt : (Finset.univ.filter (fun f : Fin n → Fin c => IsRainbow f ∅ ∧ ¬ IsRainbow f A)) =
      Finset.univ.filter (fun f : Fin n → Fin c => ¬ IsRainbow f A) := by
    ext f; simp [htriv f]
  rw [hfilt] at hbad
  have hdisj : Disjoint (Finset.univ.filter (fun f : Fin n → Fin c => IsRainbow f A))
      (Finset.univ.filter (fun f : Fin n → Fin c => ¬ IsRainbow f A)) := by
    rw [Finset.disjoint_left]
    intro f hf1 hf2
    exact (Finset.mem_filter.mp hf2).2 (Finset.mem_filter.mp hf1).2
  have hun : Finset.univ.filter (fun f : Fin n → Fin c => IsRainbow f A) ∪
      Finset.univ.filter (fun f : Fin n → Fin c => ¬ IsRainbow f A) = Finset.univ := by
    ext f; simp [em]
  have hpart : (Finset.univ.filter (fun f : Fin n → Fin c => IsRainbow f A)).card +
      (Finset.univ.filter (fun f : Fin n → Fin c => ¬ IsRainbow f A)).card = c ^ n := by
    rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  omega

private def posEval {n : ℕ} (M : Finset (Finset (Fin n))) (S : Finset (Fin n)) : Prop :=
  ∃ A ∈ M, A ⊆ S

private def negEval {n c : ℕ} (M : Finset (Finset (Fin n))) (f : Fin n → Fin c) : Prop :=
  ∃ A ∈ M, IsRainbow f A

private instance {n c : ℕ} (M : Finset (Finset (Fin n))) (f : Fin n → Fin c) : Decidable (negEval M f) := by
  unfold negEval; infer_instance

private lemma exists_plucked {n c l p : ℕ} (hl2 : 2 ≤ l) (hp : 2 ≤ p) (hlc : l * (l - 1) ≤ c) :
    ∀ (sz : ℕ) (M : Finset (Finset (Fin n))),
      M.card ≤ sz →
      (∀ A ∈ M, A.card ≤ l) →
      ∃ M' : Finset (Finset (Fin n)),
        M'.card ≤ l.factorial * (p - 1) ^ l ∧
        (∀ A ∈ M', A.card ≤ l) ∧
        (∀ S : Finset (Fin n), posEval M S → posEval M' S) ∧
        2 ^ p * (Finset.univ.filter (fun f : Fin n → Fin c => negEval M' f ∧ ¬ negEval M f)).card ≤
          M.card * c ^ n := by
  intro sz
  induction sz with
  | zero =>
    intro M hMsz hcard
    have hM0 : M.card = 0 := Nat.eq_zero_of_le_zero hMsz
    refine ⟨M, by omega, hcard, fun _ h => h, ?_⟩
    have hem : Finset.univ.filter (fun f : Fin n → Fin c => negEval M f ∧ ¬ negEval M f) = ∅ := by
      ext f; simp
    rw [hem, Finset.card_empty, Nat.mul_zero]
    exact Nat.zero_le _
  | succ s ih =>
    intro M hMsz hcard
    by_cases hle : M.card ≤ l.factorial * (p - 1) ^ l
    · refine ⟨M, hle, hcard, fun _ h => h, ?_⟩
      have hem : Finset.univ.filter (fun f : Fin n → Fin c => negEval M f ∧ ¬ negEval M f) = ∅ := by
        ext f; simp
      rw [hem, Finset.card_empty, Nat.mul_zero]
      exact Nat.zero_le _
    · have hgt : l.factorial * (p - 1) ^ l < M.card := Nat.lt_of_not_ge hle
      obtain ⟨F, hFM, K, hFcard, hFsf⟩ := exists_sunflower l p M hp hcard hgt
      let M1 := insert K (M \ F)
      have hM1card : M1.card ≤ M.card - 1 := by
        have h1 : M1.card ≤ (M \ F).card + 1 := Finset.card_insert_le K (M \ F)
        have h2 : (M \ F).card = M.card - F.card := Finset.card_sdiff_of_subset hFM
        have h3 : p ≤ M.card := hFcard ▸ Finset.card_le_card hFM
        omega
      have hM1sz : M1.card ≤ s := by omega
      have hM1el : ∀ A ∈ M1, A.card ≤ l := by
        intro A hA
        rcases Finset.mem_insert.mp hA with rfl | hAsd
        · have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨B, hBF⟩ := hFne
          exact (Finset.card_le_card (hFsf.1 B hBF)).trans (hcard B (hFM hBF))
        · exact hcard A (Finset.mem_sdiff.mp hAsd).1
      obtain ⟨M', hM'card, hM'el, hM'pos, hM'neg⟩ := ih M1 hM1sz hM1el
      have hpos1 : ∀ S : Finset (Fin n), posEval M S → posEval M1 S := by
        intro S ⟨A, hAM, hAS⟩
        by_cases hAF : A ∈ F
        · exact ⟨K, Finset.mem_insert_self K _, (hFsf.1 A hAF).trans hAS⟩
        · exact ⟨A, Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hAM, hAF⟩), hAS⟩
      have hneg1_sub : Finset.univ.filter (fun f : Fin n → Fin c => negEval M1 f ∧ ¬ negEval M f) ⊆
          Finset.univ.filter (fun f : Fin n → Fin c => IsRainbow f K ∧ ∀ A ∈ F, ¬ IsRainbow f A) := by
        intro f hf
        have ⟨⟨B, hBM1, hrbB⟩, hnotM⟩ := (Finset.mem_filter.mp hf).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ f, ?_, ?_⟩
        · rcases Finset.mem_insert.mp hBM1 with rfl | hBsd
          · exact hrbB
          · exact (hnotM ⟨B, (Finset.mem_sdiff.mp hBsd).1, hrbB⟩).elim
        · intro A hAF hrbA
          exact hnotM ⟨A, hFM hAF, hrbA⟩
      have hneg1 : 2 ^ p * (Finset.univ.filter (fun f : Fin n → Fin c => negEval M1 f ∧ ¬ negEval M f)).card ≤ c ^ n := by
        have hb := sunflower_bad_colorings hl2 hlc K F (fun A hA => hcard A (hFM hA)) hFsf
        rw [hFcard] at hb
        exact (Nat.mul_le_mul_left _ (Finset.card_le_card hneg1_sub)).trans hb
      have hneg_tri : Finset.univ.filter (fun f : Fin n → Fin c => negEval M' f ∧ ¬ negEval M f) ⊆
          Finset.univ.filter (fun f : Fin n → Fin c => negEval M' f ∧ ¬ negEval M1 f) ∪
          Finset.univ.filter (fun f : Fin n → Fin c => negEval M1 f ∧ ¬ negEval M f) := by
        intro f hf
        have ⟨hM'f, hnotMf⟩ := (Finset.mem_filter.mp hf).2
        by_cases hM1f : negEval M1 f
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ f, hM1f, hnotMf⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ f, hM'f, hM1f⟩)
      refine ⟨M', hM'card, hM'el, fun S hS => hM'pos S (hpos1 S hS), ?_⟩
      have hMpos : 1 ≤ M.card := by
        have h3 : p ≤ M.card := hFcard ▸ Finset.card_le_card hFM
        omega
      calc 2 ^ p * (Finset.univ.filter (fun f : Fin n → Fin c => negEval M' f ∧ ¬ negEval M f)).card
        _ ≤ 2 ^ p * ((Finset.univ.filter (fun f : Fin n → Fin c => negEval M' f ∧ ¬ negEval M1 f)).card +
            (Finset.univ.filter (fun f : Fin n → Fin c => negEval M1 f ∧ ¬ negEval M f)).card) :=
          Nat.mul_le_mul_left _ ((Finset.card_le_card hneg_tri).trans (Finset.card_union_le _ _))
        _ = 2 ^ p * (Finset.univ.filter (fun f : Fin n → Fin c => negEval M' f ∧ ¬ negEval M1 f)).card +
            2 ^ p * (Finset.univ.filter (fun f : Fin n → Fin c => negEval M1 f ∧ ¬ negEval M f)).card :=
          Nat.mul_add _ _ _
        _ ≤ M1.card * c ^ n + c ^ n := Nat.add_le_add hM'neg hneg1
        _ = (M1.card + 1) * c ^ n := by ring
        _ ≤ M.card * c ^ n := Nat.mul_le_mul_right _ (by omega)

private def edgeIdx (i j : ℕ) : ℕ := j * (j - 1) / 2 + i

private lemma tri_succ (j : ℕ) : (j + 1) * j / 2 = j * (j - 1) / 2 + j := by
  cases j with
  | zero => simp
  | succ r =>
    simp only [Nat.add_sub_cancel]
    have h : (r + 1 + 1) * (r + 1) = (r + 1) * r + 2 * (r + 1) := by ring
    rw [h, Nat.add_mul_div_left _ _ (by omega)]

private lemma tri_mono {a b : ℕ} (hab : a ≤ b) : a * (a - 1) / 2 ≤ b * (b - 1) / 2 :=
  Nat.div_le_div_right (Nat.mul_le_mul hab (Nat.sub_le_sub_right hab 1))

private lemma edgeIdx_lt {n i j : ℕ} (hij : i < j) (hjn : j < n) :
    edgeIdx i j < n * (n - 1) / 2 := by
  unfold edgeIdx
  have h1 : j * (j - 1) / 2 + i < (j + 1) * j / 2 := by
    rw [tri_succ]; omega
  have h2 : (j + 1) * j / 2 ≤ n * (n - 1) / 2 := by
    have := tri_mono (a := j + 1) (b := n) (by omega)
    simpa using this
  omega

private lemma edgeIdx_inj {i1 j1 i2 j2 : ℕ} (h1 : i1 < j1) (h2 : i2 < j2)
    (heq : edgeIdx i1 j1 = edgeIdx i2 j2) : i1 = i2 ∧ j1 = j2 := by
  unfold edgeIdx at heq
  by_cases hj : j1 = j2
  · subst hj; exact ⟨by omega, rfl⟩
  · rcases Nat.lt_or_gt_of_ne hj with hlt | hgt
    · have hle : (j1 + 1) * j1 / 2 ≤ j2 * (j2 - 1) / 2 := by
        have := tri_mono (a := j1 + 1) (b := j2) (by omega)
        simpa using this
      rw [tri_succ] at hle
      omega
    · have hle : (j2 + 1) * j2 / 2 ≤ j1 * (j1 - 1) / 2 := by
        have := tri_mono (a := j2 + 1) (b := j1) (by omega)
        simpa using this
      rw [tri_succ] at hle
      omega

private lemma exists_edge_of_lt : ∀ (n w : ℕ), w < n * (n - 1) / 2 →
    ∃ i j : Fin n, (i : ℕ) < (j : ℕ) ∧ edgeIdx i j = w := by
  intro n
  induction n with
  | zero => intro w hw; simp at hw
  | succ r ih =>
    intro w hw
    have hr : (r + 1) * r / 2 = r * (r - 1) / 2 + r := tri_succ r
    simp only [Nat.add_sub_cancel] at hw
    rw [hr] at hw
    by_cases hlt : w < r * (r - 1) / 2
    · obtain ⟨i, j, hij, heq⟩ := ih w hlt
      exact ⟨⟨i.val, by omega⟩, ⟨j.val, by omega⟩, hij, heq⟩
    · refine ⟨⟨w - r * (r - 1) / 2, by omega⟩, ⟨r, by omega⟩, by dsimp; omega, ?_⟩
      unfold edgeIdx
      dsimp
      omega

private def wirePair (n : ℕ) (w : Fin (n * (n - 1) / 2)) : Finset (Fin n) :=
  (Finset.univ.filter (fun p : Fin n × Fin n => (p.1 : ℕ) < (p.2 : ℕ) ∧ edgeIdx p.1 p.2 = w.val)).biUnion
    (fun p => {p.1, p.2})

private lemma wirePair_spec (n : ℕ) (w : Fin (n * (n - 1) / 2)) :
    ∃ i j : Fin n, (i : ℕ) < (j : ℕ) ∧ edgeIdx i j = w.val ∧ wirePair n w = {i, j} := by
  obtain ⟨i, j, hij, heq⟩ := exists_edge_of_lt n w.val w.isLt
  refine ⟨i, j, hij, heq, ?_⟩
  have hs : (Finset.univ.filter (fun p : Fin n × Fin n => (p.1 : ℕ) < (p.2 : ℕ) ∧ edgeIdx p.1 p.2 = w.val)) =
      {(i, j)} := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hab, he⟩
      obtain ⟨h1, h2⟩ := edgeIdx_inj hab hij (he.trans heq.symm)
      exact ⟨Fin.ext h1, Fin.ext h2⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨hij, heq⟩
  rw [wirePair, hs, Finset.singleton_biUnion]

private def xClique {n : ℕ} (S : Finset (Fin n)) : Fin (n * (n - 1) / 2) → Bool :=
  fun w => decide (∃ i j : Fin n, (i : ℕ) < (j : ℕ) ∧ edgeIdx i j = w.val ∧ i ∈ S ∧ j ∈ S)

private def xColor {n c : ℕ} (f : Fin n → Fin c) : Fin (n * (n - 1) / 2) → Bool :=
  fun w => decide (∃ i j : Fin n, (i : ℕ) < (j : ℕ) ∧ edgeIdx i j = w.val ∧ f i ≠ f j)

private lemma xClique_edge {n : ℕ} (S : Finset (Fin n)) (i j : Fin n) (hij : (i : ℕ) < (j : ℕ)) :
    (List.ofFn (xClique S)).getD (edgeIdx i j) false = true ↔ i ∈ S ∧ j ∈ S := by
  have hlt : edgeIdx i j < n * (n - 1) / 2 := edgeIdx_lt hij j.isLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp only [hlt, ↓reduceDIte, Option.getD_some, xClique, decide_eq_true_eq]
  constructor
  · rintro ⟨i', j', hij', heq, hi', hj'⟩
    obtain ⟨h1, h2⟩ := edgeIdx_inj hij' hij heq
    have hi : i' = i := Fin.ext h1
    have hj : j' = j := Fin.ext h2
    subst hi; subst hj; exact ⟨hi', hj'⟩
  · rintro ⟨hi, hj⟩
    exact ⟨i, j, hij, rfl, hi, hj⟩

private lemma xColor_edge {n c : ℕ} (f : Fin n → Fin c) (i j : Fin n) (hij : (i : ℕ) < (j : ℕ)) :
    (List.ofFn (xColor f)).getD (edgeIdx i j) false = true ↔ f i ≠ f j := by
  have hlt : edgeIdx i j < n * (n - 1) / 2 := edgeIdx_lt hij j.isLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp only [hlt, ↓reduceDIte, Option.getD_some, xColor, decide_eq_true_eq]
  constructor
  · rintro ⟨i', j', hij', heq, hne⟩
    obtain ⟨h1, h2⟩ := edgeIdx_inj hij' hij heq
    have hi : i' = i := Fin.ext h1
    have hj : j' = j := Fin.ext h2
    subst hi; subst hj; exact hne
  · intro hne
    exact ⟨i, j, hij, rfl, hne⟩

private def wiresFrom (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

private lemma wiresFrom_len (gs : List Gate) : ∀ x : List Bool, (wiresFrom gs x).length = x.length + gs.length := by
  induction gs with
  | nil => intro x; simp [wiresFrom]
  | cons g gs ih =>
    intro x
    change (wiresFrom gs (x ++ [g.op.eval (g.inputs.map fun i => x.getD i false)])).length = x.length + (gs.length + 1)
    rw [ih]
    simp; omega

private lemma wiresFrom_append (gs1 gs2 : List Gate) (x : List Bool) :
    wiresFrom (gs1 ++ gs2) x = wiresFrom gs2 (wiresFrom gs1 x) := by
  simp [wiresFrom, List.foldl_append]

private lemma getD_append_singleton {α : Type*} (l : List α) (a d : α) (w : ℕ) :
    (l ++ [a]).getD w d = if w < l.length then l.getD w d else if w = l.length then a else d := by
  by_cases hlt : w < l.length
  · simp only [hlt, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
  · simp only [hlt, ↓reduceIte]
    by_cases heq : w = l.length
    · subst heq
      simp [List.getD_eq_getElem?_getD]
    · simp only [heq, ↓reduceIte, List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_none (by simp; omega)]
      rfl

private lemma card_superset_ksets {n k : ℕ} (T : Finset (Fin n)) (hTk : T.card ≤ k) :
    ((Finset.univ : Finset (Fin n)).powersetCard k |>.filter (fun S => T ⊆ S)).card =
      Nat.choose (n - T.card) (k - T.card) := by
  let lhs := (Finset.univ : Finset (Fin n)).powersetCard k |>.filter (fun S => T ⊆ S)
  let rhs := ((Finset.univ : Finset (Fin n)) \ T).powersetCard (k - T.card)
  have hcard : lhs.card = rhs.card := by
    refine Finset.card_bij (fun S _ => S \ T) ?_ ?_ ?_
    · intro S hS
      have hSp := (Finset.mem_filter.mp hS).1
      have hTS := (Finset.mem_filter.mp hS).2
      have hSc : S.card = k := (Finset.mem_powersetCard.mp hSp).2
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ S) (by rfl), ?_⟩
      rw [Finset.card_sdiff_of_subset hTS, hSc]
    · intro S1 hS1 S2 hS2 hEq
      have h1 := (Finset.mem_filter.mp hS1).2
      have h2 := (Finset.mem_filter.mp hS2).2
      have := congrArg (· ∪ T) hEq
      rwa [Finset.sdiff_union_of_subset h1, Finset.sdiff_union_of_subset h2] at this
    · intro R hR
      have hRsub : R ⊆ Finset.univ \ T := (Finset.mem_powersetCard.mp hR).1
      have hRc : R.card = k - T.card := (Finset.mem_powersetCard.mp hR).2
      have hdisj : Disjoint R T := by
        rw [Finset.disjoint_left]
        intro x hxR hxT
        exact (Finset.mem_sdiff.mp (hRsub hxR)).2 hxT
      refine ⟨R ∪ T, ?_, Finset.union_sdiff_cancel_right hdisj⟩
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.subset_union_right⟩
      rw [Finset.card_union_of_disjoint hdisj, hRc]
      omega
  rw [hcard, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, Fintype.card_fin]

private lemma approx_gates {n c k l p : ℕ}
    (hl2 : 2 ≤ l) (hp : 2 ≤ p) (hlc : l * (l - 1) ≤ c) (_hck : c < k) (hkn : k ≤ n)
    (gs : List Gate) (hgs : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    let m := l.factorial * (p - 1) ^ l
    ∃ (approx : List (Finset (Finset (Fin n))))
      (errPos : Finset (Finset (Fin n)))
      (errNeg : Finset (Fin n → Fin c)),
      approx.length = n * (n - 1) / 2 + gs.length ∧
      (∀ M ∈ approx, M.card ≤ m ∧ ∀ A ∈ M, A.card ≤ l) ∧
      errPos.card ≤ gs.length * (m ^ 2 * Nat.choose (n - (l + 1)) (k - (l + 1))) ∧
      2 ^ p * errNeg.card ≤ gs.length * (m ^ 2 * c ^ n) ∧
      (∀ S : Finset (Fin n), S.card = k → S ∉ errPos → ∀ w : ℕ,
        (wiresFrom gs (List.ofFn (xClique S))).getD w false = true → posEval (approx.getD w ∅) S) ∧
      (∀ f : Fin n → Fin c, f ∉ errNeg → ∀ w : ℕ,
        negEval (approx.getD w ∅) f → (wiresFrom gs (List.ofFn (xColor f))).getD w false = true) := by
  intro m
  have hm2 : 2 ≤ m := by
    have h1 : 2 ≤ l.factorial := by
      obtain ⟨r, rfl⟩ : ∃ r, l = r + 2 := ⟨l - 2, by omega⟩
      have hrp : 1 ≤ r.factorial := Nat.factorial_pos r
      simp only [Nat.factorial_succ]
      have hmid : 1 ≤ (r + 1) * r.factorial := (by omega : 1 ≤ 1 * 1).trans (Nat.mul_le_mul (by omega) hrp)
      exact (by omega : 2 ≤ 2 * 1).trans (Nat.mul_le_mul (by omega) hmid)
    have h2 : 1 ≤ (p - 1) ^ l := Nat.one_le_pow l (p - 1) (by omega)
    exact (by omega : 2 ≤ 2 * 1).trans (Nat.mul_le_mul h1 h2)
  induction gs using List.reverseRecOn with
  | nil =>
    let initA : List (Finset (Finset (Fin n))) := List.ofFn (fun w : Fin (n * (n - 1) / 2) => {wirePair n w})
    refine ⟨initA, ∅, ∅, by simp [initA], ?_, by simp, by simp, ?_, ?_⟩
    · intro M hM
      rw [List.mem_ofFn] at hM
      obtain ⟨w, rfl⟩ := hM
      refine ⟨by simp; omega, ?_⟩
      intro A hA
      rw [Finset.mem_singleton.mp hA]
      obtain ⟨i, j, _, _, hwp⟩ := wirePair_spec n w
      rw [hwp]
      exact (Finset.card_le_two).trans hl2
    · intro S _ _ w hw
      simp only [wiresFrom, List.foldl_nil] at hw
      by_cases hlt : w < n * (n - 1) / 2
      · obtain ⟨i, j, hij, heq, hwp⟩ := wirePair_spec n ⟨w, hlt⟩
        have hgetA : initA.getD w ∅ = {{i, j}} := by
          simp only [initA, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_some, hwp]
        rw [hgetA]
        dsimp at heq; rw [← heq, xClique_edge S i j hij] at hw
        refine ⟨{i, j}, Finset.mem_singleton_self _, ?_⟩
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz2
        · exact hw.1
        · rw [Finset.mem_singleton.mp hz2]; exact hw.2
      · rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn] at hw
        simp [hlt] at hw
    · intro f _ w hw
      simp only [wiresFrom, List.foldl_nil]
      by_cases hlt : w < n * (n - 1) / 2
      · obtain ⟨i, j, hij, heq, hwp⟩ := wirePair_spec n ⟨w, hlt⟩
        have hgetA : initA.getD w ∅ = {{i, j}} := by
          simp only [initA, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_some, hwp]
        rw [hgetA] at hw
        obtain ⟨A, hA, hrb⟩ := hw
        rw [Finset.mem_singleton.mp hA] at hrb
        have hneij : i ≠ j := fun h => by subst h; omega
        have hfi : f i ≠ f j := hrb i (Finset.mem_insert_self i _) j (Finset.mem_insert_of_mem (Finset.mem_singleton_self j)) hneij
        dsimp at heq; rw [← heq, xColor_edge f i j hij]
        exact hfi
      · have hgetA : initA.getD w ∅ = ∅ := by
          simp only [initA, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_none]
        rw [hgetA] at hw
        obtain ⟨A, hA, _⟩ := hw
        exact (Finset.notMem_empty A hA).elim
  | append_singleton gs g ih =>
    have hgs' : ∀ g' ∈ gs, g'.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g'.inputs.length ≤ 2 :=
      fun g' hg' => hgs g' (List.mem_append_left [g] hg')
    have hg : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2 :=
      hgs g (List.mem_append_right gs (List.mem_singleton_self g))
    obtain ⟨approx, errPos, errNeg, hAlen, hAok, hPosc, hNegc, hPosInv, hNegInv⟩ := ih hgs'
    have hget_ok : ∀ u : ℕ, (approx.getD u ∅).card ≤ m ∧ ∀ A ∈ approx.getD u ∅, A.card ≤ l := by
      intro u
      by_cases hu : u < approx.length
      · have hmem : approx.getD u ∅ ∈ approx := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu]
          exact List.getElem_mem hu
        exact hAok _ hmem
      · have hnil : approx.getD u ∅ = ∅ := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt hu)]; rfl
        rw [hnil]; simp
    have hstep_exists : ∃ (Mnew : Finset (Finset (Fin n)))
        (dPos : Finset (Finset (Fin n)))
        (dNeg : Finset (Fin n → Fin c)),
        (Mnew.card ≤ m ∧ ∀ A ∈ Mnew, A.card ≤ l) ∧
        dPos.card ≤ m ^ 2 * Nat.choose (n - (l + 1)) (k - (l + 1)) ∧
        2 ^ p * dNeg.card ≤ m ^ 2 * c ^ n ∧
        (∀ S : Finset (Fin n), S.card = k → S ∉ errPos → S ∉ dPos →
          g.op.eval (g.inputs.map fun i => (wiresFrom gs (List.ofFn (xClique S))).getD i false) = true →
          posEval Mnew S) ∧
        (∀ f : Fin n → Fin c, f ∉ errNeg → f ∉ dNeg →
          negEval Mnew f →
          g.op.eval (g.inputs.map fun i => (wiresFrom gs (List.ofFn (xColor f))).getD i false) = true) := by
      have hlen2 : g.inputs.length ≤ 2 := hg.2
      have hop : g.op = GateOp.and ∨ g.op = GateOp.or := by
        simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hg.1
      match hin : g.inputs with
      | [] =>
        rcases hop with h1 | h2
        · refine ⟨{∅}, ∅, ∅, ⟨by simp; omega, fun A hA => by rw [Finset.mem_singleton.mp hA]; simp⟩,
            by simp, by simp, ?_, ?_⟩
          · intro S _ _ _ _; exact ⟨∅, Finset.mem_singleton_self ∅, Finset.empty_subset S⟩
          · intro f _ _ _; simp [h1, GateOp.eval]
        · refine ⟨∅, ∅, ∅, ⟨by simp, fun A hA => (Finset.notMem_empty A hA).elim⟩,
            by simp, by simp, ?_, ?_⟩
          · intro S _ _ _ hval; simp [h2, GateOp.eval] at hval
          · intro f _ _ ⟨A, hA, _⟩; exact (Finset.notMem_empty A hA).elim
      | [u] =>
        refine ⟨approx.getD u ∅, ∅, ∅, hget_ok u, by simp, by simp, ?_, ?_⟩
        · intro S hSk hS _ hval
          have hu : (wiresFrom gs (List.ofFn (xClique S))).getD u false = true := by
            rcases hop with h1 | h1 <;> simpa [h1, GateOp.eval] using hval
          exact hPosInv S hSk hS u hu
        · intro f hf _ hne
          have hu := hNegInv f hf u hne
          rcases hop with h1 | h1 <;> simpa [h1, GateOp.eval] using hu
      | [u, v] =>
        let Mu := approx.getD u ∅
        let Mv := approx.getD v ∅
        have hMu := hget_ok u
        have hMv := hget_ok v
        rcases hop with h1 | h2
        · let ProdU := (Mu ×ˢ Mv).image (fun ab => ab.1 ∪ ab.2)
          let Keep := ProdU.filter (fun T => T.card ≤ l)
          let Drop := ProdU.filter (fun T => l < T.card)
          have hProd_card : ProdU.card ≤ m ^ 2 := by
            calc ProdU.card
              _ ≤ (Mu ×ˢ Mv).card := Finset.card_image_le
              _ = Mu.card * Mv.card := Finset.card_product Mu Mv
              _ ≤ m * m := Nat.mul_le_mul hMu.1 hMv.1
              _ = m ^ 2 := by ring
          have hKeep_card : Keep.card ≤ m ^ 2 := (Finset.card_filter_le _ _).trans hProd_card
          have hDrop_card : Drop.card ≤ m ^ 2 := (Finset.card_filter_le _ _).trans hProd_card
          obtain ⟨Mnew, hMnew_c, hMnew_el, hMnew_pos, hMnew_neg⟩ :=
            exists_plucked (c := c) hl2 hp hlc Keep.card Keep le_rfl (fun T hT => (Finset.mem_filter.mp hT).2)
          let dPos := ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun S => ∃ T ∈ Drop, T ⊆ S)
          let dNeg := Finset.univ.filter (fun f : Fin n → Fin c => negEval Mnew f ∧ ¬ negEval Keep f)
          have hdPos_card : dPos.card ≤ m ^ 2 * Nat.choose (n - (l + 1)) (k - (l + 1)) := by
            have hsub : dPos ⊆ Drop.biUnion (fun T => ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun S => T ⊆ S)) := by
              intro S hS
              have ⟨hSp, T, hTD, hTS⟩ := Finset.mem_filter.mp hS
              exact Finset.mem_biUnion.mpr ⟨T, hTD, Finset.mem_filter.mpr ⟨hSp, hTS⟩⟩
            have hTle : ∀ T ∈ Drop,
                (((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun S => T ⊆ S)).card ≤
                  Nat.choose (n - (l + 1)) (k - (l + 1)) := by
              intro T hTD
              have hTl : l + 1 ≤ T.card := (Finset.mem_filter.mp hTD).2
              by_cases hTk : T.card ≤ k
              · rw [card_superset_ksets T hTk]
                exact choose_drop_le hkn hTl hTk
              · have hem : ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun S => T ⊆ S) = ∅ := by
                  rw [Finset.filter_eq_empty_iff]
                  intro S hSp hTS
                  have hSc : S.card = k := (Finset.mem_powersetCard.mp hSp).2
                  have := Finset.card_le_card hTS
                  omega
                rw [hem, Finset.card_empty]
                exact Nat.zero_le _
            calc dPos.card
              _ ≤ (Drop.biUnion (fun T => ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun S => T ⊆ S))).card :=
                Finset.card_le_card hsub
              _ ≤ ∑ T ∈ Drop, (((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun S => T ⊆ S)).card :=
                Finset.card_biUnion_le
              _ ≤ ∑ _T ∈ Drop, Nat.choose (n - (l + 1)) (k - (l + 1)) := Finset.sum_le_sum hTle
              _ = Drop.card * Nat.choose (n - (l + 1)) (k - (l + 1)) := by simp
              _ ≤ m ^ 2 * Nat.choose (n - (l + 1)) (k - (l + 1)) := Nat.mul_le_mul_right _ hDrop_card
          refine ⟨Mnew, dPos, dNeg, ⟨hMnew_c, hMnew_el⟩, hdPos_card,
            hMnew_neg.trans (Nat.mul_le_mul_right _ hKeep_card), ?_, ?_⟩
          · intro S hSk hS hSd hval
            simp only [h1, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq, Bool.and_true, Bool.and_eq_true] at hval
            obtain ⟨A, hAMu, hAS⟩ := hPosInv S hSk hS u hval.1
            obtain ⟨B, hBMv, hBS⟩ := hPosInv S hSk hS v hval.2
            have hUmem : A ∪ B ∈ ProdU :=
              Finset.mem_image.mpr ⟨(A, B), Finset.mem_product.mpr ⟨hAMu, hBMv⟩, rfl⟩
            have hUsub : A ∪ B ⊆ S := Finset.union_subset hAS hBS
            have hUle : (A ∪ B).card ≤ l := by
              by_contra hgt
              have hlt : l < (A ∪ B).card := Nat.lt_of_not_ge hgt
              apply hSd
              exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hSk⟩,
                A ∪ B, Finset.mem_filter.mpr ⟨hUmem, hlt⟩, hUsub⟩
            exact hMnew_pos S ⟨A ∪ B, Finset.mem_filter.mpr ⟨hUmem, hUle⟩, hUsub⟩
          · intro f hf hfd hne
            have hKeepf : negEval Keep f := by
              by_contra hnot
              exact hfd (Finset.mem_filter.mpr ⟨Finset.mem_univ f, hne, hnot⟩)
            obtain ⟨T, hTKeep, hrbT⟩ := hKeepf
            obtain ⟨⟨A, B⟩, hAB, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hTKeep).1
            have hAMu : A ∈ Mu := (Finset.mem_product.mp hAB).1
            have hBMv : B ∈ Mv := (Finset.mem_product.mp hAB).2
            have hrbA : IsRainbow f A := fun x hx y hy hxy =>
              hrbT x (Finset.mem_union_left B hx) y (Finset.mem_union_left B hy) hxy
            have hrbB : IsRainbow f B := fun x hx y hy hxy =>
              hrbT x (Finset.mem_union_right A hx) y (Finset.mem_union_right A hy) hxy
            have hu := hNegInv f hf u ⟨A, hAMu, hrbA⟩
            have hv := hNegInv f hf v ⟨B, hBMv, hrbB⟩
            simp only [h1, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq, Bool.and_true, hu, hv]
        · let U := Mu ∪ Mv
          have hUcard : U.card ≤ m ^ 2 := by
            calc U.card
              _ ≤ Mu.card + Mv.card := Finset.card_union_le Mu Mv
              _ ≤ m + m := Nat.add_le_add hMu.1 hMv.1
              _ = 2 * m := by ring
              _ ≤ m * m := Nat.mul_le_mul_right m hm2
              _ = m ^ 2 := by ring
          have hUel : ∀ A ∈ U, A.card ≤ l := by
            intro A hA
            rcases Finset.mem_union.mp hA with h1 | h2
            · exact hMu.2 A h1
            · exact hMv.2 A h2
          obtain ⟨Mnew, hMnew_c, hMnew_el, hMnew_pos, hMnew_neg⟩ :=
            exists_plucked (c := c) hl2 hp hlc U.card U le_rfl hUel
          let dNeg := Finset.univ.filter (fun f : Fin n → Fin c => negEval Mnew f ∧ ¬ negEval U f)
          refine ⟨Mnew, ∅, dNeg, ⟨hMnew_c, hMnew_el⟩, by simp,
            hMnew_neg.trans (Nat.mul_le_mul_right _ hUcard), ?_, ?_⟩
          · intro S hSk hS _ hval
            simp only [h2, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq, Bool.or_false, Bool.or_eq_true] at hval
            rcases hval with hu | hv
            · obtain ⟨A, hAMu, hAS⟩ := hPosInv S hSk hS u hu
              exact hMnew_pos S ⟨A, Finset.mem_union_left Mv hAMu, hAS⟩
            · obtain ⟨B, hBMv, hBS⟩ := hPosInv S hSk hS v hv
              exact hMnew_pos S ⟨B, Finset.mem_union_right Mu hBMv, hBS⟩
          · intro f hf hfd hne
            have hUf : negEval U f := by
              by_contra hnot
              exact hfd (Finset.mem_filter.mpr ⟨Finset.mem_univ f, hne, hnot⟩)
            obtain ⟨A, hAU, hrbA⟩ := hUf
            rcases Finset.mem_union.mp hAU with hAMu | hAMv
            · have hu := hNegInv f hf u ⟨A, hAMu, hrbA⟩
              simp only [h2, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq, Bool.or_false, hu, Bool.true_or]
            · have hv := hNegInv f hf v ⟨A, hAMv, hrbA⟩
              simp only [h2, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq, Bool.or_false, hv, Bool.or_true]
      | _ :: _ :: _ :: _ =>
        simp [hin] at hlen2
    obtain ⟨Mnew, dPos, dNeg, hMnewOk, hdPos_c, hdNeg_c, hStepPos, hStepNeg⟩ := hstep_exists
    refine ⟨approx ++ [Mnew], errPos ∪ dPos, errNeg ∪ dNeg, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hAlen]; omega
    · intro M hM
      rcases List.mem_append.mp hM with h1 | h2
      · exact hAok M h1
      · rw [List.mem_singleton.mp h2]; exact hMnewOk
    · calc (errPos ∪ dPos).card
        _ ≤ errPos.card + dPos.card := Finset.card_union_le _ _
        _ ≤ gs.length * (m ^ 2 * Nat.choose (n - (l + 1)) (k - (l + 1))) +
            m ^ 2 * Nat.choose (n - (l + 1)) (k - (l + 1)) := Nat.add_le_add hPosc hdPos_c
        _ = (gs.length + 1) * (m ^ 2 * Nat.choose (n - (l + 1)) (k - (l + 1))) := by ring
        _ = (gs ++ [g]).length * (m ^ 2 * Nat.choose (n - (l + 1)) (k - (l + 1))) := by simp
    · calc 2 ^ p * (errNeg ∪ dNeg).card
        _ ≤ 2 ^ p * (errNeg.card + dNeg.card) := Nat.mul_le_mul_left _ (Finset.card_union_le _ _)
        _ = 2 ^ p * errNeg.card + 2 ^ p * dNeg.card := Nat.mul_add _ _ _
        _ ≤ gs.length * (m ^ 2 * c ^ n) + m ^ 2 * c ^ n := Nat.add_le_add hNegc hdNeg_c
        _ = (gs.length + 1) * (m ^ 2 * c ^ n) := by ring
        _ = (gs ++ [g]).length * (m ^ 2 * c ^ n) := by simp
    · intro S hSk hS w hw
      have hS1 : S ∉ errPos := fun h => hS (Finset.mem_union_left dPos h)
      have hS2 : S ∉ dPos := fun h => hS (Finset.mem_union_right errPos h)
      rw [wiresFrom_append] at hw
      change (wiresFrom gs (List.ofFn (xClique S)) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom gs (List.ofFn (xClique S))).getD i false)]).getD w false = true at hw
      have hWlen : (wiresFrom gs (List.ofFn (xClique S))).length = approx.length := by
        rw [wiresFrom_len, List.length_ofFn, hAlen]
      rw [getD_append_singleton, hWlen] at hw
      rw [getD_append_singleton]
      by_cases hlt : w < approx.length
      · simp only [hlt, ↓reduceIte] at hw ⊢
        exact hPosInv S hSk hS1 w hw
      · simp only [hlt, ↓reduceIte] at hw ⊢
        by_cases heq : w = approx.length
        · simp only [heq, ↓reduceIte] at hw ⊢
          exact hStepPos S hSk hS1 hS2 hw
        · simp only [heq, ↓reduceIte] at hw
          exact (Bool.false_ne_true hw).elim
    · intro f hf w hw
      have hf1 : f ∉ errNeg := fun h => hf (Finset.mem_union_left dNeg h)
      have hf2 : f ∉ dNeg := fun h => hf (Finset.mem_union_right errNeg h)
      rw [wiresFrom_append]
      change (wiresFrom gs (List.ofFn (xColor f)) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom gs (List.ofFn (xColor f))).getD i false)]).getD w false = true
      have hWlen : (wiresFrom gs (List.ofFn (xColor f))).length = approx.length := by
        rw [wiresFrom_len, List.length_ofFn, hAlen]
      rw [getD_append_singleton, hWlen]
      rw [getD_append_singleton] at hw
      by_cases hlt : w < approx.length
      · simp only [hlt, ↓reduceIte] at hw ⊢
        exact hNegInv f hf1 w hw
      · simp only [hlt, ↓reduceIte] at hw ⊢
        by_cases heq : w = approx.length
        · simp only [heq, ↓reduceIte] at hw ⊢
          exact hStepNeg f hf1 hf2 hw
        · simp only [heq, ↓reduceIte] at hw
          obtain ⟨A, hA, _⟩ := hw
          exact (Finset.notMem_empty A hA).elim

theorem solve : ∀ (n c k l : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), 2 ≤ l → l * (l - 1) ≤ c → c < k → PEqualNP.MetaComplexity.Monotone2 C → (∀ x : Fin (n * (n - 1) / 2) → Bool, (∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) → C.eval (List.ofFn x) = true) → (∀ x : Fin (n * (n - 1) / 2) → Bool, (∃ f : Fin n → Fin c, ∀ i j : Fin n, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true → f i ≠ f j) → C.eval (List.ofFn x) = false) → (n / (16 * k * l ^ 4 * (Nat.log 2 n + 1) ^ 2)) ^ l ≤ C.size := by
  intro n c k l C hl2 hlc hck hmono hPos hNeg
  let L := Nat.log 2 n + 1
  let Q := n / (16 * k * l ^ 4 * L ^ 2)
  change Q ^ l ≤ C.size
  by_cases hQ0 : Q = 0
  · rw [hQ0, zero_pow (by omega)]
    exact Nat.zero_le _
  · have hQ1 : 1 ≤ Q := Nat.pos_of_ne_zero hQ0
    have hQn : Q * (16 * k * l ^ 4 * L ^ 2) ≤ n := by
      have := Nat.div_mul_le_self n (16 * k * l ^ 4 * L ^ 2)
      exact this
    have hc2 : 2 ≤ c := by
      have := two_le_mul_pred hl2
      omega
    have hk3 : 3 ≤ k := by omega
    have hL1 : 1 ≤ L := by omega
    have hl4 : 16 ≤ l ^ 4 := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ l ^ 4 := Nat.pow_le_pow_left hl2 4
    have hkn_lt : k < n := by
      have h1 : 16 * k * l ^ 4 * L ^ 2 ≤ n := by
        calc 16 * k * l ^ 4 * L ^ 2 = 1 * (16 * k * l ^ 4 * L ^ 2) := by ring
          _ ≤ Q * (16 * k * l ^ 4 * L ^ 2) := Nat.mul_le_mul_right _ hQ1
          _ ≤ n := hQn
      have hL2 : 1 ≤ L ^ 2 := (by omega : 1 ≤ 1 * 1).trans (by rw [sq]; exact Nat.mul_le_mul hL1 hL1)
      have h16k : 16 * k * 16 * 1 ≤ 16 * k * l ^ 4 * L ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left (16 * k) hl4) hL2
      omega
    have hkn : k ≤ n := Nat.le_of_lt hkn_lt
    have hl1k : l + 1 ≤ k := by
      have := le_mul_pred_of_two_le hl2
      omega
    let p := 1 + 3 * l * L
    have hp2 : 2 ≤ p := by
      have : 6 ≤ 3 * l * L := by nlinarith
      omega
    let m := l.factorial * (p - 1) ^ l
    by_contra hlt_size
    have hsz : C.size ≤ Q ^ l := by omega
    obtain ⟨approx, errPos, errNeg, hAlen, hAok, hPosc, hNegc, hPosInv, hNegInv⟩ :=
      approx_gates (c := c) hl2 hp2 hlc hck hkn C.gates hmono
    have hpm : p - 1 = 3 * l * L := by omega
    have hm_le : m ≤ (3 * l ^ 2 * L) ^ l := by
      calc m = l.factorial * (3 * l * L) ^ l := by simp [m, hpm]
        _ ≤ l ^ l * (3 * l * L) ^ l := Nat.mul_le_mul_right _ (factorial_le_pow l)
        _ = (l * (3 * l * L)) ^ l := (Nat.mul_pow _ _ _).symm
        _ = (3 * l ^ 2 * L) ^ l := by congr 1; ring
    have hm2_le : m ^ 2 ≤ (9 * l ^ 4 * L ^ 2) ^ l := by
      calc m ^ 2 = m * m := by ring
        _ ≤ (3 * l ^ 2 * L) ^ l * (3 * l ^ 2 * L) ^ l := Nat.mul_le_mul hm_le hm_le
        _ = ((3 * l ^ 2 * L) * (3 * l ^ 2 * L)) ^ l := (Nat.mul_pow _ _ _).symm
        _ = (9 * l ^ 4 * L ^ 2) ^ l := by congr 1; ring
    let Mout := approx.getD C.output ∅
    have hMout_ok : Mout.card ≤ m ∧ ∀ A ∈ Mout, A.card ≤ l := by
      by_cases ho : C.output < approx.length
      · have hmem : Mout ∈ approx := by
          dsimp only [Mout]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ho]
          exact List.getElem_mem ho
        exact hAok _ hmem
      · have hnil : Mout = ∅ := by
          dsimp only [Mout]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt ho)]; rfl
        rw [hnil]; simp
    by_cases hMout_em : Mout = ∅
    · have hchoose_pos : 0 < Nat.choose n k := Nat.choose_pos hkn
      have hn_pos : 0 < n := by omega
      have hbase_le : Q * (9 * k * l ^ 4 * L ^ 2) ≤ n := by
        have h916 : 9 * k * l ^ 4 * L ^ 2 ≤ 16 * k * l ^ 4 * L ^ 2 := by
          calc 9 * k * l ^ 4 * L ^ 2 = 9 * (k * l ^ 4 * L ^ 2) := by ring
            _ ≤ 16 * (k * l ^ 4 * L ^ 2) := Nat.mul_le_mul_right _ (by omega)
            _ = 16 * k * l ^ 4 * L ^ 2 := by ring
        exact (Nat.mul_le_mul_left Q h916).trans hQn
      have hnum_lt : C.size * m ^ 2 * k ^ (l + 1) < n ^ (l + 1) := by
        calc C.size * m ^ 2 * k ^ (l + 1)
          _ ≤ Q ^ l * (9 * l ^ 4 * L ^ 2) ^ l * k ^ (l + 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul hsz hm2_le)
          _ = (Q ^ l * (9 * l ^ 4 * L ^ 2) ^ l * k ^ l) * k := by rw [pow_succ]; ring
          _ = (Q * (9 * l ^ 4 * L ^ 2) * k) ^ l * k := by rw [← Nat.mul_pow, ← Nat.mul_pow]
          _ = (Q * (9 * k * l ^ 4 * L ^ 2)) ^ l * k := by congr 2; ring
          _ ≤ n ^ l * k := Nat.mul_le_mul_right k (Nat.pow_le_pow_left hbase_le l)
          _ < n ^ l * n := Nat.mul_lt_mul_of_pos_left hkn_lt (Nat.pow_pos hn_pos)
          _ = n ^ (l + 1) := (pow_succ n l).symm
      have herr_lt : errPos.card < Nat.choose n k := by
        have hmul : errPos.card * n ^ (l + 1) < Nat.choose n k * n ^ (l + 1) := by
          calc errPos.card * n ^ (l + 1)
            _ ≤ (C.gates.length * (m ^ 2 * Nat.choose (n - (l + 1)) (k - (l + 1)))) * n ^ (l + 1) :=
              Nat.mul_le_mul_right _ hPosc
            _ = (C.size * m ^ 2) * (Nat.choose (n - (l + 1)) (k - (l + 1)) * n ^ (l + 1)) := by
              change (C.size * (m ^ 2 * Nat.choose (n - (l + 1)) (k - (l + 1)))) * n ^ (l + 1) = _; ring
            _ ≤ (C.size * m ^ 2) * (Nat.choose n k * k ^ (l + 1)) :=
              Nat.mul_le_mul_left _ (choose_drop_mul_le n k (l + 1) hkn hl1k)
            _ = Nat.choose n k * (C.size * m ^ 2 * k ^ (l + 1)) := by ring
            _ < Nat.choose n k * n ^ (l + 1) := Nat.mul_lt_mul_of_pos_left hnum_lt hchoose_pos
        exact Nat.lt_of_mul_lt_mul_right hmul
      have hcard_k : ((Finset.univ : Finset (Fin n)).powersetCard k).card = Nat.choose n k := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      have hnot_sub : ¬ ((Finset.univ : Finset (Fin n)).powersetCard k ⊆ errPos) := by
        intro hsub
        have := Finset.card_le_card hsub
        omega
      obtain ⟨S, hSk_mem, hSnot⟩ := Finset.not_subset.mp hnot_sub
      have hSk : S.card = k := (Finset.mem_powersetCard.mp hSk_mem).2
      have hCtrue : C.eval (List.ofFn (xClique S)) = true := by
        apply hPos (xClique S)
        refine ⟨S, hSk, ?_⟩
        intro i hi j hj hij
        exact (xClique_edge S i j hij).mpr ⟨hi, hj⟩
      have hposOut := hPosInv S hSk hSnot C.output hCtrue
      change posEval Mout S at hposOut
      rw [hMout_em] at hposOut
      obtain ⟨A, hA, _⟩ := hposOut
      exact Finset.notMem_empty A hA
    · have hMout_ne : Mout.Nonempty := Finset.nonempty_iff_ne_empty.mpr hMout_em
      obtain ⟨A0, hA0⟩ := hMout_ne
      have hhalf : c ^ n ≤ 2 * (Finset.univ.filter (fun f : Fin n → Fin c => negEval Mout f)).card := by
        have h1 := single_set_rainbow_ge hl2 hlc A0 (hMout_ok.2 A0 hA0)
        have hsub : Finset.univ.filter (fun f : Fin n → Fin c => IsRainbow f A0) ⊆
            Finset.univ.filter (fun f : Fin n → Fin c => negEval Mout f) := by
          intro f hf
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ f, A0, hA0, (Finset.mem_filter.mp hf).2⟩
        exact h1.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub))
      have hQbase : Q * (9 * l ^ 4 * L ^ 2) ≤ n := by
        have h916 : 9 * l ^ 4 * L ^ 2 ≤ 16 * k * l ^ 4 * L ^ 2 := by
          have h9k : 9 ≤ 16 * k := by omega
          calc 9 * l ^ 4 * L ^ 2 = 9 * (l ^ 4 * L ^ 2) := by ring
            _ ≤ (16 * k) * (l ^ 4 * L ^ 2) := Nat.mul_le_mul_right _ h9k
            _ = 16 * k * l ^ 4 * L ^ 2 := by ring
        exact (Nat.mul_le_mul_left Q h916).trans hQn
      have hn_lt_2L : n < 2 ^ L := Nat.lt_pow_succ_log_self (by omega : 1 < 2) n
      have h2p_gt : 2 * (C.size * m ^ 2) < 2 ^ p := by
        have h1 : C.size * m ^ 2 ≤ n ^ l := by
          calc C.size * m ^ 2
            _ ≤ Q ^ l * (9 * l ^ 4 * L ^ 2) ^ l := Nat.mul_le_mul hsz hm2_le
            _ = (Q * (9 * l ^ 4 * L ^ 2)) ^ l := (Nat.mul_pow _ _ _).symm
            _ ≤ n ^ l := Nat.pow_le_pow_left hQbase l
        have h2 : n ^ l < (2 ^ L) ^ l := Nat.pow_lt_pow_left hn_lt_2L (by omega)
        have h3 : (2 ^ L) ^ l ≤ 2 ^ (3 * l * L) := by
          rw [← pow_mul]
          have hle_exp : L * l ≤ 3 * l * L := by
            calc L * l = 1 * (l * L) := by ring
              _ ≤ 3 * (l * L) := Nat.mul_le_mul_right (l * L) (by omega)
              _ = 3 * l * L := by ring
          exact Nat.pow_le_pow_right (by omega) hle_exp
        have hlt1 : C.size * m ^ 2 < 2 ^ (3 * l * L) := lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)
        have hp_eq : 2 ^ p = 2 * 2 ^ (3 * l * L) := by
          dsimp only [p]; rw [pow_add, pow_one]
        rw [hp_eq]
        exact Nat.mul_lt_mul_of_pos_left hlt1 (by omega)
      have hc_pow_pos : 0 < c ^ n := Nat.pow_pos (by omega)
      have herr_lt : 2 * errNeg.card < c ^ n := by
        have hmul : 2 ^ p * (2 * errNeg.card) < 2 ^ p * c ^ n := by
          calc 2 ^ p * (2 * errNeg.card)
            _ = 2 * (2 ^ p * errNeg.card) := by ring
            _ ≤ 2 * (C.gates.length * (m ^ 2 * c ^ n)) := Nat.mul_le_mul_left 2 hNegc
            _ = (2 * (C.size * m ^ 2)) * c ^ n := by
              change 2 * (C.size * (m ^ 2 * c ^ n)) = _; ring
            _ < 2 ^ p * c ^ n := Nat.mul_lt_mul_of_pos_right h2p_gt hc_pow_pos
        exact Nat.lt_of_mul_lt_mul_left hmul
      have hcard_lt : errNeg.card < (Finset.univ.filter (fun f : Fin n → Fin c => negEval Mout f)).card := by
        omega
      have hnot_sub : ¬ (Finset.univ.filter (fun f : Fin n → Fin c => negEval Mout f) ⊆ errNeg) := by
        intro hsub
        have := Finset.card_le_card hsub
        omega
      obtain ⟨f, hfMem, hfNot⟩ := Finset.not_subset.mp hnot_sub
      have hneOut : negEval Mout f := (Finset.mem_filter.mp hfMem).2
      have hCtrue : C.eval (List.ofFn (xColor f)) = true := hNegInv f hfNot C.output hneOut
      have hCfalse : C.eval (List.ofFn (xColor f)) = false := by
        apply hNeg (xColor f)
        refine ⟨f, ?_⟩
        intro i j hij hedge
        exact (xColor_edge f i j hij).mp hedge
      rw [hCtrue] at hCfalse
      cases hCfalse

end G237_aux

theorem G237 : ∀ (n c k l : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), 2 ≤ l → l * (l - 1) ≤ c → c < k → PEqualNP.MetaComplexity.Monotone2 C → (∀ x : Fin (n * (n - 1) / 2) → Bool, (∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) → C.eval (List.ofFn x) = true) → (∀ x : Fin (n * (n - 1) / 2) → Bool, (∃ f : Fin n → Fin c, ∀ i j : Fin n, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true → f i ≠ f j) → C.eval (List.ofFn x) = false) → (n / (16 * k * l ^ 4 * (Nat.log 2 n + 1) ^ 2)) ^ l ≤ C.size :=
  G237_aux.solve

end

section

namespace G238

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def row (n : ℕ) : ℕ := n * (n - 1) / 2

theorem row_mono : Monotone row := by
  intro a b h
  exact Nat.div_le_div_right (Nat.mul_le_mul h (Nat.sub_le_sub_right h 1))

theorem row_succ (n : ℕ) : row (n + 1) = row n + n := by
  cases n with
  | zero => rfl
  | succ n =>
    unfold row
    rw [show n.succ + 1 - 1 = n.succ by omega, Nat.succ_sub_one]
    change ((n + 1 + 1) * (n + 1)) / 2 = ((n + 1) * n) / 2 + (n + 1)
    rw [show (n + 1 + 1) * (n + 1) = (n + 1) * n + 2 * (n + 1) by ring]
    omega

def edge {n : ℕ} (a b : Fin n) (hab : a < b) : Fin (row n) :=
  ⟨row b.val + a.val, by
    have h₁ : b.val + 1 ≤ n := b.isLt
    have h₂ := row_mono h₁
    rw [row_succ] at h₂
    exact lt_of_lt_of_le (Nat.add_lt_add_left hab _) h₂⟩

theorem edge_inj {n : ℕ} {a b c d : Fin n} {hab : a < b} {hcd : c < d}
    (h : edge a b hab = edge c d hcd) : a = c ∧ b = d := by
  have e : row b.val + a.val = row d.val + c.val := congrArg Fin.val h
  have sep : ∀ {i j k : Fin n}, i < j → j < k → row j.val + i.val < row k.val := by
    intro i j k hij hjk
    have h₁ : j.val + 1 ≤ k.val := hjk
    have h₂ := row_mono h₁
    rw [row_succ] at h₂
    exact lt_of_lt_of_le (Nat.add_lt_add_left hij _) h₂
  have hbd : b = d := by
    rcases lt_trichotomy b d with hb | hb | hb
    · have := sep hab hb
      omega
    · exact hb
    · have := sep hcd hb
      omega
  subst d
  exact ⟨Fin.ext (by omega), rfl⟩

def Clique (n k : ℕ) (x : Fin (row n) → Bool) : Prop :=
  ∃ S : Finset (Fin n), S.card = k ∧ ∀ a ∈ S, ∀ b ∈ S, ∀ hab : a < b, x (edge a b hab) = true

theorem clique_iff {n k : ℕ} (x : Fin (row n) → Bool) :
    Clique n k x ↔ (∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S,
      (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) := by
  constructor <;> rintro ⟨S, hS, h⟩ <;> refine ⟨S, hS, ?_⟩ <;> intro a ha b hb hab
  · change (List.ofFn x).getD (edge a b hab).val false = true
    simpa using h a ha b hb hab
  · have h' := h a ha b hb hab
    change (List.ofFn x).getD (edge a b hab).val false = true at h'
    simpa using h'

theorem clique_mono {n k : ℕ} {x y : Fin (row n) → Bool} (h : ∀ i, x i = true → y i = true) :
    Clique n k x → Clique n k y := by
  rintro ⟨S, hS, hed⟩
  exact ⟨S, hS, fun a ha b hb hab => h _ (hed a ha b hb hab)⟩

theorem clique_empty {n k : ℕ} (hk : 2 ≤ k) : ¬ Clique n k (fun _ => false) := by
  rintro ⟨S, hS, hed⟩
  have hcard : 1 < S.card := by omega
  obtain ⟨a, ha, b, hb, hne⟩ := Finset.one_lt_card.mp hcard
  rcases lt_or_gt_of_ne hne with h | h
  · exact Bool.noConfusion (hed a ha b hb h)
  · exact Bool.noConfusion (hed b hb a ha h)

open G241 in
theorem restrictCircuit {n m : ℕ} (C : Circuit) (hC : Monotone2 C)
    (f : Fin n → Sum Bool (Fin m)) :
    ∃ Q : Circuit, Monotone2 Q ∧ Q.size ≤ C.size + 2 ∧
      ∀ y : Fin m → Bool,
        Q.eval (List.ofFn y) = C.eval (List.ofFn (fun i => (f i).elim id y)) := by
  let ren (i : ℕ) : ℕ :=
    if h : i < n then
      (f ⟨i, h⟩).elim (fun b => if b then m else m + 1) Fin.val
    else m + 2 + (i - n)
  let gate (g : Gate) : Gate := ⟨g.op, g.inputs.map ren⟩
  let gt : Gate := ⟨GateOp.and, []⟩
  let gf : Gate := ⟨GateOp.or, []⟩
  refine ⟨⟨gt :: gf :: C.gates.map gate, ren C.output⟩, ?_, ?_, ?_⟩
  · intro g hg
    change g ∈ gt :: gf :: C.gates.map gate at hg
    simp only [List.mem_cons, List.mem_map] at hg
    rcases hg with rfl | rfl | ⟨a, ha, rfl⟩
    · simp [gt]
    · simp [gf]
    · simpa [gate] using hC a ha
  · change (gt :: gf :: C.gates.map gate).length ≤ C.gates.length + 2
    simp
  · intro y
    have replay : ∀ (gs : List Gate) (u w : List Bool),
        n ≤ w.length → u.length + n = w.length + (m + 2) →
        (∀ i, u.getD (ren i) false = w.getD i false) →
        ∀ i, ((gs.map gate).foldl stp u).getD (ren i) false =
          (gs.foldl stp w).getD i false := by
      intro gs
      induction gs with
      | nil => intro u w _ _ h i; exact h i
      | cons g gs ih =>
        intro u w hw hlen h i
        let b := g.op.eval (g.inputs.map fun j => w.getD j false)
        have hmap : (gate g).inputs.map (fun j => u.getD j false) =
            g.inputs.map (fun j => w.getD j false) := by
          change (g.inputs.map ren).map (fun j => u.getD j false) = _
          rw [List.map_map]
          exact congrArg (fun k : ℕ → Bool => g.inputs.map k) (funext h)
        have hstep : stp u (gate g) = u ++ [b] := by
          change u ++ [g.op.eval ((gate g).inputs.map fun j => u.getD j false)] = _
          rw [hmap]
        simp only [List.map_cons, List.foldl_cons, hstep]
        change ((gs.map gate).foldl stp (u ++ [b])).getD (ren i) false =
          (gs.foldl stp (w ++ [b])).getD i false
        apply ih (u ++ [b]) (w ++ [b])
        · simp only [List.length_append, List.length_singleton]; omega
        · simp only [List.length_append, List.length_singleton]; omega
        · intro j
          have hren : j < n → ren j < m + 2 := by
            intro hj
            simp only [ren, dif_pos hj]
            cases f ⟨j, hj⟩ with
            | inl a => cases a <;> simp <;> omega
            | inr a => exact Nat.lt_trans a.isLt (by omega)
          have hshift : n ≤ j → ren j + n = m + 2 + j := by
            intro hj
            simp only [ren, dif_neg (Nat.not_lt_of_ge hj)]
            omega
          by_cases hj : j < w.length
          · have hu : ren j < u.length := by
              by_cases hn : j < n
              · have := hren hn
                omega
              · have := hshift (by omega)
                omega
            rw [getD_snoc_lt _ _ _ hu, getD_snoc_lt _ _ _ hj, h]
          · have hs := hshift (by omega)
            by_cases he : j = w.length
            · have hu : ren j = u.length := by omega
              rw [hu, he, getD_snoc_eq, getD_snoc_eq]
            · have hu : (u ++ [b]).length ≤ ren j := by
                simp only [List.length_append, List.length_singleton]; omega
              have hw' : (w ++ [b]).length ≤ j := by
                simp only [List.length_append, List.length_singleton]; omega
              rw [getD_ge _ _ hu, getD_ge _ _ hw']
    have base : ∀ i,
        (((List.ofFn y) ++ [true]) ++ [false]).getD (ren i) false =
          (List.ofFn (fun j => (f j).elim id y)).getD i false := by
      intro i
      let u := List.ofFn y
      let w := List.ofFn (fun j => (f j).elim id y)
      have hu : u.length = m := List.length_ofFn
      have hw : w.length = n := List.length_ofFn
      change ((u ++ [true]) ++ [false]).getD (ren i) false = w.getD i false
      by_cases hi : i < n
      · have hi' : i < w.length := by omega
        rw [List.getD_eq_getElem _ _ hi']
        change ((u ++ [true]) ++ [false]).getD (ren i) false =
          (List.ofFn (fun j => (f j).elim id y))[i]'hi'
        rw [List.getElem_ofFn]
        simp only [ren, dif_pos hi]
        cases hf : f ⟨i, hi⟩ with
        | inl a =>
          cases a with
          | false =>
            change ((u ++ [true]) ++ [false]).getD (m + 1) false = false
            have hl : (u ++ [true]).length = m + 1 := by simp [hu]
            rw [← hl, getD_snoc_eq]
          | true =>
            change ((u ++ [true]) ++ [false]).getD m false = true
            have hl : m < (u ++ [true]).length := by simp [hu]
            rw [getD_snoc_lt _ _ _ hl, ← hu, getD_snoc_eq]
        | inr a =>
          change ((u ++ [true]) ++ [false]).getD a.val false = y a
          have ha : a.val < u.length := by rw [hu]; exact a.isLt
          have ha' : a.val < (u ++ [true]).length := by
            simp only [List.length_append, List.length_singleton]; omega
          rw [getD_snoc_lt _ _ _ ha', getD_snoc_lt _ _ _ ha, List.getD_eq_getElem _ _ ha]
          change (List.ofFn y)[a.val]'ha = y a
          rw [List.getElem_ofFn]
      · simp only [ren, dif_neg hi]
        rw [getD_ge w i (by omega), getD_ge _ _ (by simp [hu] <;> omega)]
    change (((gt :: gf :: C.gates.map gate).foldl stp (List.ofFn y))).getD
      (ren C.output) false =
      (C.gates.foldl stp (List.ofFn (fun i => (f i).elim id y))).getD C.output false
    change ((C.gates.map gate).foldl stp ((List.ofFn y ++ [true]) ++ [false])).getD
      (ren C.output) false = _
    exact replay C.gates _ _ (by simp) (by simp <;> omega) base C.output

abbrev OrderedFamily {v w L : ℕ} (blk : Fin L → Fin w → Fin v) :=
  ∀ t a b, a < b → blk t a < blk t b

abbrev DisjointFamily {v w L : ℕ} (blk : Fin L → Fin w → Fin v) :=
  ∀ t₁ t₂, t₁ ≠ t₂ → ∀ a₁ b₁ a₂ b₂, a₁ ≠ b₁ →
    blk t₁ a₁ = blk t₂ a₂ → blk t₁ b₁ = blk t₂ b₂ → False

def Corr {v w L : ℕ} (blk : Fin L → Fin w → Fin v) (ord : OrderedFamily blk)
    (t : Fin L) (i : Fin (row v)) (j : Fin (row w)) : Prop :=
  ∃ a b : Fin w, ∃ h : a < b, i = edge (blk t a) (blk t b) (ord t a b h) ∧ j = edge a b h

theorem corr_unique {v w L : ℕ} {blk : Fin L → Fin w → Fin v}
    {ord : OrderedFamily blk} {t : Fin L} {i : Fin (row v)} {j j' : Fin (row w)}
    (h : Corr blk ord t i j) (h' : Corr blk ord t i j') : j = j' := by
  obtain ⟨a, b, hab, he, hj⟩ := h
  obtain ⟨c, d, hcd, he', hj'⟩ := h'
  have mono : StrictMono (blk t) := fun _ _ hlt => ord t _ _ hlt
  have hinj := mono.injective
  obtain ⟨ha, hb⟩ := edge_inj (he.symm.trans he')
  cases hinj ha
  cases hinj hb
  exact hj.trans hj'.symm

theorem corr_disjoint {v w L : ℕ} {blk : Fin L → Fin w → Fin v} {ord : OrderedFamily blk}
    (disj : DisjointFamily blk) {t u : Fin L} (hne : t ≠ u)
    {i : Fin (row v)} {j l : Fin (row w)} (h : Corr blk ord t i j) (h' : Corr blk ord u i l) : False := by
  obtain ⟨a, b, hab, hi, _⟩ := h
  obtain ⟨c, d, hcd, hi', _⟩ := h'
  obtain ⟨ea, eb⟩ := edge_inj (hi.symm.trans hi')
  exact disj t u hne a b c d hab.ne ea eb

def corrDec {v w L : ℕ} (blk : Fin L → Fin w → Fin v) (ord : OrderedFamily blk)
    (t : Fin L) (i : Fin (row v)) (j : Fin (row w)) : Decidable (Corr blk ord t i j) := by
  unfold Corr; infer_instance

def mask {v w L : ℕ} (blk : Fin L → Fin w → Fin v) (ord : OrderedFamily blk)
    (p : ℕ) (i : Fin (row v)) : Bool :=
  letI := corrDec blk ord
  decide (∃ t : Fin L, t.val < p ∧ ∃ j, Corr blk ord t i j)

theorem mask_spec {v w L : ℕ} {blk : Fin L → Fin w → Fin v} {ord : OrderedFamily blk}
    {p : ℕ} {i : Fin (row v)} : mask blk ord p i = true ↔
    ∃ t : Fin L, t.val < p ∧ ∃ j, Corr blk ord t i j := by
  classical
  simp [mask]

def selector {v w L : ℕ} (blk : Fin L → Fin w → Fin v) (ord : OrderedFamily blk)
    (t : Fin L) (h : Fin (row v) → Bool) (i : Fin (row v)) : Sum Bool (Fin (row w)) :=
  letI := corrDec blk ord
  if H : ∃ j, Corr blk ord t i j then
    .inr (Fintype.choose (fun j => Corr blk ord t i j)
      (by obtain ⟨j, hj⟩ := H; exact ⟨j, hj, fun j' hj' => corr_unique hj' hj⟩))
  else .inl (h i)

theorem select_active {v w L : ℕ} {blk : Fin L → Fin w → Fin v} {ord : OrderedFamily blk}
    {t : Fin L} {h : Fin (row v) → Bool} {i : Fin (row v)} {j : Fin (row w)}
    (hi : Corr blk ord t i j) : selector blk ord t h i = .inr j := by
  unfold selector
  rw [dif_pos (show ∃ l, Corr blk ord t i l from ⟨j, hi⟩)]
  exact congrArg Sum.inr (corr_unique (@Fintype.choose_spec _ _ _ (corrDec blk ord t i) _) hi)

theorem select_inactive {v w L : ℕ} {blk : Fin L → Fin w → Fin v} {ord : OrderedFamily blk}
    {t : Fin L} {h : Fin (row v) → Bool} {i : Fin (row v)}
    (hi : ¬ ∃ j, Corr blk ord t i j) : selector blk ord t h i = .inl (h i) := by
  classical
  simp [selector, hi]


theorem getD_edge {n : ℕ} (x : Fin (row n) → Bool) (a b : Fin n) (hab : a < b) :
    (List.ofFn x).getD ((b : ℕ) * ((b : ℕ) - 1) / 2 + (a : ℕ)) false = x (edge a b hab) := by
  change (List.ofFn x).getD (edge a b hab).val false = _
  simp

theorem solve (v w L k s size_cap T : ℕ) (B : Fin L → Fin w → Fin v) (C : Circuit)
    (hs1 : 1 ≤ s) (hsk : s < k) (hTL : 2 ^ T ≤ L)
    (ord : OrderedFamily B) (disj : DisjointFamily B)
    (hloc : ∀ t : Fin L, ∀ a b : Fin w, a ≠ b → ∀ S : Finset (Fin v), S.card = s → (∀ z ∈ S, ∀ c : Fin w, B t c ≠ z) → (∀ z ∈ S, ∃ t₁ : Fin L, (t₁ : ℕ) < (t : ℕ) ∧ (∃ c₁ c₂ : Fin w, B t₁ c₁ = B t a ∧ B t₁ c₂ = z)) → (∀ z ∈ S, ∃ t₂ : Fin L, (t₂ : ℕ) < (t : ℕ) ∧ (∃ c₁ c₂ : Fin w, B t₂ c₁ = B t b ∧ B t₂ c₂ = z)) → (∀ z₁ ∈ S, ∀ z₂ ∈ S, z₁ ≠ z₂ → ∃ t₃ : Fin L, (t₃ : ℕ) < (t : ℕ) ∧ (∃ c₁ c₂ : Fin w, B t₃ c₁ = z₁ ∧ B t₃ c₂ = z₂)) → False)
    (hC : FanInTwo C) (hs : C.size ≤ size_cap)
    (hn : (C.gates.filter (fun g => g.op.eval [true] = false)).length ≤ T)
    (hCP : ∀ x, C.eval (List.ofFn x) = true ↔ Clique v k x) :
    ∃ M : Circuit, Monotone2 M ∧ M.size ≤ size_cap + T + 3 ∧
      (∀ y : Fin (row w) → Bool, (∃ K : Finset (Fin w), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) → (List.ofFn y).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) → M.eval (List.ofFn y) = true) ∧
      (∀ y : Fin (row w) → Bool, (¬ ∃ K : Finset (Fin w), K.card = k - s + 1 ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) → (List.ofFn y).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) → M.eval (List.ofFn y) = false) := by
  classical
  have hk : 2 ≤ k := by omega
  let E : Fin (L + 1) → Fin (row v) → Bool := fun p => mask B ord p.val
  have hE : ∀ (t : Fin L) (i : Fin (row v)),
      E ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩ i = true → E ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩ i = true := by
    intro t i hi
    obtain ⟨u, hu, hj⟩ := mask_spec.mp hi
    exact mask_spec.mpr ⟨u, Nat.lt_trans hu (Nat.lt_succ_self t.val), hj⟩
  obtain ⟨t, h, M, ht, hh, hM, hMs, htrue, hfalse⟩ :=
    G241 (row v) L size_cap T E (Clique v k) C hTL hE
      (fun _ _ hz => clique_mono hz) (clique_empty hk) hC hs hn hCP
  obtain ⟨Q, hQ, hQs, hQeval⟩ := restrictCircuit M hM (selector B ord t h)
  refine ⟨Q, hQ, by omega, ?_⟩
  have key : ∀ y : Fin (row w) → Bool,
      Q.eval (List.ofFn y) = M.eval (List.ofFn (fun i => (selector B ord t h i).elim id y)) ∧
      ((∃ K : Finset (Fin w), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) → (List.ofFn y).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) →
        M.eval (List.ofFn (fun i => (selector B ord t h i).elim id y)) = true) ∧
      ((¬ ∃ K : Finset (Fin w), K.card = k - s + 1 ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) → (List.ofFn y).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) →
        M.eval (List.ofFn (fun i => (selector B ord t h i).elim id y)) = false) := by
    intro y
    refine ⟨hQeval y, ?_⟩
    let x : Fin (row v) → Bool := fun i => (selector B ord t h i).elim id y
    change ((∃ K : Finset (Fin w), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) → (List.ofFn y).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) → M.eval (List.ofFn x) = true) ∧
      ((¬ ∃ K : Finset (Fin w), K.card = k - s + 1 ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) → (List.ofFn y).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) → M.eval (List.ofFn x) = false)
    have active {i j} (hi : Corr B ord t i j) : x i = y j := by
      simp only [x, select_active hi, Sum.elim_inr]
    have inactive {i} (hi : ¬ ∃ j, Corr B ord t i j) : x i = h i := by
      simp only [x, select_inactive hi, Sum.elim_inl, id_eq]
    have hlo : ∀ i, h i = true → x i = true := by
      intro i hi
      have hoff : ¬ ∃ j, Corr B ord t i j := by
        rintro ⟨j, hj⟩
        obtain ⟨u, hu, l, hl⟩ := mask_spec.mp (ht i hi)
        exact corr_disjoint disj (fun he => (ne_of_lt hu) (congrArg Fin.val he)) hl hj
      exact (inactive hoff).trans hi
    have hhi : ∀ i, x i = true → E ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩ i = true := by
      intro i hi
      by_cases he : ∃ j, Corr B ord t i j
      · exact mask_spec.mpr ⟨t, Nat.lt_succ_self _, he⟩
      · exact hE t i (ht i ((inactive he).symm.trans hi))
    have localEdge (a b : Fin w) (hab : a < b) :
        x (edge (B t a) (B t b) (ord t a b hab)) = y (edge a b hab) :=
      active ⟨a, b, hab, rfl, rfl⟩
    have hsupp : ∀ i j : Fin v, (i : ℕ) < (j : ℕ) → (List.ofFn h).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true → ∃ u : Fin L, (u : ℕ) < (t : ℕ) ∧ (∃ c₁ c₂ : Fin w, B u c₁ = i ∧ B u c₂ = j) := by
      intro i j hij he
      rw [getD_edge h i j hij] at he
      obtain ⟨u, hu, jj, p, q, hpq, hidx, _⟩ := mask_spec.mp (ht _ he)
      obtain ⟨hp, hq⟩ := edge_inj hidx
      exact ⟨u, hu, p, q, hp.symm, hq.symm⟩
    have hfree : ¬ ∃ K : Finset (Fin v), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) → (List.ofFn h).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true :=
      fun hc => hh ((clique_iff h).mpr hc)
    have hyx : ∀ a b : Fin w, (a : ℕ) < (b : ℕ) → (List.ofFn y).getD ((b : ℕ) * ((b : ℕ) - 1) / 2 + (a : ℕ)) false = true → (List.ofFn x).getD ((B t b : ℕ) * ((B t b : ℕ) - 1) / 2 + (B t a : ℕ)) false = true := by
      intro a b hab he
      rw [getD_edge y a b hab] at he
      rw [getD_edge x (B t a) (B t b) (ord t a b hab), localEdge a b hab]
      exact he
    have hx : ∀ i j : Fin v, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true → (List.ofFn h).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true ∨ ∃ a b : Fin w, (a : ℕ) < (b : ℕ) ∧ B t a = i ∧ B t b = j ∧ (List.ofFn y).getD ((b : ℕ) * ((b : ℕ) - 1) / 2 + (a : ℕ)) false = true := by
      intro i j hij he
      rw [getD_edge x i j hij] at he
      by_cases hm : ∃ jj, Corr B ord t (edge i j hij) jj
      · obtain ⟨jj, p, q, hpq, hidx, hjj⟩ := hm
        have hact := active (i := edge i j hij) (j := jj) ⟨p, q, hpq, hidx, hjj⟩
        obtain ⟨hp, hq⟩ := edge_inj hidx
        refine Or.inr ⟨p, q, hpq, hp.symm, hq.symm, ?_⟩
        rw [getD_edge y p q hpq, ← hjj, ← hact]
        exact he
      · left
        rw [getD_edge h i j hij, ← inactive hm]
        exact he
    obtain ⟨up, down⟩ := G239 v w L k s B t h x y hs1 hsk ord disj
      (hloc t) hsupp hfree hyx hx
    constructor
    · intro hy
      exact htrue x hlo ((clique_iff x).mpr (up hy))
    · intro hy
      exact hfalse x hlo hhi (fun hc => hy (down ((clique_iff x).mp hc)))
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · rw [(key y).1]; exact (key y).2.1 hy
  · rw [(key y).1]; exact (key y).2.2 hy

end G238

theorem G238 : (∀ (v w L k s size_cap T : ℕ) (B : Fin L → Fin w → Fin v) (C : PEqualNP.CircuitLowerBounds.Circuit), 1 ≤ s → s < k → 2 ^ T ≤ L → (∀ t : Fin L, ∀ a b : Fin w, (a : ℕ) < (b : ℕ) → (B t a : ℕ) < (B t b : ℕ)) → (∀ t₁ t₂ : Fin L, t₁ ≠ t₂ → ∀ a₁ b₁ a₂ b₂ : Fin w, a₁ ≠ b₁ → B t₁ a₁ = B t₂ a₂ → B t₁ b₁ = B t₂ b₂ → False) → (∀ t : Fin L, ∀ a b : Fin w, a ≠ b → ∀ S : Finset (Fin v), S.card = s → (∀ z ∈ S, ∀ c : Fin w, B t c ≠ z) → (∀ z ∈ S, ∃ t₁ : Fin L, (t₁ : ℕ) < (t : ℕ) ∧ (∃ c₁ c₂ : Fin w, B t₁ c₁ = B t a ∧ B t₁ c₂ = z)) → (∀ z ∈ S, ∃ t₂ : Fin L, (t₂ : ℕ) < (t : ℕ) ∧ (∃ c₁ c₂ : Fin w, B t₂ c₁ = B t b ∧ B t₂ c₂ = z)) → (∀ z₁ ∈ S, ∀ z₂ ∈ S, z₁ ≠ z₂ → ∃ t₃ : Fin L, (t₃ : ℕ) < (t : ℕ) ∧ (∃ c₁ c₂ : Fin w, B t₃ c₁ = z₁ ∧ B t₃ c₂ = z₂)) → False) → PEqualNP.MetaComplexity.FanInTwo C → C.size ≤ size_cap → (C.gates.filter (fun g => g.op.eval [true] = false)).length ≤ T → (∀ x : Fin (v * (v - 1) / 2) → Bool, (C.eval (List.ofFn x) = true ↔ (∃ K : Finset (Fin v), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true))) → ∃ M : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 M ∧ M.size ≤ size_cap + T + 3 ∧ (∀ y : Fin (w * (w - 1) / 2) → Bool, (∃ K : Finset (Fin w), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) → (List.ofFn y).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) → M.eval (List.ofFn y) = true) ∧ (∀ y : Fin (w * (w - 1) / 2) → Bool, (¬ ∃ K : Finset (Fin w), K.card = k - s + 1 ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) → (List.ofFn y).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) → M.eval (List.ofFn y) = false)) := by
  intro v w L k s size_cap T B C hs1 hsk hTL hord hdisj hloc hC hs hn hCP
  exact G238.solve v w L k s size_cap T B C hs1 hsk hTL hord hdisj hloc hC hs hn
    (fun x => (hCP x).trans (G238.clique_iff x).symm)

end

section

namespace G246_aux

lemma coloring_excludes_clique {n c : ℕ} {x : Fin (n * (n - 1) / 2) → Bool}
    (f : Fin n → Fin c)
    (hf : ∀ i j : Fin n, (i : ℕ) < (j : ℕ) →
      (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true →
      f i ≠ f j) :
    ¬ ∃ K : Finset (Fin n), K.card = c + 1 ∧ ∀ i ∈ K, ∀ j ∈ K,
      (i : ℕ) < (j : ℕ) →
      (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true := by
  intro h
  obtain ⟨K, hK, hEdges⟩ := h
  have hcard : (Finset.univ : Finset (Fin c)).card < K.card := by
    simp [hK]
  obtain ⟨i, hi, j, hj, hij, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
      (f := f) (fun v _ => Finset.mem_univ (f v))
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hf i j hlt (hEdges i hi j hj hlt) heq
  · exact hf j i hgt (hEdges j hj i hi hgt) heq.symm

end G246_aux

theorem G246 :
    ∀ (q d L m r t s M k l T : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), Nat.Prime q → 2 ≤ d → 2 ≤ m → 2 ≤ r → 3 ≤ t → 2 ≤ s → 1 ≤ M → 2 * m * L ≤ q ^ d * (q ^ d - 1) / (q * (q - 1)) → 16 * m < q ^ d * (q ^ d - 1) / (q * (q - 1)) → 4 * (q ^ d) ^ 2 * ((q ^ d - 1) / (q - 1)) * q.choose r < m ^ r → 4 * (q ^ d) ^ 2 * (q ^ d * (q ^ d - 1) / (q * (q - 1))) * q.choose t < m ^ (2 * t) → M * ((t - 1) * (t - 2) / 2) ≤ s * (s - 1) / 2 - s * (r - 1) → 4 * (q ^ d) ^ 2 * (q ^ d).choose s < m ^ M → 2 ^ T ≤ L → s < k → 2 ≤ l → l * (l - 1) ≤ k - s → PEqualNP.MetaComplexity.FanInTwo C → (C.gates.filter (fun g => g.op.eval [true] = false)).length ≤ T → (∀ x : Fin (q ^ d * (q ^ d - 1) / 2) → Bool, (C.eval (List.ofFn x) = true ↔ (∃ K : Finset (Fin (q ^ d)), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true))) → (q / (16 * k * l ^ 4 * (Nat.log 2 q + 1) ^ 2)) ^ l ≤ C.size + T + 3 := by
  intro q d L m r t s M k l T C hq hd hm hr ht hs hM hL hlarge hrCount htCount hgap hsCount hTL hsk hl hlc hC hNot hEval
  obtain ⟨B, hOrd, hDisj, hLoc⟩ :=
    G234 q d L m r t s M hq hd hm hr ht hs hM hL hlarge hrCount htCount hgap hsCount
  have hsPos : 1 ≤ s := by omega
  obtain ⟨D, hMono, hSize, hYes, hNo⟩ :=
    G238 (q ^ d) q L k s C.size T B C hsPos hsk hTL hOrd hDisj hLoc hC le_rfl hNot hEval
  have hck : k - s < k := by omega
  refine (G237 q (k - s) k l D hl hlc hck hMono hYes ?_).trans hSize
  intro x hx
  obtain ⟨f, hf⟩ := hx
  exact hNo x (G246_aux.coloring_excludes_clique f hf)

end

section
def sqStep (m b e r : ℕ) : ℕ := if e % 2 = 1 then r * r % m * b % m else r * r % m

def pm (m b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | n + 1, e => sqStep m b e (pm m b n (e / 2))

theorem pm_spec (m b : ℕ) : ∀ n e : ℕ, e < 2 ^ n → pm m b n e = b ^ e % m := by
  intro n
  induction n with
  | zero =>
    intro e he
    have : e = 0 := by simpa using he
    subst this; simp [pm]
  | succ n ih =>
    intro e he
    have h2 : e / 2 < 2 ^ n := by rw [pow_succ] at he; omega
    simp only [pm, sqStep, ih _ h2]
    have hsplit : e = e / 2 + e / 2 + e % 2 := by omega
    split_ifs with hodd
    · conv_rhs => rw [hsplit, hodd, pow_add, pow_add, pow_one]
      rw [Nat.mul_mod (b ^ (e / 2) * b ^ (e / 2)) b, Nat.mul_mod (b ^ (e / 2)) (b ^ (e / 2))]
      simp [Nat.mod_mod, Nat.mul_mod]
    · have h0 : e % 2 = 0 := by omega
      conv_rhs => rw [hsplit, h0, Nat.add_zero, pow_add]
      rw [Nat.mul_mod (b ^ (e / 2)) (b ^ (e / 2))]

theorem lucas (p : ℕ) (a : ZMod p) (ha : a ^ (p - 1) = 1)
    (hd : ∀ q : ℕ, q.Prime → q ∣ p - 1 → a ^ ((p - 1) / q) ≠ 1) : p.Prime := by
  have h : p ≠ 0 ∧ p ≠ 1 := by
    constructor <;> rintro rfl <;> exact hd 2 Nat.prime_two (dvd_zero _) (pow_zero _)
  have hp1 : 1 < p := Nat.one_lt_iff_ne_zero_and_ne_one.2 h
  have : NeZero p := ⟨h.1⟩
  rw [Nat.prime_iff_card_units]
  apply (Nat.card_units_zmod_lt_sub_one hp1).antisymm
  let a' : (ZMod p)ˣ := Units.mkOfMulEqOne a _ (by rwa [← pow_succ', tsub_add_eq_add_tsub hp1])
  calc p - 1 = orderOf a := (orderOf_eq_of_pow_and_pow_div_prime ha hd).symm
    _ = orderOf a' := orderOf_injective (Units.coeHom _) Units.val_injective a'
    _ ≤ Fintype.card (ZMod p)ˣ := orderOf_le_card_univ

theorem dvd_list_le {f : ℕ} (hf : f.Prime) (B : ℕ) :
    ∀ l : List ℕ, (∀ r ∈ l, 1 ≤ r ∧ r ≤ B) → f ∣ l.prod → f ≤ B := by
  intro l
  induction l with
  | nil => intro _ h; exact absurd (Nat.dvd_one.mp h) hf.ne_one
  | cons r l ih =>
    intro hB h
    rw [List.prod_cons] at h
    rcases (Nat.Prime.dvd_mul hf).mp h with h1 | h1
    · have hr := hB r (List.mem_cons_self ..)
      exact (Nat.le_of_dvd hr.1 h1).trans hr.2
    · exact ih (fun x hx => hB x (List.mem_cons_of_mem _ hx)) h1

theorem powCast (p g n e : ℕ) (he : e < 2 ^ n) :
    ((g : ℕ) : ZMod p) ^ e = ((pm p g n e : ℕ) : ZMod p) := by
  rw [pm_spec p g n e he, ZMod.natCast_mod, Nat.cast_pow]

theorem lucasCheck (p g n B : ℕ) (l : List ℕ) (hn : p - 1 < 2 ^ n)
    (hl : p - 1 = l.prod) (hB : ∀ r ∈ l, 1 ≤ r ∧ r ≤ B)
    (h1 : pm p g n (p - 1) % p = 1 % p)
    (h2 : ∀ f < B + 1, 2 ≤ f → (p - 1) % f = 0 → pm p g n ((p - 1) / f) % p ≠ 1 % p) :
    p.Prime := by
  apply lucas p ((g : ℕ) : ZMod p)
  · rw [powCast p g n _ hn]
    have := (ZMod.natCast_eq_natCast_iff' (pm p g n (p - 1)) 1 p).mpr h1
    rwa [Nat.cast_one] at this
  · intro f hf hdvd heq
    rw [powCast p g n _ (lt_of_le_of_lt (Nat.div_le_self _ _) hn)] at heq
    have heq' := (ZMod.natCast_eq_natCast_iff' (pm p g n ((p - 1) / f)) 1 p).mp
      (by rw [Nat.cast_one]; exact heq)
    have hfB := dvd_list_le hf B l hB (hl ▸ hdvd)
    exact h2 f (by omega) hf.two_le (Nat.mod_eq_zero_of_dvd hdvd) heq'

theorem choose_lt {A n r B : ℕ} (h : A * n ^ r < B * r.factorial) : A * n.choose r < B := by
  have hd : r.factorial * n.choose r ≤ n ^ r := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow n r
  have : A * n.choose r * r.factorial < B * r.factorial :=
    lt_of_le_of_lt (by rw [Nat.mul_assoc, Nat.mul_comm (n.choose r)]; exact Nat.mul_le_mul_left A hd) h
  exact Nat.lt_of_mul_lt_mul_right this

theorem qPrime : Nat.Prime (2 ^ 61 - 1) :=
  lucasCheck (2 ^ 61 - 1) 37 61 1321 [2, 3, 3, 5, 5, 7, 11, 13, 31, 41, 61, 151, 331, 1321]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end

end PEqualNP.Outside.L_clb_414

theorem PEqualNP.Outside.L_clb_414 : ∀ (C : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.MetaComplexity.FanInTwo C →
  (C.gates.filter (fun g => g.op.eval [true] = false)).length ≤ 281 →
  (∀ x : Fin ((2 ^ 61 - 1) ^ 4 * ((2 ^ 61 - 1) ^ 4 - 1) / 2) → Bool,
    (C.eval (List.ofFn x) = true ↔
      (∃ K : Finset (Fin ((2 ^ 61 - 1) ^ 4)), K.card = 1746 ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) →
        (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true))) →
  2 ^ 520 ≤ C.size + 284 := by
  intro C hC hNot hEval
  have h := PEqualNP.Outside.L_clb_414.G246 (2 ^ 61 - 1) 4 (2 ^ 281) ((2 ^ 61 - 1) ^ 4 * ((2 ^ 61 - 1) ^ 4 - 1) / ((2 ^ 61 - 1) * ((2 ^ 61 - 1) - 1)) / (2 * 2 ^ 281)) 26 8 172 495 1746 40 281 C PEqualNP.Outside.L_clb_414.qPrime
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (PEqualNP.Outside.L_clb_414.choose_lt (by decide +kernel)) (PEqualNP.Outside.L_clb_414.choose_lt (by decide +kernel)) (by decide +kernel) (PEqualNP.Outside.L_clb_414.choose_lt (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hC hNot hEval
  have hlog : Nat.log 2 (2 ^ 61 - 1) = 60 := Nat.log_eq_of_pow_le_of_lt_pow (by decide +kernel) (by decide +kernel)
  rw [hlog] at h
  have hb : 2 ^ 520 ≤ ((2 ^ 61 - 1) / (16 * 1746 * 40 ^ 4 * (60 + 1) ^ 2)) ^ 40 := by decide +kernel
  exact hb.trans (h.trans (Nat.le_of_eq (by omega)))
