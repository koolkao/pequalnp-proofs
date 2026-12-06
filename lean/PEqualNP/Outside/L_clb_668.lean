import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_668

open Finset

private theorem contained {n : ℕ} {x y : Finset (Fin n)}
    (h : (x \ y).card ≠ 1) (h' : (x \ y).card ≤ 1) : x ⊆ y :=
  sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))

private theorem shadowBound {n k : ℕ} {ι : Type} (E : Finset ι)
    (a b : ι → Finset (Fin n))
    (ha : ∀ i ∈ E, (a i).card = k + 1)
    (hb : ∀ i ∈ E, (b i).card = k + 3)
    (hab : ∀ i ∈ E, a i ⊆ b i)
    (hcross : ∀ i ∈ E, ∀ j ∈ E, (a i \ b j).card ≠ 1)
    (hinj : Set.InjOn a ↑E) :
    E.card * (n - k) ≤ 3 * n.choose (k + 1) := by
  classical
  let S : Finset (Finset (Fin n)) := univ.powersetCard k
  have hlocal (s : Finset (Fin n)) (hs : s ∈ S) :
      (E.filter (fun i => s ⊆ a i)).card ≤ 3 := by
    obtain ⟨_, hsk⟩ := mem_powersetCard.mp hs
    by_cases hn : (E.filter (fun i => s ⊆ a i)).Nonempty
    · obtain ⟨j, hj⟩ := hn
      obtain ⟨hjE, hsj⟩ := mem_filter.mp hj
      have hsb := hsj.trans (hab j hjE)
      have hc : (b j \ s).card = 3 := by
        rw [card_sdiff_of_subset hsb, hb j hjE, hsk]
        omega
      calc
        _ ≤ ((b j \ s).powersetCard 1).card := by
          apply card_le_card_of_injOn (fun i => a i \ s)
          · intro i hi
            obtain ⟨hiE, hsi⟩ := mem_filter.mp hi
            have hone : (a i \ s).card = 1 := by
              rw [card_sdiff_of_subset hsi, ha i hiE, hsk]
              omega
            have hiB := contained (hcross i hiE j hjE)
              ((card_le_card (sdiff_subset_sdiff_right (a i) hsb)).trans hone.le)
            exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff_left s hiB, hone⟩
          · intro i hi i' hi' he
            obtain ⟨hiE, hsi⟩ := mem_filter.mp hi
            obtain ⟨hiE', hsi'⟩ := mem_filter.mp hi'
            apply hinj hiE hiE'
            simpa only [sdiff_union_of_subset hsi, sdiff_union_of_subset hsi'] using
              congrArg (fun t : Finset (Fin n) => t ∪ s) he
        _ = 3 := by simp [card_powersetCard, hc]
    · simp [not_nonempty_iff_eq_empty.mp hn]
  have row (i : ι) (hi : i ∈ E) : (S.filter (fun s => s ⊆ a i)).card = k + 1 := by
    have heq : S.filter (fun s => s ⊆ a i) = (a i).powersetCard k := by
      ext s
      simp [S, and_comm, mem_powersetCard]
    rw [heq, card_powersetCard, ha i hi, Nat.choose_succ_self_right]
  have hd : E.card * (k + 1) ≤ 3 * n.choose k := by
    calc
      _ = ∑ i ∈ E, (S.filter (fun s => s ⊆ a i)).card := by
        rw [sum_congr rfl row]
        simp
      _ = ∑ s ∈ S, (E.filter (fun i => s ⊆ a i)).card := by
        simp only [card_filter]
        apply sum_comm
      _ ≤ ∑ _s ∈ S, 3 := sum_le_sum hlocal
      _ = _ := by simp [S, card_powersetCard, Nat.mul_comm]
  apply Nat.le_of_mul_le_mul_right (c := k + 1) _ (by omega)
  calc
    _ = E.card * (k + 1) * (n - k) := by ring
    _ ≤ 3 * n.choose k * (n - k) := Nat.mul_le_mul_right _ hd
    _ = _ := by rw [Nat.mul_assoc, ← Nat.choose_succ_right_eq, Nat.mul_assoc]

private theorem goodMiddle {n l : ℕ} {A B : Finset (Finset (Fin n))}
    (hA : ∀ x ∈ A, x.card = l) (hB : ∀ y ∈ B, y.card = l + 2)
    (hH : ∀ x ∈ A, ∀ y ∈ B, (x \ y).card ≠ 1)
    {x y w v : Finset (Fin n)} (hx : x ∈ A) (hy : y ∈ B) (hxy : x ⊆ y)
    (hw : w ∈ B) (hxw : x ⊆ w) (hwy : w ≠ y)
    (hv : v ∈ A) (hvy : v ⊆ y) (hvx : v ≠ x) :
    ∃ z : Finset (Fin n), z.card = l + 1 ∧ x ⊆ z ∧ z ⊆ y ∧
      (∀ a ∈ A, a ⊆ z → a = x) ∧ (∀ b ∈ B, z ⊆ b → b = y) := by
  classical
  have hn : ¬ y ⊆ w := fun h => hwy (eq_of_subset_of_card_le h (by rw [hB _ hw, hB _ hy])).symm
  obtain ⟨c, hcy, hcw⟩ := not_subset.mp hn
  have hcx : c ∉ x := fun hc => hcw (hxw hc)
  let z := insert c x
  have hxz : x ⊆ z := subset_insert _ _
  have hzy : z ⊆ y := insert_subset hcy hxy
  have hzc : z.card = l + 1 := by simp [z, hcx, hA _ hx]
  have low (a) (ha : a ∈ A) (haz : a ⊆ z) : a = x := by
    have ht := card_le_card (sdiff_subset_sdiff haz hxw)
    rw [card_sdiff_of_subset hxz, hzc, hA _ hx] at ht
    have haw := contained (hH _ ha _ hw) (by omega)
    apply eq_of_subset_of_card_le _ (by rw [hA _ hx, hA _ ha])
    intro d hd
    rcases mem_insert.mp (haz hd) with he | hd'
    · exact (hcw (he ▸ haw hd)).elim
    · exact hd'
  refine ⟨z, hzc, hxz, hzy, low, ?_⟩
  intro b hb hzb
  by_contra hne
  have ht := card_le_card (sdiff_subset_sdiff hvy hzb)
  rw [card_sdiff_of_subset hzy, hB _ hy, hzc] at ht
  have hvb := contained (hH _ hv _ hb) (by omega)
  apply hvx (low v hv ?_)
  have hlt : (y ∩ b).card < y.card := by
    apply card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left, ?_⟩)
    intro he
    have hyb : y ⊆ b := he ▸ inter_subset_right (s₁ := y) (s₂ := b)
    exact hne (eq_of_subset_of_card_le hyb (by rw [hB _ hy, hB _ hb])).symm
  have hzyb : z = y ∩ b := eq_of_subset_of_card_le (subset_inter hzy hzb) (by
    rw [hB _ hy] at hlt
    omega)
  rw [hzyb]
  exact subset_inter hvy hvb

private theorem middleBound {n l : ℕ} {ι : Type} (E : Finset ι)
    (a z b : ι → Finset (Fin n))
    (ha : ∀ i ∈ E, (a i).card = l) (hz : ∀ i ∈ E, (z i).card = l + 1)
    (hb : ∀ i ∈ E, (b i).card = l + 2)
    (haz : ∀ i ∈ E, a i ⊆ z i) (hzb : ∀ i ∈ E, z i ⊆ b i)
    (hcross : ∀ i ∈ E, ∀ j ∈ E, (a i \ b j).card ≠ 1)
    (hinj : Set.InjOn z ↑E) : E.card * l ≤ 2 * n.choose l := by
  classical
  let S : Finset (Finset (Fin n)) := univ.powersetCard l
  let R (i : ι) (s : Finset (Fin n)) := s ⊆ z i ∧ s ≠ a i
  have row (i) (hi : i ∈ E) : (S.filter (R i)).card = l := by
    have heq : S.filter (R i) = ((z i).powersetCard l).erase (a i) := by
      ext s
      simp [S, R, mem_powersetCard, and_comm, and_left_comm]
    rw [heq, card_erase_of_mem (mem_powersetCard.mpr ⟨haz i hi, ha i hi⟩),
      card_powersetCard, hz i hi, Nat.choose_succ_self_right]
    omega
  have col (s) (hs : s ∈ S) : (E.filter (fun i => R i s)).card ≤ 2 := by
    have hsl := (mem_powersetCard.mp hs).2
    by_cases hn : (E.filter (fun i => R i s)).Nonempty
    · obtain ⟨j, hj⟩ := hn
      obtain ⟨hjE, hsj, _⟩ := mem_filter.mp hj
      have hsb := hsj.trans (hzb j hjE)
      have hc : (b j \ s).card = 2 := by
        rw [card_sdiff_of_subset hsb, hb j hjE, hsl]
        omega
      calc
        _ ≤ ((b j \ s).powersetCard 1).card := by
          apply card_le_card_of_injOn (fun i => z i \ s)
          · intro i hi
            obtain ⟨hiE, hsi, hne⟩ := mem_filter.mp hi
            have hone : (z i \ s).card = 1 := by
              rw [card_sdiff_of_subset hsi, hz i hiE, hsl]
              omega
            have hab := contained (hcross i hiE j hjE)
              ((card_le_card (sdiff_subset_sdiff (haz i hiE) hsb)).trans hone.le)
            have he : s ∪ a i = z i := by
              apply eq_of_subset_of_card_le (union_subset hsi (haz i hiE))
              have hlt : s.card < (s ∪ a i).card := by
                apply card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_left, ?_⟩)
                intro he
                have has : a i ⊆ s := he ▸ subset_union_right (s₁ := s) (s₂ := a i)
                exact hne (eq_of_subset_of_card_le has (by rw [hsl, ha i hiE])).symm
              rw [hz i hiE]
              omega
            have hzi : z i ⊆ b j := he ▸ union_subset hsb hab
            exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff_left s hzi, hone⟩
          · intro i hi i' hi' he
            obtain ⟨hiE, hsi, _⟩ := mem_filter.mp hi
            obtain ⟨hiE', hsi', _⟩ := mem_filter.mp hi'
            apply hinj hiE hiE'
            simpa only [sdiff_union_of_subset hsi, sdiff_union_of_subset hsi'] using
              congrArg (fun t : Finset (Fin n) => t ∪ s) he
        _ = 2 := by simp [card_powersetCard, hc]
    · simp [not_nonempty_iff_eq_empty.mp hn]
  calc
    _ = ∑ i ∈ E, (S.filter (R i)).card := by rw [sum_congr rfl row]; simp
    _ = ∑ s ∈ S, (E.filter (fun i => R i s)).card := by simp only [card_filter]; apply sum_comm
    _ ≤ ∑ _s ∈ S, 2 := sum_le_sum col
    _ = _ := by simp [S, card_powersetCard, Nat.mul_comm]

private def edges {n : ℕ} (A B : Finset (Finset (Fin n))) :=
  (A ×ˢ B).filter (fun p => p.1 ⊆ p.2)

private theorem countEdges (n l : ℕ) (A B : Finset (Finset (Fin n)))
    (hn : n = 2 * l + 2) (hl : 1 ≤ l)
    (hA : ∀ x ∈ A, x.card = l) (hB : ∀ y ∈ B, y.card = l + 2)
    (hH : ∀ x ∈ A, ∀ y ∈ B, (x \ y).card ≠ 1) :
    (edges A B).card * l ≤ 8 * n.choose l := by
  classical
  let E := (A ×ˢ B).filter (fun p => p.1 ⊆ p.2)
  change E.card * _ ≤ _
  have hE {p} (hp : p ∈ E) : p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 ⊆ p.2 := by
    simpa only [E, mem_filter, mem_product, and_assoc] using hp
  let P (p : Finset (Fin n) × Finset (Fin n)) := ∀ w ∈ B, p.1 ⊆ w → w = p.2
  let Q (p : Finset (Fin n) × Finset (Fin n)) := ∀ v ∈ A, v ⊆ p.2 → v = p.1
  let D := E.filter P
  let F := E.filter (fun p => ¬ P p)
  let U := F.filter Q
  let G := F.filter (fun p => ¬ Q p)
  have hD {p} (hp : p ∈ D) := hE (mem_filter.mp hp).1
  have hU {p} (hp : p ∈ U) := hE (mem_filter.mp (mem_filter.mp hp).1).1
  have hG {p} (hp : p ∈ G) := hE (mem_filter.mp (mem_filter.mp hp).1).1
  have injD : Set.InjOn (fun p : Finset (Fin n) × Finset (Fin n) => p.1) ↑D := by
    intro p hp q hq he
    change p.1 = q.1 at he
    apply Prod.ext he
    exact ((mem_filter.mp hp).2 q.2 (hD hq).2.1 (he ▸ (hD hq).2.2)).symm
  have injU : Set.InjOn (fun p : Finset (Fin n) × Finset (Fin n) => p.2ᶜ) ↑U := by
    intro p hp q hq he
    have heq : p.2 = q.2 := compl_inj_iff.mp he
    apply Prod.ext _ heq
    exact ((mem_filter.mp hp).2 q.1 (hU hq).1 (heq ▸ (hU hq).2.2)).symm
  have down : D.card * (n - l + 1) ≤ 3 * n.choose l := by
    have h := shadowBound (k := l - 1) D Prod.fst Prod.snd
      (fun p hp => by rw [hA _ (hD hp).1]; omega)
      (fun p hp => by rw [hB _ (hD hp).2.1]; omega)
      (fun p hp => (hD hp).2.2)
      (fun p hp q hq => hH _ (hD hp).1 _ (hD hq).2.1) injD
    rwa [show l - 1 + 1 = l by omega, show n - (l - 1) = n - l + 1 by omega] at h
  have up : U.card * (l + 3) ≤ 3 * n.choose (l + 2) := by
    have h := shadowBound (k := n - (l + 3)) U (fun p => p.2ᶜ) (fun p => p.1ᶜ)
      (fun p hp => by rw [card_compl, Fintype.card_fin, hB _ (hU hp).2.1]; omega)
      (fun p hp => by rw [card_compl, Fintype.card_fin, hA _ (hU hp).1]; omega)
      (fun p hp => compl_subset_compl.mpr (hU hp).2.2)
      (fun p hp q hq => by rw [compl_sdiff_compl]; exact hH _ (hU hq).1 _ (hU hp).2.1) injU
    rwa [show n - (n - (l + 3)) = l + 3 by omega,
      show n - (l + 3) + 1 = n - (l + 2) by omega, Nat.choose_symm (by omega)] at h
  have mid (p) (hp : p ∈ G) : ∃ z : Finset (Fin n), z.card = l + 1 ∧ p.1 ⊆ z ∧ z ⊆ p.2 ∧
      (∀ a ∈ A, a ⊆ z → a = p.1) ∧ (∀ b ∈ B, z ⊆ b → b = p.2) := by
    have hnp : ¬ ∀ w ∈ B, p.1 ⊆ w → w = p.2 := (mem_filter.mp (mem_filter.mp hp).1).2
    have hnq : ¬ ∀ v ∈ A, v ⊆ p.2 → v = p.1 := (mem_filter.mp hp).2
    push Not at hnp hnq
    obtain ⟨w, hw, hxw, hwy⟩ := hnp
    obtain ⟨v, hv, hvy, hvx⟩ := hnq
    exact goodMiddle hA hB hH (hG hp).1 (hG hp).2.1 (hG hp).2.2 hw hxw hwy hv hvy hvx
  let z (p) : Finset (Fin n) := if hp : p ∈ G then (mid p hp).choose else ∅
  have hz (p) (hp : p ∈ G) : (z p).card = l + 1 ∧ p.1 ⊆ z p ∧ z p ⊆ p.2 ∧
      (∀ a ∈ A, a ⊆ z p → a = p.1) ∧ (∀ b ∈ B, z p ⊆ b → b = p.2) := by
    simpa only [z, dite_eq_left hp] using (mid p hp).choose_spec
  have injG : Set.InjOn z ↑G := by
    intro p hp q hq he
    exact Prod.ext ((hz q hq).2.2.2.1 _ (hG hp).1 (he ▸ (hz p hp).2.1))
      ((hz q hq).2.2.2.2 _ (hG hp).2.1 (he ▸ (hz p hp).2.2.1))
  have left := middleBound G Prod.fst z Prod.snd
    (fun p hp => hA _ (hG hp).1) (fun p hp => (hz p hp).1) (fun p hp => hB _ (hG hp).2.1)
    (fun p hp => (hz p hp).2.1) (fun p hp => (hz p hp).2.2.1)
    (fun p hp q hq => hH _ (hG hp).1 _ (hG hq).2.1) injG

  have sym : n.choose (l + 2) = n.choose l := by
    simpa only [show n - l = l + 2 by omega] using Nat.choose_symm (n := n) (k := l) (by omega)
  have hd := (Nat.mul_le_mul_left D.card (show l ≤ n - l + 1 by omega)).trans down
  have hu := (Nat.mul_le_mul_left U.card (show l ≤ l + 3 by omega)).trans up
  rw [sym] at hu
  have hDF : D.card + F.card = E.card := card_filter_add_card_filter_not P
  have hUG : U.card + G.card = F.card := card_filter_add_card_filter_not Q
  rw [← hDF, ← hUG, Nat.add_mul, Nat.add_mul]
  omega

private theorem finish (n l L : ℕ) (A B : Fin L → Finset (Finset (Fin n)))
    (i : Fin L → Fin n) (hn : n = 2 * l + 2)
    (cover : ∀ x y : Finset (Fin n), x.card = l → y.card = l + 2 →
      ∃ k : Fin L, x ∈ A k ∧ y ∈ B k)
    (rule : ∀ k : Fin L, ∀ x ∈ A k, ∀ y ∈ B k, x.card = l → y.card = l + 2 →
      (x \ y).card = 1 → i k ∈ x ∧ i k ∉ y) :
    (n - 2) ^ 3 ≤ 512 * L := by
  classical
  by_cases hl : l = 0
  · simp [hn, hl]
  have sym : n.choose (l + 2) = n.choose l := by
    simpa only [show n - l = l + 2 by omega] using Nat.choose_symm (n := n) (k := l) (by omega)
  let X (k : Fin L) := (A k).filter (fun x => x.card = l)
  let Y (k : Fin L) := (B k).filter (fun y => y.card = l + 2)
  let R (k : Fin L) := edges ((X k).filter (fun x => i k ∉ x)) (Y k)
  let S (k : Fin L) := edges ((X k).filter (fun x => i k ∈ x)) ((Y k).filter (fun y => i k ∈ y))
  have localBound (k : Fin L) : ((R k) ∪ (S k)).card * l ≤ 16 * n.choose l := by
    have hr : (R k).card * l ≤ 8 * n.choose l := by
      apply countEdges n l _ _ hn (by omega)
      · intro x hx
        exact (mem_filter.mp (mem_filter.mp hx).1).2
      · intro y hy
        exact (mem_filter.mp hy).2
      · intro x hx y hy h
        obtain ⟨hx', hnmem⟩ := mem_filter.mp hx
        obtain ⟨ha, hl⟩ := mem_filter.mp hx'
        obtain ⟨hb, hl'⟩ := mem_filter.mp hy
        exact hnmem (rule k x ha y hb hl hl' h).1
    have hs : (S k).card * l ≤ 8 * n.choose l := by
      apply countEdges n l _ _ hn (by omega)
      · intro x hx
        exact (mem_filter.mp (mem_filter.mp hx).1).2
      · intro y hy
        exact (mem_filter.mp (mem_filter.mp hy).1).2
      · intro x hx y hy h
        obtain ⟨ha, hl⟩ := mem_filter.mp (mem_filter.mp hx).1
        obtain ⟨hy', hmem⟩ := mem_filter.mp hy
        obtain ⟨hb, hl'⟩ := mem_filter.mp hy'
        exact (rule k x ha y hb hl hl' h).2 hmem
    have h := Nat.mul_le_mul_right l (card_union_le (R k) (S k))
    rw [Nat.add_mul] at h
    omega
  let V : Finset (Finset (Fin n)) := univ.powersetCard l
  let W : Finset (Finset (Fin n)) := univ.powersetCard (l + 2)
  have sub : edges V W ⊆ univ.biUnion (fun k => R k ∪ S k) := by
    rintro ⟨x, y⟩ hp
    obtain ⟨hp', hsub⟩ := mem_filter.mp hp
    obtain ⟨hx, hy⟩ := mem_product.mp hp'
    have hl := (mem_powersetCard.mp hx).2
    have hl' := (mem_powersetCard.mp hy).2
    obtain ⟨k, ha, hb⟩ := cover x y hl hl'
    refine mem_biUnion.mpr ⟨k, mem_univ _, mem_union.mpr ?_⟩
    by_cases hi : i k ∈ x
    · right
      exact mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨ha, hl⟩, hi⟩,
         mem_filter.mpr ⟨mem_filter.mpr ⟨hb, hl'⟩, hsub hi⟩⟩, hsub⟩
    · left
      exact mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨ha, hl⟩, hi⟩, mem_filter.mpr ⟨hb, hl'⟩⟩, hsub⟩
  have row (y : Finset (Fin n)) (hy : y ∈ W) : (V.filter (fun x => x ⊆ y)).card = (l + 2).choose l := by
    have he : V.filter (fun x => x ⊆ y) = y.powersetCard l := by
      ext x
      simp [V, mem_powersetCard, and_comm]
    rw [he, card_powersetCard, (mem_powersetCard.mp hy).2]
  have total : (edges V W).card = n.choose l * ((l + 2).choose l) := by
    calc
      _ = ∑ y ∈ W, (V.filter (fun x => x ⊆ y)).card := by
        simp only [edges, card_filter, sum_product_right]
      _ = _ := by rw [sum_congr rfl row]; simp [W, card_powersetCard, sym]
  have h : n.choose l * ((l + 2).choose l) * l ≤ L * (16 * n.choose l) := by
    calc
      _ = (edges V W).card * l := by rw [total]
      _ ≤ (∑ k, (R k ∪ S k).card) * l :=
        Nat.mul_le_mul_right _ ((card_le_card sub).trans card_biUnion_le)
      _ = ∑ k, (R k ∪ S k).card * l := sum_mul _ _ _
      _ ≤ ∑ _k : Fin L, 16 * n.choose l := sum_le_sum fun k _ => localBound k
      _ = _ := by simp
  have hc : (l + 2).choose l * l ≤ 16 * L := by
    apply Nat.le_of_mul_le_mul_left (c := n.choose l) _ (Nat.choose_pos (by omega))
    calc
      _ = n.choose l * ((l + 2).choose l) * l := by ring
      _ ≤ _ := h
      _ = _ := by ring
  have he := Nat.choose_succ_right_eq (l + 2) l
  rw [Nat.choose_succ_self_right (l + 1), show l + 2 - l = 2 by omega] at he
  have hprod := congrArg (fun t : ℕ => t * l) he
  change (l + 2) * (l + 1) * l = (l + 2).choose l * 2 * l at hprod
  rw [show n - 2 = 2 * l by omega]
  nlinarith only [hc, hprod, Nat.zero_le (l*l), Nat.zero_le l]

end PEqualNP.Outside.L_clb_668

theorem PEqualNP.Outside.L_clb_668 : ∀ (n l L : ℕ) (A B : Fin L → Finset (Finset (Fin n))) (i : Fin L → Fin n), n = 2 * l + 2 →
  (∀ x y : Finset (Fin n), x.card = l → y.card = l + 2 → ∃ k : Fin L, x ∈ A k ∧ y ∈ B k) →
  (∀ k : Fin L, ∀ x ∈ A k, ∀ y ∈ B k, x.card = l → y.card = l + 2 → (x \ y).card = 1 →
    i k ∈ x ∧ i k ∉ y) →
  (n - 2) ^ 3 ≤ 512 * L := by
  exact PEqualNP.Outside.L_clb_668.finish
