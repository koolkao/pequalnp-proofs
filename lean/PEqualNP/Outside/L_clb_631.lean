import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_631

open Finset

private theorem contained {n : ℕ} {x y : Finset (Fin n)}
    (h : (x \ y).card ≠ 1) (h' : (x \ y).card ≤ 1) : x ⊆ y :=
  sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))

private theorem levelBound {n k : ℕ} {A : Finset (Finset (Fin n))}
    (h : ∀ x ∈ A, x.card = k) : A.card ≤ n.choose k := by
  calc
    A.card ≤ (univ.powersetCard k : Finset (Finset (Fin n))).card :=
      card_le_card fun x hx => mem_powersetCard.mpr ⟨subset_univ _, h x hx⟩
    _ = _ := by simp [card_powersetCard]

private theorem shadowBound {n k : ℕ} {ι : Type} (E : Finset ι)
    (a b : ι → Finset (Fin n))
    (ha : ∀ i ∈ E, (a i).card = k + 1)
    (hb : ∀ i ∈ E, (b i).card = k + 2)
    (hab : ∀ i ∈ E, a i ⊆ b i)
    (hcross : ∀ i ∈ E, ∀ j ∈ E, (a i \ b j).card ≠ 1)
    (hinj : Set.InjOn a ↑E) :
    E.card * (n - k) ≤ 2 * n.choose (k + 1) := by
  classical
  let S : Finset (Finset (Fin n)) := univ.powersetCard k
  have hlocal (s : Finset (Fin n)) (hs : s ∈ S) :
      (E.filter (fun i => s ⊆ a i)).card ≤ 2 := by
    obtain ⟨_, hsk⟩ := mem_powersetCard.mp hs
    by_cases hn : (E.filter (fun i => s ⊆ a i)).Nonempty
    · obtain ⟨j, hj⟩ := hn
      obtain ⟨hjE, hsj⟩ := mem_filter.mp hj
      have hsb := hsj.trans (hab j hjE)
      have hc : (b j \ s).card = 2 := by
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
        _ = 2 := by simp [card_powersetCard, hc]
    · simp [not_nonempty_iff_eq_empty.mp hn]
  have row (i : ι) (hi : i ∈ E) : (S.filter (fun s => s ⊆ a i)).card = k + 1 := by
    have heq : S.filter (fun s => s ⊆ a i) = (a i).powersetCard k := by
      ext s
      simp [S, and_comm, mem_powersetCard]
    rw [heq, card_powersetCard, ha i hi, Nat.choose_succ_self_right]
  have hd : E.card * (k + 1) ≤ 2 * n.choose k := by
    calc
      _ = ∑ i ∈ E, (S.filter (fun s => s ⊆ a i)).card := by
        rw [sum_congr rfl row]
        simp
      _ = ∑ s ∈ S, (E.filter (fun i => s ⊆ a i)).card := by
        simp only [card_filter]
        apply sum_comm
      _ ≤ ∑ _s ∈ S, 2 := sum_le_sum hlocal
      _ = _ := by simp [S, card_powersetCard, Nat.mul_comm]
  apply Nat.le_of_mul_le_mul_right (c := k + 1) _ (by omega)
  calc
    _ = E.card * (k + 1) * (n - k) := by ring
    _ ≤ 2 * n.choose k * (n - k) := Nat.mul_le_mul_right _ hd
    _ = _ := by rw [Nat.mul_assoc, ← Nat.choose_succ_right_eq, Nat.mul_assoc]

private theorem commonLower {n l : ℕ} {x z y w : Finset (Fin n)}
    (hx : x.card = l) (hz : z.card = l) (hy : y.card = l + 1) (hw : w.card = l + 1)
    (hxy : x ⊆ y) (hzy : z ⊆ y) (hxw : x ⊆ w) (hne : w ≠ y)
    (hc : (z \ w).card ≠ 1) : x = z := by
  have hzw : z ⊆ w := by
    apply contained hc
    have h := card_le_card (sdiff_subset_sdiff hzy hxw)
    rw [card_sdiff_of_subset hxy, hx, hy] at h
    omega
  have hlt : (y ∩ w).card < y.card := by
    apply card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left, ?_⟩)
    intro he
    have hyw : y ⊆ w := he ▸ inter_subset_right (s₁ := y) (s₂ := w)
    exact hne (eq_of_subset_of_card_le hyw (by omega)).symm
  have h1 := eq_of_subset_of_card_le (subset_inter hxy hxw) (by omega)
  have h2 := eq_of_subset_of_card_le (subset_inter hzy hzw) (by omega)
  exact h1.trans h2.symm

private theorem countEdges (n l : ℕ) (A B : Finset (Finset (Fin n)))
    (hA : ∀ x ∈ A, x.card = l) (hB : ∀ y ∈ B, y.card = l + 1)
    (hH : ∀ x ∈ A, ∀ y ∈ B, (x \ y).card ≠ 1) :
    ((A ×ˢ B).filter (fun p : Finset (Fin n) × Finset (Fin n) => p.1 ⊆ p.2)).card *
      ((n - l + 1) * (l + 2)) ≤
      2 * n.choose l * (l + 2) + 2 * n.choose (l + 1) * (n - l + 1) := by
  classical
  let E := (A ×ˢ B).filter (fun p => p.1 ⊆ p.2)
  change E.card * _ ≤ _
  have hE {p} (hp : p ∈ E) : p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 ⊆ p.2 := by
    simpa only [E, mem_filter, mem_product, and_assoc] using hp
  have htriv : E.card ≤ n.choose l * n.choose (l + 1) := by
    calc
      _ ≤ (A ×ˢ B).card := card_le_card (filter_subset _ _)
      _ ≤ _ := by rw [card_product]; exact Nat.mul_le_mul (levelBound hA) (levelBound hB)
  by_cases h0 : l = 0
  · subst l
    simp only [Nat.choose_zero_right, Nat.zero_add, Nat.choose_one_right, one_mul] at htriv
    simp only [Nat.choose_zero_right, Nat.zero_add, Nat.choose_one_right, Nat.sub_zero]
    nlinarith [Nat.mul_le_mul_right ((n + 1) * 2) htriv]
  by_cases hbig : n ≤ l
  · rw [Nat.choose_eq_zero_of_lt (by omega : n < l + 1), Nat.mul_zero] at htriv
    simp [show E.card = 0 by omega]
  by_cases htop : n = l + 1
  · subst n
    simp only [Nat.choose_succ_self_right, Nat.choose_self, Nat.mul_one] at htriv
    simp only [Nat.choose_succ_self_right, Nat.choose_self, Nat.add_sub_cancel_left]
    nlinarith [Nat.mul_le_mul_right (2 * (l + 2)) htriv]
  let P (p : Finset (Fin n) × Finset (Fin n)) := ∀ w ∈ B, p.1 ⊆ w → w = p.2
  let D := E.filter P
  let U := E.filter (fun p => ¬ P p)
  have hD {p} (hp : p ∈ D) := hE (mem_filter.mp hp).1
  have hU {p} (hp : p ∈ U) := hE (mem_filter.mp hp).1
  have injD : Set.InjOn (fun p : Finset (Fin n) × Finset (Fin n) => p.1) ↑D := by
    intro p hp q hq he
    change p.1 = q.1 at he
    apply Prod.ext he
    exact ((mem_filter.mp hp).2 q.2 (hD hq).2.1 (he ▸ (hD hq).2.2)).symm
  have injU : Set.InjOn (fun p : Finset (Fin n) × Finset (Fin n) => p.2ᶜ) ↑U := by
    intro p hp q hq he
    have heq : p.2 = q.2 := compl_inj_iff.mp he
    have hn : ¬ ∀ w ∈ B, p.1 ⊆ w → w = p.2 := (mem_filter.mp hp).2
    push Not at hn
    obtain ⟨w, hw, hpw, hne⟩ := hn
    apply Prod.ext _ heq
    exact commonLower (hA _ (hU hp).1) (hA _ (hU hq).1) (hB _ (hU hp).2.1) (hB _ hw)
      (hU hp).2.2 (heq ▸ (hU hq).2.2) hpw hne (hH _ (hU hq).1 _ hw)
  have down : D.card * (n - l + 1) ≤ 2 * n.choose l := by
    have h := shadowBound (k := l - 1) D Prod.fst Prod.snd
      (fun p hp => by rw [hA _ (hD hp).1]; omega)
      (fun p hp => by rw [hB _ (hD hp).2.1]; omega)
      (fun p hp => (hD hp).2.2)
      (fun p hp q hq => hH _ (hD hp).1 _ (hD hq).2.1) injD
    rwa [show l - 1 + 1 = l by omega, show n - (l - 1) = n - l + 1 by omega] at h
  have up : U.card * (l + 2) ≤ 2 * n.choose (l + 1) := by
    have h := shadowBound (k := n - (l + 2)) U (fun p => p.2ᶜ) (fun p => p.1ᶜ)
      (fun p hp => by rw [card_compl, Fintype.card_fin, hB _ (hU hp).2.1]; omega)
      (fun p hp => by rw [card_compl, Fintype.card_fin, hA _ (hU hp).1]; omega)
      (fun p hp => compl_subset_compl.mpr (hU hp).2.2)
      (fun p hp q hq => by rw [compl_sdiff_compl]; exact hH _ (hU hq).1 _ (hU hp).2.1) injU
    rwa [show n - (n - (l + 2)) = l + 2 by omega,
      show n - (l + 2) + 1 = n - (l + 1) by omega, Nat.choose_symm (by omega)] at h
  have he : D.card + U.card = E.card := card_filter_add_card_filter_not P
  calc
    _ = D.card * (n - l + 1) * (l + 2) + U.card * (l + 2) * (n - l + 1) := by
      rw [← he]
      ring
    _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_right _ down) (Nat.mul_le_mul_right _ up)

private def edges {n : ℕ} (A B : Finset (Finset (Fin n))) :=
  (A ×ˢ B).filter (fun p => p.1 ⊆ p.2)

private theorem finish (n l L : ℕ) (A B : Fin L → Finset (Finset (Fin n)))
    (i : Fin L → Fin n) (hn : n = 2 * l + 1)
    (cover : ∀ x y : Finset (Fin n), x.card = l → y.card = l + 1 →
      ∃ k : Fin L, x ∈ A k ∧ y ∈ B k)
    (rule : ∀ k : Fin L, ∀ x ∈ A k, ∀ y ∈ B k, x.card = l → y.card = l + 1 →
      (x \ y).card = 1 → i k ∈ x ∧ i k ∉ y) :
    (n + 1) * (n + 3) ≤ 32 * L := by
  classical
  have sym : n.choose (l + 1) = n.choose l := by
    simpa only [show n - l = l + 1 by omega] using Nat.choose_symm (n := n) (k := l) (by omega)
  have bound (X Y : Finset (Finset (Fin n))) (hx : ∀ x ∈ X, x.card = l)
      (hy : ∀ y ∈ Y, y.card = l + 1) (hc : ∀ x ∈ X, ∀ y ∈ Y, (x \ y).card ≠ 1) :
      (edges X Y).card * (l + 2) ≤ 4 * n.choose l := by
    have h := countEdges n l X Y hx hy hc
    rw [sym, show n - l + 1 = l + 2 by omega] at h
    apply Nat.le_of_mul_le_mul_right (c := l + 2) _ (by omega)
    simpa only [edges, Nat.mul_assoc, ← Nat.add_mul, ← Nat.add_mul] using h
  let X (k : Fin L) := (A k).filter (fun x => x.card = l)
  let Y (k : Fin L) := (B k).filter (fun y => y.card = l + 1)
  let R (k : Fin L) := edges ((X k).filter (fun x => i k ∉ x)) (Y k)
  let S (k : Fin L) := edges ((X k).filter (fun x => i k ∈ x)) ((Y k).filter (fun y => i k ∈ y))
  have localBound (k : Fin L) : ((R k) ∪ (S k)).card * (l + 2) ≤ 8 * n.choose l := by
    have hr : (R k).card * (l + 2) ≤ 4 * n.choose l := by
      apply bound
      · intro x hx
        exact (mem_filter.mp (mem_filter.mp hx).1).2
      · intro y hy
        exact (mem_filter.mp hy).2
      · intro x hx y hy h
        obtain ⟨hx', hnmem⟩ := mem_filter.mp hx
        obtain ⟨ha, hl⟩ := mem_filter.mp hx'
        obtain ⟨hb, hl'⟩ := mem_filter.mp hy
        exact hnmem (rule k x ha y hb hl hl' h).1
    have hs : (S k).card * (l + 2) ≤ 4 * n.choose l := by
      apply bound
      · intro x hx
        exact (mem_filter.mp (mem_filter.mp hx).1).2
      · intro y hy
        exact (mem_filter.mp (mem_filter.mp hy).1).2
      · intro x hx y hy h
        obtain ⟨ha, hl⟩ := mem_filter.mp (mem_filter.mp hx).1
        obtain ⟨hy', hmem⟩ := mem_filter.mp hy
        obtain ⟨hb, hl'⟩ := mem_filter.mp hy'
        exact (rule k x ha y hb hl hl' h).2 hmem
    have h := Nat.mul_le_mul_right (l + 2) (card_union_le (R k) (S k))
    rw [Nat.add_mul] at h
    omega
  let V : Finset (Finset (Fin n)) := univ.powersetCard l
  let W : Finset (Finset (Fin n)) := univ.powersetCard (l + 1)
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
  have row (y : Finset (Fin n)) (hy : y ∈ W) : (V.filter (fun x => x ⊆ y)).card = l + 1 := by
    have he : V.filter (fun x => x ⊆ y) = y.powersetCard l := by
      ext x
      simp [V, mem_powersetCard, and_comm]
    rw [he, card_powersetCard, (mem_powersetCard.mp hy).2, Nat.choose_succ_self_right]
  have total : (edges V W).card = n.choose l * (l + 1) := by
    calc
      _ = ∑ y ∈ W, (V.filter (fun x => x ⊆ y)).card := by
        simp only [edges, card_filter, sum_product_right]
      _ = _ := by rw [sum_congr rfl row]; simp [W, card_powersetCard, sym]
  have h : n.choose l * (l + 1) * (l + 2) ≤ L * (8 * n.choose l) := by
    calc
      _ = (edges V W).card * (l + 2) := by rw [total]
      _ ≤ (∑ k, (R k ∪ S k).card) * (l + 2) :=
        Nat.mul_le_mul_right _ ((card_le_card sub).trans card_biUnion_le)
      _ = ∑ k, (R k ∪ S k).card * (l + 2) := sum_mul _ _ _
      _ ≤ ∑ _k : Fin L, 8 * n.choose l := sum_le_sum fun k _ => localBound k
      _ = _ := by simp
  have hc : (l + 1) * (l + 2) ≤ 8 * L := by
    apply Nat.le_of_mul_le_mul_left (c := n.choose l) _ (Nat.choose_pos (by omega))
    calc
      _ = n.choose l * (l + 1) * (l + 2) := by ring
      _ ≤ _ := h
      _ = _ := by ring
  subst n
  nlinarith

end PEqualNP.Outside.L_clb_631

theorem PEqualNP.Outside.L_clb_631 : ∀ (n l L : ℕ) (A B : Fin L → Finset (Finset (Fin n))) (i : Fin L → Fin n), n = 2 * l + 1 →
  (∀ x y : Finset (Fin n), x.card = l → y.card = l + 1 → ∃ k : Fin L, x ∈ A k ∧ y ∈ B k) →
  (∀ k : Fin L, ∀ x ∈ A k, ∀ y ∈ B k, x.card = l → y.card = l + 1 → (x \ y).card = 1 →
    i k ∈ x ∧ i k ∉ y) →
  (n + 1) * (n + 3) ≤ 32 * L := by
  exact PEqualNP.Outside.L_clb_631.finish
