import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_666

open Finset

private theorem contained {n : ℕ} {x y : Finset (Fin n)}
    (h : (x \ y).card ≠ 1) (h' : (x \ y).card ≤ 1) : x ⊆ y :=
  sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))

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

private theorem packing : ∀ (n l : ℕ) (A B : Finset (Finset (Fin n))),
  (∀ x ∈ A, x.card = l) → (∀ y ∈ B, y.card = l + 2) →
  (∀ x ∈ A, ∀ y ∈ B, (x \ y).card ≠ 1) →
  {p : Finset (Fin n) × Finset (Fin n) | p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 ⊆ p.2 ∧
    (∃ y ∈ B, p.1 ⊆ y ∧ y ≠ p.2) ∧
    ∀ y ∈ B, p.1 ⊆ y → y ≠ p.2 → Disjoint (y \ p.1) (p.2 \ p.1)}.ncard * l ≤ Nat.choose n l := by
  classical
  intro n l A B hA hB hH
  let P := Finset (Fin n) × Finset (Fin n)
  let S : Set P := {p | p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 ⊆ p.2 ∧
    (∃ y ∈ B, p.1 ⊆ y ∧ y ≠ p.2) ∧
    ∀ y ∈ B, p.1 ⊆ y → y ≠ p.2 → Disjoint (y \ p.1) (p.2 \ p.1)}
  let E := S.toFinset
  let D := E.sigma (fun p => p.2 \ p.1)
  let z (i : Sigma (fun _ : P => Fin n)) := insert i.2 i.1.1
  have info {p : P} (hp : p ∈ E) : p ∈ S := Set.mem_toFinset.mp hp
  have low {p : P} (hp : p ∈ E) {c : Fin n} (hc : c ∈ p.2 \ p.1)
      {a : Finset (Fin n)} (ha : a ∈ A) (has : a ⊆ insert c p.1) : a = p.1 := by
    obtain ⟨hx, _, _, ⟨w, hw, hxw, hne⟩, hdis⟩ := info hp
    obtain ⟨_, hcx⟩ := mem_sdiff.mp hc
    have hcw : c ∉ w := fun h => disjoint_left.mp (hdis w hw hxw hne) (mem_sdiff.mpr ⟨h, hcx⟩) hc
    have ht := card_le_card (sdiff_subset_sdiff has hxw)
    rw [card_sdiff_of_subset (subset_insert c p.1), card_insert_of_notMem hcx] at ht
    have haw := contained (hH a ha w hw) (by omega)
    apply eq_of_subset_of_card_le _ (by rw [hA _ hx, hA _ ha])
    intro d hd
    rcases mem_insert.mp (has hd) with he | hm
    · exact (hcw (he ▸ haw hd)).elim
    · exact hm
  have inj : Set.InjOn z ↑D := by
    rintro ⟨p,c⟩ hi ⟨q,d⟩ hj he
    obtain ⟨hp,hc⟩ := mem_sigma.mp hi
    obtain ⟨hq,hd⟩ := mem_sigma.mp hj
    change insert c p.1 = insert d q.1 at he
    have he₁ : p.1 = q.1 := low hq hd (info hp).1 (he ▸ subset_insert c p.1)
    have hcd : c = d := by
      have hm : c ∈ insert d q.1 := he ▸ mem_insert_self c p.1
      exact (mem_insert.mp hm).resolve_right (he₁ ▸ (mem_sdiff.mp hc).2)
    have he₂ : q.2 = p.2 := by
      by_contra hne
      have hdis := (info hp).2.2.2.2 q.2 (info hq).2.1 (he₁ ▸ (info hq).2.2.1) hne
      exact disjoint_left.mp hdis (show c ∈ q.2 \ p.1 by simpa only [hcd, he₁] using hd) hc
    exact Sigma.ext (Prod.ext he₁ he₂.symm) (heq_of_eq hcd)
  have bound := middleBound D (fun i => i.1.1) z (fun i => i.1.2)
    (fun i hi => hA _ (info (mem_sigma.mp hi).1).1)
    (fun i hi => by
      dsimp only [z]
      rw [card_insert_of_notMem (mem_sdiff.mp (mem_sigma.mp hi).2).2,
        hA _ (info (mem_sigma.mp hi).1).1])
    (fun i hi => hB _ (info (mem_sigma.mp hi).1).2.1)
    (fun i _ => subset_insert _ _)
    (fun i hi => insert_subset (mem_sdiff.mp (mem_sigma.mp hi).2).1 (info (mem_sigma.mp hi).1).2.2.1)
    (fun i hi j hj => hH _ (info (mem_sigma.mp hi).1).1 _ (info (mem_sigma.mp hj).1).2.1) inj
  have row (p) (hp : p ∈ E) : (p.2 \ p.1).card = 2 := by
    obtain ⟨hx, hy, hxy, _⟩ := info hp
    rw [card_sdiff_of_subset hxy, hB _ hy, hA _ hx]
    omega
  have hc : D.card = E.card * 2 := by
    dsimp only [D]
    rw [card_sigma, sum_congr rfl row]
    simp
  change S.ncard * l ≤ _
  have hn : S.ncard = E.card := by simpa only [E, Set.coe_toFinset] using Set.ncard_coe_finset E
  rw [hn]
  rw [hc, Nat.mul_right_comm] at bound
  omega

end PEqualNP.Outside.L_clb_666

theorem PEqualNP.Outside.L_clb_666 : ∀ (n l : ℕ) (A B : Finset (Finset (Fin n))),
  (∀ x ∈ A, x.card = l) → (∀ y ∈ B, y.card = l + 2) →
  (∀ x ∈ A, ∀ y ∈ B, (x \ y).card ≠ 1) →
  {p : Finset (Fin n) × Finset (Fin n) | p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 ⊆ p.2 ∧
    (∃ y ∈ B, p.1 ⊆ y ∧ y ≠ p.2) ∧
    ∀ y ∈ B, p.1 ⊆ y → y ≠ p.2 → Disjoint (y \ p.1) (p.2 \ p.1)}.ncard * l ≤ Nat.choose n l := by
  exact PEqualNP.Outside.L_clb_666.packing
