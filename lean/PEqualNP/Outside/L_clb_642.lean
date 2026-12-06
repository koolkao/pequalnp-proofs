import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_642

private theorem fresh {q n : ℕ} (S T : Finset (Fin q)) (y : Fin q → Fin n)
    (hT : T ⊆ S) (h : (T.image y).card + (S.card - T.card) ≤ n) :
    ∃ f : Fin q → Fin n, (∀ i ∈ T, f i = y i) ∧
      ∀ i ∈ S, ∀ j ∈ S, f i = f j → i = j ∨ (i ∈ T ∧ j ∈ T) := by
  classical
  let D := S \ T
  let C := (T.image y)ᶜ
  have hc : Fintype.card D ≤ Fintype.card C := by
    simp only [D, C, Fintype.card_coe, Finset.card_compl, Fintype.card_fin,
      Finset.card_sdiff_of_subset hT]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  let f (i : Fin q) : Fin n := if hi : i ∈ D then (e ⟨i, hi⟩).val else y i
  have agree (i) (hi : i ∈ T) : f i = y i := by simp [f, D, hi]
  have sep (i j) (hi : i ∈ D) (hj : j ∈ T) : f i ≠ f j := by
    rw [agree j hj]
    intro he
    have hm := Finset.mem_image_of_mem y hj
    rw [← he] at hm
    have hn := (e ⟨i, hi⟩).property
    exact (Finset.mem_compl.mp hn) (by simpa [f, hi] using hm)
  refine ⟨f, agree, ?_⟩
  intro i hi j hj he
  by_cases hit : i ∈ T
  · by_cases hjt : j ∈ T
    · exact Or.inr ⟨hit, hjt⟩
    · exact (sep j i (Finset.mem_sdiff.mpr ⟨hj, hjt⟩) hit he.symm).elim
  · have hid : i ∈ D := Finset.mem_sdiff.mpr ⟨hi, hit⟩
    by_cases hjt : j ∈ T
    · exact (sep i j hid hjt he).elim
    · have hjd : j ∈ D := Finset.mem_sdiff.mpr ⟨hj, hjt⟩
      have eqv : e ⟨i, hid⟩ = e ⟨j, hjd⟩ := Subtype.ext (by simpa [f, hid, hjd] using he)
      exact Or.inl (congrArg Subtype.val (e.injective eqv))

private theorem mergePair {q k : ℕ} {K T : Finset (Fin q)} {y : Fin q → Fin (k - 1)}
    {b : Fin q → Fin q → Bool} (hk : K.card = k) (hT : T ⊆ K)
    (hb : ∀ i j, b i j = true → i ∈ K ∧ j ∈ K)
    (hy : Set.InjOn y (↑T)) {u v : Fin q} (hu : u ∈ K) (hv : v ∈ K)
    (huv : u ≠ v) (hvt : v ∉ T) (h₁ : b u v ≠ true) (h₂ : b v u ≠ true) :
    ∃ f : Fin q → Fin (k - 1), (∀ i ∈ T, f i = y i) ∧
      ∀ i j, b i j = true → i ≠ j → f i ≠ f j := by
  classical
  have ht' : T ⊆ K.erase v := Finset.subset_erase.mpr ⟨hT, hvt⟩
  have hle := Finset.card_le_card ht'
  have hc := Finset.card_erase_of_mem hv
  obtain ⟨f, ha, hf⟩ := fresh (K.erase v) T y ht' (by
    rw [Finset.card_image_of_injOn hy]
    omega)
  have fi : Set.InjOn f (↑(K.erase v)) := by
    intro i hi j hj he
    obtain h | ⟨hit, hjt⟩ := hf i hi j hj he
    · exact h
    · exact hy hit hjt (by rwa [← ha i hit, ← ha j hjt])
  let r (i : Fin q) := if i = v then u else i
  have hr (i) (hi : i ∈ K) : r i ∈ K.erase v := by
    by_cases h : i = v <;> simp [r, h, huv, hu, hi]
  refine ⟨fun i => f (r i), ?_, ?_⟩
  · intro i hi
    have h : i ≠ v := fun he => hvt (he ▸ hi)
    simpa [r, h] using ha i hi
  · intro i j hij hn he
    obtain ⟨hi, hj⟩ := hb i j hij
    have eqr := fi (hr i hi) (hr j hj) he
    by_cases hiv : i = v <;> by_cases hjv : j = v <;> simp_all [r]

end PEqualNP.Outside.L_clb_642

theorem PEqualNP.Outside.L_clb_642 : ∀ (q k : ℕ) (K T : Finset (Fin q)) (Y : Set (Fin q → Fin (k - 1))) (b : Fin q → Fin q → Bool),
  1 ≤ k → K.card = k → T ⊆ K → (∀ i j : Fin q, b i j = true → i ∈ K ∧ j ∈ K) →
  ((¬ ∃ χ : Fin q → Fin (k - 1), (∃ y ∈ Y, ∀ u ∈ T, χ u = y u) ∧
      ∀ i j : Fin q, b i j = true → i ≠ j → χ i ≠ χ j) ↔
    ((∀ y ∈ Y, ∃ i ∈ T, ∃ j ∈ T, i ≠ j ∧ b i j = true ∧ y i = y j) ∨
      ((∀ y ∈ Y, (∀ i ∈ T, ∀ j ∈ T, i ≠ j → b i j = true → y i ≠ y j) →
          ∀ i ∈ T, ∀ j ∈ T, y i = y j → i = j) ∧
        ∀ i ∈ K, ∀ j ∈ K, i ≠ j → ¬ (i ∈ T ∧ j ∈ T) → (b i j = true ∨ b j i = true)))) := by
  classical
  intro q k K T Y b hk hK hT hb
  constructor
  · intro noExt
    by_cases bad : ∀ y ∈ Y, ∃ i ∈ T, ∃ j ∈ T, i ≠ j ∧ b i j = true ∧ y i = y j
    · exact Or.inl bad
    right
    have forceInj (y) (hy : y ∈ Y)
        (hp : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → b i j = true → y i ≠ y j) :
        Set.InjOn y (↑T) := by
      by_contra hn
      have hc : (T.image y).card ≠ T.card := fun he => hn (Finset.injOn_of_card_image_eq he)
      have hle := Finset.card_image_le (s := T) (f := y)
      have htk := Finset.card_le_card hT
      obtain ⟨f, ha, hf⟩ := L_clb_642.fresh K T y hT (by omega)
      apply noExt
      refine ⟨f, ⟨y, hy, ha⟩, ?_⟩
      intro i j hij hnij he
      obtain ⟨hi, hj⟩ := hb i j hij
      obtain heq | ⟨hit, hjt⟩ := hf i hi j hj he
      · exact hnij heq
      · exact hp i hit j hjt hnij hij (by rwa [← ha i hit, ← ha j hjt])
    refine ⟨fun y hy hp i hi j hj => forceInj y hy hp hi hj, ?_⟩
    push Not at bad
    obtain ⟨y, hy, hp⟩ := bad
    have hinj := forceInj y hy hp
    intro i hi j hj hn ht
    by_contra! he
    have build := @L_clb_642.mergePair q k K T y b hK hT hb hinj
    have finished : (∃ f : Fin q → Fin (k - 1), (∀ u ∈ T, f u = y u) ∧
        ∀ a d, b a d = true → a ≠ d → f a ≠ f d) → False := by
      rintro ⟨f, ha, hf⟩
      exact noExt ⟨f, ⟨y, hy, ha⟩, hf⟩
    by_cases hjt : j ∈ T
    · exact finished (build hj hi hn.symm (fun hit => ht ⟨hit, hjt⟩)
        (by simp_all) (by simp_all))
    · exact finished (build hi hj hn hjt (by simp_all) (by simp_all))
  · rintro h ⟨f, ⟨y, hy, ha⟩, hf⟩
    rcases h with h | ⟨hinj, hall⟩
    · obtain ⟨i, hi, j, hj, hn, hij, he⟩ := h y hy
      exact hf i j hij hn (by rwa [ha i hi, ha j hj])
    · have hp : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → b i j = true → y i ≠ y j := by
        intro i hi j hj hn hij
        simpa [← ha i hi, ← ha j hj] using hf i j hij hn
      have fi : Set.InjOn f (↑K) := by
        intro i hi j hj he
        by_contra hn
        by_cases ht : i ∈ T ∧ j ∈ T
        · exact hn (hinj y hy hp i ht.1 j ht.2 (by rwa [← ha i ht.1, ← ha j ht.2]))
        · rcases hall i hi j hj hn ht with hij | hji
          · exact hf i j hij hn he
          · exact hf j i hji (Ne.symm hn) he.symm
      have hc := Finset.card_image_of_injOn fi
      have hle := Finset.card_le_univ (K.image f)
      rw [Fintype.card_fin] at hle
      omega
