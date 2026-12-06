import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_687

private theorem modSmul {A : Type*} [AddCommGroup A] (hh : ∀ a : A, a + a = 0)
    (n : ℕ) (a : A) : n • a = if Odd n then a else 0 := by
  by_cases h : Odd n
  · simp only [h, ↓reduceIte]
    obtain ⟨m, rfl⟩ := h
    simp [add_nsmul, mul_nsmul, two_nsmul, hh]
  · simp only [h, ↓reduceIte]
    obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp h
    rw [hm, ← two_mul, mul_nsmul, two_nsmul, hh, nsmul_zero]

private def through {q : ℕ} (V : Finset (Finset (Fin q))) (i : Fin q) :=
  V.filter (fun K => i ∈ K)

private noncomputable def nbr {q : ℕ} (V : Finset (Finset (Fin q))) (i : Fin q) := by
  classical
  exact (Finset.univ.erase i).filter (fun x => Odd (((through V i).filter (fun K => x ∈ K)).card))

private theorem nbr_mem {q : ℕ} {V : Finset (Finset (Fin q))} {i x : Fin q} :
    x ∈ nbr V i ↔ x ≠ i ∧ Odd (V.filter (fun K => i ∈ K ∧ x ∈ K)).card := by
  classical
  simp [nbr, through, Finset.filter_filter]

private theorem nbr_sum {q : ℕ} {A : Type*} [AddCommGroup A] (hh : ∀ a : A, a + a = 0)
    (V : Finset (Finset (Fin q))) (i : Fin q) (f : Fin q → A) (c : A)
    (hc : ∀ K ∈ through V i, ∑ x ∈ K.erase i, f x = c) :
    ∑ x ∈ nbr V i, f x = if Odd (through V i).card then c else 0 := by
  classical
  let T := through V i
  let D := Finset.univ.erase i
  calc
    _ = ∑ x ∈ D, if Odd (T.filter (fun K => x ∈ K)).card then f x else 0 := by
      unfold nbr
      rw [Finset.sum_filter]
    _ = ∑ x ∈ D, ∑ K ∈ T, if x ∈ K then f x else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.sum_filter, Finset.sum_const, modSmul hh]
    _ = ∑ K ∈ T, ∑ x ∈ D, if x ∈ K then f x else 0 := Finset.sum_comm
    _ = ∑ _K ∈ T, c := by
      apply Finset.sum_congr rfl
      intro K hK
      rw [← Finset.sum_filter, ← hc K hK]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext x
      simp [D, and_comm]
    _ = _ := by rw [Finset.sum_const, modSmul hh]

private def edge {q : ℕ} (i x : Fin q) : Fin q × Fin q :=
  if i < x then (i,x) else (x,i)

private theorem edge_inj {q : ℕ} (i : Fin q) : Function.Injective (edge i) := by
  intro x y h
  unfold edge at h
  split at h <;> split at h <;> simp_all

private theorem edge_swap {q : ℕ} (i x : Fin q) : edge i x = edge x i := by
  unfold edge
  split <;> split <;> simp_all <;> omega

private theorem edge_inc {q : ℕ} (i x : Fin q) :
    (edge i x).1 = x ∨ (edge i x).2 = x := by
  unfold edge
  split <;> simp

private theorem nbr_edge {q : ℕ} {V : Finset (Finset (Fin q))} {M : Finset (Fin q × Fin q)}
    (hm : ∀ a b : Fin q, a < b →
      (Odd (V.filter (fun K => a ∈ K ∧ b ∈ K)).card ↔ (a,b) ∈ M))
    {i x : Fin q} (hne : i ≠ x) : x ∈ nbr V i ↔ edge i x ∈ M := by
  rw [nbr_mem, and_iff_right hne.symm]
  rcases lt_or_gt_of_ne hne with hl | hl
  · simpa [edge, hl] using hm i x hl
  · simpa [edge, not_lt_of_gt hl, and_comm] using hm x i hl

private theorem small_side {q : ℕ} {V : Finset (Finset (Fin q))} {M : Finset (Fin q × Fin q)}
    (hc : M.card ≤ 6)
    (hm : ∀ a b : Fin q, a < b →
      (Odd (V.filter (fun K => a ∈ K ∧ b ∈ K)).card ↔ (a,b) ∈ M))
    {i j : Fin q} (hij : i ≠ j) (hi : i ∈ nbr V j) :
    (nbr V i).card ≤ 3 ∨ (nbr V j).card ≤ 3 := by
  classical
  let S := (nbr V i).image (edge i)
  let T := ((nbr V j).erase i).image (edge j)
  have hST : Disjoint S T := by
    refine Finset.disjoint_left.mpr ?_
    intro e he hf
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hf
    have hyi := (Finset.mem_erase.mp hy).1
    unfold edge at hyx
    split at hyx <;> split at hyx <;> simp_all
  have hsub : S ∪ T ⊆ M := by
    intro e he
    rcases Finset.mem_union.mp he with hs | ht
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hs
      exact (nbr_edge hm (nbr_mem.mp hx).1.symm).mp hx
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
      have h := (Finset.mem_erase.mp hx).2
      exact (nbr_edge hm (nbr_mem.mp h).1.symm).mp h
  have h := (Finset.card_le_card hsub).trans hc
  rw [Finset.card_union_of_disjoint hST] at h
  dsimp [S, T] at h
  rw [Finset.card_image_of_injective _ (edge_inj _),
    Finset.card_image_of_injective _ (edge_inj _), Finset.card_erase_of_mem hi] at h
  omega

private theorem twoZero (a : ZMod 2) : a + a = 0 :=
  (add_eq_zero_iff_eq_neg.mpr (ZMod.neg_eq_self_mod_two a).symm)

private theorem nbr_even {q k : ℕ} (hk : Odd k) (V : Finset (Finset (Fin q)))
    (hs : ∀ K ∈ V, K.card = k) (i : Fin q) : Even (nbr V i).card := by
  classical
  have h := nbr_sum twoZero V i (fun _ => (1 : ZMod 2)) 0 (by
    intro K hK
    obtain ⟨hv, hi⟩ := Finset.mem_filter.mp hK
    rw [Finset.sum_const, Finset.card_erase_of_mem hi, hs K hv, modSmul twoZero]
    have hn : ¬ Odd (k - 1) := by
      rw [Nat.odd_iff] at hk ⊢
      omega
    simp [hn])
  rw [Finset.sum_const, modSmul twoZero] at h
  apply Nat.not_odd_iff_even.mp
  intro ho
  simp [ho] at h

private abbrev GroupBits (d : ℕ) := Fin d → ZMod 2

private theorem bitsZero {d : ℕ} (a : GroupBits d) : a + a = 0 :=
  funext (fun t => twoZero (a t))

private theorem third_small {q k d : ℕ} (f : Fin q → GroupBits d) (hf : Function.Injective f)
    (hk : Odd k) (V : Finset (Finset (Fin q))) (hs : ∀ K ∈ V, K.card = k)
    (hz : ∀ K ∈ V, ∑ x ∈ K, f x = 0) {i j : Fin q}
    (hj : j ∈ nbr V i) (hsmall : (nbr V i).card ≤ 3) :
    ∃ z ∈ nbr V i, z ≠ j ∧ f z = f i + f j := by
  classical
  have he := nbr_even hk V hs i
  have hp := Finset.card_pos.mpr ⟨j, hj⟩
  have hc : ((nbr V i).erase j).card = 1 := by
    rw [Finset.card_erase_of_mem hj, Nat.even_iff] at *
    omega
  obtain ⟨z, hzj⟩ := Finset.card_eq_one.mp hc
  have hzm : z ∈ (nbr V i).erase j := by simp [hzj]
  obtain ⟨hne, hzi⟩ := Finset.mem_erase.mp hzm
  refine ⟨z, hzi, hne, ?_⟩
  have h := nbr_sum bitsZero V i f (f i) (by
    intro K hK
    obtain ⟨hv, hi⟩ := Finset.mem_filter.mp hK
    have heq := K.sum_erase_add f hi
    rw [hz K hv] at heq
    exact add_right_cancel (heq.trans (bitsZero (f i)).symm))
  rw [← (nbr V i).sum_erase_add f hj, hzj, Finset.sum_singleton] at h
  split at h
  · exact add_right_cancel (b := f j) (by simpa [add_assoc, bitsZero] using h)
  · exact (hne (hf (add_right_cancel (h.trans (bitsZero (f j)).symm)))).elim

private theorem third_vertex {q k d : ℕ} (f : Fin q → GroupBits d) (hf : Function.Injective f)
    (hk : Odd k) (V : Finset (Finset (Fin q))) (hs : ∀ K ∈ V, K.card = k)
    (hz : ∀ K ∈ V, ∑ x ∈ K, f x = 0) {M : Finset (Fin q × Fin q)} {i j : Fin q}
    (hij : i < j) (hp : (i,j) ∈ M) (hc : M.card ≤ 6)
    (hm : ∀ a b : Fin q, a < b →
      (Odd (V.filter (fun K => a ∈ K ∧ b ∈ K)).card ↔ (a,b) ∈ M)) :
    ∃ z, z ≠ i ∧ z ≠ j ∧ f z = f i + f j ∧ ∃ e ∈ M, e.1 = z ∨ e.2 = z := by
  have hpair : edge i j ∈ M := by simpa [edge, hij] using hp
  have hj := (nbr_edge hm hij.ne).mpr hpair
  have hi := (nbr_edge hm hij.ne.symm).mpr ((edge_swap i j) ▸ hpair)
  rcases small_side hc hm hij.ne hi with h | h
  · obtain ⟨z, hzi, hzj, hz⟩ := third_small f hf hk V hs hz hj h
    have hne := (nbr_mem.mp hzi).1
    exact ⟨z, hne, hzj, hz, edge i z, (nbr_edge hm hne.symm).mp hzi, edge_inc i z⟩
  · obtain ⟨z, hzj, hzi, hz⟩ := third_small f hf hk V hs hz hi h
    have hne := (nbr_mem.mp hzj).1
    exact ⟨z, hzi, hne, hz.trans (add_comm _ _), edge j z,
      (nbr_edge hm hne.symm).mp hzj, edge_inc j z⟩

private theorem family {q k : ℕ} (hq : 0 < q) (hk : Odd k) :
    ∃ (d : ℕ) (f : Fin q → GroupBits d) (U : Finset (Finset (Fin q))),
      Function.Injective f ∧ (∀ K ∈ U, K.card = k) ∧ (∀ K ∈ U, ∑ x ∈ K, f x = 0) ∧
      q.choose k ≤ U.card * (2*q) := by
  classical
  let d := Nat.log 2 q + 1
  have hd : Fintype.card (GroupBits d) = 2^d := by simp [GroupBits, ZMod.card]
  have hle : q ≤ Fintype.card (GroupBits d) := by
    rw [hd]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) q).le
  have hup : Fintype.card (GroupBits d) ≤ 2*q := by
    rw [hd, show 2^d = 2*2^(Nat.log 2 q) by simp [d, pow_succ, mul_comm]]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hq.ne')
  let g : Fin q → GroupBits d := (Fintype.equivFin _).symm ∘ Fin.castLE hle
  have hg : Function.Injective g := (Fintype.equivFin _).symm.injective.comp (Fin.castLE_injective _)
  let S := (Finset.univ : Finset (Fin q)).powersetCard k
  let val := fun K : Finset (Fin q) => ∑ x ∈ K, g x
  let F := fun t : GroupBits d => S.filter (fun K => val K = t)
  obtain ⟨t, _, ht⟩ := Finset.univ.exists_max_image (fun t => (F t).card) Finset.univ_nonempty
  refine ⟨d, fun x => g x + t, F t, fun _ _ h => hg (add_right_cancel h), ?_, ?_, ?_⟩
  · intro K hK
    exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hK).1).2
  · intro K hK
    obtain ⟨hm, hv⟩ := Finset.mem_filter.mp hK
    have hs := (Finset.mem_powersetCard.mp hm).2
    change (∑ x ∈ K, (g x + t)) = 0
    rw [Finset.sum_add_distrib, Finset.sum_const, hs, modSmul bitsZero]
    change val K + _ = _
    simp [hv, hk, bitsZero]
  · calc
      q.choose k = S.card := by simp [S]
      _ = ∑ s : GroupBits d, (F s).card :=
        Finset.card_eq_sum_card_fiberwise (f := val) (fun _ _ => Finset.mem_univ _)
      _ ≤ ∑ _s : GroupBits d, (F t).card := Finset.sum_le_sum ht
      _ = (F t).card * Fintype.card (GroupBits d) := by simp [Nat.mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ hup

end PEqualNP.Outside.L_clb_687

theorem PEqualNP.Outside.L_clb_687 : ¬ (∀ B : ℕ, ∃ μ q₀ : ℕ, ∀ (q k : ℕ) (U : Finset (Finset (Fin q))),
  q₀ ≤ q → Odd k → k ^ 3 ≤ q → q < (k + 1) ^ 3 → (∀ K ∈ U, K.card = k) →
  μ * (k * (k - 1)) * q.choose k < U.card * (q * (q - 1)) →
  2 * {χ : Fin q → Fin (k - 1) | ∀ K ∈ U, ∃ i ∈ K, ∃ j ∈ K, i < j ∧ χ i = χ j ∧
      ¬ ∃ M : Fin (3 * B + 7) → Finset (Fin q × Fin q),
        (∀ l : Fin (3 * B + 7), (i, j) ∈ M l ∧ (M l).card ≤ 6 ∧ (∀ e ∈ M l, e.1 < e.2) ∧
          ∃ V ⊆ U, Even V.card ∧ ∀ a b : Fin q, a < b →
            (Odd (V.filter (fun K₁ : Finset (Fin q) => a ∈ K₁ ∧ b ∈ K₁)).card ↔ (a, b) ∈ M l)) ∧
        ∀ l₁ l₂ : Fin (3 * B + 7), l₁ ≠ l₂ → ∀ x : Fin q, (∃ e ∈ M l₁, e.1 = x ∨ e.2 = x) →
          (∃ e ∈ M l₂, e.1 = x ∨ e.2 = x) → x = i ∨ x = j}.ncard * q ^ B ≤ (k - 1) ^ q) := by
  classical
  intro hall
  obtain ⟨μ, q₀, hμ⟩ := hall 0
  let k := 2 * (μ + q₀ + 2) + 1
  let q := k^3
  have hk : Odd k := ⟨_, rfl⟩
  have hk3 : 3 ≤ k := by dsimp [k]; omega
  have hkq : k ≤ q := Nat.le_pow (b := 3) (by decide)
  have hq0 : q₀ ≤ q := by dsimp [k] at hkq; omega
  have hq : 0 < q := by omega
  have hnext : q < (k+1)^3 := by dsimp [q]; nlinarith
  have hbig : 2 * μ * (k * (k - 1)) + 2 ≤ q := by
    dsimp [q, k]
    ring_nf
    omega
  obtain ⟨d, f, U, hf, hs, hz, hdense⟩ := L_clb_687.family (k := k) hq hk
  have hC := Nat.choose_pos hkq
  have hU : 0 < U.card := by
    by_contra! he
    simp [show U.card = 0 by omega] at hdense
    omega
  have hd : μ * (k * (k - 1)) * q.choose k < U.card * (q * (q - 1)) := by
    calc
      _ ≤ μ * (k * (k - 1)) * (U.card * (2*q)) := Nat.mul_le_mul_left _ hdense
      _ = (U.card*q) * (2 * μ * (k * (k - 1))) := by ring
      _ < (U.card*q) * (q-1) := Nat.mul_lt_mul_of_pos_left (by omega) (Nat.mul_pos hU hq)
      _ = _ := by ring
  have hbad := hμ q k U hq0 hk (by rfl) hnext hs hd
  have hblock : ∀ (χ : Fin q → Fin (k-1)), ∀ K ∈ U, ∃ i ∈ K, ∃ j ∈ K,
      i < j ∧ χ i = χ j := by
    intro χ K hm
    obtain ⟨x, hx, y, hy, hne, hxy⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := K) (t := Finset.univ) (f := χ) (by simp [hs K hm]; omega)
      (fun _ _ => Finset.mem_univ _)
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨x, hx, y, hy, h, hxy⟩
    · exact ⟨y, hy, x, hx, h, hxy.symm⟩
  have heq : ∀ (P : (Fin q → Fin (k-1)) → Prop), (∀ χ, P χ) →
      {χ | P χ}.ncard = (k-1)^q := by
    intro P hP
    simp [show {χ | P χ} = Set.univ from Set.eq_univ_of_forall hP, Set.ncard_univ]
  rw [heq] at hbad
  · simp only [pow_zero, mul_one] at hbad
    have hp : 0 < (k-1)^q := pow_pos (by omega) _
    omega
  · intro χ K hK
    obtain ⟨i, hi, j, hj, hij, hχ⟩ := hblock χ K hK
    refine ⟨i, hi, j, hj, hij, hχ, ?_⟩
    rintro ⟨M, hM, hdis⟩
    have aux (l : Fin (3*0+7)) :
        ∃ z, z ≠ i ∧ z ≠ j ∧ f z = f i + f j ∧ ∃ e ∈ M l, e.1 = z ∨ e.2 = z := by
      obtain ⟨hp, hc, _, V, hV, _, hv⟩ := hM l
      exact L_clb_687.third_vertex f hf hk V (fun K h => hs K (hV h))
        (fun K h => hz K (hV h)) hij hp hc hv
    obtain ⟨x, hxi, hxj, hx, hxm⟩ := aux 0
    obtain ⟨y, _, _, hy, hym⟩ := aux 1
    have hxy := hf (hx.trans hy.symm)
    subst y
    exact (hdis 0 1 (by decide) x hxm hym).elim hxi hxj
