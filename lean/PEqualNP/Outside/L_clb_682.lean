import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_682

open Finset
variable {q : ℕ} {F : Type} [Field F]

private def edges (K : Finset (Fin q)) :=
  (K ×ˢ K).filter (fun e => e.1 < e.2)

private theorem exchange [CharP F 2] (V : Finset (Finset (Fin q))) (P : Finset (Fin q × Fin q))
    (ho : ∀ e ∈ P, e.1 < e.2)
    (hp : ∀ a b : Fin q, a < b →
      (Odd (V.filter (fun K => a ∈ K ∧ b ∈ K)).card ↔ (a,b) ∈ P))
    (w : Fin q × Fin q → F) :
    ∑ K ∈ V, ∑ e ∈ edges K, w e = ∑ e ∈ P, w e := by
  classical
  have hK (K : Finset (Fin q)) :
      ∑ e ∈ edges K, w e = ∑ e, if e ∈ edges K then w e else 0 := by
    simp [sum_ite_mem]
  rw [show (∑ K ∈ V, ∑ e ∈ edges K, w e) =
      ∑ K ∈ V, ∑ e, if e ∈ edges K then w e else 0 from sum_congr rfl (fun K _ => hK K)]
  rw [sum_comm, ← show (∑ e, if e ∈ P then w e else 0) = ∑ e ∈ P, w e by simp [sum_ite_mem]]
  apply sum_congr rfl
  rintro ⟨a,b⟩ _
  by_cases hab : a < b
  · simp only [edges, mem_filter, mem_product, hab, and_true]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    by_cases hm : (a,b) ∈ P
    · obtain ⟨t, ht⟩ := (hp a b hab).mpr hm
      have hz : (2 : F) = 0 := by simpa only [Nat.cast_ofNat] using CharP.cast_eq_zero F 2
      simp [hm, ht, hz]
    · have hev : Even (V.filter (fun K => a ∈ K ∧ b ∈ K)).card := by
        exact Nat.not_odd_iff_even.mp (fun h => hm ((hp a b hab).mp h))
      rw [(CharP.cast_eq_zero_iff F 2 _).mpr (even_iff_two_dvd.mp hev)]
      simp [hm]
  · have hn : (a,b) ∉ P := fun h => hab (ho _ h)
    simp [edges, hab, hn]

private theorem grow {K : Finset (Fin q)} {a : Fin q} (h : ∀ x ∈ K, x < a)
    {M : Type} [AddCommMonoid M] (w : Fin q × Fin q → M) :
    ∑ e ∈ edges (insert a K), w e =
      (∑ x ∈ K, w (x,a)) + ∑ e ∈ edges K, w e := by
  classical
  have ha : a ∉ K := fun ha => lt_irrefl _ (h a ha)
  simp only [edges, sum_filter, sum_product, sum_insert ha, lt_irrefl, ite_false, zero_add]
  have z : (∑ y ∈ K, if a < y then w (a,y) else 0) = 0 :=
    sum_eq_zero fun y hy => by simp [not_lt.mpr (h y hy).le]
  rw [z, zero_add, sum_add_distrib]
  congr 1
  exact sum_congr rfl fun x hx => by simp [h x hx]

private theorem num (K : Finset (Fin q)) :
    (∑ _e ∈ edges K, (1 : ℕ)) = K.card.choose 2 := by
  induction K using induction_on_max with
  | empty => simp [edges]
  | insert a K h ih =>
    rw [grow h, ih, card_insert_of_notMem (fun ha => lt_irrefl _ (h a ha)), Nat.choose_succ_succ]
    simp

private def delta (u x : Fin q) : F := if x = u then 1 else 0

private def inc (u : Fin q) (e : Fin q × Fin q) : F :=
  delta u e.1 + delta u e.2

private theorem degree (u : Fin q) (K : Finset (Fin q)) :
    ∑ e ∈ edges K, (inc u e : F) = if u ∈ K then ((K.card - 1 : ℕ) : F) else 0 := by
  induction K using induction_on_max with
  | empty => simp [edges]
  | insert a K h ih =>
    have ha : a ∉ K := fun ha => lt_irrefl _ (h a ha)
    rw [grow h, ih, card_insert_of_notMem ha]
    simp only [inc, delta, sum_add_distrib, sum_ite_eq', mem_insert, Nat.add_sub_cancel]
    by_cases hu : u = a
    · subst a
      simp [ha]
    · by_cases hK : u ∈ K
      · have hc := card_pos.mpr ⟨u, hK⟩
        simp [hu, Ne.symm hu, hK]
        simpa only [Nat.cast_add, Nat.cast_one] using congrArg (fun n : ℕ => (n : F)) (show 1 + (K.card - 1) = K.card by omega)
      · simp [hu, Ne.symm hu, hK]

private def link (x y : Fin q) : Fin q × Fin q := (min x y, max x y)

private def weight (f : Fin q → F) (e : Fin q × Fin q) : F := f e.1 * f e.2

private theorem inc_link (u x y : Fin q) :
    (inc u (link x y) : F) = delta u x + delta u y := by
  rcases le_total x y with h | h <;> simp [inc, link, h, add_comm]

private theorem weight_link (f : Fin q → F) (x y : Fin q) :
    weight f (link x y) = f x * f y := by
  rcases le_total x y with h | h <;> simp [weight, link, h, mul_comm]

private theorem pick (S : Finset (Fin q × Fin q)) (u : Fin q)
    (ho : ∀ e ∈ S, e.1 < e.2) (hs : (∑ e ∈ S, inc u e : F) ≠ 0) :
    ∃ v, v ≠ u ∧ link u v ∈ S := by
  classical
  obtain ⟨⟨x,y⟩, he, hn⟩ := exists_ne_zero_of_sum_ne_zero hs
  have h := ho (x,y) he
  change x < y at h
  by_cases hx : x = u
  · subst x
    exact ⟨y, h.ne', by simpa [link, h.le] using he⟩
  · have hy : y = u := by
      by_contra h'
      exact hn (by simp [inc, delta, hx, h'])
    subst y
    exact ⟨x, h.ne, by simpa [link, h.le] using he⟩

private theorem small [CharP F 2] (f : Fin q → F) (hf : Function.Injective f)
    (P : Finset (Fin q × Fin q)) (ho : ∀ e ∈ P, e.1 < e.2)
    (hne : P.Nonempty) (hs : P.card < 6) (hev : Even P.card)
    (hd : ∀ u, (∑ e ∈ P, inc u e : F) = 0)
    (hw : ∑ e ∈ P, weight f e = 0) : False := by
  classical
  obtain ⟨⟨a,b⟩, hab⟩ := hne
  have hlt := ho (a,b) hab
  change a < b at hlt
  have hab' : link a b ∈ P := by simpa [link, hlt.le] using hab
  let S := P.erase (link a b)
  have hS (w : Fin q × Fin q → F) :
      ∑ e ∈ S, w e + w (link a b) = ∑ e ∈ P, w e := sum_erase_add _ _ hab'
  have hSa : (∑ e ∈ S, inc a e : F) ≠ 0 := by
    intro h
    have he := hS (inc a)
    rw [hd, h, inc_link] at he
    simp [delta, hlt.ne'] at he
  have hSo : ∀ e ∈ S, e.1 < e.2 := fun e h => ho e (mem_of_mem_erase h)
  obtain ⟨c, hca, hac⟩ := pick S a hSo hSa
  have hcb : c ≠ b := fun he => (ne_of_mem_erase hac) (he ▸ rfl)
  let T := S.erase (link a c)
  have hT (w : Fin q × Fin q → F) :
      ∑ e ∈ T, w e + w (link a c) = ∑ e ∈ S, w e := sum_erase_add _ _ hac
  have hTb : (∑ e ∈ T, inc b e : F) ≠ 0 := by
    intro h
    have he := hS (inc b)
    rw [hd, ← hT, h, inc_link, inc_link] at he
    simp [delta, hlt.ne, hcb] at he
  have hTo : ∀ e ∈ T, e.1 < e.2 := fun e h => hSo e (mem_of_mem_erase h)
  obtain ⟨d, hdb, hbd⟩ := pick T b hTo hTb
  have hda : d ≠ a := by
    rintro rfl
    have he := ne_of_mem_erase (mem_of_mem_erase hbd : link b d ∈ S)
    exact he (by simp [link, min_comm, max_comm])
  let R := T.erase (link b d)
  have hR (w : Fin q × Fin q → F) :
      ∑ e ∈ R, w e + w (link b d) = ∑ e ∈ T, w e := sum_erase_add _ _ hbd
  have szS : S.card = P.card - 1 := card_erase_of_mem hab'
  have szT : T.card = S.card - 1 := card_erase_of_mem hac
  have szR : R.card = T.card - 1 := card_erase_of_mem hbd
  have sz : R.card = 1 := by
    have hp := card_pos.mpr (show P.Nonempty from ⟨_, hab⟩)
    have hsp := card_pos.mpr (show S.Nonempty from ⟨_, hac⟩)
    have htp := card_pos.mpr (show T.Nonempty from ⟨_, hbd⟩)
    rw [Nat.even_iff] at hev
    omega
  obtain ⟨⟨x,y⟩, hxy⟩ := card_eq_one.mp sz
  have hxy' : (x,y) ∈ R := by simp [hxy]
  have hlt' := hTo _ (mem_of_mem_erase hxy')
  change x < y at hlt'
  have total (w : Fin q × Fin q → F) :
      w (x,y) + w (link b d) + w (link a c) + w (link a b) = ∑ e ∈ P, w e := by
    rw [← hS, ← hT, ← hR, hxy, sum_singleton]
  have par (u : Fin q) :
      ((delta u x + delta u y) + (delta u c + delta u d) : F) = 0 := by
    have he := total (inc u)
    rw [hd] at he
    simp only [inc_link] at he
    simp only [inc] at he
    linear_combination he - CharTwo.add_self_eq_zero (delta u a : F) -
      CharTwo.add_self_eq_zero (delta u b : F)
  have hx : x = c ∨ x = d := by
    by_contra! h
    simpa [delta, hlt'.ne', Ne.symm h.1, Ne.symm h.2] using par x
  have hy : y = c ∨ y = d := by
    by_contra! h
    simpa [delta, hlt'.ne, Ne.symm h.1, Ne.symm h.2] using par y
  have prod : f x * f y = f c * f d := by
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> grind [mul_comm]
  have he := total (weight f)
  rw [hw] at he
  simp only [weight_link] at he
  simp only [weight] at he
  rw [prod] at he
  have hz : (f a + f d) * (f b + f c) = 0 := by linear_combination he
  exact (mul_ne_zero (fun h => hda (hf (CharTwo.add_eq_zero.mp h)).symm)
    (fun h => hcb (hf (CharTwo.add_eq_zero.mp h)).symm)) hz

private theorem ruleOut [CharP F 2] (k : ℕ) (f : Fin q → F) (θ : F)
    (P : Finset (Fin q × Fin q)) (hf : Function.Injective f) (hk : Odd k)
    (hn : P.Nonempty) (hs : P.card < 6) (ho : ∀ e ∈ P, e.1 < e.2)
    (V : Finset (Finset (Fin q)))
    (hm : ∀ K ∈ V, K.card = k ∧ (∑ i ∈ K, ∑ j ∈ K, if i < j then f i * f j else 0) = θ)
    (hv : Even V.card)
    (hp : ∀ a b : Fin q, a < b → (Odd (V.filter (fun K => a ∈ K ∧ b ∈ K)).card ↔ (a,b) ∈ P)) :
    False := by
  classical
  have hzero : (V.card : F) = 0 :=
    (CharP.cast_eq_zero_iff F 2 _).mpr (even_iff_two_dvd.mp hv)
  apply small f hf P ho hn hs
  · apply even_iff_two_dvd.mpr
    apply (CharP.cast_eq_zero_iff F 2 _).mp
    have h := exchange V P ho hp (fun _ => (1 : F))
    have hnK (K : Finset (Fin q)) (hK : K ∈ V) :
        (∑ _e ∈ edges K, (1 : F)) = (k.choose 2 : F) := by
      rw [← (hm K hK).1]
      simpa only [Nat.cast_sum, Nat.cast_one] using congrArg (fun n : ℕ => (n : F)) (num K)
    rw [sum_congr rfl hnK] at h
    simpa [hzero] using h.symm
  · intro u
    rw [← exchange V P ho hp]
    apply sum_eq_zero
    intro K hK
    rw [degree, (hm K hK).1]
    have he : Even (k - 1) := by rw [Nat.even_iff]; rw [Nat.odd_iff] at hk; omega
    simp [(CharP.cast_eq_zero_iff F 2 _).mpr (even_iff_two_dvd.mp he)]
  · rw [← exchange V P ho hp]
    have hK (K : Finset (Fin q)) (h : K ∈ V) : ∑ e ∈ edges K, weight f e = θ := by
      simpa only [edges, sum_filter, sum_product, weight] using (hm K h).2
    rw [sum_congr rfl hK]
    simp [hzero, nsmul_eq_mul]

end PEqualNP.Outside.L_clb_682

theorem PEqualNP.Outside.L_clb_682 : ∀ (q k : ℕ) (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (f : Fin q → F) (θ : F)
  (P : Finset (Fin q × Fin q)),
  Function.Injective f → Odd k → P.Nonempty → P.card < 6 → (∀ e ∈ P, e.1 < e.2) →
  ¬ ∃ V ⊆ Finset.univ.filter (fun K : Finset (Fin q) =>
      K.card = k ∧ (∑ i ∈ K, ∑ j ∈ K, if i < j then f i * f j else 0) = θ),
    Even V.card ∧ ∀ a b : Fin q, a < b →
      (Odd (V.filter (fun K : Finset (Fin q) => a ∈ K ∧ b ∈ K)).card ↔ (a, b) ∈ P) := by
  intro q k F _ _ _ _ f θ P hf hk hn hs ho
  rintro ⟨V, hv, he, hp⟩
  exact PEqualNP.Outside.L_clb_682.ruleOut k f θ P hf hk hn hs ho V
    (fun K h => (Finset.mem_filter.mp (hv h)).2) he hp
