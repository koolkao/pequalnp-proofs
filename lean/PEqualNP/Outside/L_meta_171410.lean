import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171410

open Equiv Equiv.Perm

variable {m : ℕ}

private def Family (H : Subgroup (Perm (Fin m))) (t : ℕ) : Prop :=
  ∃ (R : Finset (Fin m)) (ι : Type) (f : ι → Perm (Fin m)),
    R.card ≤ 2 * t ∧ Nat.card ι = 2 ^ t ∧
    Function.Injective (fun i => (f i : Perm (Fin m) ⧸ H)) ∧
    (∀ i x, x ∉ R → f i x = x) ∧
    (∀ i, f i * f i = 1) ∧
    (∀ i j, ∃ k, f i * f j = f k)

private theorem emptyFamily (H : Subgroup (Perm (Fin m))) : Family H 0 := by
  refine ⟨∅, Unit, fun _ => 1, by simp, by simp, ?_, by simp, by simp, ?_⟩
  · exact fun _ _ _ => Subsingleton.elim _ _
  · exact fun _ _ => ⟨(), one_mul _⟩

private theorem rankBound {H : Subgroup (Perm (Fin m))} {t : ℕ}
    (h : Family H t) : t ≤ Nat.log 2 H.index := by
  obtain ⟨_, ι, f, _, hc, hi, _⟩ := h
  apply Nat.le_log_of_pow_le (by decide)
  rw [← hc, Subgroup.index_eq_card]
  exact Nat.card_le_card_of_injective _ hi

private theorem extendFamily {H : Subgroup (Perm (Fin m))} {t : ℕ}
    {R : Finset (Fin m)} {ι : Type} (f : ι → Perm (Fin m))
    (hr : R.card ≤ 2 * t) (hc : Nat.card ι = 2 ^ t)
    (hi : Function.Injective (fun i => (f i : Perm (Fin m) ⧸ H)))
    (hf : ∀ i x, x ∉ R → f i x = x) (hs : ∀ i, f i * f i = 1)
    (hm : ∀ i j, ∃ k, f i * f j = f k)
    (x y : Fin m) (hx : x ∉ R) (hy : y ∉ R)
    (hd : ∀ i j, (f i : Perm (Fin m) ⧸ H) ≠ ↑(swap x y * f j)) :
    Family H (t + 1) := by
  classical
  let d (b : Bool) : Perm (Fin m) := if b then swap x y else 1
  let e (p : Bool × ι) := d p.1 * f p.2
  have hcomm i b : Commute (f i) (d b) := by
    cases b
    · simp [d]
    · change f i * swap x y = swap x y * f i
      rw [mul_swap_eq_swap_mul, hf i x hx, hf i y hy]
  have hprod b c : d b * d c = d (Bool.xor b c) := by
    cases b <;> cases c <;> simp [d]
  refine ⟨insert x (insert y R), Bool × ι, e, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := Finset.card_insert_le x (insert y R)
    have := Finset.card_insert_le y R
    omega
  · rw [Nat.card_prod, hc, pow_succ, mul_comm]
    simp [Nat.card_eq_fintype_card]
  · rintro ⟨b,i⟩ ⟨c,j⟩ h
    cases b <;> cases c <;> simp only [e, d, Bool.false_eq_true, ite_false, one_mul,
      ite_true] at h
    · exact Prod.ext rfl (hi h)
    · exact (hd i j h).elim
    · exact (hd j i h.symm).elim
    · exact Prod.ext rfl (hi (QuotientGroup.mk_mul_left_cancel_iff.mp h))
  · rintro ⟨b,i⟩ z hz
    simp only [Finset.mem_insert, not_or] at hz
    cases b <;> simp [e, d, mul_apply, hf i z hz.2.2, swap_apply_of_ne_of_ne hz.1 hz.2.1]
  · rintro ⟨b,i⟩
    change d b * f i * (d b * f i) = 1
    rw [(hcomm i b).mul_mul_mul_comm, hs, mul_one]
    cases b <;> simp [d]
  · rintro ⟨b,i⟩ ⟨c,j⟩
    obtain ⟨k,hk⟩ := hm i j
    refine ⟨(Bool.xor b c,k), ?_⟩
    change d b * f i * (d c * f j) = d (Bool.xor b c) * f k
    rw [(hcomm i c).mul_mul_mul_comm, hprod, hk]

private theorem evenList {α : Type} [DecidableEq α] [Fintype α]
    (K : Subgroup (Perm α))
    (hpair : ∀ a b : Perm α, a.IsSwap → b.IsSwap → a * b ∈ K)
    (l : List (Perm α)) (hl : ∀ a ∈ l, IsSwap a) (he : sign l.prod = 1) :
    l.prod ∈ K := by
  match l with
  | [] => exact K.one_mem
  | [a] =>
    have ha := (hl a (by simp)).sign_eq
    simp only [List.prod_singleton, ha] at he
    exact (by decide : (-1 : ℤˣ) ≠ 1) he |>.elim
  | a :: b :: rest =>
    have ha := hl a (by simp)
    have hb := hl b (by simp)
    have hr : sign rest.prod = 1 := by
      simpa [ha.sign_eq, hb.sign_eq] using he
    simpa only [List.prod_cons, ← mul_assoc] using
      K.mul_mem (hpair a b ha hb)
        (evenList K hpair rest (fun c hc => hl c (by simp [hc])) hr)

private theorem evenFromThree {α : Type} [DecidableEq α] [Fintype α]
    (K : Subgroup (Perm α)) (h : ∀ c : Perm α, IsThreeCycle c → c ∈ K)
    (g : Perm α) (hg : sign g = 1) : g ∈ K := by
  have hle : Subgroup.closure {c : Perm α | IsThreeCycle c} ≤ K :=
    (Subgroup.closure_le K).mpr (fun c hc => h c hc)
  obtain ⟨⟨l, hl, hs⟩⟩ := truncSwapFactors g
  subst g
  exact evenList K (fun _ _ ha hb => hle (ha.mul_mem_closure_three_cycles hb)) l hs hg

private theorem finishFamily {H : Subgroup (Perm (Fin m))} {R : Finset (Fin m)}
    {ι : Type} (f : ι → Perm (Fin m))
    (hf : ∀ i x, x ∉ R → f i x = x) (hs : ∀ i, f i * f i = 1)
    (hm : ∀ i j, ∃ k, f i * f j = f k)
    (hc : ∀ x ∉ R, ∀ y ∉ R, ∃ i, f i * swap x y ∈ H)
    (g : Perm (Fin m)) (hfix : ∀ r ∈ R, g r = r) (he : sign g = 1) : g ∈ H := by
  classical
  let A := {x : Fin m // x ∉ R}
  let emb : Perm A →* Perm (Fin m) := ofSubtype
  have comm (i : ι) (x y : A) : Commute (f i) (swap x.val y.val) := by
    change f i * swap x.val y.val = _
    rw [mul_swap_eq_swap_mul, hf i x x.property, hf i y y.property]
  have hthree (c : Perm A) (ht : c.IsThreeCycle) : emb c ∈ H := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < c.support.card by rw [ht.card_support]; decide)
    let y := c x
    let z := c y
    have hfac : emb c = swap x.val y.val * swap y.val z.val := by
      calc
        emb c = emb (swap x y * swap y z) := congrArg emb (ht.eq_swap_mul_swap_iff_mem_support.mpr hx)
        _ = _ := by rw [map_mul]; exact congrArg₂ (· * ·) (ofSubtype_swap_eq x y) (ofSubtype_swap_eq y z)
    obtain ⟨i, hi⟩ := hc x x.property y y.property
    obtain ⟨j, hj⟩ := hc y y.property z z.property
    obtain ⟨k, hk⟩ := hm i j
    have hmem := H.mul_mem hi hj
    rw [(comm j x y).symm.mul_mul_mul_comm, hk, ← hfac] at hmem
    have hcom : Commute (f k) (emb c) := hfac ▸ (comm k x y).mul_right (comm k y z)
    have hfour := H.pow_mem hmem 4
    have htwo : f k ^ 2 = 1 := by rw [pow_two, hs]
    have hthree : emb c ^ 3 = 1 := by
      rw [← map_pow, ← ht.orderOf, pow_orderOf_eq_one, map_one]
    rwa [hcom.mul_pow, show f k ^ 4 = 1 by rw [show 4 = 2 * 2 by decide, pow_mul, htwo, one_pow],
      one_mul, show emb c ^ 4 = emb c by rw [pow_succ, hthree, one_mul]] at hfour
  have hg : g ∈ emb.range := by
    apply mem_range_ofSubtype_iff.mpr
    intro x hx hr
    exact mem_support.mp hx (hfix x hr)
  obtain ⟨c, rfl⟩ := hg
  apply evenFromThree (H.comap emb) hthree c
  exact (sign_ofSubtype c).symm.trans he

private theorem solve (s : ℕ) (H : Subgroup (Perm (Fin m))) (hidx : H.index ≤ s) :
    ∃ R : Finset (Fin m), R.card ≤ 2 * Nat.log 2 s ∧
      ∀ g : Perm (Fin m), (∀ r ∈ R, g r = r) → sign g = 1 → g ∈ H := by
  classical
  let t := Nat.findGreatest (Family H) (Nat.log 2 H.index)
  have ht : Family H t := Nat.findGreatest_spec (Nat.zero_le _) (emptyFamily H)
  have hmax : ¬ Family H (t + 1) := by
    intro h
    have := Nat.le_findGreatest (rankBound h) h
    change t + 1 ≤ t at this
    omega
  obtain ⟨R, ι, f, hr, hc, hi, hf, hs, hm⟩ := ht
  refine ⟨R, hr.trans (Nat.mul_le_mul_left 2 ?_), finishFamily f hf hs hm ?_⟩
  · exact (Nat.findGreatest_le _).trans (Nat.log_mono_right hidx)
  · intro x hx y hy
    have hn : ¬ ∀ i j, (f i : Perm (Fin m) ⧸ H) ≠ ↑(swap x y * f j) :=
      fun hd => hmax (extendFamily f hr hc hi hf hs hm x y hx hy hd)
    push Not at hn
    obtain ⟨i, j, hij⟩ := hn
    have hh := QuotientGroup.eq.mp hij
    obtain ⟨k, hk⟩ := hm i j
    refine ⟨k, ?_⟩
    have hcomm : f j * swap x y = swap x y * f j := by
      rw [mul_swap_eq_swap_mul, hf j x hx, hf j y hy]
    rwa [inv_eq_of_mul_eq_one_left (hs i), ← hcomm, ← mul_assoc, hk] at hh

end PEqualNP.Outside.L_meta_171410

theorem PEqualNP.Outside.L_meta_171410 : ∀ (m s : ℕ) (H : Subgroup (Equiv.Perm (Fin m))), H.index ≤ s →
  ∃ R : Finset (Fin m), R.card ≤ 2 * Nat.log 2 s ∧
    ∀ g : Equiv.Perm (Fin m), (∀ r ∈ R, g r = r) → Equiv.Perm.sign g = 1 → g ∈ H := by
  exact fun _ s H => L_meta_171410.solve s H
