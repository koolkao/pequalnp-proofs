import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_713

noncomputable def T (k : ℕ) := Nat.ceil ((k : ℝ) * Real.logb 2 ((k ^ 2 : ℕ) : ℝ)) + 2

noncomputable def A (k : ℕ) := Nat.ceil ((241 / 100 : ℝ) * (((k * k ^ 2 : ℕ) : ℝ) *
    Real.logb 2 ((k - 1 : ℕ) : ℝ) + Real.logb 2 (T k : ℝ) + 1))

private theorem logs (k : ℕ) (hk : 131072 ≤ k) :
    T k ≤ k ^ 2 ∧ A k ≤ k ^ 4 ∧
    8 * ((k - 1 : ℕ) : ℝ) * Real.log (3 * (k : ℝ) * ((k - 1 : ℕ) : ℝ)) ≤
      ((k ^ 2 : ℕ) : ℝ) := by
  have hk' : (131072 : ℝ) ≤ k := by exact_mod_cast hk
  have kp : 0 < (k : ℝ) := by linarith
  have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hlog : Real.log k ≤ (k : ℝ) / 128 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (k : ℝ) / 256 by positivity)
    rw [Real.log_div (ne_of_gt kp) (by norm_num)] at h
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 256 by norm_num)]
  have hbase : 1 / 2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (1 : ℝ) / 2 by norm_num)
    rw [Real.log_div one_ne_zero (by norm_num), Real.log_one] at h
    linarith
  have h2 : Real.logb 2 ((k ^ 2 : ℕ) : ℝ) ≤ (k : ℝ) / 16 := by
    rw [Nat.cast_pow, Real.logb, Real.log_pow, div_le_iff₀ (by linarith)]
    norm_num
    nlinarith [mul_le_mul_of_nonneg_left hbase kp.le]
  have ht : T k ≤ k ^ 2 := by
    unfold T
    have hsq : 2 ≤ k ^ 2 := by nlinarith
    suffices Nat.ceil ((k : ℝ) * Real.logb 2 ((k ^ 2 : ℕ) : ℝ)) ≤ k ^ 2 - 2 by omega
    apply Nat.ceil_le.mpr
    rw [Nat.cast_sub hsq]
    push_cast at h2 ⊢
    calc
      _ ≤ (k : ℝ) * (k / 16) := mul_le_mul_of_nonneg_left h2 kp.le
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hk' kp.le]
  have hlower : Real.logb 2 ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) / 16 := by
    apply le_trans _ h2
    apply Real.logb_le_logb_of_le (by norm_num)
    · rw [hsub]
      linarith
    · exact_mod_cast (show k - 1 ≤ k ^ 2 by nlinarith [Nat.sub_le k 1])
  have hT : Real.logb 2 (T k : ℝ) ≤ (k : ℝ) / 16 := by
    apply le_trans _ h2
    apply Real.logb_le_logb_of_le (by norm_num)
    · exact_mod_cast (show 0 < T k by unfold T; omega)
    · exact_mod_cast ht
  refine ⟨ht, ?_, ?_⟩
  · apply Nat.ceil_le.mpr
    push_cast
    have h3 : (k : ℝ) ≤ (k : ℝ) ^ 3 := by
      exact_mod_cast (Nat.le_pow (a := k) (by decide : 0 < 3))
    nlinarith only [mul_le_mul_of_nonneg_left hlower (show 0 ≤ (k : ℝ) ^ 3 by positivity),
      hT, h3, mul_le_mul_of_nonneg_left h3 kp.le, hk', mul_le_mul_of_nonneg_left hk' kp.le]
  · rw [Nat.cast_pow, hsub]
    have hmono : Real.log (3 * (k : ℝ) * (k - 1)) ≤ Real.log (3 * (k : ℝ) ^ 2) := by
      apply Real.log_le_log
      · have : 0 < (k : ℝ) - 1 := by linarith
        positivity
      · nlinarith
    rw [Real.log_mul (x := 3) (y := (k : ℝ) ^ 2) (by norm_num) (by positivity), Real.log_pow] at hmono
    have hsmall : Real.log (3 * (k : ℝ) * (k - 1)) ≤ (k : ℝ) / 8 := by
      norm_num at hmono
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_left hsmall (show 0 ≤ (k : ℝ) - 1 by linarith)]

private theorem fractionBounds (C k t s M B : ℕ) (hk : 2 ≤ k)
    (hb : B = (C + 3) ^ 2) (hp : 8 * B * 2 ^ t ≤ k)
    (hs : s ≤ k ^ C) (hlarge : 8 * M ^ 2 * B ^ (C + 3) ≤ k) :
    let e := (((C + 3) * (C + 3 - 1) : ℕ) : ℝ) / (2 * ((k - 1 : ℕ) : ℝ))
    (2 : ℝ) ^ t * e ≤ 1 / 8 ∧ (s : ℝ) * (M : ℝ) ^ 2 * 4 ^ t * e ^ (C + 3) ≤ 1 / 8 := by
  dsimp only
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have kp : 0 < (k : ℝ) := by linarith
  have hn : (C + 3) * (C + 3 - 1) ≤ B := by
    rw [hb, pow_two]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have he : (((C + 3) * (C + 3 - 1) : ℕ) : ℝ) / (2 * ((k - 1 : ℕ) : ℝ)) ≤
      (B : ℝ) / k := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    apply (div_le_div_iff₀ (by linarith) kp).mpr
    exact mul_le_mul (by exact_mod_cast hn) (by linarith) kp.le (by positivity)
  have hp' : 8 * (B : ℝ) * 2 ^ t ≤ k := by exact_mod_cast hp
  have hb1 : 1 ≤ B := by rw [hb]; nlinarith
  have ht : 2 ^ t ≤ k := by
    calc
      2 ^ t ≤ (8 * B) * 2 ^ t := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ k := hp
  constructor
  · calc
      _ ≤ (2 : ℝ) ^ t * (B / (k : ℝ)) := by gcongr
      _ ≤ _ := by rw [← mul_div_assoc, div_le_iff₀ kp]; linarith only [hp']
  · have hf : (4 : ℝ) ^ t ≤ (k : ℝ) ^ 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, Nat.mul_comm, pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast ht) 2
    have hs' : (s : ℝ) ≤ (k : ℝ) ^ C := by exact_mod_cast hs
    calc
      _ ≤ (k : ℝ) ^ C * (M : ℝ) ^ 2 * (k : ℝ) ^ 2 * (B / (k : ℝ)) ^ (C + 3) := by gcongr
      _ ≤ _ := by
        rw [div_pow, ← mul_div_assoc, div_le_iff₀ (pow_pos kp _)]
        have hL : 8 * (M : ℝ) ^ 2 * (B : ℝ) ^ (C + 3) ≤ k := by exact_mod_cast hlarge
        have hh := mul_le_mul_of_nonneg_right hL (show 0 ≤ (k : ℝ) ^ (C + 2) by positivity)
        rw [pow_add (k : ℝ) C 2] at hh
        rw [pow_add (k : ℝ) C 3]
        linarith only [hh]

private theorem sizeBound (C k t s M : ℕ) (hk : 2 ≤ k) (hM : 2 * M ≤ k)
    (ha : A k ≤ k ^ 4) (hs : s ≤ k ^ C) (ht : 2 ^ t ≤ k) :
    2 * (A k : ℝ) * ((s : ℝ) * (M : ℝ) ^ 2 * 4 ^ t / ((k ^ 2 : ℕ) : ℝ) ^ (C + 3 + 1)) ≤ 1 := by
  have hf : 4 ^ t ≤ k ^ 2 := by
    rw [show 4 = 2 ^ 2 by decide, ← pow_mul, Nat.mul_comm, pow_mul]
    exact Nat.pow_le_pow_left ht _
  have kp : 0 < k := by omega
  rw [← mul_div_assoc, div_le_iff₀ (by positivity), one_mul]
  have hm2 : 2 * M ^ 2 ≤ k ^ 2 := by
    simpa [pow_two, Nat.mul_assoc] using Nat.mul_le_mul hM (show M ≤ k by omega)
  exact_mod_cast (show 2 * A k * (s * M ^ 2 * 4 ^ t) ≤ (k ^ 2) ^ (C + 3 + 1) by
    calc
      _ = A k * (s * (2 * M ^ 2) * 4 ^ t) := by ring
      _ ≤ k ^ 4 * (k ^ C * k ^ 2 * k ^ 2) := by gcongr
      _ = k ^ (C + 8) := by rw [pow_add]; ring
      _ ≤ (k ^ 2) ^ (C + 3 + 1) := by
        rw [← pow_mul]
        exact Nat.pow_le_pow_right kp (by omega))

private theorem countBound (C Δ k t r M : ℕ) (hM : M ≤ k) (ht : 2 ^ t ≤ k)
    (hr : r ≤ k ^ C) (hc : (C + 3).choose 2 ≤ k) (hT : T k ≤ k ^ 2) (ha : A k ≤ k ^ 4) :
    T k * A k * ((C + 3).choose 2 * (r * M * 2 ^ t * (t + 1)) ^ Δ) ≤ k ^ ((C + 3) * Δ + 7) := by
  have ht' : t + 1 ≤ k := le_trans (Nat.lt_two_pow_self (n := t)) ht
  have hin : r * M * 2 ^ t * (t + 1) ≤ k ^ (C + 3) := by
    calc
      _ ≤ k ^ C * k * k * k := by gcongr
      _ = _ := by rw [pow_add]; ring
  calc
    _ ≤ k ^ 2 * k ^ 4 * (k * (k ^ (C + 3)) ^ Δ) := by gcongr
    _ = _ := by rw [pow_add _ ((C + 3) * Δ), pow_mul]; ring

end PEqualNP.Outside.L_clb_713

theorem PEqualNP.Outside.L_clb_713 : ∀ C Δ : ℕ, ∃ k₁ : ℕ, ∀ (k t r s : ℕ),
  k₁ ≤ k → 1 ≤ t → 8 * (C + 3) ^ 2 * 2 ^ t ≤ k → s ≤ k ^ C → r ≤ k ^ C →
  2 ≤ C + 3 ∧ C + 3 < k ∧
  (2 : ℝ) ^ t * ((((C + 3) * (C + 3 - 1) : ℕ) : ℝ) / (2 * ((k - 1 : ℕ) : ℝ))) ≤ 1 / 8 ∧
  (s : ℝ) * ((Nat.factorial (C + 3) * (C + 3 - 1) ^ (C + 3) : ℕ) : ℝ) ^ 2 * 4 ^ t *
      ((((C + 3) * (C + 3 - 1) : ℕ) : ℝ) / (2 * ((k - 1 : ℕ) : ℝ))) ^ (C + 3) ≤ 1 / 8 ∧
  2 * (Nat.ceil ((241 / 100 : ℝ) * (((k * k ^ 2 : ℕ) : ℝ) * Real.logb 2 ((k - 1 : ℕ) : ℝ) +
        Real.logb 2 ((Nat.ceil ((k : ℝ) * Real.logb 2 ((k ^ 2 : ℕ) : ℝ)) + 2 : ℕ) : ℝ) + 1)) : ℝ) *
      ((s : ℝ) * ((Nat.factorial (C + 3) * (C + 3 - 1) ^ (C + 3) : ℕ) : ℝ) ^ 2 * 4 ^ t /
        ((k ^ 2 : ℕ) : ℝ) ^ (C + 3 + 1)) ≤ 1 ∧
  8 * ((k - 1 : ℕ) : ℝ) * Real.log (3 * (k : ℝ) * ((k - 1 : ℕ) : ℝ)) ≤ ((k ^ 2 : ℕ) : ℝ) ∧
  (Nat.ceil ((k : ℝ) * Real.logb 2 ((k ^ 2 : ℕ) : ℝ)) + 2) *
    Nat.ceil ((241 / 100 : ℝ) * (((k * k ^ 2 : ℕ) : ℝ) * Real.logb 2 ((k - 1 : ℕ) : ℝ) +
      Real.logb 2 ((Nat.ceil ((k : ℝ) * Real.logb 2 ((k ^ 2 : ℕ) : ℝ)) + 2 : ℕ) : ℝ) + 1)) *
    ((C + 3).choose 2 * (r * (Nat.factorial (C + 3) * (C + 3 - 1) ^ (C + 3)) * 2 ^ t * (t + 1)) ^ Δ) ≤
    k ^ ((C + 3) * Δ + 7) := by
  intro C Δ
  let M := Nat.factorial (C + 3) * (C + 3 - 1) ^ (C + 3)
  let B := (C + 3) ^ 2
  refine ⟨131072 + (C + 4) + 2 * M + (C + 3).choose 2 + 8 * M ^ 2 * B ^ (C + 3), ?_⟩
  intro k t r s hk _ hp hs hr
  have hk2 : 2 ≤ k := by omega
  have hM : 2 * M ≤ k := by omega
  have hB : 1 ≤ B := by dsimp [B]; nlinarith
  have ht : 2 ^ t ≤ k := by
    calc
      _ ≤ 8 * B * 2 ^ t := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ _ := hp
  obtain ⟨hT, ha, hlog⟩ := PEqualNP.Outside.L_clb_713.logs k (by omega)
  obtain ⟨h₁, h₂⟩ := PEqualNP.Outside.L_clb_713.fractionBounds C k t s M B hk2 rfl hp hs (by omega)
  exact ⟨by omega, by omega, h₁, h₂,
    PEqualNP.Outside.L_clb_713.sizeBound C k t s M hk2 hM ha hs ht, hlog,
    PEqualNP.Outside.L_clb_713.countBound C Δ k t r M (by omega) ht hr (by omega) hT ha⟩
