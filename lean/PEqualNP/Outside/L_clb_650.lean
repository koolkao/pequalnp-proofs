import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_650

private def cnt {k c : ℕ} (x : Fin k → Fin c) (a : Fin c) :=
  ∑ j, if x j = a then 1 else 0

private def pairs {k c : ℕ} (x : Fin k → Fin c) :=
  (Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2 ∧ x p.1 = x p.2)).card

private theorem more {k c : ℕ} (x : Fin (k+1) → Fin c) :
    pairs x = pairs (fun i => x i.castSucc) + cnt (fun i => x i.castSucc) (x (Fin.last k)) := by
  simp only [pairs, Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type, cnt]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.sum_univ_castSucc (fun j => if _ then 1 else 0), Fin.castSucc_lt_castSucc_iff,
    Fin.castSucc_lt_last, true_and, lt_irrefl, false_and, ite_false]
  simp [Finset.sum_add_distrib]
  intro i hi
  exact (not_lt_of_gt (Fin.castSucc_lt_last i) hi).elim

private noncomputable def q (t : ℕ) : ℂ :=
  (1 - Complex.I) * Complex.I ^ t + (1 + Complex.I) * (-Complex.I) ^ t

private theorem qstep (t : ℕ) : q (t+1) = q t * (-1 : ℂ)^t := by
  have h : (-Complex.I)^t * (-1 : ℂ)^t = Complex.I^t := by rw [← mul_pow]; simp
  have g : Complex.I^t * (-1 : ℂ)^t = (-Complex.I)^t := by rw [← mul_pow]; simp
  simp only [q, pow_succ, add_mul, mul_assoc, g, h]
  linear_combination -(Complex.I ^ t + (-Complex.I) ^ t) * Complex.I_mul_I

private theorem phase {k c : ℕ} (x : Fin k → Fin c) :
    (2 : ℂ)^c * (-1 : ℂ)^pairs x = ∏ a, q (cnt x a) := by
  induction k with
  | zero => norm_num [pairs, cnt, q]
  | succ k ih =>
    let y := fun i : Fin k => x i.castSucc
    let b := x (Fin.last k)
    have hc (a : Fin c) : cnt x a = cnt y a + (if b = a then 1 else 0) := by
      exact Fin.sum_univ_castSucc _
    rw [more, pow_add, ← mul_assoc, ih]
    change (∏ a, q (cnt y a)) * (-1 : ℂ)^cnt y b = _
    have hh (a : Fin c) : q (cnt x a) = q (cnt y a) * (if b = a then (-1 : ℂ)^cnt y b else 1) := by
      rw [hc]
      by_cases h : b = a
      · subst a
        simp [qstep]
      · simp [h]
    simp only [hh, Finset.prod_mul_distrib]
    simp

private noncomputable def w (b : Bool) : ℂ := if b then 1 - Complex.I else 1 + Complex.I

private noncomputable def z (b : Bool) : ℂ := if b then Complex.I else -Complex.I

private def sign (b : Bool) : ℤ := if b then 1 else -1

private theorem regroup {k c : ℕ} (x : Fin k → Fin c) (v : Fin c → ℂ) :
    ∏ a, v a ^ cnt x a = ∏ j, v (x j) := by
  rw [← Finset.prod_fiberwise Finset.univ x (fun j => v (x j))]
  apply Finset.prod_congr rfl
  intro a _
  simp only [cnt, Finset.sum_boole, Nat.cast_id]
  rw [← Finset.prod_const]
  apply Finset.prod_congr rfl
  intro j hj
  rw [(Finset.mem_filter.mp hj).2]

private theorem expandPhase {k c : ℕ} (x : Fin k → Fin c) :
    (2 : ℂ)^c * (-1 : ℂ)^pairs x =
    ∑ s : Fin c → Bool, (∏ a, w (s a)) * ∏ j, z (s (x j)) := by
  rw [phase]
  have h (t : ℕ) : q t = ∑ b : Bool, w b * z b ^ t := by rw [Fintype.sum_bool]; rfl
  simp only [h, Fintype.prod_sum, Finset.prod_mul_distrib, regroup]

private theorem total {m n c : ℕ} (φ : Fin m → Fin c) :
    (2 : ℂ)^c * ∑ χ : Fin n → Fin c, (-1 : ℂ)^pairs (Fin.append φ χ) =
    ∑ s : Fin c → Bool, ((∏ a, w (s a)) * ∏ j, z (s (φ j))) * (∑ a, z (s a))^n := by
  rw [Finset.mul_sum]
  simp only [expandPhase, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [Fintype.sum_pow, Finset.mul_sum]
  simp only [mul_assoc]

private theorem nw (b : Bool) : ‖w b‖ = Real.sqrt 2 := by
  cases b <;> norm_num [w, Complex.norm_def, Complex.normSq_apply]

private theorem nz (b : Bool) : ‖z b‖ = 1 := by cases b <;> simp [z]

private theorem nzs {c : ℕ} (s : Fin c → Bool) :
    ‖∑ a, z (s a)‖ = |((∑ a, sign (s a) : ℤ) : ℝ)| := by
  have hz (b : Bool) : z b = Complex.I * (sign b : ℂ) := by cases b <;> simp [z, sign]
  simp only [hz, ← Finset.mul_sum, ← Int.cast_sum, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_intCast]

private theorem bound {m n c : ℕ} (φ : Fin m → Fin c) :
    (2 : ℤ)^c * (∑ χ : Fin n → Fin c, (-1 : ℤ)^pairs (Fin.append φ χ))^2 ≤
      (∑ s : Fin c → Bool, |∑ a, sign (s a)|^n)^2 := by
  let A := ∑ χ : Fin n → Fin c, (-1 : ℤ)^pairs (Fin.append φ χ)
  let B := ∑ s : Fin c → Bool, |∑ a, sign (s a)|^n
  have h := norm_sum_le Finset.univ (fun s : Fin c → Bool =>
    ((∏ a, w (s a)) * ∏ j, z (s (φ j))) * (∑ a, z (s a))^n)
  rw [← total φ] at h
  have ha : (∑ χ : Fin n → Fin c, (-1 : ℂ)^pairs (Fin.append φ χ)) = (A : ℂ) := by
    simp [A]
  rw [ha] at h
  simp only [norm_mul, norm_pow, Complex.norm_intCast, norm_prod, nw, nz, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, one_pow, mul_one, nzs, ← Finset.mul_sum] at h
  have hb : (∑ s : Fin c → Bool, |((∑ a, sign (s a) : ℤ) : ℝ)|^n) = (B : ℝ) := by
    simp [B]
  rw [hb] at h
  have hreal : (2 : ℝ)^c * |(A : ℝ)| ≤ (Real.sqrt 2)^c * (B : ℝ) := by
    simpa using h
  have hh := pow_le_pow_left₀ (by positivity : 0 ≤ (2 : ℝ)^c * |(A : ℝ)|) hreal 2
  rw [mul_pow, mul_pow, sq_abs, pow_right_comm (Real.sqrt 2), Real.sq_sqrt (by norm_num)] at hh
  rw [pow_two, mul_assoc] at hh
  have hr := (mul_le_mul_iff_right₀ (by positivity : 0 < (2 : ℝ)^c)).mp hh
  change (2 : ℤ)^c * A^2 ≤ B^2
  exact_mod_cast hr

end PEqualNP.Outside.L_clb_650

theorem PEqualNP.Outside.L_clb_650 : ∀ (m n c : ℕ) (φ : Fin m → Fin c),
  2 ^ c * (∑ χ : Fin n → Fin c, (-1 : ℤ) ^ (Finset.univ.filter (fun p : Fin (m + n) × Fin (m + n) =>
      p.1 < p.2 ∧ Fin.append φ χ p.1 = Fin.append φ χ p.2)).card) ^ 2 ≤
    (∑ σ : Fin c → Bool, |∑ i : Fin c, (if σ i then (1 : ℤ) else -1)| ^ n) ^ 2 := by
  exact fun _ _ _ φ => PEqualNP.Outside.L_clb_650.bound φ
