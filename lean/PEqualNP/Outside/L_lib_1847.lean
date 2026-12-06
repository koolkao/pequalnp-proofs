import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1847_aux

def tail (m q k : ℕ) : ℕ → ℕ
  | 0 => m.choose k
  | d+1 => m.choose k * q^(d+1) + tail m q (k+1) d

theorem expansion (m q k d : ℕ) :
    tail m q k d = ∑ i ∈ Finset.range (d+1), m.choose (k+i) * q^(d-i) := by
  induction d generalizing k with
  | zero => simp [tail]
  | succ d ih =>
    rw [tail, Finset.sum_range_succ', ih]
    simp [add_comm, add_left_comm]

theorem full (m q : ℕ) : (q+1)^m = tail m q 0 m := by
  rw [expansion, add_comm q, add_pow]
  simp [mul_comm]

theorem coeff (m b a : ℕ) (hm : 3 ≤ m) (hb : b = m / 3) (ha : a = m.choose 2)
    (k : ℕ) : m.choose (k+3) ≤ a*b^(k+1) := by
  induction k with
  | zero =>
    have h := Nat.choose_succ_right_eq m 2
    have h' : m-2 ≤ 3*b := by omega
    simp only [Nat.zero_add, pow_one]
    subst a
    nlinarith [Nat.mul_le_mul_left (m.choose 2) h']
  | succ k ih =>
    have h := Nat.choose_succ_right_eq m (k+3)
    have h' : m-(k+3) ≤ 4*b := by omega
    have hc : m.choose (k+3+1) ≤ m.choose (k+3)*b := by
      nlinarith [Nat.mul_le_mul_left (m.choose (k+3)) h',
        Nat.zero_le (m.choose (k+3+1) * k)]
    rw [pow_succ b (k+1), ← mul_assoc]
    exact hc.trans (Nat.mul_le_mul_right b ih)

theorem bound (m q a b : ℕ) (hb : 0 < b) (hq : a+b ≤ q)
    (hc : ∀ k, m.choose (k+3) ≤ a*b^(k+1)) (k d : ℕ) :
    tail m q (k+3) d < b^(k+1)*q^(d+1) := by
  induction d generalizing k with
  | zero =>
    change m.choose (k+3) < b^(k+1)*q^1
    rw [pow_one]
    have := Nat.mul_le_mul_left (b^(k+1)) hq
    nlinarith [hc k, Nat.mul_pos (Nat.pow_pos hb : 0 < b^(k+1)) hb]
  | succ d ih =>
    rw [tail]
    have h := ih (k+1)
    rw [pow_succ b (k+1)] at h
    have h1 := Nat.mul_le_mul_right (q^(d+1)) (hc k)
    have h2 := Nat.mul_le_mul_left (b^(k+1)*q^(d+1)) hq
    rw [pow_succ q (d+1)]
    nlinarith


theorem lower (m q k d : ℕ) : m.choose k * q^d ≤ tail m q k d := by
  cases d <;> simp [tail]

theorem below (d q : ℕ) (hq : q < (d+3).choose 2 + (d+3)/3) :
    q*q ≤ (d+3).choose 2*q + (d+3).choose 3 := by
  let a := (d+3).choose 2
  let b := d/3
  have hb : 3*b ≤ d := by dsimp [b]; omega
  have hq' : q ≤ a+b := by dsimp [a,b]; omega
  have h2 := Nat.choose_succ_right_eq (d+3) 1
  have h3 := Nat.choose_succ_right_eq (d+3) 2
  change a*2 = (d+3).choose 1 * (d+2) at h2
  rw [Nat.choose_one_right] at h2
  change (d+3).choose 3 * 3 = a*(d+1) at h3
  have ha : 3*b*b ≤ a := by
    nlinarith [Nat.mul_self_le_mul_self hb]
  change q*q ≤ a*q + (d+3).choose 3
  nlinarith [Nat.mul_le_mul_left q hq', Nat.mul_le_mul_left b hq',
    Nat.mul_le_mul_left a hb]

end PEqualNP.Outside.L_lib_1847_aux

theorem PEqualNP.Outside.L_lib_1847 :
∀ m q : ℕ, 3 ≤ m → 0 < q →
  ((q + 1)^m < q^m + (m + 1) * q^(m - 1) ↔ m.choose 2 + m / 3 ≤ q) := by
  intro m q hm hq
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm 3 d]
  have hh := L_lib_1847_aux.full (d+3) q
  simp only [L_lib_1847_aux.tail, Nat.choose_zero_right, Nat.choose_one_right,
    one_mul, Nat.reduceAdd] at hh
  change (q+1)^(d+3) < q^(d+3) + (d+3+1)*q^(d+2) ↔ _
  rw [hh]
  constructor
  · intro h
    by_contra! hf
    have h0 := L_lib_1847_aux.below d q hf
    have h1 := L_lib_1847_aux.lower (d+3) q 3 d
    have h2 := Nat.mul_le_mul_right (q^d) h0
    simp only [pow_succ] at h
    nlinarith
  · intro h
    have hb : 0 < (d+3)/3 := by omega
    have h1 := L_lib_1847_aux.bound (d+3) q _ _ hb h
      (L_lib_1847_aux.coeff (d+3) _ _ (by omega) rfl rfl) 0 d
    change L_lib_1847_aux.tail (d+3) q 3 d < ((d+3)/3)^1*q^(d+1) at h1
    rw [pow_one] at h1
    have h2 := Nat.mul_le_mul_right (q^(d+1)) h
    simp only [pow_succ] at *
    nlinarith
