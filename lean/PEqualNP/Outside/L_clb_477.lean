import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_477

theorem base_mono {a b : ℕ} (hab : a ≤ b) (n : ℕ) :
    a ^ n ≤ b ^ n := by
  induction n with
  | zero => simp only [pow_zero, le_refl]
  | succ n ih =>
    simpa only [pow_succ] using Nat.mul_le_mul ih hab

theorem exp_mono {a b : ℕ} (hab : a ≤ b) :
    (2 : ℕ) ^ a ≤ 2 ^ b := by
  induction hab with
  | refl => exact le_rfl
  | step h ih =>
    rw [pow_succ]
    omega

theorem log_lower {n : ℕ} (hn : 0 < n) :
    2 ^ Nat.log 2 n ≤ n := by
  apply Nat.pow_log_le_self <;> omega

theorem log_upper (n : ℕ) :
    n < 2 ^ (Nat.log 2 n + 1) := by
  apply Nat.lt_pow_succ_log_self <;> decide

theorem rounded (x y : ℕ) (hy : 36 ≤ y) (hxy : x ≤ 2 * y) :
    2 ≤ max 2 ((x + 9) / 9) ∧
    4 * max 2 ((x + 9) / 9) ≤ y ∧
    x + 1 ≤ 9 * max 2 ((x + 9) / 9) := by
  rcases le_total ((x + 9) / 9) 2 with h | h
  · rw [max_eq_left h]
    exact ⟨by omega, by omega, by omega⟩
  · rw [max_eq_right h]
    exact ⟨by omega, by omega, by omega⟩

theorem denominator_bound (k l p g d s : ℕ)
    (hk : k ≤ 2 * l ^ 2 * p) (hl : 4 * l ≤ g * p)
    (hp : p ≤ d * s) :
    512 * (4 * k * l ^ 4 * s ^ 2) ≤ g ^ 6 * d ^ 7 * s ^ 9 := by
  have hld : 4 * l ≤ g * (d * s) :=
    hl.trans (Nat.mul_le_mul_left g hp)
  calc
    512 * (4 * k * l ^ 4 * s ^ 2)
        ≤ 512 * (4 * (2 * l ^ 2 * p) * l ^ 4 * s ^ 2) := by
          exact Nat.mul_le_mul_left 512
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
              (Nat.mul_le_mul_left 4 hk)))
    _ = (4 * l) ^ 6 * p * s ^ 2 := by ring
    _ ≤ (g * (d * s)) ^ 6 * (d * s) * s ^ 2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (base_mono hld 6) hp)
    _ = g ^ 6 * d ^ 7 * s ^ 9 := by ring

theorem pair_bound (n p g : ℕ) (hp : 1 ≤ p) (hn : n ≤ 2 ^ p) :
    (n * (n - 1) / 2) ^ g ≤ 2 ^ (g * (2 * p - 1)) := by
  have hsplit : p + p = (2 * p - 1) + 1 := by omega
  have hprod : n * (n - 1) ≤ 2 ^ (2 * p - 1) * 2 := calc
    n * (n - 1) ≤ 2 ^ p * 2 ^ p :=
      Nat.mul_le_mul hn ((Nat.sub_le n 1).trans hn)
    _ = 2 ^ (p + p) := (pow_add (2 : ℕ) p p).symm
    _ = 2 ^ (2 * p - 1) * 2 := by rw [hsplit, pow_succ]
  have hhalf : n * (n - 1) / 2 ≤ 2 ^ (2 * p - 1) := by omega
  calc
    (n * (n - 1) / 2) ^ g ≤ (2 ^ (2 * p - 1)) ^ g :=
      base_mono hhalf g
    _ = 2 ^ (g * (2 * p - 1)) := by
      rw [← pow_mul, Nat.mul_comm (2 * p - 1) g]

theorem twice_le_pow (n : ℕ) : 2 * n ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      decide
    · rw [pow_succ]
      omega

end PEqualNP.Outside.L_clb_477

theorem PEqualNP.Outside.L_clb_477 :
∀ d g e : ℕ, 2 ≤ d → 1 ≤ g → g ^ 6 * d ^ 7 * (e + 1) ^ 9 ≤ 2 ^ e → 36 ≤ g * (d * e + 2) →
  ∀ q q' : ℕ, Nat.log 2 q = e → Nat.Prime q' → Nat.log 2 q' = (d - 1) * e → q ≤ q' →
  let Lp := d * e + 2
  let l := max 2 ((g * (2 * Lp - 1) + 9) / 9)
  let c := l * (l - 1)
  let k := 2 * c * Lp + 2
  let T := 2 * ((d - 1) * e) - 2
  Nat.Prime q' ∧ q ≤ q' ∧ 2 ≤ l ∧ l * (l - 1) ≤ c ∧
  2 * c * (k * (Nat.log 2 (q * q') + 1) + 3) ≤ k * (k - 1) ∧
  2 ^ (T + 2) ≤ q' ^ 2 ∧
  (q * q' * (q * q' - 1) / 2) ^ g + 2 * T + 3 < (q / (4 * k * l ^ 4 * (Nat.log 2 q + 1) ^ 2)) ^ l := by
  intro d g e hd hg hsize hscale q q' he hprime he' hqq
  let Lp := d * e + 2
  let r := (d - 1) * e
  let x := g * (2 * Lp - 1)
  let l := max 2 ((x + 9) / 9)
  let c := l * (l - 1)
  let k := 2 * c * Lp + 2
  let T := 2 * r - 2

  have hepos : 0 < e := by
    by_contra h
    have he0 : e = 0 := by omega
    have hlow :
        1 ^ 6 * 2 ^ 7 * (e + 1) ^ 9 ≤ g ^ 6 * d ^ 7 * (e + 1) ^ 9 :=
      Nat.mul_le_mul_right _
        (Nat.mul_le_mul (PEqualNP.Outside.L_clb_477.base_mono hg 6)
          (PEqualNP.Outside.L_clb_477.base_mono hd 7))
    have himp := hlow.trans hsize
    rw [he0] at himp
    norm_num at himp
  have hqpos : 0 < q := by
    by_contra h
    have hq0 : q = 0 := by omega
    have hz : Nat.log 2 q = 0 := by rw [hq0] <;> decide
    omega
  have hdepos : 0 < d * e := Nat.mul_pos (by omega) hepos
  have hLp3 : 3 ≤ Lp := by
    dsimp only [Lp]
    omega
  have hrpos : 0 < r := Nat.mul_pos (by omega : 0 < d - 1) hepos
  have hdrec : d - 1 + 1 = d := by omega
  have hrsum : r + e = d * e := calc
    r + e = (d - 1 + 1) * e := by dsimp only [r]; ring
    _ = d * e := by rw [hdrec]

  have hqlo : 2 ^ e ≤ q := by
    simpa only [he] using PEqualNP.Outside.L_clb_477.log_lower hqpos
  have hq'lo : 2 ^ r ≤ q' := by
    simpa only [r, he'] using PEqualNP.Outside.L_clb_477.log_lower hprime.pos
  have hqhi : q < 2 ^ (e + 1) := by
    simpa only [he] using PEqualNP.Outside.L_clb_477.log_upper q
  have hq'hi : q' < 2 ^ (r + 1) := by
    simpa only [r, he'] using PEqualNP.Outside.L_clb_477.log_upper q'
  have hexps : (e + 1) + (r + 1) = Lp := by
    dsimp only [Lp]
    omega
  have hNlt : q * q' < 2 ^ Lp := calc
    q * q' < 2 ^ (e + 1) * q' :=
      Nat.mul_lt_mul_of_pos_right hqhi hprime.pos
    _ ≤ 2 ^ (e + 1) * 2 ^ (r + 1) :=
      Nat.mul_le_mul_left _ hq'hi.le
    _ = 2 ^ Lp := by rw [← pow_add, hexps]
  have hNpos : 0 < q * q' := Nat.mul_pos hqpos hprime.pos
  have hlogN : Nat.log 2 (q * q') + 1 ≤ Lp := by
    by_contra h
    have hge : Lp ≤ Nat.log 2 (q * q') := by omega
    have hbad := (PEqualNP.Outside.L_clb_477.exp_mono hge).trans
      (PEqualNP.Outside.L_clb_477.log_lower hNpos)
    omega

  have hxup : x ≤ 2 * (g * Lp) := calc
    x ≤ g * (2 * Lp) := Nat.mul_le_mul_left g (Nat.sub_le _ 1)
    _ = 2 * (g * Lp) := by ring
  obtain ⟨hl2, hl4, hxl⟩ :=
    PEqualNP.Outside.L_clb_477.rounded x (g * Lp) hscale hxup
  change 2 ≤ l at hl2
  change 4 * l ≤ g * Lp at hl4
  change x + 1 ≤ 9 * l at hxl

  refine ⟨hprime, hqq, hl2, le_rfl, ?_, ?_, ?_⟩
  · change 2 * c * (k * (Nat.log 2 (q * q') + 1) + 3) ≤ k * (k - 1)
    have hkpred : k - 1 = 2 * c * Lp + 1 := by
      dsimp only [k]
      omega
    have hsix : 6 * c ≤ k := calc
      6 * c = (2 * c) * 3 := by ring
      _ ≤ (2 * c) * Lp := Nat.mul_le_mul_left _ hLp3
      _ ≤ k := by dsimp only [k]; omega
    calc
      2 * c * (k * (Nat.log 2 (q * q') + 1) + 3)
          ≤ 2 * c * (k * Lp + 3) :=
            Nat.mul_le_mul_left _
              (Nat.add_le_add_right (Nat.mul_le_mul_left k hlogN) 3)
      _ = k * (2 * c * Lp) + 6 * c := by ring
      _ ≤ k * (2 * c * Lp) + k := Nat.add_le_add_left hsix _
      _ = k * (k - 1) := by rw [hkpred]; ring
  · change 2 ^ (T + 2) ≤ q' ^ 2
    have hT : T + 2 = r + r := by
      dsimp only [T]
      omega
    rw [hT, pow_add, pow_two]
    exact Nat.mul_le_mul hq'lo hq'lo
  · change (q * q' * (q * q' - 1) / 2) ^ g + 2 * T + 3 <
        (q / (4 * k * l ^ 4 * (Nat.log 2 q + 1) ^ 2)) ^ l
    rw [he]
    have hlpred : l - 1 + 1 = l := by omega
    have hc : c + l = l ^ 2 := calc
      c + l = l * (l - 1 + 1) := by dsimp only [c]; ring
      _ = l ^ 2 := by rw [hlpred, pow_two]
    have hlp : 0 < l * Lp := Nat.mul_pos (by omega) (by omega)
    have hkupper : k ≤ 2 * l ^ 2 * Lp := by
      dsimp only [k]
      rw [← hc]
      nlinarith only [hlp]
    have hLpupper : Lp ≤ d * (e + 1) := by
      dsimp only [Lp]
      rw [Nat.mul_add, Nat.mul_one]
      omega
    let D := 4 * k * l ^ 4 * (e + 1) ^ 2
    have hD : 512 * D ≤ g ^ 6 * d ^ 7 * (e + 1) ^ 9 :=
      PEqualNP.Outside.L_clb_477.denominator_bound
        k l Lp g d (e + 1) hkupper hl4 hLpupper
    have hkpos : 0 < k := by dsimp only [k]; omega
    have hlpos : 0 < l := by omega
    have hDpos : 0 < D := by
      dsimp only [D]
      positivity
    have hdiv : 512 ≤ q / D :=
      (Nat.le_div_iff_mul_le hDpos).2 (hD.trans (hsize.trans hqlo))

    have hpairs : (q * q' * (q * q' - 1) / 2) ^ g ≤ 2 ^ x :=
      PEqualNP.Outside.L_clb_477.pair_bound (q * q') Lp g (by omega) hNlt.le
    have hxlow : 2 * Lp - 1 ≤ x := by
      simpa only [x, one_mul] using Nat.mul_le_mul_right (2 * Lp - 1) hg
    have hLpval : Lp = d * e + 2 := rfl
    have htailSmall : 2 * T + 3 < 2 * x := by
      dsimp only [T]
      omega
    have htail : 2 * T + 3 < 2 ^ x :=
      lt_of_lt_of_le htailSmall (PEqualNP.Outside.L_clb_477.twice_le_pow x)
    calc
      (q * q' * (q * q' - 1) / 2) ^ g + 2 * T + 3 < 2 ^ x * 2 := by
        omega
      _ = 2 ^ (x + 1) := (pow_succ (2 : ℕ) x).symm
      _ ≤ 2 ^ (9 * l) := PEqualNP.Outside.L_clb_477.exp_mono hxl
      _ = 512 ^ l := by rw [pow_mul] <;> norm_num
      _ ≤ (q / D) ^ l := PEqualNP.Outside.L_clb_477.base_mono hdiv l
