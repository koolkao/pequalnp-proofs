import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25563
open UniformTemplate

private def digit (c i : ℕ) := dig 3 c (i + 1)

private theorem digit_lt (c i : ℕ) : digit c i < 3 := Nat.mod_lt _ (by decide)

private theorem digit_zero (c : ℕ) : digit c 0 = c % 3 := by simp [digit, dig]

private theorem digit_succ (c i : ℕ) : digit c (i+1) = digit (c/3) i := by
  simp [digit, dig, pow_succ', Nat.div_div_eq_div_mul]

private def Proper (n m c : ℕ) :=
  ∀ u v : ℕ, u < n → v < n → adj m u v = true → digit c u ≠ digit c v

private theorem colors (n m : ℕ) : threeCol n m = true ↔ ∃ c < 3^n, Proper n m c := by
  simp only [threeCol, List.any_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true',
    Bool.and_eq_false_iff, beq_eq_false_iff_ne, Proper, digit]
  constructor
  · rintro ⟨c,hc,h⟩
    refine ⟨c,hc,?_⟩
    intro u v hu hv he
    exact (h u hu v hv).resolve_left (by simp [he])
  · rintro ⟨c,hc,h⟩
    refine ⟨c,hc,?_⟩
    intro u hu v hv
    cases he : adj m u v with
    | false => exact Or.inl rfl
    | true => exact Or.inr (h u v hu hv he)

private theorem encode (k : ℕ) (f : ℕ → Fin 3)
    (ht : f (k+1) = 0) (hp : (f k).val ≤ 1) :
    ∃ c < 2*3^k, ∀ i < k+2, digit c i = (f i).val := by
  induction k generalizing f with
  | zero =>
    refine ⟨(f 0).val, by simpa using Nat.lt_succ_of_le hp, ?_⟩
    intro i hi
    interval_cases i
    · rw [digit_zero, Nat.mod_eq_of_lt (f 0).isLt]
    · rw [digit_succ, Nat.div_eq_of_lt (f 0).isLt, digit_zero, ht]
      rfl
  | succ k ih =>
    obtain ⟨c,hc,h⟩ := ih (fun i => f (i+1)) ht hp
    refine ⟨(f 0).val + 3*c, ?_, ?_⟩
    · rw [pow_succ]
      have := (f 0).isLt
      omega
    · intro i hi
      cases i with
      | zero => rw [digit_zero, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (f 0).isLt]
      | succ i =>
        rw [digit_succ, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (f 0).isLt,
          Nat.zero_add]
        exact h i (by omega)

private theorem recolor : ∀ a b : Fin 3, ∃ f : Fin 3 → Fin 3,
    Function.Injective f ∧ f a = 0 ∧ (f b).val ≤ 1 := by decide

private theorem upper (k m : ℕ) (hm : threeCol (k+2) m = true) :
    ∃ c < 2*3^k, Proper (k+2) m c := by
  obtain ⟨c,_,h⟩ := (colors _ _).mp hm
  let g (i : ℕ) : Fin 3 := ⟨digit c i, digit_lt c i⟩
  obtain ⟨f,hf,ht,hp⟩ := recolor (g (k+1)) (g k)
  obtain ⟨d,hd,he⟩ := encode k (fun i => f (g i)) ht hp
  refine ⟨d,hd,?_⟩
  intro u v hu hv huv eq
  rw [he u hu, he v hv] at eq
  exact h u v hu hv huv (congrArg Fin.val (hf (Fin.ext eq)))
private theorem mask_bits (k : Nat) (p : Nat → Bool) (i : Nat) :
    (maskOf k p).testBit i = true ↔ i < k ∧ p i = true := by
  induction k with
  | zero => simp [maskOf]
  | succ k ih =>
    simp only [maskOf, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at *
    split <;> rename_i h
    · rw [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
      simp only [Bool.or_eq_true, decide_eq_true_eq, ih]
      by_cases he : k = i
      · subst i
        simp [h]
      · constructor
        · rintro (⟨hk,hp⟩ | heq)
          · exact ⟨by omega,hp⟩
          · omega
        · rintro ⟨hk,hp⟩
          exact Or.inl ⟨by omega,hp⟩
    · rw [ih]
      have ne : i = k → p i ≠ true := fun he => he ▸ h
      grind

private def tri (m : ℕ) := m * (m-1) / 2

private theorem tri_succ (m : ℕ) : tri (m+1) = tri m + m := by
  simp only [tri, ← Nat.choose_two_right, Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]

private theorem tri_mono {a b : ℕ} (h : a ≤ b) : tri a ≤ tri b := by
  simpa only [tri, ← Nat.choose_two_right] using Nat.choose_le_choose 2 h

private def graph (k : ℕ) := maskOf (tri (k+2)) fun i => decide (tri k ≤ i)

private theorem edge (k u v : ℕ) (hu : u < k+2) (hv : v < k+2) :
    adj (graph k) u v = true ↔ u ≠ v ∧ k ≤ max u v := by
  simp only [adj, graph, Bool.and_eq_true, bne_iff_ne, mask_bits, decide_eq_true_eq]
  apply and_congr_right
  intro huv
  let a := min u v
  let b := max u v
  have hab : a < b := by dsimp [a,b]; omega
  have hb : b < k+2 := by dsimp [b]; omega
  change tri b + a < tri (k+2) ∧ tri k ≤ tri b + a ↔ k ≤ b
  have hlt : tri b + a < tri (b+1) := by rw [tri_succ]; omega
  have hmax := tri_mono (show b+1 ≤ k+2 by omega)
  constructor
  · intro h
    by_contra! h'
    have := tri_mono (show b+1 ≤ k by omega)
    omega
  · intro h
    have := tri_mono h
    omega

private def witnessColor (k i : ℕ) : Fin 3 :=
  if i = k+1 then 0 else if i = k then 1 else 2

private theorem graph_color (k : ℕ) : threeCol (k+2) (graph k) = true := by
  obtain ⟨c,hc,he⟩ := encode k (witnessColor k) (by simp [witnessColor])
    (by simp [witnessColor])
  apply (colors _ _).mpr
  refine ⟨c, ?_, ?_⟩
  · rw [pow_succ, pow_succ]
    omega
  · intro u v hu hv huv
    obtain ⟨hne,hmax⟩ := (edge k u v hu hv).mp huv
    rw [he u hu, he v hv]
    simp only [witnessColor]
    repeat' split
    all_goals first | decide | omega

private theorem lower_digits (k c : ℕ) (hk : digit c k = 1)
    (h : ∀ i < k, digit c i = 2) : 2*3^k ≤ c+1 := by
  induction k generalizing c with
  | zero => rw [digit_zero] at hk; simp; omega
  | succ k ih =>
    rw [digit_succ] at hk
    have hi := ih (c/3) hk (fun i hi => (digit_succ c i) ▸ h (i+1) (by omega))
    have hz := h 0 (by omega)
    rw [digit_zero] at hz
    rw [pow_succ]
    omega

private theorem conflict (k c : ℕ) (hc : c < 2*3^k - 1) :
    ∃ u v : ℕ, u < k+2 ∧ v < k+2 ∧ adj (graph k) u v = true ∧ digit c u = digit c v := by
  by_contra! h
  have ht : digit c (k+1) = 0 := by
    simp only [digit, dig, Nat.add_sub_cancel, pow_succ]
    rw [Nat.div_eq_of_lt (by omega), Nat.zero_mod]
  have hp : digit c k ≤ 1 := by
    have H : c / 3^k < 2 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by omega)
    simpa [digit, dig, Nat.mod_eq_of_lt (show c / 3^k < 3 by omega)] using (show c / 3^k ≤ 1 by omega)
  have diff (u v : ℕ) (hu : u < k+2) (hv : v < k+2) (hne : u ≠ v) (hm : k ≤ max u v) :=
    h u v hu hv ((edge _ _ _ hu hv).mpr ⟨hne,hm⟩)
  have hn := diff k (k+1) (by omega) (by omega) (by omega) (by omega)
  have hp' : digit c k = 1 := by omega
  have hl := lower_digits k c hp' (by
    intro i hi
    have := diff i k (by omega) (by omega) (by omega) (by omega)
    have := diff i (k+1) (by omega) (by omega) (by omega) (by omega)
    have := digit_lt c i
    omega)
  omega

end PEqualNP.Outside.L_lib_25563

theorem PEqualNP.Outside.L_lib_25563 : ∀ n : ℕ, 2 ≤ n →
  (∀ m : ℕ, PEqualNP.UniformTemplate.threeCol n m = true →
    ∃ c : ℕ, c < 2 * 3 ^ (n - 2) ∧ ∀ u v : ℕ, u < n → v < n →
      PEqualNP.UniformTemplate.adj m u v = true →
      PEqualNP.UniformTemplate.dig 3 c (u + 1) ≠ PEqualNP.UniformTemplate.dig 3 c (v + 1)) ∧
  ∃ m : ℕ, PEqualNP.UniformTemplate.threeCol n m = true ∧
    ∀ c : ℕ, c < 2 * 3 ^ (n - 2) - 1 → ∃ u v : ℕ, u < n ∧ v < n ∧
      PEqualNP.UniformTemplate.adj m u v = true ∧
      PEqualNP.UniformTemplate.dig 3 c (u + 1) = PEqualNP.UniformTemplate.dig 3 c (v + 1) := by
  intro n hn
  match n with
  | 0 | 1 => omega
  | k+2 =>
    exact ⟨PEqualNP.Outside.L_lib_25563.upper k,
      PEqualNP.Outside.L_lib_25563.graph k, PEqualNP.Outside.L_lib_25563.graph_color k,
      PEqualNP.Outside.L_lib_25563.conflict k⟩
