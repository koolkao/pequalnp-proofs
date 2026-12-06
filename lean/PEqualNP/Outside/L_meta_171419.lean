import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171419

private def bit (q : ℝ) (a : Bool) := if a = true then q else 1 - q

private def mass {n : ℕ} (q : ℝ) (x : Fin n → Bool) := ∏ i, bit q (x i)

private def supp {n : ℕ} (x : Fin n → Bool) := Finset.univ.filter (fun i => x i = true)

private theorem mass_formula {n : ℕ} (q : ℝ) (x : Fin n → Bool) :
    mass q x = q ^ (supp x).card * (1 - q) ^ (n - (supp x).card) := by
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => x i = true)
  simp only [Finset.card_univ, Fintype.card_fin] at h
  unfold mass bit supp
  rw [Finset.prod_ite]
  simp only [Finset.prod_const]
  congr 2
  omega

private theorem mass_total {n : ℕ} (q : ℝ) : ∑ x : Fin n → Bool, mass q x = 1 := by
  unfold mass
  rw [← Fintype.prod_sum]
  simp [bit]

private def supportEquiv (n : ℕ) : (Fin n → Bool) ≃ Finset (Fin n) where
  toFun := supp
  invFun := fun s i => decide (i ∈ s)
  left_inv := by intro x; funext i; simp [supp]
  right_inv := by intro s; ext i; simp [supp]

private theorem group_weights {n : ℕ} (f : ℕ → ℝ) :
    ∑ x : Fin n → Bool, f (supp x).card =
      ∑ j ∈ Finset.range (n+1), (n.choose j : ℝ) * f j := by
  calc
    _ = ∑ s : Finset (Fin n), f s.card :=
      Fintype.sum_equiv (supportEquiv n) _ _ (by intro x; rfl)
    _ = _ := by
      simpa [nsmul_eq_mul] using
        (Finset.sum_powerset_apply_card f (x := (Finset.univ : Finset (Fin n))))

private theorem half_bound {α : Type} [Fintype α] (s : Finset α) (d : α → ℝ)
    (hz : ∑ x, d x = 0) :
    |∑ x ∈ s, d x| ≤ (1 / 2) * ∑ x, |d x| := by
  classical
  have h := Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => x ∈ s) d
  have ht := Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => x ∈ s) (fun x => |d x|)
  have he : Finset.univ.filter (fun x => x ∈ s) = s := by ext; simp
  rw [he, hz] at h
  rw [he] at ht
  have ha := Finset.abs_sum_le_sum_abs d s
  have hb := Finset.abs_sum_le_sum_abs d (Finset.univ.filter (fun x => x ∉ s))
  have hc : ∑ x ∈ Finset.univ.filter (fun x => x ∉ s), d x = -(∑ x ∈ s, d x) := by linarith
  rw [hc, abs_neg] at hb
  linarith

private theorem first_bound {n : ℕ} (s : Finset (Fin n → Bool)) (a b : ℝ) :
    |(∑ x ∈ s, mass a x) - ∑ x ∈ s, mass b x| ≤ (1 / 2) *
      ∑ j ∈ Finset.range (n + 1),
        |(n.choose j : ℝ) * a ^ j * (1-a) ^ (n-j) -
         (n.choose j : ℝ) * b ^ j * (1-b) ^ (n-j)| := by
  rw [← Finset.sum_sub_distrib]
  apply (half_bound s _ (by rw [Finset.sum_sub_distrib, mass_total, mass_total, sub_self])).trans
  apply le_of_eq
  congr 1
  simp_rw [mass_formula]
  rw [group_weights (fun j => |a ^ j * (1-a) ^ (n-j) - b ^ j * (1-b) ^ (n-j)|)]
  apply Finset.sum_congr rfl
  intro j _
  simp only [mul_assoc, ← mul_sub, abs_mul, Nat.abs_cast]

open CircuitLowerBounds

private def step (w : List Bool) (g : Gate) :=
  w ++ [g.op.eval (g.inputs.map (fun i => w.getD i false))]

private theorem gate_true (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or)
    {u v : List Bool} (h : ∀ i, u.getD i false = true → v.getD i false = true) :
    g.op.eval (g.inputs.map (fun i => u.getD i false)) = true →
    g.op.eval (g.inputs.map (fun i => v.getD i false)) = true := by
  rcases hg with hg | hg
  · simp [hg, GateOp.eval, List.all_eq_true]
    intro hu i hi
    exact h _ (hu i hi)
  · simp [hg, GateOp.eval, List.any_eq_true]
    intro i hi hu
    exact ⟨i, hi, h _ hu⟩

private theorem fold_true (gs : List Gate)
    (hg : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    {u v : List Bool} (hl : u.length = v.length)
    (h : ∀ i, u.getD i false = true → v.getD i false = true) :
    ∀ i, (gs.foldl step u).getD i false = true → (gs.foldl step v).getD i false = true := by
  induction gs generalizing u v with
  | nil => exact h
  | cons g gs ih =>
    apply ih (fun a ha => hg a (List.mem_cons_of_mem _ ha))
    · simp [step, hl]
    · intro i
      by_cases hi : i < u.length
      · simpa only [step, List.getD_append _ _ _ _ hi, List.getD_append _ _ _ _ (hl ▸ hi)] using h i
      · have hv : ¬ i < v.length := hl ▸ hi
        simp only [step, List.getD_eq_getElem?_getD, List.getElem?_append, ite_eq_right hv, hl]
        cases i - v.length with
        | zero => exact gate_true g (hg _ (by simp)) h
        | succ d => simp

private theorem eval_true {n : ℕ} {C : Circuit} (hm : MetaComplexity.Monotone2 C)
    {y x : Fin n → Bool} (hy : ∀ i, y i = true → x i = true) :
    C.eval (List.ofFn y) = true → C.eval (List.ofFn x) = true := by
  apply fold_true C.gates (fun g hg => (hm g hg).1) (by simp) _ C.output
  intro i
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  split
  · exact hy _
  · simp

private def edgeIdx {N : ℕ} (i j : Fin N) : ℕ := j.val * (j.val - 1) / 2 + i.val

private def pairIdx {N : ℕ} (s : Finset (Fin N)) :=
  if h : s.Nonempty then edgeIdx (s.min' h) (s.max' h) else 0

private theorem pairIdx_pair {N : ℕ} {i j : Fin N} (hij : i < j) :
    pairIdx {i,j} = edgeIdx i j := by
  simp [pairIdx, Finset.min'_insert i {j} (by simp), Finset.max'_insert i {j} (by simp),
    min_eq_left hij.le, max_eq_right hij.le]

private def hasClique {n N : ℕ} (k : ℕ) (x : Fin n → Bool) :=
  ∃ K : Finset (Fin N), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, i.val < j.val →
    (List.ofFn x).getD (edgeIdx i j) false = true

private theorem certificate {n N k : ℕ} {x : Fin n → Bool} (hx : hasClique (N := N) k x) :
    ∃ E : Finset (Fin n), E.card ≤ k.choose 2 ∧ (∀ b ∈ E, x b = true) ∧
      ∀ y : Fin n → Bool, (∀ b ∈ E, y b = true) → hasClique (N := N) k y := by
  classical
  obtain ⟨K, hK, hxK⟩ := hx
  let codes := (K.powersetCard 2).image pairIdx
  let E := Finset.univ.filter (fun b : Fin n => b.val ∈ codes ∧ x b = true)
  refine ⟨E, ?_, fun b hb => (Finset.mem_filter.mp hb).2.2, ?_⟩
  · calc
      E.card ≤ codes.card := Finset.card_le_card_of_injOn Fin.val
        (fun _ hb => (Finset.mem_filter.mp hb).2.1) (fun _ _ _ _ he => Fin.ext he)
      _ ≤ (K.powersetCard 2).card := Finset.card_image_le
      _ = k.choose 2 := by rw [Finset.card_powersetCard, hK]
  · intro y hy
    refine ⟨K, hK, ?_⟩
    intro i hi j hj hij
    have hxij := hxK i hi j hj hij
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn] at hxij ⊢
    split at hxij
    next h =>
      rw [dite_eq_left h]
      apply hy ⟨_, h⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hxij⟩
      apply Finset.mem_image.mpr
      refine ⟨{i,j}, Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair (ne_of_lt (show i < j from hij))⟩,
        pairIdx_pair hij⟩
      exact Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj)
    next => simp at hxij

private def cell (p c : ℝ) : Bool → Bool → ℝ
  | true, true => p
  | true, false => (c-1)*p
  | false, true => 0
  | false, false => 1-c*p

private def joint {n : ℕ} (p c : ℝ) (x y : Fin n → Bool) :=
  ∏ i, cell p c (x i) (y i)

private theorem joint_nonneg {n : ℕ} {p c : ℝ} (hp : 0 ≤ p) (hc : 1 ≤ c) (ht : c*p ≤ 1)
    (x y : Fin n → Bool) : 0 ≤ joint p c x y := by
  apply Finset.prod_nonneg
  intro i _
  cases x i <;> cases y i <;> simp only [cell]
  · linarith
  · rfl
  · exact mul_nonneg (sub_nonneg.mpr hc) hp
  · exact hp

private theorem column_sum {n : ℕ} (p c : ℝ) (y : Fin n → Bool) :
    ∑ x, joint p c x y = mass p y := by
  unfold joint mass
  rw [← Fintype.prod_sum (fun i a => cell p c a (y i))]
  apply Finset.prod_congr rfl
  intro i _
  cases y i <;> simp [cell, bit]
  ring

private def allowed {n : ℕ} (E : Finset (Fin n)) (p c : ℝ) (x : Fin n → Bool) (i : Fin n)
    (b : Bool) := if i ∈ E ∧ b = false then 0 else cell p c (x i) b

private theorem row_sum {n : ℕ} (E : Finset (Fin n)) (p c : ℝ) (x : Fin n → Bool)
    (hx : ∀ i ∈ E, x i = true) :
    mass (c*p) x = c ^ E.card * ∑ y : Fin n → Bool, ∏ i, allowed E p c x i (y i) := by
  have hprod : c ^ E.card = ∏ i : Fin n, if i ∈ E then c else 1 := by
    rw [Finset.prod_ite_mem]
    simp
  rw [hprod, ← Fintype.prod_sum, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ E
  · simp [hi, hx i hi, allowed, bit, cell]
  · cases h : x i <;> simp [hi, h, allowed, bit, cell]
    ring

private theorem certified_row {n d : ℕ} {p c : ℝ} (hp : 0 ≤ p) (hc : 1 ≤ c) (ht : c*p ≤ 1)
    (A : Finset (Fin n → Bool)) (x : Fin n → Bool) (E : Finset (Fin n))
    (hd : E.card ≤ d) (hx : ∀ i ∈ E, x i = true)
    (hsafe : ∀ y : Fin n → Bool, (∀ i, y i = true → x i = true) → (∀ i ∈ E, y i = true) → y ∈ A) :
    mass (c*p) x ≤ c ^ d * ∑ y ∈ A, joint p c x y := by
  classical
  have hn := joint_nonneg hp hc ht x
  rw [row_sum E p c x hx]
  apply le_trans (mul_le_mul_of_nonneg_left _ (pow_nonneg (by linarith : 0 ≤ c) _))
  · apply mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc hd)
    exact Finset.sum_nonneg (fun y _ => hn y)
  · calc
      _ ≤ ∑ y : Fin n → Bool, if y ∈ A then joint p c x y else 0 := by
        apply Finset.sum_le_sum
        intro y _
        by_cases hz : (∏ i, allowed E p c x i (y i)) = 0
        · rw [hz]
          split <;> simp [hn]
        · have hbits (i : Fin n) : allowed E p c x i (y i) ≠ 0 :=
            fun he => hz (Finset.prod_eq_zero (Finset.mem_univ i) he)
          have he : ∀ i ∈ E, y i = true := by
            intro i hi
            cases hy : y i with
            | true => rfl
            | false => exact False.elim (hbits i (by simp [allowed, hi, hy]))
          have hl : ∀ i, y i = true → x i = true := by
            intro i hy
            cases h : x i with
            | true => rfl
            | false => exact False.elim (hbits i (by simp [allowed, hy, h, cell]))
          rw [ite_eq_left (hsafe y hl he)]
          apply le_of_eq (Finset.prod_congr rfl ?_)
          intro i _
          by_cases hi : i ∈ E
          · simp [allowed, hi, he i hi]
          · simp [allowed, hi]
      _ = _ := by simp

private theorem thinning {n d : ℕ} {p c : ℝ} (hp : 0 ≤ p) (hc : 1 ≤ c) (ht : c*p ≤ 1)
    (A B : Finset (Fin n → Bool))
    (hB : ∀ x ∈ B, ∃ E : Finset (Fin n), E.card ≤ d ∧ (∀ i ∈ E, x i = true) ∧
      ∀ y : Fin n → Bool, (∀ i, y i = true → x i = true) → (∀ i ∈ E, y i = true) → y ∈ A) :
    ∑ x ∈ B, mass (c*p) x ≤ c ^ d * ∑ y ∈ A, mass p y := by
  calc
    _ ≤ ∑ x ∈ B, c ^ d * ∑ y ∈ A, joint p c x y := by
      apply Finset.sum_le_sum
      intro x hx
      obtain ⟨E, hd, he, hsafe⟩ := hB x hx
      exact certified_row hp hc ht A x E hd he hsafe
    _ = c ^ d * ∑ y ∈ A, ∑ x ∈ B, joint p c x y := by rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by linarith : 0 ≤ c) _)
      apply Finset.sum_le_sum
      intro y _
      rw [← column_sum p c]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => joint_nonneg hp hc ht x y)

end PEqualNP.Outside.L_meta_171419

theorem PEqualNP.Outside.L_meta_171419 : ∀ (N k : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) (p₁ p₂ p c : ℝ),
  let n := N * (N - 1) / 2
  let clq : (Fin (N * (N - 1) / 2) → Bool) → Bool := fun x =>
    decide (∃ K : Finset (Fin N), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) →
      (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)
  let pr : ℝ → (Fin (N * (N - 1) / 2) → Bool) → ℝ := fun q x =>
    ∏ b, (if x b = true then q else 1 - q)
  let err : ℝ → ℝ := fun q =>
    ∑ x ∈ Finset.univ.filter (fun x => C.eval (List.ofFn x) ≠ clq x), pr q x
  let fneg : ℝ → ℝ := fun q =>
    ∑ x ∈ Finset.univ.filter (fun x => clq x = true ∧ C.eval (List.ofFn x) = false), pr q x
  let bin : ℝ → ℕ → ℝ := fun q j => ((n.choose j : ℕ) : ℝ) * q ^ j * (1 - q) ^ (n - j)
  (0 ≤ p₁ → p₁ ≤ 1 → 0 ≤ p₂ → p₂ ≤ 1 →
    |err p₁ - err p₂| ≤ (1 / 2) * ∑ j ∈ Finset.range (n + 1), |bin p₁ j - bin p₂ j|) ∧
  (PEqualNP.MetaComplexity.Monotone2 C → 0 ≤ p → 1 ≤ c → c * p ≤ 1 → fneg (c * p) ≤ c ^ (k.choose 2) * err p) := by
  classical
  intro N k C p₁ p₂ p c n clq pr err fneg bin
  constructor
  · intro _ _ _ _
    exact L_meta_171419.first_bound _ p₁ p₂
  · intro hm hp hc ht
    apply L_meta_171419.thinning hp hc ht
    intro x hx
    obtain ⟨hcl, hfalse⟩ := (Finset.mem_filter.mp hx).2
    have hK : L_meta_171419.hasClique (N := N) k x := by
      simpa [clq, L_meta_171419.hasClique, L_meta_171419.edgeIdx] using hcl
    obtain ⟨E, hd, he, hcert⟩ := L_meta_171419.certificate hK
    refine ⟨E, hd, he, ?_⟩
    intro y hy hE
    have hcy : clq y = true := by
      simpa [clq, L_meta_171419.hasClique, L_meta_171419.edgeIdx] using hcert y hE
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro herr
    have htrue := L_meta_171419.eval_true hm hy (herr.trans hcy)
    simp [hfalse] at htrue
