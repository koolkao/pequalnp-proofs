import Mathlib.Tactic
import Mathlib.Data.Nat.Dist
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25799

private def e {n : ℕ} : (Fin n → Fin n → Fin 3) → Fin n → Fin n → ℤ := fun A i j => ((A i j).val : ℤ) - 1

private def asm (n : ℕ) : Finset (Fin n → Fin n → Fin 3) := Finset.univ.filter (fun A : Fin n → Fin n → Fin 3 =>
    (∀ i j : Fin n,
      0 ≤ (Finset.univ.filter (fun l : Fin n => l ≤ j)).sum (fun l => e A i l) ∧
      (Finset.univ.filter (fun l : Fin n => l ≤ j)).sum (fun l => e A i l) ≤ 1 ∧
      0 ≤ (Finset.univ.filter (fun l : Fin n => l ≤ i)).sum (fun l => e A l j) ∧
      (Finset.univ.filter (fun l : Fin n => l ≤ i)).sum (fun l => e A l j) ≤ 1) ∧
    (∀ i : Fin n, Finset.univ.sum (fun l : Fin n => e A i l) = 1) ∧
    (∀ j : Fin n, Finset.univ.sum (fun l : Fin n => e A l j) = 1))

private def total (n : ℕ) (lam : ℚ) (M : ℕ → ℕ → ℚ) : ℚ :=
  (asm n).sum (fun A =>
    lam ^ (Finset.univ.sum (fun p : (Fin n × Fin n) × (Fin n × Fin n) =>
        if p.1.1 < p.2.1 ∧ p.2.2 < p.1.2 then e A p.1.1 p.1.2 * e A p.2.1 p.2.2 else 0) : ℤ) *
    (1 + 1 / lam) ^ (Finset.univ.filter (fun p : Fin n × Fin n => A p.1 p.2 = 0)).card *
    Finset.univ.prod (fun p : Fin n × Fin n => M p.1.val p.2.val ^ (e A p.1 p.2 : ℤ)))

private theorem one_total (lam : ℚ) (M : ℕ → ℕ → ℚ) : total 1 lam M = M 0 0 := by
  classical
  have h : asm 1 = {fun _ _ => 2} := by
    ext A
    simp only [asm, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro ha
      funext i j
      fin_cases i
      fin_cases j
      have hv := ha.2.1 0
      simp [e] at hv
      apply Fin.ext
      change (A 0 0).val = 2
      omega
    · rintro rfl
      simp [e]
  have hh (x y : Fin 1) : ¬ x < y := by omega
  simp [total, h, e, hh]

private def above {n : ℕ} (A : Fin n → Fin n → Fin 3) (i j : Fin n) : ℤ :=
  ∑ k : Fin n, if k < i then e A k j else 0

private def leftSum {n : ℕ} (A : Fin n → Fin n → Fin 3) (i j : Fin n) : ℤ :=
  ∑ l : Fin n, if l < j then e A i l else 0

private theorem inv_local {n : ℕ} (A : Fin n → Fin n → Fin 3) :
    (∑ p : (Fin n × Fin n) × (Fin n × Fin n),
      if p.1.1 < p.2.1 ∧ p.2.2 < p.1.2 then e A p.1.1 p.1.2 * e A p.2.1 p.2.2 else 0) =
    ∑ p : Fin n × Fin n, above A p.1 p.2 * leftSum A p.1 p.2 := by
  simp only [Fintype.sum_prod_type, above, leftSum, Finset.sum_mul, Finset.mul_sum]
  conv_lhs =>
    rw [Finset.sum_comm]
    arg 2
    ext j
    rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  split_ifs <;> simp_all

private def localWeight {n : ℕ} (lam : ℚ) (M : ℕ → ℕ → ℚ)
    (A : Fin n → Fin n → Fin 3) (p : Fin n × Fin n) : ℚ :=
  lam ^ (above A p.1 p.2 * leftSum A p.1 p.2) *
    (if A p.1 p.2 = 0 then 1 + 1 / lam else 1) *
    M p.1.val p.2.val ^ e A p.1 p.2

private theorem total_local (n : ℕ) {lam : ℚ} (hl : lam ≠ 0) (M : ℕ → ℕ → ℚ) :
    total n lam M = ∑ A ∈ asm n, ∏ p, localWeight lam M A p := by
  unfold total
  apply Finset.sum_congr rfl
  intro A _
  rw [inv_local]
  simp only [localWeight, Finset.prod_mul_distrib]
  congr 2
  · induction (Finset.univ : Finset (Fin n × Fin n)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [ha, zpow_add₀ hl, ih]
  · simp [Finset.prod_ite]

private def accum {n : ℕ} (f : Fin n → ℤ) (k : ℕ) : ℤ :=
  ∑ l, if l.val < k then f l else 0

private theorem accum_zero {n : ℕ} (f : Fin n → ℤ) : accum f 0 = 0 := by
  simp [accum]

private theorem accum_all {n : ℕ} (f : Fin n → ℤ) : accum f n = ∑ l, f l := by
  simp [accum]

private theorem accum_next {n : ℕ} (f : Fin n → ℤ) (i : Fin n) :
    accum f (i.val + 1) = accum f i.val + f i := by
  have step (l : Fin n) :
      (if l.val < i.val + 1 then f l else 0) =
      (if l.val < i.val then f l else 0) + (if i = l then f l else 0) := by
    split_ifs <;> simp_all <;> omega
  simp only [accum, step, Finset.sum_add_distrib]
  simp

private theorem accum_le {n : ℕ} (f : Fin n → ℤ) (i : Fin n) :
    accum f (i.val + 1) = (Finset.univ.filter (fun l : Fin n => l ≤ i)).sum f := by
  simp only [accum, Nat.lt_succ_iff, Fin.le_def, Finset.sum_filter]

private def bit (v : ℤ) : Prop := 0 ≤ v ∧ v ≤ 1

private theorem accum_bit {n : ℕ} {f : Fin n → ℤ}
    (h : ∀ j : Fin n, bit ((Finset.univ.filter (fun l : Fin n => l ≤ j)).sum f))
    (k : ℕ) (hk : k ≤ n) : bit (accum f k) := by
  cases k with
  | zero => simp [accum_zero, bit]
  | succ k => exact (accum_le f ⟨k, by omega⟩) ▸ h ⟨k, by omega⟩

private theorem edges_bit {n : ℕ} {A : Fin n → Fin n → Fin 3} (hA : A ∈ asm n)
    (i j : Fin n) :
    bit (above A i j) ∧ bit (leftSum A i j) ∧
    bit (above A i j + e A i j) ∧ bit (leftSum A i j + e A i j) := by
  obtain ⟨h, _, _⟩ := (Finset.mem_filter.mp hA).2
  have row := accum_bit (f := e A i) (fun l => And.intro (h i l).1 (h i l).2.1)
  have col := accum_bit (f := fun k => e A k j) (fun k => (h k j).2.2)
  exact ⟨col _ (by omega), row _ (by omega),
    (accum_next _ i) ▸ col (i.val + 1) (by omega),
    (accum_next _ j) ▸ row (j.val + 1) (by omega)⟩

private def height {n : ℕ} (A : Fin n → Fin n → Fin 3) (i j : ℕ) : ℤ :=
  accum (fun k => accum (e A k) j) i

private theorem height_swap {n : ℕ} (A : Fin n → Fin n → Fin 3) (i j : ℕ) :
    height A i j = accum (fun l => accum (fun k => e A k l) i) j := by
  simp only [height, accum, ← Finset.sum_filter]
  rw [Finset.sum_comm]

private theorem height_down {n : ℕ} (A : Fin n → Fin n → Fin 3) (i j : Fin n) :
    height A (i.val + 1) j.val = height A i.val j.val + leftSum A i j :=
  accum_next _ i

private theorem height_right {n : ℕ} (A : Fin n → Fin n → Fin 3) (i j : Fin n) :
    height A i.val (j.val + 1) = height A i.val j.val + above A i j := by
  rw [height_swap, height_swap A i.val j.val]
  exact accum_next _ j

private theorem height_diag {n : ℕ} (A : Fin n → Fin n → Fin 3) (i j : Fin n) :
    height A (i.val + 1) (j.val + 1) =
    height A i.val j.val + above A i j + leftSum A i j + e A i j := by
  rw [height, accum_next]
  change height A i.val (j.val + 1) + accum (e A i) (j.val + 1) = _
  rw [height_right, accum_next, ← add_assoc]
  rfl

private def choices (u v z : ℤ) : Finset (Fin 2) :=
  Finset.univ.filter (fun t => u + v + z - 1 ≤ (t.val : ℤ) ∧
    (t.val : ℤ) ≤ u ∧ (t.val : ℤ) ≤ v)

private theorem choices_sum {lam : ℚ} (hl : lam ≠ 0) {u v : ℤ} (z : Fin 3)
    (hu : bit u) (hv : bit v) (hu' : bit (u + ((z.val : ℤ) - 1)))
    (hv' : bit (v + ((z.val : ℤ) - 1))) :
    (∑ t ∈ choices u v ((z.val : ℤ) - 1), lam ^ t.val) =
    lam ^ (u * v) * (if z = 0 then 1 + 1 / lam else 1) := by
  obtain ⟨_, _⟩ := hu
  obtain ⟨_, _⟩ := hv
  unfold bit at hu' hv'
  interval_cases u <;> interval_cases v <;> fin_cases z <;>
    norm_num [choices, Finset.sum_filter, Fin.sum_univ_two] at *
  field_simp
  ring

private def opts {n : ℕ} (A : Fin n → Fin n → Fin 3) (p : Fin n × Fin n) : Finset (Fin 2) :=
  choices (above A p.1 p.2) (leftSum A p.1 p.2) (e A p.1 p.2)

private theorem opts_compat {n : ℕ} (A : Fin n → Fin n → Fin 3) (i j : Fin n) (t : Fin 2) :
    t ∈ opts A (i,j) ↔
      let x := height A i.val j.val + t.val
      max (height A i.val j.val) (height A (i.val + 1) (j.val + 1) - 1) ≤ x ∧
      x ≤ min (height A (i.val + 1) j.val) (height A i.val (j.val + 1)) := by
  simp only [opts, choices, Finset.mem_filter, Finset.mem_univ, true_and, max_le_iff, le_min_iff,
    height_diag, height_down, height_right]
  omega

private theorem total_choices (n : ℕ) {lam : ℚ} (hl : lam ≠ 0) (M : ℕ → ℕ → ℚ) :
    total n lam M = ∑ A ∈ asm n, ∑ t ∈ Fintype.piFinset (opts A),
      ∏ p : Fin n × Fin n, lam ^ (t p).val * M p.1.val p.2.val ^ e A p.1 p.2 := by
  rw [total_local n hl]
  apply Finset.sum_congr rfl
  intro A hA
  rw [← Finset.prod_univ_sum (opts A) (fun p (t : Fin 2) => lam ^ t.val * M p.1.val p.2.val ^ e A p.1 p.2)]
  apply Finset.prod_congr rfl
  intro p _
  obtain ⟨hu,hv,hu',hv'⟩ := edges_bit hA p.1 p.2
  unfold localWeight
  rw [← choices_sum hl (A p.1 p.2) hu hv hu' hv', ← Finset.sum_mul]
  rfl

private theorem telescope {n : ℕ} (f : ℕ → ℤ) (k : ℕ) (hk : k ≤ n) :
    accum (n := n) (fun i => f (i.val + 1) - f i.val) k = f k - f 0 := by
  induction k with
  | zero => simp [accum_zero]
  | succ k ih =>
    rw [accum_next _ (⟨k, by omega⟩ : Fin n), ih (by omega)]
    simp

private theorem accum_ones {n k : ℕ} (hk : k ≤ n) :
    accum (n := n) (fun _ => 1) k = k := by
  simpa using telescope (n := n) (fun i => i) k hk

private def surface (n : ℕ) (H : ℕ → ℕ → ℤ) : Prop :=
  (∀ i ≤ n, H 0 i = 0 ∧ H i 0 = 0 ∧ H n i = i ∧ H i n = i) ∧
  (∀ i < n, ∀ j ≤ n, bit (H (i + 1) j - H i j)) ∧
  (∀ i ≤ n, ∀ j < n, bit (H i (j + 1) - H i j))

private theorem surface_height {n : ℕ} {A : Fin n → Fin n → Fin 3} (hA : A ∈ asm n) :
    surface n (height A) := by
  obtain ⟨h, hr, hc⟩ := (Finset.mem_filter.mp hA).2
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    refine ⟨accum_zero _, ?_, ?_, ?_⟩
    · rw [height_swap, accum_zero]
    · rw [height_swap]
      simpa only [accum_all, hc] using (show
        accum (fun l => accum (fun k => e A k l) n) i = i from by
          simp only [accum_all, hc]
          exact accum_ones hi)
    · simp only [height, accum_all, hr]
      exact accum_ones hi
  · intro i hi j hj
    rw [height, accum_next _ (⟨i, hi⟩ : Fin n)]
    simp only [height, add_sub_cancel_left]
    exact accum_bit (f := e A ⟨i, hi⟩) (fun l => ⟨(h _ l).1, (h _ l).2.1⟩) j hj
  · intro i hi j hj
    rw [height_swap, height_swap A i j, accum_next _ (⟨j, hj⟩ : Fin n)]
    simp only [add_sub_cancel_left]
    exact accum_bit (f := fun k => e A k ⟨j, hj⟩) (fun k => (h k _).2.2) i hi

private def diff (H : ℕ → ℕ → ℤ) (i j : ℕ) : ℤ :=
  H (i + 1) (j + 1) - H i (j + 1) - (H (i + 1) j - H i j)

private def matrixOf (n : ℕ) (H : ℕ → ℕ → ℤ) : Fin n → Fin n → Fin 3 :=
  fun i j => Fin.ofNat 3 (diff H i.val j.val + 1).toNat

private theorem entry_matrixOf {n : ℕ} {H : ℕ → ℕ → ℤ} (h : surface n H) (i j : Fin n) :
    e (matrixOf n H) i j = diff H i.val j.val := by
  obtain ⟨hl, hu⟩ := h.2.1 i.val i.isLt j.val (by omega)
  obtain ⟨hl', hu'⟩ := h.2.1 i.val i.isLt (j.val + 1) (by omega)
  simp only [e, matrixOf, Fin.val_ofNat, diff]
  omega

private theorem row_matrixOf {n : ℕ} {H : ℕ → ℕ → ℤ} (h : surface n H) (i : Fin n)
    (j : ℕ) (hj : j ≤ n) :
    accum (e (matrixOf n H) i) j = H (i.val + 1) j - H i.val j := by
  change accum (fun l => e (matrixOf n H) i l) j = _
  simp_rw [entry_matrixOf h, diff]
  have ht := telescope (n := n) (fun b => H (i.val + 1) b - H i.val b) j hj
  simpa only [(h.1 _ (show i.val + 1 ≤ n by omega)).2.1,
    (h.1 _ (show i.val ≤ n by omega)).2.1, sub_zero] using ht

private theorem col_matrixOf {n : ℕ} {H : ℕ → ℕ → ℤ} (h : surface n H) (j : Fin n)
    (i : ℕ) (hi : i ≤ n) :
    accum (fun k => e (matrixOf n H) k j) i = H i (j.val + 1) - H i j.val := by
  have hd (k : Fin n) : e (matrixOf n H) k j =
      (H (k.val + 1) (j.val + 1) - H (k.val + 1) j.val) -
      (H k.val (j.val + 1) - H k.val j.val) := by
    rw [entry_matrixOf h, diff]
    ring
  simp_rw [hd]
  have ht := telescope (n := n) (fun a => H a (j.val + 1) - H a j.val) i hi
  simpa only [(h.1 _ (show j.val + 1 ≤ n by omega)).1,
    (h.1 _ (show j.val ≤ n by omega)).1, sub_zero] using ht

private theorem mem_matrixOf {n : ℕ} {H : ℕ → ℕ → ℤ} (h : surface n H) :
    matrixOf n H ∈ asm n := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
  · intro i j
    rw [← accum_le, ← accum_le, row_matrixOf h _ _ (by omega), col_matrixOf h _ _ (by omega)]
    exact ⟨(h.2.1 _ i.isLt _ (by omega)).1, (h.2.1 _ i.isLt _ (by omega)).2,
      h.2.2 _ (by omega) _ j.isLt⟩
  · intro i
    rw [← accum_all, row_matrixOf h _ _ le_rfl, (h.1 _ (by omega)).2.2.2,
      (h.1 _ (by omega)).2.2.2]
    omega
  · intro j
    rw [← accum_all, col_matrixOf h _ _ le_rfl, (h.1 _ (by omega)).2.2.1,
      (h.1 _ (by omega)).2.2.1]
    omega

private theorem height_matrixOf {n : ℕ} {H : ℕ → ℕ → ℤ} (h : surface n H)
    (i j : ℕ) (hi : i ≤ n) (hj : j ≤ n) :
    height (matrixOf n H) i j = H i j := by
  simp only [height, row_matrixOf h _ _ hj]
  rw [telescope (fun a => H a j) _ hi, (h.1 _ hj).1, sub_zero]

private def fits (n : ℕ) (H G : ℕ → ℕ → ℤ) : Prop :=
  ∀ i ≤ n, ∀ j ≤ n, H i j ≤ G i j ∧ H (i + 1) (j + 1) - 1 ≤ G i j ∧
    G i j ≤ H (i + 1) j ∧ G i j ≤ H i (j + 1)

private theorem surface_of_fits {n : ℕ} {H G : ℕ → ℕ → ℤ} (h : surface (n + 1) H)
    (f : fits n H G) : surface n G := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have f₁ := f 0 (by omega) i hi
    have f₂ := f i hi 0 (by omega)
    have f₃ := f n (by omega) i hi
    have f₄ := f i hi n (by omega)
    have b := h.1 i (by omega)
    have c := h.1 (i + 1) (by omega)
    omega
  · intro i hi j hj
    have a := f i (by omega) j hj
    have b := f (i + 1) (by omega) j hj
    unfold bit
    omega
  · intro i hi j hj
    have a := f i hi j (by omega)
    have b := f i hi (j + 1) (by omega)
    unfold bit
    omega

private def lowerH {n : ℕ} (A : Fin n → Fin n → Fin 3) (t : Fin n × Fin n → Fin 2)
    (i j : ℕ) : ℤ :=
  height A i j + if hi : i < n then (if hj : j < n then (t (⟨i, hi⟩, ⟨j, hj⟩)).val else 0) else 0

private theorem lower_val {n : ℕ} (A : Fin n → Fin n → Fin 3) (t : Fin n × Fin n → Fin 2)
    (i j : Fin n) : lowerH A t i.val j.val = height A i.val j.val + (t (i,j)).val := by
  simp only [lowerH, i.isLt, j.isLt, dite_true]

private theorem lower_fits {n : ℕ} (A : Fin (n + 1) → Fin (n + 1) → Fin 3)
    {t : Fin (n + 1) × Fin (n + 1) → Fin 2} (ht : t ∈ Fintype.piFinset (opts A)) :
    fits n (height A) (lowerH A t) := by
  intro i hi j hj
  let a : Fin (n + 1) := ⟨i, by omega⟩
  let b : Fin (n + 1) := ⟨j, by omega⟩
  have hf := (opts_compat A a b (t (a,b))).mp ((Fintype.mem_piFinset.mp ht) (a,b))
  change _ ≤ lowerH A t a.val b.val ∧ _
  simp only [max_le_iff, le_min_iff, ← lower_val] at hf
  exact ⟨hf.1.1, hf.1.2, hf.2⟩

private theorem diff_height {n : ℕ} (A : Fin n → Fin n → Fin 3) (i j : Fin n) :
    diff (height A) i.val j.val = e A i j := by
  rw [diff, height_diag, height_down, height_right]
  ring

private def fromLower {n : ℕ} (A : Fin (n + 1) → Fin (n + 1) → Fin 3)
    (B : Fin n → Fin n → Fin 3) (p : Fin (n + 1) × Fin (n + 1)) : Fin 2 :=
  Fin.ofNat 2 (height B p.1.val p.2.val - height A p.1.val p.2.val).toNat

private theorem fromLower_val {n : ℕ} {A : Fin (n + 1) → Fin (n + 1) → Fin 3}
    (hA : A ∈ asm (n + 1)) {B : Fin n → Fin n → Fin 3} (f : fits n (height A) (height B))
    (i j : Fin (n + 1)) :
    ((fromLower A B (i,j)).val : ℤ) = height B i.val j.val - height A i.val j.val := by
  have a := f i.val (by omega) j.val (by omega)
  obtain ⟨_, hu⟩ := (surface_height hA).2.1 i.val i.isLt j.val (by omega)
  simp only [fromLower, Fin.val_ofNat]
  omega

private theorem fromLower_mem {n : ℕ} {A : Fin (n + 1) → Fin (n + 1) → Fin 3}
    (hA : A ∈ asm (n + 1)) {B : Fin n → Fin n → Fin 3} (f : fits n (height A) (height B)) :
    fromLower A B ∈ Fintype.piFinset (opts A) := by
  apply Fintype.mem_piFinset.mpr
  rintro ⟨i,j⟩
  apply (opts_compat ..).mpr
  have a := f i.val (by omega) j.val (by omega)
  simp only [fromLower_val hA f, max_le_iff, le_min_iff]
  omega

private def realize {n : ℕ} (A : Fin (n + 1) → Fin (n + 1) → Fin 3)
    (t : Fin (n + 1) × Fin (n + 1) → Fin 2) := matrixOf n (lowerH A t)

open Classical in
private noncomputable def neighbors {n : ℕ} (A : Fin (n + 1) → Fin (n + 1) → Fin 3) :=
  (asm n).filter (fun B => fits n (height A) (height B))

private theorem realize_height {n : ℕ} {A : Fin (n + 1) → Fin (n + 1) → Fin 3}
    (hA : A ∈ asm (n + 1)) {t : Fin (n + 1) × Fin (n + 1) → Fin 2}
    (ht : t ∈ Fintype.piFinset (opts A)) (i j : Fin (n + 1)) :
    height (realize A t) i.val j.val = height A i.val j.val + (t (i,j)).val := by
  rw [realize, height_matrixOf (surface_of_fits (surface_height hA) (lower_fits A ht))
    _ _ (by omega) (by omega), lower_val]

private theorem realize_mem {n : ℕ} {A : Fin (n + 1) → Fin (n + 1) → Fin 3}
    (hA : A ∈ asm (n + 1)) {t : Fin (n + 1) × Fin (n + 1) → Fin 2}
    (ht : t ∈ Fintype.piFinset (opts A)) : realize A t ∈ neighbors A := by
  classical
  have hf := lower_fits A ht
  have hs := surface_of_fits (surface_height hA) hf
  apply Finset.mem_filter.mpr
  refine ⟨mem_matrixOf hs, ?_⟩
  intro i hi j hj
  simp only [realize, height_matrixOf hs _ _ hi hj]
  exact hf i hi j hj

private theorem height_ext {n : ℕ} {A B : Fin n → Fin n → Fin 3}
    (h : ∀ i ≤ n, ∀ j ≤ n, height A i j = height B i j) : A = B := by
  funext i j
  have hh : diff (height A) i.val j.val = diff (height B) i.val j.val := by
    unfold diff
    rw [h _ (by omega) _ (by omega), h _ (by omega) _ (by omega),
      h _ (by omega) _ (by omega), h _ (by omega) _ (by omega)]
  simp only [diff_height, e] at hh
  apply Fin.ext
  omega

private theorem lift_sum {n : ℕ} {A : Fin (n + 1) → Fin (n + 1) → Fin 3}
    (hA : A ∈ asm (n + 1)) (f : (Fin (n + 1) × Fin (n + 1) → Fin 2) → ℚ)
    (g : (Fin n → Fin n → Fin 3) → ℚ)
    (he : ∀ t ∈ Fintype.piFinset (opts A), f t = g (realize A t)) :
    ∑ t ∈ Fintype.piFinset (opts A), f t = ∑ B ∈ neighbors A, g B := by
  classical
  apply Finset.sum_nbij' (realize A) (fromLower A) (fun _ => realize_mem hA)
    (fun _ hh => fromLower_mem hA (Finset.mem_filter.mp hh).2) _ _ he
  · intro t ht
    funext ⟨i,j⟩
    apply Fin.ext
    have hh := fromLower_val hA (Finset.mem_filter.mp (realize_mem hA ht)).2 i j
    rw [realize_height hA ht] at hh
    omega
  · intro B hB
    have hf := (Finset.mem_filter.mp hB).2
    apply height_ext
    intro i hi j hj
    rw [realize_height hA (fromLower_mem hA hf) (⟨i,by omega⟩ : Fin (n + 1))
      (⟨j,by omega⟩ : Fin (n + 1)), fromLower_val hA hf]
    simp

private def pairWeight {n : ℕ} (lam : ℚ) (X Y : ℕ → ℕ → ℚ)
    (A : Fin (n + 1) → Fin (n + 1) → Fin 3) (B : Fin n → Fin n → Fin 3) : ℚ :=
  (∏ p : Fin (n + 1) × Fin (n + 1),
    lam ^ (height B p.1.val p.2.val - height A p.1.val p.2.val) *
    X p.1.val p.2.val ^ e A p.1 p.2) *
  ∏ p : Fin n × Fin n, Y p.1.val p.2.val ^ (-e B p.1 p.2)

private noncomputable def partition (n : ℕ) (lam : ℚ) (X Y : ℕ → ℕ → ℚ) : ℚ :=
  ∑ A ∈ asm (n + 1), ∑ B ∈ neighbors A, pairWeight lam X Y A B

private theorem total_partition (n : ℕ) {lam : ℚ} (hl : lam ≠ 0) (M : ℕ → ℕ → ℚ) :
    total (n + 1) lam M = partition n lam M (fun _ _ => 1) := by
  rw [total_choices _ hl, partition]
  apply Finset.sum_congr rfl
  intro A hA
  apply lift_sum hA
  intro t ht
  simp [pairWeight, realize_height hA ht]

private def wall (n : ℕ) (H : ℕ → ℕ → ℤ) : Prop :=
  ∀ i ≤ n, H 0 i = 0 ∧ H i 0 = 0 ∧ H n i = i ∧ H i n = i

private def cells (n : ℕ) (H G : ℕ → ℕ → ℤ) : Prop :=
  ∀ i < n, ∀ j < n, G (i + 1) j ≤ H (i + 1) (j + 1) ∧
    G i (j + 1) ≤ H (i + 1) (j + 1) ∧ H (i + 1) (j + 1) ≤ G i j + 1 ∧
    H (i + 1) (j + 1) ≤ G (i + 1) (j + 1)

private theorem fits_cells {n : ℕ} {H G : ℕ → ℕ → ℤ} (h : fits n H G) : cells n H G := by
  intro i hi j hj
  have x := h i (by omega) j (by omega)
  have y := h (i + 1) (by omega) j (by omega)
  have z := h i (by omega) (j + 1) (by omega)
  have w := h (i + 1) (by omega) (j + 1) (by omega)
  omega

private theorem cells_fits {n : ℕ} {H G : ℕ → ℕ → ℤ} (hw : wall (n + 1) H)
    (gw : wall n G) (h : cells n H G) : fits n H G := by
  intro i hi j hj
  have bi := hw i (by omega)
  have bj := hw j (by omega)
  have ci := hw (i+1) (by omega)
  have cj := hw (j+1) (by omega)
  have wi := gw i hi
  have wj := gw j hj
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases i with
    | zero => omega
    | succ i =>
      cases j with
      | zero => omega
      | succ j => exact (h i (by omega) j (by omega)).2.2.2
  · by_cases a : i = n
    · subst i
      omega
    by_cases b : j = n
    · subst j
      omega
    have := (h i (by omega) j (by omega)).2.2.1
    omega
  · by_cases a : i = n
    · subst i
      omega
    cases j with
    | zero => omega
    | succ j => exact (h i (by omega) j (by omega)).2.1
  · by_cases a : j = n
    · subst j
      omega
    cases i with
    | zero => omega
    | succ i => exact (h i (by omega) j (by omega)).1

private theorem upper_surface {n : ℕ} {H G : ℕ → ℕ → ℤ} (hw : wall (n + 1) H)
    (f : fits n H G) : surface (n + 1) H := by
  refine ⟨hw, ?_, ?_⟩
  · intro i hi j hj
    have a := hw i (by omega)
    have b := hw (i + 1) (by omega)
    unfold bit
    by_cases h : j = n + 1
    · subst j
      omega
    cases j with
    | zero => omega
    | succ j =>
      have x := f i (by omega) (j + 1) (by omega)
      have y := f i (by omega) j (by omega)
      omega
  · intro i hi j hj
    have a := hw j (by omega)
    have b := hw (j + 1) (by omega)
    unfold bit
    by_cases h : i = n + 1
    · subst i
      omega
    cases i with
    | zero => omega
    | succ i =>
      have x := f (i + 1) (by omega) j (by omega)
      have y := f i (by omega) j (by omega)
      omega

private def upperOpts {n : ℕ} (B : Fin n → Fin n → Fin 3) (p : Fin n × Fin n) : Finset (Fin 2) :=
  Finset.univ.filter (fun t => above B p.1 p.2 ≤ (t.val : ℤ) ∧ leftSum B p.1 p.2 ≤ (t.val : ℤ) ∧
    (t.val : ℤ) ≤ above B p.1 p.2 + leftSum B p.1 p.2 + e B p.1 p.2)

private def upperH {n : ℕ} (B : Fin n → Fin n → Fin 3) (s : Fin n × Fin n → Fin 2)
    (i j : ℕ) : ℤ :=
  if hi : 0 < i ∧ i ≤ n then
    if hj : 0 < j ∧ j ≤ n then
      height B (i - 1) (j - 1) + (s (⟨i-1, by omega⟩, ⟨j-1, by omega⟩)).val
    else min i j
  else min i j

private theorem upper_wall {n : ℕ} (B : Fin n → Fin n → Fin 3) (s : Fin n × Fin n → Fin 2) :
    wall (n + 1) (upperH B s) := by
  intro i hi
  simp [upperH]
  omega

private theorem upper_val {n : ℕ} (B : Fin n → Fin n → Fin 3) (s : Fin n × Fin n → Fin 2)
    (i j : Fin n) : upperH B s (i.val + 1) (j.val + 1) = height B i.val j.val + (s (i,j)).val := by
  simp [upperH, Nat.succ_le_of_lt i.isLt, Nat.succ_le_of_lt j.isLt]

private theorem upper_fits {n : ℕ} {B : Fin n → Fin n → Fin 3} (hB : B ∈ asm n)
    {s : Fin n × Fin n → Fin 2} (hs : s ∈ Fintype.piFinset (upperOpts B)) :
    fits n (upperH B s) (height B) := by
  apply cells_fits (upper_wall B s) (surface_height hB).1
  intro i hi j hj
  let a : Fin n := ⟨i,hi⟩
  let b : Fin n := ⟨j,hj⟩
  obtain ⟨h₁,h₂,h₃⟩ := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hs (a,b))).2
  change _ ≤ upperH B s (a.val + 1) (b.val + 1) ∧ _
  rw [upper_val]
  simp only [show i = a.val from rfl, show j = b.val from rfl, height_diag, height_down, height_right]
  have h₄ := (s (a,b)).isLt
  dsimp only at h₁ h₂ h₃
  omega

private def raiseMatrix {n : ℕ} (B : Fin n → Fin n → Fin 3) (s : Fin n × Fin n → Fin 2) :=
  matrixOf (n + 1) (upperH B s)

private theorem raised_height {n : ℕ} {B : Fin n → Fin n → Fin 3} (hB : B ∈ asm n)
    {s : Fin n × Fin n → Fin 2} (hs : s ∈ Fintype.piFinset (upperOpts B)) (i j : ℕ)
    (hi : i ≤ n + 1) (hj : j ≤ n + 1) : height (raiseMatrix B s) i j = upperH B s i j :=
  height_matrixOf (upper_surface (upper_wall B s) (upper_fits hB hs)) i j hi hj

open Classical in
private noncomputable def upperNeighbors {n : ℕ} (B : Fin n → Fin n → Fin 3) :=
  (asm (n + 1)).filter (fun A => fits n (height A) (height B))

private theorem raised_mem {n : ℕ} {B : Fin n → Fin n → Fin 3} (hB : B ∈ asm n)
    {s : Fin n × Fin n → Fin 2} (hs : s ∈ Fintype.piFinset (upperOpts B)) :
    raiseMatrix B s ∈ upperNeighbors B := by
  classical
  have hf := upper_fits hB hs
  apply Finset.mem_filter.mpr
  refine ⟨mem_matrixOf (upper_surface (upper_wall B s) hf), ?_⟩
  intro i hi j hj
  rw [raised_height hB hs _ _ (by omega) (by omega), raised_height hB hs _ _ (by omega) (by omega),
    raised_height hB hs _ _ (by omega) (by omega), raised_height hB hs _ _ (by omega) (by omega)]
  exact hf i hi j hj

private def fromUpper {n : ℕ} (B : Fin n → Fin n → Fin 3)
    (A : Fin (n + 1) → Fin (n + 1) → Fin 3) (p : Fin n × Fin n) : Fin 2 :=
  Fin.ofNat 2 (height A (p.1.val + 1) (p.2.val + 1) - height B p.1.val p.2.val).toNat

private theorem fromUpper_val {n : ℕ} {B : Fin n → Fin n → Fin 3} (hB : B ∈ asm n)
    {A : Fin (n + 1) → Fin (n + 1) → Fin 3} (hf : fits n (height A) (height B))
    (i j : Fin n) : ((fromUpper B A (i,j)).val : ℤ) =
      height A (i.val + 1) (j.val + 1) - height B i.val j.val := by
  have a := fits_cells hf i.val i.isLt j.val j.isLt
  have b := (surface_height hB).2.1 i.val i.isLt j.val (by omega)
  unfold bit at b
  simp only [fromUpper, Fin.val_ofNat]
  omega

private theorem fromUpper_mem {n : ℕ} {B : Fin n → Fin n → Fin 3} (hB : B ∈ asm n)
    {A : Fin (n + 1) → Fin (n + 1) → Fin 3} (hf : fits n (height A) (height B)) :
    fromUpper B A ∈ Fintype.piFinset (upperOpts B) := by
  apply Fintype.mem_piFinset.mpr
  rintro ⟨i,j⟩
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  have a := fits_cells hf i.val i.isLt j.val j.isLt
  rw [height_diag, height_down, height_right] at a
  simp only [fromUpper_val hB hf]
  omega

private theorem raise_sum {n : ℕ} {B : Fin n → Fin n → Fin 3} (hB : B ∈ asm n)
    (f : (Fin n × Fin n → Fin 2) → ℚ) (g : (Fin (n + 1) → Fin (n + 1) → Fin 3) → ℚ)
    (he : ∀ s ∈ Fintype.piFinset (upperOpts B), f s = g (raiseMatrix B s)) :
    ∑ s ∈ Fintype.piFinset (upperOpts B), f s = ∑ A ∈ upperNeighbors B, g A := by
  classical
  apply Finset.sum_nbij' (raiseMatrix B) (fromUpper B) (fun _ => raised_mem hB)
    (fun _ hh => fromUpper_mem hB (Finset.mem_filter.mp hh).2) _ _ he
  · intro s hs
    funext ⟨i,j⟩
    apply Fin.ext
    have hh := fromUpper_val hB (Finset.mem_filter.mp (raised_mem hB hs)).2 i j
    rw [raised_height hB hs _ _ (by omega) (by omega), upper_val] at hh
    omega
  · intro A hA
    obtain ⟨ha,hf⟩ := Finset.mem_filter.mp hA
    apply height_ext
    intro i hi j hj
    rw [raised_height hB (fromUpper_mem hB hf) _ _ hi hj]
    have wu := upper_wall B (fromUpper B A)
    have a := wu i hi
    have b := wu j hj
    have c := (surface_height ha).1 i hi
    have d := (surface_height ha).1 j hj
    by_cases ib : i = n + 1
    · subst i
      omega
    by_cases jb : j = n + 1
    · subst j
      omega
    cases i with
    | zero => omega
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        rw [upper_val _ _ (⟨i, by omega⟩ : Fin n) (⟨j, by omega⟩ : Fin n), fromUpper_val hB hf]
        simp

private theorem partition_swap (n : ℕ) (lam : ℚ) (X Y : ℕ → ℕ → ℚ) :
    partition n lam X Y = ∑ B ∈ asm n, ∑ A ∈ upperNeighbors B, pairWeight lam X Y A B := by
  classical
  simp only [partition, upperNeighbors, neighbors, Finset.sum_filter]
  rw [Finset.sum_comm]

private def mono (n : ℕ) (X : ℕ → ℕ → ℚ) (H : ℕ → ℕ → ℤ) : ℚ :=
  ∏ i : Fin n, ∏ j : Fin n, X i.val j.val ^ diff H i.val j.val

private def ratio (X : ℕ → ℕ → ℚ) (i j : ℕ) :=
  X i j * X (i+1) (j+1) / (X i (j+1) * X (i+1) j)

private theorem summation_parts (n : ℕ) (X : ℕ → ℚ) (u : ℕ → ℤ)
    (hx : ∀ i ≤ n, X i ≠ 0) (h0 : u 0 = 0) (hn : u (n+1) = 0) :
    (∏ i : Fin (n+1), X i.val ^ (u (i.val+1) - u i.val)) =
    ∏ i : Fin n, (X i.val / X (i.val+1)) ^ u (i.val+1) := by
  have sub (i : Fin (n+1)) := zpow_sub₀ (hx i.val (by omega)) (u (i.val+1)) (u i.val)
  simp_rw [sub]
  rw [Finset.prod_div_distrib, Fin.prod_univ_castSucc, Fin.prod_univ_succ]
  simp only [Fin.val_last, Fin.val_castSucc, Fin.val_zero, Fin.val_succ, hn, h0,
    zpow_zero, mul_one, one_mul]
  simp only [div_zpow, Finset.prod_div_distrib]

private theorem mono_parts {n : ℕ} (X : ℕ → ℕ → ℚ) (H : ℕ → ℕ → ℤ)
    (hx : ∀ i ≤ n, ∀ j ≤ n, X i j ≠ 0)
    (hz : ∀ i ≤ n+1, H 0 i = 0 ∧ H i 0 = 0 ∧ H (n+1) i = 0 ∧ H i (n+1) = 0) :
    mono (n+1) X H = ∏ i : Fin n, ∏ j : Fin n, ratio X i.val j.val ^ H (i.val+1) (j.val+1) := by
  unfold mono
  have h₁ (i : Fin (n+1)) :
      (∏ j : Fin (n+1), X i.val j.val ^ diff H i.val j.val) =
      ∏ j : Fin n, (X i.val j.val / X i.val (j.val+1)) ^ (H (i.val+1) (j.val+1) - H i.val (j.val+1)) := by
    apply summation_parts n (X i.val) (fun b => H (i.val+1) b - H i.val b) (hx _ (by omega))
    · simp only [(hz _ (show i.val + 1 ≤ n+1 by omega)).2.1, (hz _ (show i.val ≤ n+1 by omega)).2.1, sub_self]
    · simp only [(hz _ (show i.val + 1 ≤ n+1 by omega)).2.2.2, (hz _ (show i.val ≤ n+1 by omega)).2.2.2, sub_self]
  simp_rw [h₁]
  rw [Finset.prod_comm]
  conv_rhs => rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro j _
  rw [summation_parts n (fun a => X a j.val / X a (j.val+1)) (fun a => H a (j.val+1))
    (fun a ha => div_ne_zero (hx a ha _ (by omega)) (hx a ha _ (by omega)))
    (hz _ (by omega)).1 (hz _ (by omega)).2.2.1]
  apply Finset.prod_congr rfl
  intro i _
  congr 1
  unfold ratio
  field_simp

private def shifted (H : ℕ → ℕ → ℤ) (i j : ℕ) := H (i-1) (j-1)

private def downRight {α : Type} (X : ℕ → ℕ → α) (i j : ℕ) := X (i+1) (j+1)

private theorem mono_shift (n : ℕ) (X : ℕ → ℕ → ℚ) (H : ℕ → ℕ → ℤ) :
    mono (n+1) X (shifted H) = mono n (downRight X) H := by
  unfold mono
  rw [Fin.prod_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ]
  have d₀ (j : ℕ) : diff (shifted H) 0 j = 0 := by simp [diff, shifted]
  have d₁ (i : ℕ) : diff (shifted H) i 0 = 0 := by simp [diff, shifted]
  simp only [d₀, zpow_zero, Finset.prod_const_one, one_mul]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fin.prod_univ_succ]
  simp [diff, shifted, downRight]

private theorem accum_cap {n : ℕ} (f : Fin n → ℤ) (k : ℕ) :
    accum f k = accum f (min k n) := by
  unfold accum
  apply Finset.sum_congr rfl
  intro i _
  have hi := i.isLt
  simp [hi]

private theorem height_cap {n : ℕ} (A : Fin n → Fin n → Fin 3) (i j : ℕ) :
    height A i j = height A (min i n) (min j n) := by
  unfold height
  rw [accum_cap _ i]
  congr 1
  funext k
  exact accum_cap _ _

private theorem mono_cap {n : ℕ} (X : ℕ → ℕ → ℚ) (A : Fin n → Fin n → Fin 3) :
    mono (n+1) X (height A) = mono n X (height A) := by
  have h₁ (j : ℕ) : height A (n+1) j = height A n j := by
    rw [height_cap A (n+1) j, height_cap A n j]
    simp
  have h₂ (i : ℕ) : height A i (n+1) = height A i n := by
    rw [height_cap A i (n+1), height_cap A i n]
    simp
  have d₁ (j : ℕ) : diff (height A) n j = 0 := by simp [diff, h₁]
  have d₂ (i : ℕ) : diff (height A) i n = 0 := by simp [diff, h₂]
  unfold mono
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.val_last, Fin.val_castSucc, d₁, zpow_zero, Finset.prod_const_one, mul_one]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fin.prod_univ_castSucc]
  simp [d₂]

private def discrepancy (H G K : ℕ → ℕ → ℤ) (i j : ℕ) :=
  H i j + shifted K i j - G i j - shifted G i j

private theorem mono_discrepancy (n : ℕ) (X : ℕ → ℕ → ℚ) (H G K : ℕ → ℕ → ℤ)
    (hx : ∀ i < n, ∀ j < n, X i j ≠ 0) :
    mono n X (discrepancy H G K) =
    mono n X H * mono n X (shifted K) / mono n X G / mono n X (shifted G) := by
  unfold mono
  simp only [← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j _
  have hn := hx i.val i.isLt j.val j.isLt
  rw [← zpow_add₀ hn, ← zpow_sub₀ hn, ← zpow_sub₀ hn]
  congr 1
  unfold diff discrepancy
  ring

private theorem height_last {n : ℕ} {A : Fin n → Fin n → Fin 3} (hA : A ∈ asm n)
    (i : ℕ) (hi : n ≤ i) (j : ℕ) : height A i j = min j n ∧ height A j i = min j n := by
  have wa := (surface_height hA).1 (min j n) (by omega)
  rw [height_cap A i j, height_cap A j i, min_eq_right hi]
  exact ⟨wa.2.2.1, wa.2.2.2⟩

private theorem height_first {n : ℕ} (A : Fin n → Fin n → Fin 3) (i : ℕ) :
    height A i 0 = 0 ∧ height A 0 i = 0 := by
  constructor
  · rw [height_swap, accum_zero]
  · exact accum_zero _

private theorem discrepancy_border {n : ℕ} {A : Fin (n+2) → Fin (n+2) → Fin 3}
    {B : Fin (n+1) → Fin (n+1) → Fin 3} {C : Fin n → Fin n → Fin 3}
    (hA : A ∈ asm (n+2)) (hB : B ∈ asm (n+1)) (hC : C ∈ asm n) (i : ℕ) (hi : i ≤ n+2) :
    let U := discrepancy (height A) (height B) (height C)
    U 0 i = 0 ∧ U i 0 = 0 ∧ U (n+2) i = 0 ∧ U i (n+2) = 0 := by
  simp only [discrepancy, shifted, Nat.zero_sub, show n+2-1 = n+1 by omega,
    (height_first A _).1, (height_first A _).2, (height_first B _).1, (height_first B _).2,
    (height_first C _).1, (height_first C _).2, zero_add, sub_zero]
  have ha := height_last hA (n+2) (by omega) i
  have hb := height_last hB (n+2) (by omega) i
  have hb' := height_last hB (n+1) (by omega) (i-1)
  have hc := height_last hC (n+1) (by omega) (i-1)
  simp only [ha.1, ha.2, hb.1, hb.2, hc.1, hc.2, hb'.1, hb'.2]
  by_cases h : i ≤ n + 1
  · simp [min_eq_left h, min_eq_left (show i-1 ≤ n by omega), min_eq_left hi, min_eq_left (show i-1 ≤ n+1 by omega)]
  · have : i = n+2 := by omega
    subst i
    simp
    omega

private theorem three_mono {n : ℕ} {A : Fin (n+2) → Fin (n+2) → Fin 3}
    {B : Fin (n+1) → Fin (n+1) → Fin 3} {C : Fin n → Fin n → Fin 3}
    (hA : A ∈ asm (n+2)) (hB : B ∈ asm (n+1)) (hC : C ∈ asm n) (X : ℕ → ℕ → ℚ)
    (hx : ∀ i < n+2, ∀ j < n+2, X i j ≠ 0) :
    mono (n+2) X (height A) * mono n (downRight X) (height C) /
      mono (n+1) X (height B) / mono (n+1) (downRight X) (height B) =
    ∏ i : Fin (n+1), ∏ j : Fin (n+1), ratio X i.val j.val ^
      discrepancy (height A) (height B) (height C) (i.val+1) (j.val+1) := by
  have hm := mono_discrepancy _ X (height A) (height B) (height C) hx
  rw [mono_shift, mono_cap, mono_shift, mono_cap X B] at hm
  rw [← hm]
  exact mono_parts X _ (fun i hi j hj => hx i (by omega) j (by omega)) (discrepancy_border hA hB hC)

private def gap {n : ℕ} (A : Fin (n+1) → Fin (n+1) → Fin 3)
    (B : Fin n → Fin n → Fin 3) : ℤ :=
  ∑ i : Fin (n+1), ∑ j : Fin (n+1), (height B i.val j.val - height A i.val j.val)

private theorem pair_sep {n : ℕ} {lam : ℚ} (hl : lam ≠ 0) (X Y : ℕ → ℕ → ℚ)
    (A : Fin (n+1) → Fin (n+1) → Fin 3) (B : Fin n → Fin n → Fin 3) :
    pairWeight lam X Y A B = lam ^ gap A B * mono (n+1) X (height A) / mono n Y (height B) := by
  have pow_sum {ι : Type} (s : Finset ι) (f : ι → ℤ) : lam ^ (∑ i ∈ s, f i) = ∏ i ∈ s, lam ^ f i := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => simp [hi, zpow_add₀ hl, ih]
  simp only [pairWeight, Fintype.prod_prod_type, Finset.prod_mul_distrib, zpow_neg, Finset.prod_inv_distrib,
    gap, pow_sum, mono, diff_height, div_eq_mul_inv]

private theorem gap_trim {n : ℕ} (A : Fin (n+1) → Fin (n+1) → Fin 3) (B : Fin n → Fin n → Fin 3) :
    gap A B = ∑ i : Fin n, ∑ j : Fin n, (height B (i.val+1) (j.val+1) - height A (i.val+1) (j.val+1)) := by
  rw [gap, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ, (height_first A _).2, (height_first B _).2, sub_zero,
    Finset.sum_const_zero, zero_add]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ, (height_first A _).1, (height_first B _).1, sub_zero, zero_add]

private def rise {n : ℕ} (B : Fin n → Fin n → Fin 3) (i j : Fin n) : ℤ :=
  height B (i.val+1) (j.val+1) - height B i.val j.val

private theorem gap_raise {n : ℕ} {B : Fin n → Fin n → Fin 3} (hB : B ∈ asm n)
    {s : Fin n × Fin n → Fin 2} (hs : s ∈ Fintype.piFinset (upperOpts B)) :
    gap (raiseMatrix B s) B = ∑ i : Fin n, ∑ j : Fin n, (rise B i j - (s (i,j)).val) := by
  rw [gap_trim]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [raised_height hB hs _ _ (by omega) (by omega), upper_val, rise]
  ring

private theorem gap_lower {n : ℕ} {B : Fin (n+1) → Fin (n+1) → Fin 3} (hB : B ∈ asm (n+1))
    {t : Fin (n+1) × Fin (n+1) → Fin 2} (ht : t ∈ Fintype.piFinset (opts B)) :
    gap B (realize B t) = ∑ i : Fin (n+1), ∑ j : Fin (n+1), ((t (i,j)).val : ℤ) := by
  simp only [gap, realize_height hB ht, add_sub_cancel_left]

private def upperSet (u v z : ℤ) : Finset (Fin 2) :=
  Finset.univ.filter (fun t => u ≤ (t.val : ℤ) ∧ v ≤ (t.val : ℤ) ∧ (t.val : ℤ) ≤ u + v + z)

private theorem cell_sums {q : ℚ} {u v : ℤ} (z : Fin 3)
    (hu : bit u) (hv : bit v) (hu' : bit (u + ((z.val : ℤ) - 1)))
    (hv' : bit (v + ((z.val : ℤ) - 1))) (hn : z = 0 → 1 + q ≠ 0) :
    let b : ℤ := (z.val : ℤ) - 1
    (∑ s ∈ upperSet u v b, q ^ (u + v + b - s.val)) =
    (1 + q) ^ b * ∑ t ∈ choices u v b, q ^ ((t.val : ℤ)) := by
  obtain ⟨_, _⟩ := hu
  obtain ⟨_, _⟩ := hv
  unfold bit at hu' hv'
  interval_cases u <;> interval_cases v <;> fin_cases z <;>
    norm_num [upperSet, choices, Finset.sum_filter, Fin.sum_univ_two] at *
  field_simp at *
  all_goals grind

private theorem nonempty_choices {u v : ℤ} (z : Fin 3)
    (hu : bit u) (hv : bit v) (hu' : bit (u + ((z.val : ℤ) - 1)))
    (hv' : bit (v + ((z.val : ℤ) - 1))) :
    (upperSet u v (z.val - 1 : ℤ)).Nonempty ∧ (choices u v (z.val - 1 : ℤ)).Nonempty := by
  obtain ⟨_, _⟩ := hu
  obtain ⟨_, _⟩ := hv
  unfold bit at hu' hv'
  interval_cases u <;> interval_cases v <;> fin_cases z <;>
    norm_num [upperSet, choices] at * <;> decide

private def factors {ι : Type} [Fintype ι] (x : ι → ℚ) (a : ι → ℤ) :=
  ∏ p, x p ^ a p

private def bigExp {n : ℕ} (B : Fin n → Fin n → Fin 3) (s : Fin n × Fin n → Fin 2)
    (p : Fin n × Fin n) : ℤ := rise B p.1 p.2 - (s p).val

private def smallExp {n : ℕ} (t : Fin n × Fin n → Fin 2) (p : Fin n × Fin n) : ℤ := (t p).val

private def squareRatio {n : ℕ} (X : ℕ → ℕ → ℚ) (p : Fin n × Fin n) := ratio X p.1.val p.2.val

private theorem mono_ne {n : ℕ} {X : ℕ → ℕ → ℚ} (hx : ∀ i < n, ∀ j < n, X i j ≠ 0)
    (H : ℕ → ℕ → ℤ) : mono n X H ≠ 0 := by
  unfold mono
  exact Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j _ =>
    zpow_ne_zero _ (hx _ i.isLt _ j.isLt)

private theorem fac_ne {ι : Type} [Fintype ι] {x : ι → ℚ} (hx : ∀ p, x p ≠ 0) (a : ι → ℤ) :
    factors x a ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => zpow_ne_zero _ (hx p)

private theorem rat_ne {n : ℕ} {X : ℕ → ℕ → ℚ} (hx : ∀ i < n+1, ∀ j < n+1, X i j ≠ 0)
    (p : Fin n × Fin n) : squareRatio X p ≠ 0 := by
  unfold squareRatio ratio
  exact div_ne_zero (mul_ne_zero (hx _ (by omega) _ (by omega)) (hx _ (by omega) _ (by omega)))
    (mul_ne_zero (hx _ (by omega) _ (by omega)) (hx _ (by omega) _ (by omega)))

private theorem fac_div {ι : Type} [Fintype ι] {lam : ℚ} (hl : lam ≠ 0) (x : ι → ℚ) (a : ι → ℤ) :
    factors (fun p => lam / x p) a = lam ^ (∑ p, a p) / factors x a := by
  classical
  unfold factors
  simp_rw [div_zpow]
  rw [Finset.prod_div_distrib]
  congr 1
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | insert p s hp ih => simp [hp, zpow_add₀ hl, ih]

private theorem normalize_pair {n : ℕ} {B : Fin (n+1) → Fin (n+1) → Fin 3}
    (hB : B ∈ asm (n+1)) {s t : Fin (n+1) × Fin (n+1) → Fin 2}
    (hs : s ∈ Fintype.piFinset (upperOpts B)) (ht : t ∈ Fintype.piFinset (opts B))
    (X : ℕ → ℕ → ℚ) (hx : ∀ i < n+2, ∀ j < n+2, X i j ≠ 0) {lam : ℚ} (hl : lam ≠ 0) :
    let A := raiseMatrix B s
    let C := realize B t
    let q := fun p : Fin (n+1) × Fin (n+1) => lam / squareRatio X p
    lam ^ gap A B * mono (n+2) X (height A) / factors q (bigExp B s) =
      lam ^ gap B C / mono n (downRight X) (height C) / factors q (smallExp t) *
      (mono (n+1) X (height B) * mono (n+1) (downRight X) (height B)) := by
  classical
  dsimp only
  let A := raiseMatrix B s
  let C := realize B t
  have hA : A ∈ asm (n+2) := (Finset.mem_filter.mp (raised_mem hB hs)).1
  have hC : C ∈ asm n := (Finset.mem_filter.mp (realize_mem hB ht)).1
  have hm := three_mono hA hB hC X hx
  have hd (i j : Fin (n+1)) : discrepancy (height A) (height B) (height C) (i.val+1) (j.val+1) =
      smallExp t (i,j) - bigExp B s (i,j) := by
    simp only [discrepancy, shifted, Nat.add_sub_cancel, A, C, raised_height hB hs (i.val+1) (j.val+1) (by omega) (by omega),
      upper_val, realize_height hB ht, smallExp, bigExp, rise]
    ring
  have rat (p : Fin (n+1) × Fin (n+1)) := rat_ne hx p
  have hF : (∏ i : Fin (n+1), ∏ j : Fin (n+1), ratio X i.val j.val ^
      discrepancy (height A) (height B) (height C) (i.val+1) (j.val+1)) =
      factors (squareRatio X) (smallExp t) / factors (squareRatio X) (bigExp B s) := by
    simp only [factors, Fintype.prod_prod_type, ← Finset.prod_div_distrib, hd]
    apply Finset.prod_congr rfl
    intro i _
    apply Finset.prod_congr rfl
    intro j _
    exact zpow_sub₀ (rat (i,j)) _ _
  rw [hF] at hm
  have ha : gap A B = ∑ p, bigExp B s p := by
    rw [gap_raise hB hs, Fintype.sum_prod_type]
    rfl
  have hb : gap B C = ∑ p, smallExp t p := by
    rw [gap_lower hB ht, Fintype.sum_prod_type]
    rfl
  change lam ^ gap A B * _ / _ = lam ^ gap B C / _ / _ * _
  rw [ha, hb, fac_div hl, fac_div hl]
  have h₁ := mono_ne (n := n+1) (X := X) (fun i hi j hj => hx i (by omega) j (by omega)) (height B)
  have h₂ := mono_ne (n := n+1) (X := downRight X) (fun i hi j hj => hx (i+1) (by omega) (j+1) (by omega)) (height B)
  have h₃ := mono_ne (n := n) (X := downRight X) (fun i hi j hj => hx (i+1) (by omega) (j+1) (by omega)) (height C)
  have h₄ := fac_ne rat (bigExp B s)
  have h₅ := fac_ne rat (smallExp t)
  have h₆ := zpow_ne_zero (∑ p, bigExp B s p) hl
  have h₇ := zpow_ne_zero (∑ p, smallExp t p) hl
  change lam ^ _ * mono (n+2) X (height A) / _ = lam ^ _ / mono n (downRight X) (height C) / _ * _
  field_simp at hm ⊢
  linear_combination hm

private theorem kernel_sum {n : ℕ} {B : Fin n → Fin n → Fin 3} (hB : B ∈ asm n)
    (q : Fin n × Fin n → ℚ) (hn : ∀ p, B p.1 p.2 = 0 → 1 + q p ≠ 0) :
    (∑ s ∈ Fintype.piFinset (upperOpts B), factors q (bigExp B s)) =
    factors (fun p => 1 + q p) (fun p => e B p.1 p.2) *
      ∑ t ∈ Fintype.piFinset (opts B), factors q (smallExp t) := by
  simp only [factors, bigExp, smallExp]
  rw [← Finset.prod_univ_sum (upperOpts B) (fun p (a : Fin 2) => q p ^ (rise B p.1 p.2 - a.val)),
    ← Finset.prod_univ_sum (opts B) (fun p (a : Fin 2) => q p ^ (a.val : ℤ)), ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  rintro ⟨i,j⟩ _
  obtain ⟨hu,hv,hu',hv'⟩ := edges_bit hB i j
  have hr : rise B i j = above B i j + leftSum B i j + e B i j := by
    rw [rise, height_diag]
    ring
  simp only [hr]
  exact cell_sums (B i j) hu hv hu' hv' (hn (i,j))

private def num (lam : ℚ) (X : ℕ → ℕ → ℚ) (i j : ℕ) :=
  X i j * X (i+1) (j+1) + lam * X i (j+1) * X (i+1) j

private theorem fixed_step {n : ℕ} {B : Fin (n+1) → Fin (n+1) → Fin 3}
    (hB : B ∈ asm (n+1)) {lam : ℚ} (hl : lam ≠ 0) (X Y : ℕ → ℕ → ℚ)
    (hx : ∀ i < n+2, ∀ j < n+2, X i j ≠ 0)
    (hn : ∀ i j : Fin (n+1), B i j = 0 → num lam X i.val j.val ≠ 0) :
    (∑ A ∈ upperNeighbors B, pairWeight lam X Y A B) =
      ∑ C ∈ neighbors B, pairWeight lam (fun i j => num lam X i j / Y i j) (downRight X) B C := by
  classical
  let q (p : Fin (n+1) × Fin (n+1)) := lam / squareRatio X p
  let S := Fintype.piFinset (upperOpts B)
  let T := Fintype.piFinset (opts B)
  let u s := factors q (bigExp B s)
  let v t := factors q (smallExp t)
  let L s := lam ^ gap (raiseMatrix B s) B * mono (n+2) X (height (raiseMatrix B s))
  let R t := lam ^ gap B (realize B t) / mono n (downRight X) (height (realize B t))
  let K := mono (n+1) X (height B) * mono (n+1) (downRight X) (height B)
  have hq (p) : q p ≠ 0 := div_ne_zero hl (rat_ne hx p)
  have h₁ (s) : u s ≠ 0 := fac_ne hq _
  have h₂ (t) : v t ≠ 0 := fac_ne hq _
  have hnq (p : Fin (n+1) × Fin (n+1)) :
      X p.1.val p.2.val * X (p.1.val+1) (p.2.val+1) * (1 + q p) = num lam X p.1.val p.2.val := by
    unfold q squareRatio ratio num
    have a := hx p.1.val (by omega) p.2.val (by omega)
    have b := hx (p.1.val+1) (by omega) (p.2.val+1) (by omega)
    have c := hx p.1.val (by omega) (p.2.val+1) (by omega)
    have d := hx (p.1.val+1) (by omega) p.2.val (by omega)
    field_simp
  have hh (p : Fin (n+1) × Fin (n+1)) := by
    obtain ⟨hu,hv,hu',hv'⟩ := edges_bit hB p.1 p.2
    exact nonempty_choices (B p.1 p.2) hu hv hu' hv'
  obtain ⟨s₀,hs₀⟩ : S.Nonempty := Fintype.piFinset_nonempty.mpr (fun p => (hh p).1)
  obtain ⟨t₀,ht₀⟩ : T.Nonempty := Fintype.piFinset_nonempty.mpr (fun p => (hh p).2)
  let c := R t₀ / v t₀
  have eqs (s) (hs : s ∈ S) (t) (ht : t ∈ T) : L s / u s = R t / v t * K :=
    normalize_pair hB hs ht X hx hl
  have hL (s) (hs : s ∈ S) : L s = c * K * u s := (div_eq_iff (h₁ s)).mp (eqs s hs t₀ ht₀)
  have Kn : K ≠ 0 := mul_ne_zero
    (mono_ne (fun i hi j hj => hx i (by omega) j (by omega)) _)
    (mono_ne (fun i hi j hj => hx (i+1) (by omega) (j+1) (by omega)) _)
  have hR (t) (ht : t ∈ T) : R t = c * v t := by
    apply (div_eq_iff (h₂ t)).mp
    apply mul_right_cancel₀ Kn
    exact (eqs s₀ hs₀ t ht).symm.trans (eqs s₀ hs₀ t₀ ht₀)
  let E := factors (fun p => 1 + q p) (fun p => e B p.1 p.2)
  have hsum : ∑ s ∈ S, u s = E * ∑ t ∈ T, v t := by
    apply kernel_sum hB
    intro p hp hh'
    exact hn p.1 p.2 hp (by rw [← hnq p, hh', mul_zero])
  let Z i j := num lam X i j / Y i j
  have hZ : mono (n+1) Z (height B) = K * E / mono (n+1) Y (height B) := by
    simp only [K, E, mono, factors, Fintype.prod_prod_type, ← Finset.prod_mul_distrib,
      ← Finset.prod_div_distrib, diff_height]
    apply Finset.prod_congr rfl
    intro i _
    apply Finset.prod_congr rfl
    intro j _
    rw [← mul_zpow, ← mul_zpow, ← div_zpow]
    change (num lam X i.val j.val / _) ^ _ = _
    rw [← hnq (i,j)]
    rfl
  rw [← raise_sum hB (fun s => L s / mono (n+1) Y (height B)) _ (fun s _ => (pair_sep hl X Y _ _).symm),
    ← lift_sum hB (fun t => mono (n+1) Z (height B) * R t) _ (fun t _ => by rw [pair_sep hl]; unfold R; ring)]
  change (∑ s ∈ S, L s / _) = ∑ t ∈ T, _ * R t
  rw [← Finset.sum_div, ← Finset.mul_sum]
  rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR, ← Finset.mul_sum, ← Finset.mul_sum, hsum, hZ]
  ring

private theorem negative_inside {n : ℕ} {A : Fin n → Fin n → Fin 3} (hA : A ∈ asm n)
    (i j : Fin n) (hn : e A i j < 0) : 0 < i.val ∧ i.val+1 < n ∧ 0 < j.val ∧ j.val+1 < n := by
  obtain ⟨ha,hl,ha',hl'⟩ := edges_bit hA i j
  obtain ⟨_,hr,hc⟩ := (Finset.mem_filter.mp hA).2
  have a : accum (fun k => e A k j) i.val = above A i j := rfl
  have b : accum (e A i) j.val = leftSum A i j := rfl
  have c := accum_next (fun k => e A k j) i
  have d := accum_next (e A i) j
  have u : accum (fun k => e A k j) n = 1 := (accum_all _).trans (hc j)
  have v : accum (e A i) n = 1 := (accum_all _).trans (hr i)
  unfold bit at *
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra! hh
    rw [show i.val = 0 by omega, accum_zero] at a
    omega
  · by_contra! hh
    rw [show i.val+1 = n by omega, u, a] at c
    omega
  · by_contra! hh
    rw [show j.val = 0 by omega, accum_zero] at b
    omega
  · by_contra! hh
    rw [show j.val+1 = n by omega, v, b] at d
    omega

open Filter Topology in
private theorem sparse_step {n : ℕ} {B : Fin (n+1) → Fin (n+1) → Fin 3}
    (hB : B ∈ asm (n+1)) {lam : ℚ} (hl : lam ≠ 0) (X Y Z : ℕ → ℕ → ℚ)
    (hx : ∀ i, 0 < i → i < n+1 → ∀ j, 0 < j → j < n+1 → X i j ≠ 0)
    (hy : ∀ i < n+1, ∀ j < n+1, Y i j ≠ 0)
    (hz : ∀ i, 0 < i → i < n → ∀ j, 0 < j → j < n → Z i j ≠ 0)
    (he : ∀ i < n+1, ∀ j < n+1, Z i j * Y i j = num lam X i j) :
    (∑ A ∈ upperNeighbors B, pairWeight lam X Y A B) =
      ∑ C ∈ neighbors B, pairWeight lam Z (downRight X) B C := by
  classical
  let X' (t : ℚ) i j := if X i j = 0 then t else X i j
  let Z' (t : ℚ) i j := num lam (X' t) i j / Y i j
  let f := 𝓝[≠] (0 : ℚ)
  have hlim (i j : ℕ) : Tendsto (fun t => X' t i j) f (𝓝 (X i j)) := by
    by_cases hh : X i j = 0
    · simp only [X', hh, ite_true]
      exact (show Tendsto id f (𝓝 (0 : ℚ)) from nhdsWithin_le_nhds)
    · simp [X', hh]
  have zlim (i j : Fin (n+1)) : Tendsto (fun t => Z' t i.val j.val) f (𝓝 (Z i.val j.val)) := by
    have h := he i.val i.isLt j.val j.isLt
    rw [(eq_div_iff (hy _ i.isLt _ j.isLt)).mpr h]
    unfold Z' num
    exact (((hlim _ _).mul (hlim _ _)).add ((tendsto_const_nhds.mul (hlim _ _)).mul (hlim _ _))).div_const _
  have hni (i j : Fin (n+1)) (hb : B i j = 0) : e B i j < 0 := by simp [e, hb]
  have hZ0 (i j : Fin (n+1)) (hb : B i j = 0) : Z i.val j.val ≠ 0 := by
    obtain ⟨a,b,c,d⟩ := negative_inside hB i j (hni i j hb)
    exact hz _ a (by omega) _ c (by omega)
  have hNZ (t : ℚ) (i j : Fin (n+1)) (hb : B i j = 0) :
      num lam (X' t) i.val j.val ≠ 0 := by
    obtain ⟨a,b,c,d⟩ := negative_inside hB i j (hni i j hb)
    have hh (i j : ℕ) (a : 0 < i) (b : i < n+1) (c : 0 < j) (d : j < n+1) :
        X' t i j = X i j := by simp [X', hx i a b j c d]
    have eq : num lam (X' t) i.val j.val = num lam X i.val j.val := by
      unfold num
      rw [hh _ _ a i.isLt c j.isLt, hh _ _ (by omega) b (by omega) d,
        hh _ _ a i.isLt (by omega) d, hh _ _ (by omega) b c j.isLt]
    rw [eq, ← he _ i.isLt _ j.isLt]
    exact mul_ne_zero (hZ0 i j hb) (hy _ i.isLt _ j.isLt)
  apply tendsto_nhds_unique_of_eventuallyEq (l := f)
    (f := fun t => ∑ A ∈ upperNeighbors B, pairWeight lam (X' t) Y A B)
    (g := fun t => ∑ C ∈ neighbors B, pairWeight lam (Z' t) (downRight (X' t)) B C)
  · apply tendsto_finsetSum
    intro A hA
    apply Tendsto.mul _ tendsto_const_nhds
    apply tendsto_finsetProd
    intro p _
    apply tendsto_const_nhds.mul
    apply (hlim _ _).zpow₀
    by_cases hh : 0 ≤ e A p.1 p.2
    · exact Or.inr hh
    obtain ⟨a,b,c,d⟩ := negative_inside (Finset.mem_filter.mp hA).1 p.1 p.2 (by omega)
    exact Or.inl (hx _ a (by omega) _ c (by omega))
  · apply tendsto_finsetSum
    intro C _
    apply Tendsto.mul
    · apply tendsto_finsetProd
      intro p _
      apply tendsto_const_nhds.mul
      apply (zlim p.1 p.2).zpow₀
      by_cases hh : B p.1 p.2 = 0
      · exact Or.inl (hZ0 _ _ hh)
      · right
        unfold e
        have hv : (B p.1 p.2).val ≠ 0 := fun he => hh (Fin.ext he)
        omega
    · apply tendsto_finsetProd
      intro p _
      exact (hlim (p.1.val+1) (p.2.val+1)).zpow₀ _ (Or.inl (hx _ (by omega) (by omega) _ (by omega) (by omega)))
  · filter_upwards [show ∀ᶠ t : ℚ in f, t ≠ 0 from self_mem_nhdsWithin] with t ht
    apply fixed_step hB hl _ _ _ (hNZ t)
    intro i _ j _
    by_cases hh : X i j = 0 <;> simp [X', hh, ht]

private theorem partition_zero (lam : ℚ) (hl : lam ≠ 0) (X Y : ℕ → ℕ → ℚ) :
    partition 0 lam X Y = X 0 0 := by
  rw [← one_total lam X, total_partition 0 hl]
  simp only [partition, pairWeight, Finset.univ_eq_empty, Finset.prod_empty, mul_one]

private theorem condense {N : ℕ} {lam : ℚ} (hl : lam ≠ 0) (D : ℕ → ℕ → ℕ → ℚ)
    (hd : ∀ k i j : ℕ, 1 ≤ k → i + k < N → j + k < N →
      D (k - 1) (i + 1) (j + 1) ≠ 0 ∧
      D (k + 1) i j * D (k - 1) (i + 1) (j + 1) =
        D k i j * D k (i + 1) (j + 1) + lam * D k i (j + 1) * D k (i + 1) j) :
    ∀ k r, 1 ≤ r → r+k = N → partition k lam (D r) (downRight (D (r-1))) = D N 0 0 := by
  classical
  have nz (r i j : ℕ) (hi : 0 < i) (hj : 0 < j) (bi : i+r < N) (bj : j+r < N) :
      D r i j ≠ 0 := by
    have hh := (hd (r+1) (i-1) (j-1) (by omega) (by omega) (by omega)).1
    simpa only [Nat.add_sub_cancel, Nat.sub_add_cancel (show 1 ≤ i by omega),
      Nat.sub_add_cancel (show 1 ≤ j by omega)] using hh
  intro k
  induction k with
  | zero =>
    intro r _ he
    rw [partition_zero lam hl]
    simp_all
  | succ k ih =>
    intro r hr he
    have step : partition (k+1) lam (D r) (downRight (D (r-1))) =
        partition k lam (D (r+1)) (downRight (D r)) := by
      rw [partition_swap, partition]
      apply Finset.sum_congr rfl
      intro B hB
      apply sparse_step hB hl
      · intro i hi bi j hj bj
        exact nz _ _ _ hi hj (by omega) (by omega)
      · intro i hi j hj
        exact (hd r i j hr (by omega) (by omega)).1
      · intro i hi bi j hj bj
        exact nz _ _ _ hi hj (by omega) (by omega)
      · intro i hi j hj
        exact (hd r i j hr (by omega) (by omega)).2
    rw [step]
    exact ih (r+1) (by omega) (by omega)

private theorem base_total {n : ℕ} {lam : ℚ} (M : ℕ → ℕ → ℚ) (D : ℕ → ℕ → ℕ → ℚ)
    (hn : 1 ≤ n) (hl : lam ≠ 0) (h0 : ∀ i j, D 0 i j = 1) (h1 : ∀ i j, D 1 i j = M i j)
    (hd : ∀ k i j : ℕ, 1 ≤ k → i + k < n → j + k < n →
      D (k - 1) (i + 1) (j + 1) ≠ 0 ∧
      D (k + 1) i j * D (k - 1) (i + 1) (j + 1) =
        D k i j * D k (i + 1) (j + 1) + lam * D k i (j + 1) * D k (i + 1) j) :
    D n 0 0 = total n lam M := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  rw [total_partition k hl]
  have hh := condense hl D hd k 1 (by omega) (by omega)
  have hX : D 1 = M := funext fun i => funext fun j => h1 i j
  have hY : downRight (D (1-1)) = (fun _ _ => 1) :=
    funext fun i => funext fun j => h0 (i+1) (j+1)
  rw [hX, hY] at hh
  exact hh.symm

private def modified {n : ℕ} (i j : Fin n) (x y t : ℚ) (B : ℕ → ℕ → ℚ) (a b : ℕ) :=
  B a b * (if a = i.val ∧ b < j.val then x else 1) *
    (if b = j.val ∧ a < i.val then y else 1) * (if a = i.val ∧ b = j.val then t else 1)

private def wt {n : ℕ} (lam : ℚ) (B : ℕ → ℕ → ℚ) (A : Fin n → Fin n → Fin 3) :=
  lam ^ (Finset.univ.sum (fun p : (Fin n × Fin n) × (Fin n × Fin n) =>
    if p.1.1 < p.2.1 ∧ p.2.2 < p.1.2 then e A p.1.1 p.1.2 * e A p.2.1 p.2.2 else 0) : ℤ) *
    (1 + 1 / lam) ^ (Finset.univ.filter (fun p : Fin n × Fin n => A p.1 p.2 = 0)).card *
    Finset.univ.prod (fun p : Fin n × Fin n => B p.1.val p.2.val ^ e A p.1 p.2)

private theorem masked {ι : Type*} [Fintype ι] (c : ι → Prop) [DecidablePred c]
    (v : ι → ℤ) {x : ℚ} (hx : x ≠ 0) :
    (∏ p, (if c p then x else 1) ^ v p) = x ^ (∑ p, if c p then v p else 0) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    rw [Finset.prod_insert hp, Finset.sum_insert hp, ih]
    by_cases h : c p <;> simp [h, zpow_add₀ hx]

private theorem weight_change {n : ℕ} (i j : Fin n) {x y t : ℚ} (hx : x ≠ 0)
    (hy : y ≠ 0) (ht : t ≠ 0) (lam : ℚ) (B : ℕ → ℕ → ℚ) (A : Fin n → Fin n → Fin 3) :
    wt lam (modified i j x y t B) A =
    (x ^ leftSum A i j * y ^ above A i j * t ^ e A i j) * wt lam B A := by
  have row : (∑ p : Fin n × Fin n, if p.1.val = i.val ∧ p.2.val < j.val then e A p.1 p.2 else 0) =
      leftSum A i j := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp [leftSum, ← Fin.ext_iff, ite_and]
  have col : (∑ p : Fin n × Fin n, if p.2.val = j.val ∧ p.1.val < i.val then e A p.1 p.2 else 0) =
      above A i j := by
    rw [Fintype.sum_prod_type]
    simp [above, ← Fin.ext_iff, ite_and]
  have cell : (∑ p : Fin n × Fin n, if p.1.val = i.val ∧ p.2.val = j.val then e A p.1 p.2 else 0) =
      e A i j := by simp [Fintype.sum_prod_type, ← Fin.ext_iff, ite_and]
  simp only [wt, modified, mul_zpow, Finset.prod_mul_distrib]
  rw [masked _ _ hx, masked _ _ hy, masked _ _ ht, row, col, cell]
  ring

private theorem split_total {n : ℕ} (i j : Fin n) {x y t : ℚ} (hx : x ≠ 0)
    (hy : y ≠ 0) (ht : t ≠ 0) (lam : ℚ) (B : ℕ → ℕ → ℚ) :
    total n lam (modified i j x y t B) =
    t * ((asm n).filter (fun A => A i j = 2)).sum (wt lam B) +
    (x * y / t) * ((asm n).filter (fun A => A i j = 0)).sum (wt lam B) +
    ((asm n).filter (fun A => A i j = 1 ∧ (Finset.univ.filter (fun l : Fin n => l < j)).sum (fun l => e A i l) = 0 ∧ (Finset.univ.filter (fun l : Fin n => l < i)).sum (fun l => e A l j) = 0)).sum (wt lam B) +
    x * y * ((asm n).filter (fun A => A i j = 1 ∧ (Finset.univ.filter (fun l : Fin n => l < j)).sum (fun l => e A i l) = 1 ∧ (Finset.univ.filter (fun l : Fin n => l < i)).sum (fun l => e A l j) = 1)).sum (wt lam B) +
    x * ((asm n).filter (fun A => A i j = 1 ∧ (Finset.univ.filter (fun l : Fin n => l < j)).sum (fun l => e A i l) = 1 ∧ (Finset.univ.filter (fun l : Fin n => l < i)).sum (fun l => e A l j) = 0)).sum (wt lam B) +
    y * ((asm n).filter (fun A => A i j = 1 ∧ (Finset.univ.filter (fun l : Fin n => l < j)).sum (fun l => e A i l) = 0 ∧ (Finset.univ.filter (fun l : Fin n => l < i)).sum (fun l => e A l j) = 1)).sum (wt lam B) := by
  change (asm n).sum (wt lam (modified i j x y t B)) = _
  simp only [Finset.mul_sum, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro A hA
  have hr : (∑ a, if a < j then e A i a else 0) = leftSum A i j := rfl
  have hc : (∑ a, if a < i then e A a j else 0) = above A i j := rfl
  simp only [hr, hc]
  rw [weight_change i j hx hy ht]
  obtain ⟨hu, hw, hue, hwe⟩ := edges_bit hA i j
  unfold bit at *
  have hu' : above A i j = 0 ∨ above A i j = 1 := by omega
  have hw' : leftSum A i j = 0 ∨ leftSum A i j = 1 := by omega
  have hz : A i j = 0 ∨ A i j = 1 ∨ A i j = 2 := by
    have h := (A i j).isLt
    omega
  rcases hz with hz | hz | hz <;> rcases hu' with hu' | hu' <;> rcases hw' with hw' | hw' <;>
    first
    | solve | norm_num [e, hz, hu'] at hue
    | solve | norm_num [e, hz, hw'] at hwe
    | norm_num [e, hz, hu', hw', div_eq_mul_inv]

end PEqualNP.Outside.L_lib_25799

theorem PEqualNP.Outside.L_lib_25799 : ∀ (n : ℕ) (cp cq : Fin n) (lam x y t : ℚ) (B : ℕ → ℕ → ℚ) (D : ℕ → ℕ → ℕ → ℚ),
  lam ≠ 0 → x ≠ 0 → y ≠ 0 → t ≠ 0 → (∀ i j : ℕ, i < n → j < n → B i j ≠ 0) →
  let M : ℕ → ℕ → ℚ := fun a b =>
    B a b * (if a = cp.val ∧ b < cq.val then x else 1) * (if b = cq.val ∧ a < cp.val then y else 1) *
      (if a = cp.val ∧ b = cq.val then t else 1)
  (∀ i j : ℕ, D 0 i j = 1) → (∀ i j : ℕ, D 1 i j = M i j) →
  (∀ k i j : ℕ, 1 ≤ k → i + k < n → j + k < n →
    D (k - 1) (i + 1) (j + 1) ≠ 0 ∧
    D (k + 1) i j * D (k - 1) (i + 1) (j + 1) =
      D k i j * D k (i + 1) (j + 1) + lam * D k i (j + 1) * D k (i + 1) j) →
  let e : (Fin n → Fin n → Fin 3) → Fin n → Fin n → ℤ := fun A i j => ((A i j).val : ℤ) - 1
  let asm : Finset (Fin n → Fin n → Fin 3) := Finset.univ.filter (fun A : Fin n → Fin n → Fin 3 =>
    (∀ i j : Fin n,
      0 ≤ (Finset.univ.filter (fun l : Fin n => l ≤ j)).sum (fun l => e A i l) ∧
      (Finset.univ.filter (fun l : Fin n => l ≤ j)).sum (fun l => e A i l) ≤ 1 ∧
      0 ≤ (Finset.univ.filter (fun l : Fin n => l ≤ i)).sum (fun l => e A l j) ∧
      (Finset.univ.filter (fun l : Fin n => l ≤ i)).sum (fun l => e A l j) ≤ 1) ∧
    (∀ i : Fin n, Finset.univ.sum (fun l : Fin n => e A i l) = 1) ∧
    (∀ j : Fin n, Finset.univ.sum (fun l : Fin n => e A l j) = 1))
  let W : (Fin n → Fin n → Fin 3) → ℚ := fun A =>
    lam ^ (Finset.univ.sum (fun p : (Fin n × Fin n) × (Fin n × Fin n) =>
        if p.1.1 < p.2.1 ∧ p.2.2 < p.1.2 then e A p.1.1 p.1.2 * e A p.2.1 p.2.2 else 0) : ℤ) *
    (1 + 1 / lam) ^ (Finset.univ.filter (fun p : Fin n × Fin n => A p.1 p.2 = 0)).card *
    Finset.univ.prod (fun p : Fin n × Fin n => B p.1.val p.2.val ^ (e A p.1 p.2 : ℤ))
  let w : (Fin n → Fin n → Fin 3) → ℤ := fun A => (Finset.univ.filter (fun l : Fin n => l < cq)).sum (fun l => e A cp l)
  let u : (Fin n → Fin n → Fin 3) → ℤ := fun A => (Finset.univ.filter (fun l : Fin n => l < cp)).sum (fun l => e A l cq)
  D n 0 0 =
    t * (asm.filter (fun A => A cp cq = 2)).sum W +
    (x * y / t) * (asm.filter (fun A => A cp cq = 0)).sum W +
    (asm.filter (fun A => A cp cq = 1 ∧ w A = 0 ∧ u A = 0)).sum W +
    x * y * (asm.filter (fun A => A cp cq = 1 ∧ w A = 1 ∧ u A = 1)).sum W +
    x * (asm.filter (fun A => A cp cq = 1 ∧ w A = 1 ∧ u A = 0)).sum W +
    y * (asm.filter (fun A => A cp cq = 1 ∧ w A = 0 ∧ u A = 1)).sum W := by
  intro n cp cq lam x y t B D hl hx hy ht _ M h0 h1 hd ee mats W w u
  have hn := cp.isLt
  rw [PEqualNP.Outside.L_lib_25799.base_total M D (by omega) hl h0 h1 hd]
  exact PEqualNP.Outside.L_lib_25799.split_total cp cq hx hy ht lam B
