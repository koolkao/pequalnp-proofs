import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_483

open PEqualNP.CircuitLowerBounds
open scoped BigOperators

section

structure Params where
  m : ℕ
  j : ℕ
  l : ℕ
  p : ℕ
  hm : 2 ≤ m
  hj : 1 ≤ j
  hl : 1 ≤ l
  hp : 2 ≤ p
  hlm : l + 1 ≤ m

def cap (k : Params) : ℕ :=
  (2 * k.l).factorial * (k.p * (k.l ^ 2 - k.l + 1) - 1) ^ (2 * k.l)

def denom (k : Params) : ℝ := k.m.descFactorial (k.l + 1)

noncomputable def gamma (k : Params) : ℝ := (k.j : ℝ) / (2 * k.j + 1)

noncomputable def iota (k : Params) : ℝ := 2 * (k.j : ℝ) * (k.j + 1) / k.m

noncomputable def escape (k : Params) : ℝ := (1 - gamma k ^ k.l) ^ k.p

noncomputable def posCost (k : Params) : ℝ := (cap k : ℝ) ^ 2 * (1 / denom k)

noncomputable def negCost (k : Params) : ℝ := (cap k : ℝ) ^ 2 * escape k

lemma cap_ge_two (k : Params) : 2 ≤ cap k := by
  have hl := k.hl
  have hp := k.hp
  have hs : 1 ≤ k.l ^ 2 - k.l + 1 := by omega
  have hq : 2 ≤ k.p * (k.l ^ 2 - k.l + 1) := by
    calc
      2 = 2 * 1 := by decide
      _ ≤ k.p * (k.l ^ 2 - k.l + 1) := Nat.mul_le_mul hp hs
  have hb : 0 < k.p * (k.l ^ 2 - k.l + 1) - 1 := by omega
  have hpow : 1 ≤ (k.p * (k.l ^ 2 - k.l + 1) - 1) ^ (2 * k.l) := by
    have h : 0 < (k.p * (k.l ^ 2 - k.l + 1) - 1) ^ (2 * k.l) := pow_pos hb _
    omega
  have hf : 2 ≤ (2 * k.l).factorial := by
    calc
      2 = Nat.factorial 2 := by decide
      _ ≤ (2 * k.l).factorial := Nat.factorial_le (by omega)
  unfold cap
  simpa using Nat.mul_le_mul hf hpow

lemma gamma_bounds (k : Params) : 0 ≤ gamma k ∧ gamma k < 1 := by
  have hj : (0 : ℝ) ≤ k.j := Nat.cast_nonneg _
  have hd : (0 : ℝ) < 2 * k.j + 1 := by linarith
  refine ⟨div_nonneg hj hd.le, (div_lt_iff₀ hd).2 ?_⟩
  linarith

lemma escape_pos (k : Params) : 0 < escape k := by
  have hg := gamma_bounds k
  have hl := k.hl
  exact pow_pos (sub_pos.mpr (pow_lt_one₀ hg.1 hg.2 (show k.l ≠ 0 by omega))) _

abbrev Edge (m : ℕ) := Fin (m * m)
abbrev Graph (m : ℕ) := Edge m → Bool
abbrev Term (m : ℕ) := Finset (Edge m)
abbrev Family (m : ℕ) := Finset (Term m)

def hit {m : ℕ} (t : Term m) (x : Graph m) : Prop :=
  ∀ i ∈ t, x i = true

def accepts {m : ℕ} (F : Family m) (x : Graph m) : Prop :=
  ∃ t ∈ F, hit t x

def address {m : ℕ} (u v : Fin m) : ℕ := u.val * m + v.val

def perfect {m : ℕ} (x : Graph m) : Prop :=
  ∃ σ : Equiv.Perm (Fin m), ∀ u : Fin m,
    (List.ofFn x).getD (address u (σ u)) false = true

def pairOf {m : ℕ} (i : Edge m) : Fin m × Fin m := finProdFinEquiv.symm i

lemma pair_ext {m : ℕ} {a b : Edge m}
    (hr : (pairOf a).1 = (pairOf b).1) (hc : (pairOf a).2 = (pairOf b).2) :
    a = b :=
  finProdFinEquiv.symm.injective (Prod.ext hr hc : pairOf a = pairOf b)

lemma read_pair {m : ℕ} (x : Graph m) (u v : Fin m) :
    (List.ofFn x).getD (address u v) false = x (finProdFinEquiv (u, v)) := by
  have he : address u v = (finProdFinEquiv (u, v)).val := by
    change u.val * m + v.val = v.val + m * u.val
    ring
  rw [he]
  simp [List.getD]
  split
  · rfl
  · rename_i h
    exact (h (finProdFinEquiv (u, v)).isLt).elim

def positive {m : ℕ} (σ : Equiv.Perm (Fin m)) (i : Edge m) : Bool :=
  decide (σ (pairOf i).1 = (pairOf i).2)

lemma pos_edge {m : ℕ} (σ : Equiv.Perm (Fin m)) (i : Edge m) :
    positive σ i = true ↔ σ (pairOf i).1 = (pairOf i).2 := by
  simp [positive]

lemma positive_perfect {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    perfect (positive σ) := by
  refine ⟨σ, fun u => ?_⟩
  rw [read_pair, pos_edge]
  simp [pairOf]

abbrev Vertex (m : ℕ) := Bool × Option (Fin m)
abbrev Label (k : Params) := Fin k.j ⊕ Fin (k.j + 1)
abbrev Colors (k : Params) := Vertex k.m → Label k


def safe {k : Params} : Label k → Bool
  | .inl _ => true
  | .inr _ => false

def score (k : Params) : Label k → ℝ
  | .inl _ => -((k.j : ℝ) + 1)
  | .inr _ => k.j

def realVertex {m : ℕ} (z : Bool × Fin m) : Vertex m := (z.1, some z.2)

lemma realVertex_inj {m : ℕ} : Function.Injective (@realVertex m) := by
  rintro ⟨a, u⟩ ⟨b, v⟩ h
  simpa [realVertex] using h

def negative (k : Params) (c : Colors k) (i : Edge k.m) : Bool :=
  safe (k := k) (c (false, some (pairOf i).1)) ||
    safe (k := k) (c (true, some (pairOf i).2))

noncomputable def avg {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) : ℝ :=
  (∑ w, f w) / (Fintype.card Ω : ℝ)

noncomputable def mass {Ω X : Type*} [Fintype Ω] (sample : Ω → X) (P : X → Prop) : ℝ := by
  classical
  exact avg (fun w => if P (sample w) then 1 else 0)

lemma mass_mono {Ω X : Type*} [Fintype Ω] (f : Ω → X)
    {P Q : X → Prop} (h : ∀ x, P x → Q x) : mass f P ≤ mass f Q := by
  classical
  unfold mass avg
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro w hw
  by_cases hp : P (f w)
  · simp [hp, h (f w) hp]
  · by_cases hq : Q (f w) <;> simp [hp, hq]

lemma mass_cover {Ω X : Type*} [Fintype Ω] (f : Ω → X)
    {P Q R : X → Prop} (h : ∀ x, P x → Q x ∨ R x) :
    mass f P ≤ mass f Q + mass f R := by
  classical
  unfold mass avg
  rw [← add_div, ← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro w hw
  by_cases hp : P (f w)
  · rcases h (f w) hp with hq | hr
    · by_cases hr : R (f w) <;> simp [hp, hq, hr]
    · by_cases hq : Q (f w) <;> simp [hp, hq, hr]
  · by_cases hq : Q (f w) <;> by_cases hr : R (f w) <;> simp [hp, hq, hr]

lemma mass_zero {Ω X : Type*} [Fintype Ω] (f : Ω → X)
    {P : X → Prop} (h : ∀ w, ¬ P (f w)) : mass f P = 0 := by
  classical
  simp [mass, avg, h]

lemma mass_one {Ω X : Type*} [Fintype Ω] [Nonempty Ω] (f : Ω → X)
    {P : X → Prop} (h : ∀ w, P (f w)) : mass f P = 1 := by
  classical
  have hn : (Fintype.card Ω : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Fintype.card_pos : 0 < Fintype.card Ω))
  simp [mass, avg, h, hn]

lemma mass_exists {Ω X I : Type*} [Fintype Ω] (f : Ω → X)
    (S : Finset I) (P : I → X → Prop) (e : ℝ)
    (h : ∀ i ∈ S, mass f (P i) ≤ e) :
    mass f (fun x => ∃ i ∈ S, P i x) ≤ (S.card : ℝ) * e := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [mass, avg]
  | @insert i S hi ih =>
    have hu := mass_cover f (P := fun x => ∃ v ∈ insert i S, P v x)
      (Q := P i) (R := fun x => ∃ v ∈ S, P v x) (by
        rintro x ⟨v, hv, hx⟩
        rcases Finset.mem_insert.mp hv with he | hs
        · subst v
          exact Or.inl hx
        · exact Or.inr ⟨v, hs, hx⟩)
    have ha := h i (Finset.mem_insert_self i S)
    have hb := ih (fun v hv => h v (Finset.mem_insert_of_mem hv))
    rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    linarith

lemma avg_sum {Ω I : Type*} [Fintype Ω] (S : Finset I) (f : I → Ω → ℝ) :
    avg (fun w => ∑ i ∈ S, f i w) = ∑ i ∈ S, avg (f i) := by
  unfold avg
  rw [Finset.sum_comm, Finset.sum_div]

lemma avg_coords {I D : Type*} [Fintype I] [DecidableEq I] [Fintype D] [Nonempty D]
    (S : Finset I) (f : I → D → ℝ) :
    avg (fun c : I → D => ∏ i ∈ S, f i (c i)) = ∏ i ∈ S, avg (f i) := by
  classical
  have full (g : I → D → ℝ) :
      avg (fun c : I → D => ∏ i, g i (c i)) = ∏ i, avg (g i) := by
    unfold avg
    rw [← Fintype.prod_sum]
    simp only [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fun, Nat.cast_pow]
  let g : I → D → ℝ := fun i x => if i ∈ S then f i x else 1
  have hn : (Fintype.card D : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Fintype.card_pos : 0 < Fintype.card D))
  have hg (i : I) : avg (g i) = if i ∈ S then avg (f i) else 1 := by
    by_cases h : i ∈ S
    · simp [g, h]
    · simp [g, h, avg, hn]
  calc
    _ = avg (fun c : I → D => ∏ i, g i (c i)) := by
      congr 1
      funext c
      simp [g, Fintype.prod_ite_mem]
    _ = ∏ i, avg (g i) := full g
    _ = _ := by simp only [hg, Fintype.prod_ite_mem]

lemma score_mean (k : Params) : avg (score k) = 0 := by
  have h : (∑ x : Label k, score k x) = 0 := by
    simp [Label, Fintype.sum_sum_type, score, nsmul_eq_mul] <;> ring
  simp [avg, h]

lemma score_square (k : Params) :
    avg (fun x => score k x * score k x) = (k.j : ℝ) * (k.j + 1) := by
  unfold avg
  have hd : 0 < (Fintype.card (Label k) : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Label k))
  apply (div_eq_iff hd.ne').2
  simp [Label, Fintype.sum_sum_type, score, nsmul_eq_mul] <;> ring

def imbalance (k : Params) (c : Colors k) : ℝ :=
  k.m + ∑ i : Bool × Fin k.m, score k (c (realVertex i))

lemma imbalance_nonpos (k : Params) (c : Colors k)
    (hp : perfect (negative k c)) : imbalance k c ≤ 0 := by
  obtain ⟨σ, hσ⟩ := hp
  let r := fun u : Fin k.m => score k (c (false, some u))
  let s := fun v : Fin k.m => score k (c (true, some v))
  have bound (u : Fin k.m) : r u + s (σ u) ≤ -1 := by
    have he := hσ u
    rw [read_pair] at he
    simp only [negative, pairOf, Equiv.symm_apply_apply] at he
    have hj : (0 : ℝ) ≤ k.j := Nat.cast_nonneg _
    cases ha : c (false, some u) <;> cases hb : c (true, some (σ u)) <;>
      simp [r, s, ha, hb, score, safe] at he ⊢ <;> linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun u _ => bound u)
  rw [Finset.sum_add_distrib, Equiv.sum_comp σ s] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  unfold imbalance
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  first
  | change (k.m : ℝ) + ((∑ v, s v) + ∑ u, r u) ≤ 0
  | change (k.m : ℝ) + ((∑ u, r u) + ∑ v, s v) ≤ 0
  linarith

set_option maxHeartbeats 800000 in
lemma centered_moment (k : Params) :
    avg (fun c : Colors k => (imbalance k c - k.m) ^ 2) =
      2 * (k.m : ℝ) * k.j * (k.j + 1) := by
  classical
  let z := fun (i : Bool × Fin k.m) (c : Colors k) => score k (c (realVertex i))
  let d : ℝ := (k.j : ℝ) * (k.j + 1)
  have pair (i j : Bool × Fin k.m) :
      avg (fun c => z i c * z j c) = if i = j then d else 0 := by
    by_cases h : i = j
    · subst j
      have hs := avg_coords ({realVertex i} : Finset (Vertex k.m))
        (fun _ (x : Label k) => score k x * score k x)
      simpa [z, d, score_square] using hs
    · have hn : realVertex i ≠ realVertex j := fun he => h (realVertex_inj he)
      have hs := avg_coords ({realVertex i, realVertex j} : Finset (Vertex k.m))
        (fun _ => score k)
      simpa [z, hn, h, score_mean] using hs
  calc
    _ = avg (fun c : Colors k =>
        ∑ i : Bool × Fin k.m, ∑ j : Bool × Fin k.m, z i c * z j c) := by
      congr 1
      funext c
      simp [imbalance, z, pow_two, Fintype.sum_mul_sum]
    _ = ∑ i : Bool × Fin k.m, ∑ j : Bool × Fin k.m, if i = j then d else 0 := by
      rw [avg_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [avg_sum]
      exact Finset.sum_congr rfl (fun j _ => pair i j)
    _ = _ := by simp [d, Fintype.card_prod, nsmul_eq_mul] <;> ring

lemma negative_perfect_bound (k : Params) :
    mass (negative k) perfect ≤ iota k := by
  classical
  have hm0 := k.hm
  have hm : 0 < (k.m : ℝ) := by
    exact_mod_cast (show 0 < k.m by omega)
  have hc : mass (negative k) perfect * (k.m : ℝ) ^ 2 ≤
      avg (fun c : Colors k => (imbalance k c - k.m) ^ 2) := by
    unfold mass avg
    rw [div_mul_eq_mul_div, Finset.sum_mul]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Finset.sum_le_sum
    intro c hc
    by_cases hp : perfect (negative k c)
    · simp only [if_pos hp, one_mul]
      have hz := imbalance_nonpos k c hp
      nlinarith only [sq_nonneg (imbalance k c),
        mul_nonpos_of_nonneg_of_nonpos hm.le hz]
    · simp only [if_neg hp, zero_mul]
      exact sq_nonneg _
  rw [centered_moment] at hc
  unfold iota
  apply (le_div_iff₀ hm).2
  by_contra! h
  nlinarith only [hc, mul_pos (sub_pos.mpr h) hm]

def good (k : Params) (t : Term k.m) : Prop :=
  (∃ σ : Equiv.Perm (Fin k.m), hit t (positive σ)) ∧ t.card ≤ k.l

lemma hit_subset {m : ℕ} {s t : Term m} {x : Graph m}
    (hst : s ⊆ t) (ht : hit t x) : hit s x := by
  intro i hi
  exact ht i (hst hi)

lemma good_subset (k : Params) {s t : Term k.m}
    (hst : s ⊆ t) (ht : good k t) : good k s := by
  obtain ⟨⟨σ, hσ⟩, hn⟩ := ht
  exact ⟨⟨σ, hit_subset hst hσ⟩, (Finset.card_le_card hst).trans hn⟩

set_option maxHeartbeats 800000 in
lemma permutation_restriction (k : Params) (t : Term k.m)
    (hc : ∃ σ : Equiv.Perm (Fin k.m), hit t (positive σ))
    (hn : k.l < t.card) :
    mass (@positive k.m) (hit t) ≤ 1 / denom k := by
  classical
  obtain ⟨σ, hσ⟩ := hc
  obtain ⟨s, hst, hlen⟩ := Finset.exists_subset_card_eq
    (show k.l + 1 ≤ t.card by omega)
  let row := fun i : Edge k.m => (pairOf i).1
  let R := s.image row
  have hrow (i : Edge k.m) (hi : i ∈ s) : σ (row i) = (pairOf i).2 :=
    (pos_edge σ i).1 (hσ i (hst hi))
  have hR : R.card = k.l + 1 := by
    change (s.image row).card = _
    rw [Finset.card_image_of_injOn, hlen]
    intro a ha b hb he
    exact pair_ext he ((hrow a ha).symm.trans ((congrArg σ he).trans (hrow b hb)))
  let N := Finset.univ.filter (fun τ : Equiv.Perm (Fin k.m) => hit t (positive τ))
  have hcount : N.card ≤ (permsOfFinset Rᶜ).card := by
    apply Finset.card_le_card_of_injOn (fun τ : Equiv.Perm (Fin k.m) => τ.trans σ.symm)
    · intro τ hτ
      apply mem_perms_of_finset_iff.mpr
      intro u hmoved
      apply Finset.mem_compl.mpr
      intro hu
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
      have htτ := (Finset.mem_filter.mp hτ).2
      have he := (pos_edge τ i).1 (htτ i (hst hi))
      apply hmoved
      change σ.symm (τ (row i)) = row i
      rw [show τ (row i) = σ (row i) from he.trans (hrow i hi).symm]
      exact σ.symm_apply_apply _
    · intro a ha b hb he
      apply Equiv.ext
      intro u
      exact σ.symm.injective (congrArg (fun e : Equiv.Perm (Fin k.m) => e u) he)
  rw [card_perms_of_finset, Finset.card_compl, Fintype.card_fin, hR] at hcount
  have hnat := Nat.mul_le_mul_right (k.m.descFactorial (k.l + 1)) hcount
  rw [Nat.factorial_mul_descFactorial k.hlm] at hnat
  have hd : 0 < (k.m.descFactorial (k.l + 1) : ℝ) := by
    exact_mod_cast (Nat.descFactorial_pos.mpr k.hlm)
  have hm : 0 < (k.m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k.m
  unfold mass avg denom
  simp only [Finset.sum_boole, Fintype.card_perm, Fintype.card_fin]
  apply (div_le_div_iff₀ hm hd).2
  rw [one_mul]
  change (N.card : ℝ) * (k.m.descFactorial (k.l + 1) : ℝ) ≤ (k.m.factorial : ℝ)
  exact_mod_cast hnat

lemma bad_term (k : Params) (t : Term k.m) (hg : ¬ good k t) :
    mass (@positive k.m) (hit t) ≤ 1 / denom k := by
  by_cases hc : ∃ σ : Equiv.Perm (Fin k.m), hit t (positive σ)
  · apply permutation_restriction k t hc
    by_contra! hn
    exact hg ⟨hc, hn⟩
  · have hz := mass_zero (@positive k.m) (P := hit t)
      (fun σ ht => hc ⟨σ, ht⟩)
    rw [hz]
    unfold denom
    positivity

def trial (k : Params) (B : Finset (Vertex k.m)) (c : Colors k) : Prop :=
  ∀ v ∈ B, safe (k := k) (c v) = true

lemma safe_mean (k : Params) :
    avg (fun x : Label k => if safe (k := k) x = true then (1 : ℝ) else 0) =
      gamma k := by
  unfold avg gamma
  rw [Fintype.sum_sum_type]
  simp [Label, safe, two_mul, add_assoc]

lemma trial_mass (k : Params) (B : Finset (Vertex k.m)) :
    mass id (trial k B) = gamma k ^ B.card := by
  classical
  have h := avg_coords B
    (fun _ (x : Label k) => if safe (k := k) x = true then (1 : ℝ) else 0)
  calc
    mass id (trial k B) = avg (fun c : Colors k =>
        ∏ v ∈ B, if safe (k := k) (c v) = true then (1 : ℝ) else 0) := by
      unfold mass
      apply congrArg (fun f : Colors k → ℝ => avg f)
      funext c
      by_cases hc : ∀ v ∈ B, safe (k := k) (c v) = true
      · simp only [id_eq, trial, Finset.prod_boole, if_pos hc]
        apply @if_pos
        exact hc
      · simp only [id_eq, trial, Finset.prod_boole, if_neg hc]
        apply @if_neg
        exact hc
    _ = gamma k ^ B.card := by
      simpa only [safe_mean, Finset.prod_const] using h

lemma trial_union (k : Params) (B D : Finset (Vertex k.m)) (c : Colors k) :
    trial k (B ∪ D) c ↔ trial k B c ∧ trial k D c := by
  constructor
  · intro h
    exact ⟨fun v hv => h v (Finset.mem_union_left _ hv),
      fun v hv => h v (Finset.mem_union_right _ hv)⟩
  · rintro ⟨hB, hD⟩ v hv
    exact (Finset.mem_union.mp hv).elim (hB v) (hD v)

def packed {I V : Type*} (A : Finset I) (D : I → Finset V) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, a ≠ b → Disjoint (D a) (D b)

def failed {I : Type*} (k : Params) (L : Finset I)
    (D : I → Finset (Vertex k.m)) (c : Colors k) : Prop :=
  ∀ a ∈ L, ¬ trial k (D a) c

lemma failed_insert {I : Type*} [DecidableEq I] (k : Params) (L : Finset I)
    (D : I → Finset (Vertex k.m)) (a : I) (c : Colors k) :
    failed k (insert a L) D c ↔ ¬ trial k (D a) c ∧ failed k L D c := by
  simp [failed]

set_option maxHeartbeats 800000 in
lemma mixed_mass {I : Type*} (k : Params) (D : I → Finset (Vertex k.m))
    (L : Finset I) : ∀ B : Finset (Vertex k.m), packed L D →
      (∀ a ∈ L, Disjoint B (D a)) →
      mass id (fun c => trial k B c ∧ failed k L D c) =
        gamma k ^ B.card * ∏ a ∈ L, (1 - gamma k ^ (D a).card) := by
  classical
  induction L using Finset.induction_on with
  | empty =>
    intro B hp hd
    simpa [failed] using trial_mass k B
  | @insert a L ha ih =>
    intro B hp hd
    have hL : packed L D := fun t ht u hu =>
      hp t (Finset.mem_insert_of_mem ht) u (Finset.mem_insert_of_mem hu)
    have hb := hd a (Finset.mem_insert_self _ _)
    have hBL (t : I) (ht : t ∈ L) := hd t (Finset.mem_insert_of_mem ht)
    have hUL (t : I) (ht : t ∈ L) : Disjoint (B ∪ D a) (D t) := by
      have hat : a ≠ t := fun he => ha (he ▸ ht)
      have hat' := hp a (Finset.mem_insert_self _ _) t (Finset.mem_insert_of_mem ht) hat
      apply Finset.disjoint_left.mpr
      intro v hv hvt
      exact (Finset.mem_union.mp hv).elim
        (fun h => Finset.disjoint_left.mp (hBL t ht) h hvt)
        (fun h => Finset.disjoint_left.mp hat' h hvt)
    have split_mass :
        mass id (fun c => trial k B c ∧ failed k (insert a L) D c) =
          mass id (fun c => trial k B c ∧ failed k L D c) -
          mass id (fun c => trial k (B ∪ D a) c ∧ failed k L D c) := by
      unfold mass avg
      rw [← sub_div, ← Finset.sum_sub_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro c hc
      by_cases h₁ : trial k B c <;> by_cases h₂ : trial k (D a) c <;>
        by_cases h₃ : failed k L D c <;>
        simp [failed_insert, trial_union, h₁, h₂, h₃]
    rw [split_mass, ih B hL hBL, ih (B ∪ D a) hL hUL,
      Finset.card_union_of_disjoint hb, pow_add, Finset.prod_insert ha]
    ring

structure Separated (k : Params) (s : Term k.m) (L : Family k.m) : Prop where
  sub : ∀ t ∈ L, s ⊆ t
  cert : ∃ D : Term k.m → Finset (Vertex k.m), packed L D ∧
    (∀ t ∈ L, (D t).card ≤ k.l) ∧
    ∀ t ∈ L, ∀ c, hit s (negative k c) → trial k (D t) c → hit t (negative k c)

lemma petal_failure (k : Params) (s : Term k.m) (L : Family k.m)
    (hs : Separated k s L) :
    mass (negative k) (fun x => hit s x ∧ ¬ accepts L x) ≤
      (1 - gamma k ^ k.l) ^ L.card := by
  classical
  obtain ⟨D, hp, hn, hh⟩ := hs.cert
  have hg := gamma_bounds k
  have h₁ := mass_mono (id : Colors k → Colors k)
    (P := fun c => hit s (negative k c) ∧ ¬ accepts L (negative k c))
    (Q := fun c => trial k ∅ c ∧ failed k L D c) (by
      rintro c ⟨hc, hno⟩
      refine ⟨by simp [trial], ?_⟩
      intro t ht hd
      exact hno ⟨t, ht, hh t ht c hc hd⟩)
  have h₂ := mixed_mass k D L ∅ hp (by simp)
  rw [h₂] at h₁
  simp only [Finset.card_empty, pow_zero, one_mul] at h₁
  have h₃ : (∏ t ∈ L, (1 - gamma k ^ (D t).card)) ≤
      ∏ _t ∈ L, (1 - gamma k ^ k.l) := by
    apply Finset.prod_le_prod₀
    · intro t ht
      exact sub_nonneg.mpr (pow_le_one₀ hg.1 hg.2.le)
    · intro t ht
      linarith only [pow_le_pow_of_le_one hg.1 hg.2.le (hn t ht)]
  exact h₁.trans (by simpa only [Finset.prod_const] using h₃)

lemma term_floor (k : Params) (t : Term k.m) (ht : t.card ≤ k.l) :
    gamma k ^ k.l ≤ mass (negative k) (hit t) := by
  let v := fun i : Edge k.m => (false, some (pairOf i).1)
  let B := t.image v
  have hb : B.card ≤ k.l := Finset.card_image_le.trans ht
  have hg := gamma_bounds k
  calc
    _ ≤ gamma k ^ B.card := pow_le_pow_of_le_one hg.1 hg.2.le hb
    _ = mass id (trial k B) := (trial_mass k B).symm
    _ ≤ _ := by
      apply mass_mono (id : Colors k → Colors k)
        (Q := fun c => hit t (negative k c))
      intro c hc i hi
      have hv := hc (v i) (Finset.mem_image_of_mem v hi)
      change safe (k := k) (c (false, some (pairOf i).1)) = true at hv
      simp [negative, hv]

noncomputable def slot {m : ℕ} (t : Term m) (n : ℕ) : Option (Edge m) :=
  if h : n < t.card then some (t.equivFin.symm ⟨n, h⟩).val else none

lemma slot_sound {m : ℕ} {t : Term m} {n : ℕ} {i : Edge m}
    (h : slot t n = some i) : i ∈ t := by
  unfold slot at h
  split at h
  next hn =>
    have he := Option.some.inj h
    exact he ▸ (t.equivFin.symm ⟨n, hn⟩).property
  next => contradiction

lemma slot_complete {m l : ℕ} {t : Term m} (hl : t.card ≤ l)
    {i : Edge m} (hi : i ∈ t) : ∃ n : Fin l, slot t n.val = some i := by
  let x : t := ⟨i, hi⟩
  let u := t.equivFin x
  refine ⟨⟨u.val, u.isLt.trans_le hl⟩, ?_⟩
  simp [slot, u.isLt, u, x]

def endpoint {m : ℕ} (b : Bool) (i : Edge m) : Fin m :=
  if b then (pairOf i).2 else (pairOf i).1

noncomputable def mark {m l : ℕ} (t : Term m) (q : Bool × Fin l) : Vertex m :=
  (q.1, (slot t q.2.val).map (endpoint q.1))

lemma transfer_slot {m l : ℕ} {a b : Term m} {n : Fin l} {i : Edge m}
    (h : slot a n.val = some i)
    (h₀ : mark a (false, n) = mark b (false, n))
    (h₁ : mark a (true, n) = mark b (true, n)) : i ∈ b := by
  cases hb : slot b n.val with
  | none => simp [mark, h, hb] at h₀
  | some e =>
    have hr : (pairOf i).1 = (pairOf e).1 := by simpa [mark, endpoint, h, hb] using h₀
    have hc : (pairOf i).2 = (pairOf e).2 := by simpa [mark, endpoint, h, hb] using h₁
    exact (pair_ext hr hc) ▸ slot_sound hb

def fixed {m l : ℕ} (R : Finset (Bool × Fin l)) (A : Family m) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ q ∉ R, mark a q = mark b q

noncomputable def labels {m l : ℕ} (R : Finset (Bool × Fin l)) (a : Term m) : Finset (Vertex m) :=
  R.image (mark a)

def limit (k : Params) (n : ℕ) : ℕ := n.factorial * ((k.p - 1) * k.l) ^ n

lemma limit_le_cap (k : Params) : limit k (2 * k.l) ≤ cap k := by
  have hl := k.hl
  have hp := k.hp
  have hsq : k.l + k.l ≤ k.l ^ 2 + 1 := by
    obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero (show k.l ≠ 0 by omega)
    rw [ha]
    nlinarith [Nat.zero_le (a * a)]
  have hq : k.l ≤ k.l ^ 2 - k.l + 1 := by omega
  have hmul := Nat.mul_le_mul_left k.p hq
  have ha : k.p - 1 + 1 = k.p := by omega
  have he := congrArg (fun n : ℕ => n * k.l) ha
  simp only [Nat.add_mul, Nat.one_mul] at he
  have hb : (k.p - 1) * k.l ≤ k.p * (k.l ^ 2 - k.l + 1) - 1 := by omega
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _)

def selected (k : Params) (A : Family k.m) : Prop :=
  ∃ (L : Family k.m) (R : Finset (Bool × Fin k.l)),
    L ⊆ A ∧ L.card = k.p ∧ fixed R L ∧ packed L (labels R)

lemma packed_insert {I V : Type*} [DecidableEq I] {T : Finset I}
    {D : I → Finset V} {a : I} (hp : packed T D)
    (hd : ∀ b ∈ T, Disjoint (D a) (D b)) : packed (insert a T) D := by
  intro x hx y hy hn
  by_cases hxa : x = a
  · subst x
    exact hd y ((Finset.mem_insert.mp hy).resolve_left hn.symm)
  · have hxT := (Finset.mem_insert.mp hx).resolve_left hxa
    rcases Finset.mem_insert.mp hy with hya | hyT
    · subst y
      exact (hd x hxT).symm
    · exact hp x hxT y hyT hn

set_option maxHeartbeats 1600000 in
lemma select_records (k : Params) (n : ℕ) :
    ∀ (A : Family k.m) (R : Finset (Bool × Fin k.l)),
      R.card = n → (∀ t ∈ A, t.card ≤ k.l) → fixed R A →
      limit k n < A.card → selected k A := by
  classical
  induction n with
  | zero =>
    intro A R hr hlen hf hn
    have hR := Finset.card_eq_zero.mp hr
    subst R
    have sub (a : Term k.m) (ha : a ∈ A) (b : Term k.m) (hb : b ∈ A) : a ⊆ b := by
      intro i hi
      obtain ⟨j, hj⟩ := slot_complete (hlen a ha) hi
      exact transfer_slot hj (hf a ha b hb (false, j) (by simp))
        (hf a ha b hb (true, j) (by simp))
    have hc : A.card ≤ 1 := Finset.card_le_one.mpr
      (fun a ha b hb => Finset.Subset.antisymm (sub a ha b hb) (sub b hb a ha))
    simp [limit] at hn
    omega
  | succ n ih =>
    intro A R hr hlen hf hn
    let D : Term k.m → Finset (Vertex k.m) := labels R
    let options := A.powerset.filter (fun T => packed T D)
    have ho : ∅ ∈ options := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powerset.mpr (Finset.empty_subset A), ?_⟩
      intro a ha
      simp at ha
    obtain ⟨T, hT, hmax⟩ := options.exists_max_image Finset.card ⟨∅, ho⟩
    have hTA : T ⊆ A := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
    have hpT : packed T D := (Finset.mem_filter.mp hT).2
    by_cases hbig : k.p ≤ T.card
    · obtain ⟨L, hLT, hc⟩ := Finset.exists_subset_card_eq hbig
      exact ⟨L, R, hLT.trans hTA, hc,
        fun a ha b hb => hf a (hTA (hLT ha)) b (hTA (hLT hb)),
        fun a ha b hb => hpT a (hLT ha) b (hLT hb)⟩
    · let H := T.biUnion D
      have hhit (t : Term k.m) (ht : t ∈ A) : ∃ q ∈ R, mark t q ∈ H := by
        by_cases htT : t ∈ T
        · have hpos : 0 < R.card := by omega
          obtain ⟨q, hq⟩ := Finset.card_pos.mp hpos
          exact ⟨q, hq, Finset.mem_biUnion.mpr
            ⟨t, htT, Finset.mem_image_of_mem (mark t) hq⟩⟩
        · by_contra hnone
          have hd (b : Term k.m) (hb : b ∈ T) : Disjoint (D t) (D b) := by
            apply Finset.disjoint_left.mpr
            intro v hv hvb
            obtain ⟨q, hq, he⟩ := Finset.mem_image.mp hv
            exact hnone ⟨q, hq, he ▸ Finset.mem_biUnion.mpr ⟨b, hb, hvb⟩⟩
          have hopt : insert t T ∈ options := by
            apply Finset.mem_filter.mpr
            exact ⟨Finset.mem_powerset.mpr (Finset.insert_subset ht hTA),
              packed_insert hpT hd⟩
          have hbad := hmax (insert t T) hopt
          rw [Finset.card_insert_of_notMem htT] at hbad
          omega
      let bins := H.product (Finset.univ : Finset (Fin k.l))
      let pos := fun z : Vertex k.m × Fin k.l => (z.1.1, z.2)
      let bucket := fun z : Vertex k.m × Fin k.l =>
        A.filter (fun t => pos z ∈ R ∧ mark t (pos z) = z.1)
      have cover : A ⊆ bins.biUnion bucket := by
        intro t ht
        obtain ⟨q, hq, hh⟩ := hhit t ht
        exact Finset.mem_biUnion.mpr ⟨(mark t q, q.2),
          Finset.mem_product.mpr ⟨hh, Finset.mem_univ _⟩,
          Finset.mem_filter.mpr ⟨ht, hq, rfl⟩⟩
      have hH : H.card ≤ T.card * R.card :=
        Finset.card_biUnion_le_card_mul T D R.card (fun _ _ => Finset.card_image_le)
      have hTsize : T.card ≤ k.p - 1 := by omega
      have hbins : bins.card ≤ ((k.p - 1) * (n + 1)) * k.l := by
        have hprod : bins.card = H.card * (Finset.univ : Finset (Fin k.l)).card :=
          Finset.card_product H (Finset.univ : Finset (Fin k.l))
        rw [hprod, Finset.card_univ, Fintype.card_fin]
        rw [hr] at hH
        exact Nat.mul_le_mul_right _ (hH.trans (Nat.mul_le_mul_right _ hTsize))
      have hbudget : bins.card * limit k n ≤ limit k (n + 1) := by
        calc
          _ ≤ (((k.p - 1) * (n + 1)) * k.l) * limit k n :=
            Nat.mul_le_mul_right _ hbins
          _ = _ := by simp only [limit, Nat.factorial_succ, pow_succ]; ring
      have hlarge : ∃ z ∈ bins, limit k n < (bucket z).card := by
        by_contra! hall
        have hc := (Finset.card_le_card cover).trans
          (Finset.card_biUnion_le_card_mul bins bucket (limit k n) hall)
        omega
      obtain ⟨z, hz, hlarge⟩ := hlarge
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hlarge)
      have hq : pos z ∈ R := (Finset.mem_filter.mp ha).2.1
      have hsub : bucket z ⊆ A := Finset.filter_subset _ _
      have hfix : fixed (R.erase (pos z)) (bucket z) := by
        intro t ht u hu q hnq
        by_cases he : q = pos z
        · subst q
          exact (Finset.mem_filter.mp ht).2.2.trans (Finset.mem_filter.mp hu).2.2.symm
        · apply hf t (hsub ht) u (hsub hu) q
          exact fun hmem => hnq (Finset.mem_erase.mpr ⟨he, hmem⟩)
      have hcard : (R.erase (pos z)).card = n := by
        rw [Finset.card_erase_of_mem hq, hr] <;> omega
      obtain ⟨L, U, hL, hc, hfixed, hpacked⟩ :=
        ih (bucket z) (R.erase (pos z)) hcard (fun t ht => hlen t (hsub ht)) hfix hlarge
      exact ⟨L, U, hL.trans hsub, hc, hfixed, hpacked⟩

set_option maxHeartbeats 1000000 in
lemma extract_petals (k : Params) (A : Family k.m)
    (hg : ∀ t ∈ A, good k t) (hn : cap k < A.card) :
    ∃ (L : Family k.m) (s : Term k.m),
      L ⊆ A ∧ L.card = k.p ∧ Separated k s L := by
  classical
  obtain ⟨L, R, hLA, hc, hf, hp⟩ :=
    select_records k (2 * k.l) A Finset.univ
      (by simp [Fintype.card_prod]) (fun t ht => (hg t ht).2)
      (by intro a ha b hb q hq; exact False.elim (hq (Finset.mem_univ _)))
      ((limit_le_cap k).trans_lt hn)
  let s := Finset.univ.filter (fun i : Edge k.m => ∀ t ∈ L, i ∈ t)
  let J := Finset.univ.filter
    (fun n : Fin k.l => (false, n) ∈ R ∨ (true, n) ∈ R)
  let q := fun n : Fin k.l => (if (false, n) ∈ R then false else true, n)
  let D := fun t : Term k.m => J.image (fun n => mark t (q n))
  have hq (n : Fin k.l) (hn : n ∈ J) : q n ∈ R := by
    have hor := (Finset.mem_filter.mp hn).2
    by_cases h : (false, n) ∈ R
    · simpa [q, h] using h
    · simpa [q, h] using hor.resolve_left h
  have hD (t : Term k.m) : D t ⊆ labels R t := by
    intro v hv
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_image_of_mem _ (hq n hn)
  refine ⟨L, s, hLA, hc, ?_⟩
  constructor
  · intro t ht i hi
    exact (Finset.mem_filter.mp hi).2 t ht
  · refine ⟨D, ?_, ?_, ?_⟩
    · intro t ht u hu hne
      apply Finset.disjoint_left.mpr
      intro v hv hu'
      exact Finset.disjoint_left.mp (hp t ht u hu hne) (hD t hv) (hD u hu')
    · intro t ht
      have hJ : J.card ≤ k.l := by
        simpa using Finset.card_le_univ J
      exact Finset.card_image_le.trans hJ
    · intro t ht c hs hd i hi
      obtain ⟨n, he⟩ := slot_complete (hg t (hLA ht)).2 hi
      by_cases hnJ : n ∈ J
      · have hv := hd (mark t (q n)) (Finset.mem_image_of_mem _ hnJ)
        by_cases hleft : (false, n) ∈ R
        · have hsafe : safe (k := k) (c (false, some (pairOf i).1)) = true := by
            simpa [q, hleft, mark, he, endpoint] using hv
          simp [negative, hsafe]
        · have hsafe : safe (k := k) (c (true, some (pairOf i).2)) = true := by
            simpa [q, hleft, mark, he, endpoint] using hv
          simp [negative, hsafe]
      · have hn' : ¬ ((false, n) ∈ R ∨ (true, n) ∈ R) := by
          simpa [J] using hnJ
        apply hs i
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        intro u hu
        exact transfer_slot he (hf t ht u hu _ (fun h => hn' (Or.inl h)))
          (hf t ht u hu _ (fun h => hn' (Or.inr h)))

lemma compress (k : Params) (A : Family k.m) (hg : ∀ t ∈ A, good k t) :
    ∃ B : Family k.m, B.card ≤ cap k ∧ (∀ t ∈ B, good k t) ∧
      (∀ x, accepts A x → accepts B x) ∧
      mass (negative k) (fun x => accepts B x ∧ ¬ accepts A x) ≤
        (A.card : ℝ) * escape k := by
  classical
  by_cases hsmall : A.card ≤ cap k
  · refine ⟨A, hsmall, hg, fun _ h => h, ?_⟩
    rw [mass_zero (negative k) (fun _ h => h.2 h.1)]
    exact mul_nonneg (Nat.cast_nonneg _) (escape_pos k).le
  · obtain ⟨L, s, hLA, hL, hsep⟩ :=
      extract_petals k A hg (Nat.lt_of_not_ge hsmall)
    have hp := k.hp
    have hLpos : 0 < L.card := by omega
    obtain ⟨t₀, ht₀⟩ := Finset.card_pos.mp hLpos
    let U := insert s (A \ L)
    have hs : good k s := good_subset k (hsep.sub t₀ ht₀) (hg t₀ (hLA ht₀))
    have hU : ∀ t ∈ U, good k t := by
      intro t ht
      rcases Finset.mem_insert.mp ht with he | hd
      · subst t
        exact hs
      · exact hg t (Finset.mem_sdiff.mp hd).1
    have hcount : U.card < A.card := by
      have ha := Finset.card_le_card hLA
      have hb := Finset.card_insert_le s (A \ L)
      rw [Finset.card_sdiff_of_subset hLA] at hb
      change (insert s (A \ L)).card < A.card
      omega
    have hforward : ∀ x, accepts A x → accepts U x := by
      rintro x ⟨t, ht, hx⟩
      by_cases hl : t ∈ L
      · exact ⟨s, Finset.mem_insert_self _ _, hit_subset (hsep.sub t hl) hx⟩
      · exact ⟨t, Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨ht, hl⟩), hx⟩
    obtain ⟨B, hB, hgB, hUB, herr⟩ := compress k U hU
    refine ⟨B, hB, hgB, fun x hx => hUB x (hforward x hx), ?_⟩
    have hf := petal_failure k s L hsep
    rw [hL] at hf
    change _ ≤ escape k at hf
    have hc := mass_cover (negative k)
      (P := fun x => accepts B x ∧ ¬ accepts A x)
      (Q := fun x => accepts B x ∧ ¬ accepts U x)
      (R := fun x => hit s x ∧ ¬ accepts L x) (by
        rintro x ⟨hb, ha⟩
        by_cases hu : accepts U x
        · right
          obtain ⟨t, ht, hx⟩ := hu
          rcases Finset.mem_insert.mp ht with he | hd
          · subst t
            refine ⟨hx, ?_⟩
            rintro ⟨v, hv, hy⟩
            exact ha ⟨v, hLA hv, hy⟩
          · exact False.elim (ha ⟨t, (Finset.mem_sdiff.mp hd).1, hx⟩)
        · exact Or.inl ⟨hb, hu⟩)
    have hn : (U.card : ℝ) + 1 ≤ (A.card : ℝ) := by
      exact_mod_cast (show U.card + 1 ≤ A.card by omega)
    have hmul := mul_le_mul_of_nonneg_right hn (escape_pos k).le
    linarith
termination_by A.card

def small (k : Params) (B : Family k.m) : Prop :=
  B.card ≤ cap k ∧ ∀ t ∈ B, t.card ≤ k.l

lemma normalize (k : Params) (A : Family k.m) (hn : A.card ≤ cap k ^ 2) :
    ∃ B : Family k.m, small k B ∧
      mass (@positive k.m) (fun x => accepts A x ∧ ¬ accepts B x) ≤ posCost k ∧
      mass (negative k) (fun x => accepts B x ∧ ¬ accepts A x) ≤ negCost k := by
  classical
  let T := A.filter (good k)
  have hT : ∀ t ∈ T, good k t := fun _ ht => (Finset.mem_filter.mp ht).2
  have hTA : T ⊆ A := fun _ ht => (Finset.mem_filter.mp ht).1
  obtain ⟨B, hb, hgood, hTB, hneg⟩ := compress k T hT
  refine ⟨B, ⟨hb, fun t ht => (hgood t ht).2⟩, ?_, ?_⟩
  · let P := fun (t : Term k.m) (x : Graph k.m) => hit t x ∧ ¬ good k t
    have he : ∀ t ∈ A, mass (@positive k.m) (P t) ≤ 1 / denom k := by
      intro t ht
      by_cases h : good k t
      · rw [mass_zero (@positive k.m) (fun _ hz => hz.2 h)]
        unfold denom
        positivity
      · exact (mass_mono (@positive k.m) (P := P t) (Q := hit t)
          (fun _ hx => hx.1)).trans (bad_term k t h)
    have h₁ := mass_exists (@positive k.m) A P (1 / denom k) he
    have h₂ := mass_mono (@positive k.m)
      (P := fun x => accepts A x ∧ ¬ accepts B x)
      (Q := fun x => ∃ t ∈ A, P t x) (by
        rintro x ⟨⟨t, ht, hx⟩, hb'⟩
        refine ⟨t, ht, hx, ?_⟩
        intro hg
        exact hb' (hTB x ⟨t, Finset.mem_filter.mpr ⟨ht, hg⟩, hx⟩))
    have hc : (A.card : ℝ) ≤ (cap k : ℝ) ^ 2 := by exact_mod_cast hn
    exact h₂.trans (h₁.trans (mul_le_mul_of_nonneg_right hc
      (by unfold denom; positivity)))
  · have h₁ := mass_mono (negative k)
      (P := fun x => accepts B x ∧ ¬ accepts A x)
      (Q := fun x => accepts B x ∧ ¬ accepts T x) (by
        rintro x ⟨hx, ha⟩
        refine ⟨hx, ?_⟩
        rintro ⟨t, ht, hy⟩
        exact ha ⟨t, hTA ht, hy⟩)
    have hc : (T.card : ℝ) ≤ (cap k : ℝ) ^ 2 := by
      exact_mod_cast (Finset.card_le_card hTA).trans hn
    exact h₁.trans (hneg.trans (mul_le_mul_of_nonneg_right hc (escape_pos k).le))

def times {m : ℕ} (F G : Family m) : Family m :=
  (F.product G).image (fun z => z.1 ∪ z.2)

lemma times_card {m : ℕ} (F G : Family m) :
    (times F G).card ≤ F.card * G.card := by
  unfold times
  calc
    _ ≤ (F.product G).card := Finset.card_image_le
    _ = _ := Finset.card_product _ _

lemma accepts_times {m : ℕ} (F G : Family m) (x : Graph m) :
    accepts (times F G) x ↔ accepts F x ∧ accepts G x := by
  constructor
  · rintro ⟨t, ht, hx⟩
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    exact ⟨⟨a, ha, fun i hi => hx i (Finset.mem_union_left _ hi)⟩,
      ⟨b, hb, fun i hi => hx i (Finset.mem_union_right _ hi)⟩⟩
  · rintro ⟨⟨a, ha, hx⟩, ⟨b, hb, hy⟩⟩
    refine ⟨a ∪ b, Finset.mem_image.mpr
      ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩, ?_⟩
    intro i hi
    exact (Finset.mem_union.mp hi).elim (hx i) (hy i)

lemma accepts_union {m : ℕ} (F G : Family m) (x : Graph m) :
    accepts (F ∪ G) x ↔ accepts F x ∨ accepts G x := by
  constructor
  · rintro ⟨t, ht, hx⟩
    rcases Finset.mem_union.mp ht with ha | hb
    · exact Or.inl ⟨t, ha, hx⟩
    · exact Or.inr ⟨t, hb, hx⟩
  · rintro (⟨t, ht, hx⟩ | ⟨t, ht, hx⟩)
    · exact ⟨t, Finset.mem_union_left _ ht, hx⟩
    · exact ⟨t, Finset.mem_union_right _ ht, hx⟩

def mode : GateOp → Bool
  | .and => true
  | _ => false

def logic (a : Bool) (I : List ℕ) (P : ℕ → Prop) : Prop :=
  if a then ∀ i ∈ I, P i else ∃ i ∈ I, P i

lemma logic_mono (a : Bool) (I : List ℕ) {P Q : ℕ → Prop}
    (h : ∀ i, P i → Q i) : logic a I P → logic a I Q := by
  cases a with
  | false =>
    rintro ⟨i, hi, hx⟩
    exact ⟨i, hi, h i hx⟩
  | true =>
    intro hx i hi
    exact h i (hx i hi)

lemma eval_logic (g : Gate) (b : ℕ → Bool)
    (hg : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp)) :
    g.op.eval (g.inputs.map b) = true ↔
      logic (mode g.op) g.inputs (fun i => b i = true) := by
  change g.op = GateOp.and ∨ g.op = GateOp.or at hg
  rcases hg with ha | ho
  · simp [ha, GateOp.eval, mode, logic, List.all_eq_true]
  · simp [ho, GateOp.eval, mode, logic, List.any_eq_true]

def raw {m : ℕ} (a : Bool) (f : ℕ → Family m) : List ℕ → Family m
  | [] => if a then {∅} else ∅
  | [i] => f i
  | i :: j :: _ => if a then times (f i) (f j) else f i ∪ f j

lemma raw_logic {m : ℕ} (a : Bool) (f : ℕ → Family m) (I : List ℕ)
    (hn : I.length ≤ 2) (x : Graph m) :
    accepts (raw a f I) x ↔ logic a I (fun i => accepts (f i) x) := by
  cases I with
  | nil => cases a <;> simp [raw, logic, accepts, hit]
  | cons i I =>
    cases I with
    | nil => cases a <;> simp [raw, logic]
    | cons j I =>
      cases I with
      | nil =>
        cases a <;> simp [raw, logic, accepts_times, accepts_union]
      | cons v vs => simp at hn

lemma raw_card {m : ℕ} (a : Bool) (f : ℕ → Family m) (I : List ℕ)
    (M : ℕ) (hM : 2 ≤ M) (hn : I.length ≤ 2) (hf : ∀ i, (f i).card ≤ M) :
    (raw a f I).card ≤ M ^ 2 := by
  have h₂ : 2 * M ≤ M ^ 2 := by simpa [pow_two] using Nat.mul_le_mul_right M hM
  have h₁ : M ≤ M ^ 2 := by omega
  cases I with
  | nil => cases a <;> simp [raw] <;> omega
  | cons i I =>
    cases I with
    | nil => exact (hf i).trans h₁
    | cons j I =>
      cases I with
      | nil =>
        cases a with
        | false =>
          have hh := Finset.card_union_le (f i) (f j)
          have hi := hf i
          have hj := hf j
          change (f i ∪ f j).card ≤ M ^ 2
          omega
        | true =>
          have hh := (times_card (f i) (f j)).trans (Nat.mul_le_mul (hf i) (hf j))
          simpa [raw, pow_two] using hh
      | cons v vs => simp at hn

structure Wire (m : ℕ) where
  bit : Graph m → Bool
  fam : Family m

def zeroWire (m : ℕ) : Wire m := ⟨fun _ => false, ∅⟩

def atom {m : ℕ} (i : Fin (m * m)) : Wire m :=
  ⟨fun x => x i, {{i}}⟩

def initial (m : ℕ) : List (Wire m) :=
  List.ofFn (fun i : Fin (m * m) => atom i)

def readW {m : ℕ} (ws : List (Wire m)) (i : ℕ) : Wire m :=
  ws.getD i (zeroWire m)

def bits {m : ℕ} (ws : List (Wire m)) (x : Graph m) : List Bool :=
  ws.map (fun w => w.bit x)

lemma bits_read {m : ℕ} (ws : List (Wire m)) (x : Graph m) (i : ℕ) :
    (bits ws x).getD i false = (readW ws i).bit x := by
  induction ws generalizing i with
  | nil => cases i <;> rfl
  | cons w ws ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

lemma read_cases {m : ℕ} (ws : List (Wire m)) (i : ℕ) :
    readW ws i ∈ ws ∨ readW ws i = zeroWire m := by
  induction ws generalizing i with
  | nil => right; cases i <;> rfl
  | cons w ws ih =>
    cases i with
    | zero => exact Or.inl List.mem_cons_self
    | succ i =>
      rcases ih i with h | h
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · exact Or.inr h

def miss {m : ℕ} (w : Wire m) (x : Graph m) : Prop :=
  w.bit x = true ∧ ¬ accepts w.fam x

def extra {m : ℕ} (w : Wire m) (x : Graph m) : Prop :=
  accepts w.fam x ∧ w.bit x ≠ true

def seen {m : ℕ} (T : Wire m → Graph m → Prop)
    (ws : List (Wire m)) (x : Graph m) : Prop :=
  ∃ w ∈ ws, T w x

lemma no_read_error {m : ℕ} (T : Wire m → Graph m → Prop)
    (ws : List (Wire m)) (x : Graph m) (h : ¬ seen T ws x)
    (hz : ¬ T (zeroWire m) x) (i : ℕ) : ¬ T (readW ws i) x := by
  intro he
  rcases read_cases ws i with hw | hw
  · exact h ⟨_, hw, he⟩
  · rw [hw] at he
    exact hz he

lemma grow {Ω : Type*} [Fintype Ω] {m : ℕ} (f : Ω → Graph m)
    (T : Wire m → Graph m → Prop) (ws : List (Wire m)) (w : Wire m)
    (E : Graph m → Prop) (h : ∀ x, ¬ seen T ws x → T w x → E x) :
    mass f (seen T (ws ++ [w])) ≤ mass f (seen T ws) + mass f E := by
  apply mass_cover
  rintro x ⟨v, hv, hx⟩
  by_cases hs : seen T ws x
  · exact Or.inl hs
  · rcases List.mem_append.mp hv with hv | hv
    · exact False.elim (hs ⟨v, hv, hx⟩)
    · have he : v = w := by simpa only [List.mem_singleton] using hv
      subst v
      exact Or.inr (h x hs hx)

def updateBits (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map (fun i => w.getD i false))]

def bounded (k : Params) (ws : List (Wire k.m)) : Prop :=
  ∀ w ∈ ws, small k w.fam

lemma read_small (k : Params) (ws : List (Wire k.m)) (hb : bounded k ws)
    (i : ℕ) : small k (readW ws i).fam := by
  rcases read_cases ws i with h | h
  · exact hb _ h
  · rw [h]
    simp [small, zeroWire]

set_option maxHeartbeats 800000 in
lemma one_gate (k : Params) (ws : List (Wire k.m)) (g : Gate)
    (hb : bounded k ws)
    (hg : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∃ vs : List (Wire k.m), bounded k vs ∧
      (∀ x, bits vs x = updateBits (bits ws x) g) ∧
      mass (@positive k.m) (seen miss vs) ≤
        mass (@positive k.m) (seen miss ws) + posCost k ∧
      mass (negative k) (seen extra vs) ≤
        mass (negative k) (seen extra ws) + negCost k := by
  classical
  let f := fun i => (readW ws i).fam
  let A := raw (mode g.op) f g.inputs
  have ha : A.card ≤ cap k ^ 2 := raw_card _ f _ _ (cap_ge_two k) hg.2
    (fun i => (read_small k ws hb i).1)
  obtain ⟨B, hB, hm, he⟩ := normalize k A ha
  let w : Wire k.m :=
    ⟨fun x => g.op.eval (g.inputs.map (fun i => (readW ws i).bit x)), B⟩
  have specA (x : Graph k.m) :
      accepts A x ↔ logic (mode g.op) g.inputs (fun i => accepts (f i) x) :=
    raw_logic _ _ _ hg.2 x
  have specW (x : Graph k.m) :
      w.bit x = true ↔
        logic (mode g.op) g.inputs (fun i => (readW ws i).bit x = true) :=
    eval_logic g _ hg.1
  refine ⟨ws ++ [w], ?_, ?_, ?_, ?_⟩
  · intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact hb v hv
    · have h : v = w := by simpa only [List.mem_singleton] using hv
      subst v
      exact hB
  · intro x
    simp [bits, updateBits, w, ← bits_read ws x]
  · refine (grow (@positive k.m) miss ws w
      (fun x => accepts A x ∧ ¬ accepts B x) ?_).trans (add_le_add (le_refl _) hm)
    intro x hprev hw
    refine ⟨(specA x).2 ?_, hw.2⟩
    refine logic_mono _ _ ?_ ((specW x).1 hw.1)
    intro i hi
    exact Classical.byContradiction (fun hn =>
      no_read_error miss ws x hprev (by simp [miss, zeroWire]) i ⟨hi, hn⟩)
  · refine (grow (negative k) extra ws w
      (fun x => accepts B x ∧ ¬ accepts A x) ?_).trans (add_le_add (le_refl _) he)
    intro x hprev hw
    refine ⟨hw.1, ?_⟩
    intro hx
    apply hw.2
    apply (specW x).2
    refine logic_mono _ _ ?_ ((specA x).1 hx)
    intro i hi
    exact Classical.byContradiction (fun hn =>
      no_read_error extra ws x hprev
        (by simp [extra, zeroWire, accepts]) i ⟨hi, hn⟩)

lemma scan (k : Params) (gs : List Gate) (ws : List (Wire k.m))
    (hb : bounded k ws)
    (hg : ∀ g ∈ gs,
      g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∃ vs : List (Wire k.m), bounded k vs ∧
      (∀ x, bits vs x = gs.foldl updateBits (bits ws x)) ∧
      mass (@positive k.m) (seen miss vs) ≤
        mass (@positive k.m) (seen miss ws) + (gs.length : ℝ) * posCost k ∧
      mass (negative k) (seen extra vs) ≤
        mass (negative k) (seen extra ws) + (gs.length : ℝ) * negCost k := by
  induction gs generalizing ws with
  | nil =>
    refine ⟨ws, hb, fun _ => rfl, ?_, ?_⟩ <;> simp
  | cons g gs ih =>
    obtain ⟨us, hu, hbits, h₁, h₂⟩ := one_gate k ws g hb (hg g List.mem_cons_self)
    obtain ⟨vs, hv, hvbits, h₃, h₄⟩ :=
      ih us hu (fun a ha => hg a (List.mem_cons_of_mem g ha))
    refine ⟨vs, hv, ?_, ?_, ?_⟩
    · intro x
      simpa only [List.foldl_cons, hbits x] using hvbits x
    · simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith
    · simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith

lemma initial_mem {m : ℕ} {w : Wire m} (hw : w ∈ initial m) :
    ∃ i : Fin (m * m), atom i = w := by
  simpa [initial, List.mem_ofFn] using hw

lemma circuit_approx (k : Params) (C : Circuit)
    (hmono : PEqualNP.MetaComplexity.Monotone2 C) :
    ∃ F : Family k.m, small k F ∧
      mass (@positive k.m)
        (fun x => C.eval (List.ofFn x) = true ∧ ¬ accepts F x) ≤
          (C.size : ℝ) * posCost k ∧
      mass (negative k)
        (fun x => accepts F x ∧ C.eval (List.ofFn x) ≠ true) ≤
          (C.size : ℝ) * negCost k := by
  classical
  have hi : bounded k (initial k.m) := by
    intro w hw
    obtain ⟨i, rfl⟩ := initial_mem hw
    have hc := cap_ge_two k
    have hl := k.hl
    simp [small, atom, show 1 ≤ cap k by omega, hl]
  have hm0 : mass (@positive k.m) (seen miss (initial k.m)) = 0 := by
    apply mass_zero
    rintro σ ⟨w, hw, hx⟩
    obtain ⟨i, rfl⟩ := initial_mem hw
    simpa [miss, atom, accepts, hit] using hx
  have he0 : mass (negative k) (seen extra (initial k.m)) = 0 := by
    apply mass_zero
    rintro c ⟨w, hw, hx⟩
    obtain ⟨i, rfl⟩ := initial_mem hw
    simpa [extra, atom, accepts, hit] using hx
  obtain ⟨ws, hb, hbits, hp, hn⟩ := scan k C.gates (initial k.m) hi hmono
  rw [hm0, zero_add] at hp
  rw [he0, zero_add] at hn
  let w := readW ws C.output
  have hval (x : Graph k.m) : C.eval (List.ofFn x) = w.bit x := by
    have hstart : bits (initial k.m) x = List.ofFn x := by
      simp [bits, initial, atom, List.map_ofFn, Function.comp_def]
    have heval := hbits x
    rw [hstart] at heval
    calc
      C.eval (List.ofFn x) = (bits ws x).getD C.output false := by
        rw [heval]
        rfl
      _ = w.bit x := bits_read ws x C.output
  refine ⟨w.fam, read_small k ws hb C.output, ?_, ?_⟩
  · apply (mass_mono (@positive k.m) (Q := seen miss ws) ?_).trans hp
    rintro x ⟨hv, hf⟩
    rw [hval x] at hv
    rcases read_cases ws C.output with h | h
    · exact ⟨w, h, hv, hf⟩
    · change w = zeroWire k.m at h
      rw [h] at hv
      contradiction
  · apply (mass_mono (negative k) (Q := seen extra ws) ?_).trans hn
    rintro x ⟨hf, hv⟩
    rw [hval x] at hv
    rcases read_cases ws C.output with h | h
    · exact ⟨w, h, hf, hv⟩
    · change w = zeroWire k.m at h
      rw [h] at hf
      simpa [zeroWire, accepts] using hf

lemma finish (k : Params) (C : Circuit)
    (hmono : PEqualNP.MetaComplexity.Monotone2 C)
    (hdec : ∀ x : Graph k.m, C.eval (List.ofFn x) = true ↔ perfect x) :
    min (denom k / (cap k : ℝ) ^ 2)
      ((gamma k ^ k.l - iota k) / ((cap k : ℝ) ^ 2 * escape k)) ≤
      (C.size : ℝ) := by
  classical
  obtain ⟨F, hF, hp, hn⟩ := circuit_approx k C hmono
  have hc := cap_ge_two k
  have hcpos : (0 : ℝ) < cap k := by
    exact_mod_cast (show 0 < cap k by omega)
  have hc2 : (0 : ℝ) < (cap k : ℝ) ^ 2 := pow_pos hcpos _
  by_cases hEmpty : F = ∅
  · apply (min_le_left _ _).trans
    subst F
    have hall := mass_one (@positive k.m)
      (P := fun x => C.eval (List.ofFn x) = true ∧
        ¬ accepts (∅ : Family k.m) x) (by
        intro σ
        exact ⟨(hdec _).2 (positive_perfect σ), by simp [accepts]⟩)
    rw [hall] at hp
    have hd : 0 < denom k := by
      unfold denom
      exact_mod_cast (Nat.descFactorial_pos.mpr k.hlm)
    apply (div_le_iff₀ hc2).2
    unfold posCost at hp
    have h : (1 : ℝ) ≤ ((C.size : ℝ) * (cap k : ℝ) ^ 2) / denom k := by
      simpa only [div_eq_mul_inv, one_mul, mul_assoc] using hp
    simpa only [one_mul] using (le_div_iff₀ hd).1 h
  · apply (min_le_right _ _).trans
    obtain ⟨t, ht⟩ := Finset.nonempty_iff_ne_empty.mpr hEmpty
    have hfloor := term_floor k t (hF.2 t ht)
    have hsplit := mass_cover (negative k) (P := hit t)
      (Q := perfect)
      (R := fun x => accepts F x ∧ C.eval (List.ofFn x) ≠ true) (by
        intro x hx
        by_cases hm : perfect x
        · exact Or.inl hm
        · exact Or.inr ⟨⟨t, ht, hx⟩, fun he => hm ((hdec x).1 he)⟩)
    have hpm := negative_perfect_bound k
    have htotal := hfloor.trans (hsplit.trans (add_le_add hpm hn))
    apply (div_le_iff₀ (mul_pos hc2 (escape_pos k))).2
    unfold negCost at htotal
    linarith

end

end PEqualNP.Outside.L_clb_483

theorem PEqualNP.Outside.L_clb_483 :
∀ (m j l p : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit),
  2 ≤ m → 1 ≤ j → 1 ≤ l → 2 ≤ p → l + 1 ≤ m →
  PEqualNP.MetaComplexity.Monotone2 C →
  (∀ x : Fin (m * m) → Bool,
    (C.eval (List.ofFn x) = true ↔
      ∃ σ : Equiv.Perm (Fin m), ∀ u : Fin m,
        (List.ofFn x).getD ((u : ℕ) * m + (σ u : ℕ)) false = true)) →
  min (((m.descFactorial (l + 1) : ℕ) : ℝ) /
        (((2 * l).factorial * (p * (l ^ 2 - l + 1) - 1) ^ (2 * l) : ℕ) : ℝ) ^ 2)
      ((((j : ℝ) / (2 * j + 1)) ^ l - 2 * (j : ℝ) * (j + 1) / m) /
        ((((2 * l).factorial * (p * (l ^ 2 - l + 1) - 1) ^ (2 * l) : ℕ) : ℝ) ^ 2 *
          (1 - ((j : ℝ) / (2 * j + 1)) ^ l) ^ p))
    ≤ (C.size : ℝ) := by
  intro m j l p C hm hj hl hp hlm hmono hdec
  let k : PEqualNP.Outside.L_clb_483.Params :=
    ⟨m, j, l, p, hm, hj, hl, hp, hlm⟩
  exact PEqualNP.Outside.L_clb_483.finish k C hmono hdec
