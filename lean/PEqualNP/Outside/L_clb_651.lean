import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.ExponentialBounds
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_651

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

private theorem nw (b : Bool) : ‖w b‖ = Real.sqrt 2 := by
  cases b <;> norm_num [w, Complex.norm_def, Complex.normSq_apply]

private theorem nz (b : Bool) : ‖z b‖ = 1 := by cases b <;> simp [z]

private def mono {q c : ℕ} (K : Finset (Fin q)) (x : Fin q → Fin c) :=
  ((K ×ˢ K).filter (fun p : Fin q × Fin q => p.1 < p.2 ∧ x p.1 = x p.2)).card

private theorem phaseSet {q c : ℕ} (K : Finset (Fin q)) (x : Fin q → Fin c) :
    (2 : ℂ)^c * (-1 : ℂ)^mono K x =
    ∑ s : Fin c → Bool, (∏ a, w (s a)) * ∏ j ∈ K, z (s (x j)) := by
  classical
  let e := K.orderIsoOfFin rfl
  let y := fun i => x (e i)
  have hp : pairs y = mono K x := by
    unfold pairs mono
    apply Finset.card_nbij (fun (p : Fin K.card × Fin K.card) => ((e p.1).val, (e p.2).val))
    · intro p hp
      obtain ⟨hlt, heq⟩ := (Finset.mem_filter.mp hp).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(e p.1).property, (e p.2).property⟩,
        e.strictMono hlt, heq⟩
    · intro a _ b _ h
      exact Prod.ext (e.injective (Subtype.ext (congrArg Prod.fst h)))
        (e.injective (Subtype.ext (congrArg Prod.snd h)))
    · intro p hp
      obtain ⟨hm, hlt, heq⟩ := Finset.mem_filter.mp hp
      obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hm
      let a : K := ⟨p.1, h₁⟩
      let b : K := ⟨p.2, h₂⟩
      refine ⟨(e.symm a, e.symm b), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        e.symm.strictMono (show a < b from hlt), ?_⟩, ?_⟩
      · simpa [y,a,b] using heq
      · simp [a,b]
  rw [← hp, expandPhase]
  apply Finset.sum_congr rfl
  intro s _
  congr 1
  rw [← K.prod_attach]
  exact e.toEquiv.prod_comp (fun j => z (s (x j.val)))

private noncomputable def mix {q c : ℕ} (W : Finset (Fin q))
    (f : {i // i ∉ W} → Fin c) (g : W → Fin c) (i : Fin q) : Fin c :=
  if h : i ∈ W then g ⟨i,h⟩ else f ⟨i,h⟩

private theorem splitSum {q c : ℕ} (W : Finset (Fin q)) (H : (Fin q → Fin c) → ℝ) :
    ∑ x, H x = ∑ f, ∑ g, H (mix W f g) := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (fun i => i ∈ W) (fun _ => Fin c)
  rw [← e.symm.sum_comp H, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  apply Finset.sum_congr rfl
  intro g _
  congr 1

private noncomputable def frozen {q c : ℕ} (W : Finset (Fin q)) (f : {i // i ∉ W} → Fin c)
    (s : Fin c → Bool) (i : Fin q) : ℂ :=
  if h : i ∈ W then 1 else z (s (f ⟨i,h⟩))

private theorem splitProd {q c : ℕ} (K W : Finset (Fin q)) (hW : W ⊆ K)
    (f : {i // i ∉ W} → Fin c) (g : W → Fin c) (s : Fin c → Bool) :
    ∏ i ∈ K, z (s (mix W f g i)) =
      (∏ i ∈ K \ W, frozen W f s i) * ∏ i : W, z (s (g i)) := by
  conv_lhs => rw [← Finset.sdiff_union_of_subset hW, Finset.prod_union Finset.sdiff_disjoint]
  congr 1
  · apply Finset.prod_congr rfl
    intro i hi
    simp [mix, frozen, (Finset.mem_sdiff.mp hi).2]
  · rw [← W.prod_attach]
    apply Finset.prod_congr rfl
    intro i _
    simp [mix, i.property]

private noncomputable def sig {c : ℕ} (s : Fin c → Bool) : ℝ :=
  ∑ i, if s i then 1 else -1

private noncomputable def beta (c d : ℕ) : ℝ :=
  Real.sqrt 2 ^ c / 2 ^ c * ∑ s : Fin c → Bool, (|sig s| / c) ^ d

private theorem beta_pos (c d : ℕ) : 0 ≤ beta c d := by unfold beta; positivity

private theorem bias {q c d : ℕ} (hc : 0 < c) (K W : Finset (Fin q)) (hW : W ⊆ K)
    (hd : d ≤ W.card) (f : {i // i ∉ W} → Fin c) :
    |∑ g : W → Fin c, (-1 : ℝ)^mono K (mix W f g)| ≤ (c : ℝ)^W.card * beta c d := by
  classical
  let A (s : Fin c → Bool) := (∏ i, w (s i)) * ∏ i ∈ K \ W, frozen W f s i
  have totalSum : (2 : ℂ)^c * ∑ g : W → Fin c, (-1 : ℂ)^mono K (mix W f g) =
      ∑ s, A s * (∑ i, z (s i))^W.card := by
    rw [Finset.mul_sum]
    simp only [phaseSet, splitProd K W hW, ← mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    rw [← Finset.mul_sum, ← Fintype.prod_sum (fun (_ : W) i => z (s i))]
    simp [A]
  have hh := norm_sum_le Finset.univ (fun s => A s * (∑ i, z (s i))^W.card)
  rw [← totalSum] at hh
  have hz (s : Fin c → Bool) : ‖∑ i, z (s i)‖ = |sig s| := by
    have hz' (b : Bool) : z b = Complex.I * ((if b then (1 : ℝ) else -1) : ℝ) := by
      cases b <;> simp [z]
    simp only [hz', ← Finset.mul_sum, ← Complex.ofReal_sum, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, sig]
  have hf (s : Fin c → Bool) (i : Fin q) : ‖frozen W f s i‖ = 1 := by
    unfold frozen
    split <;> simp [nz]
  have ha (s : Fin c → Bool) : ‖A s‖ = Real.sqrt 2 ^ c := by simp [A, norm_prod, hf, nw]
  have he : (∑ g : W → Fin c, (-1 : ℂ)^mono K (mix W f g)) =
      ((∑ g : W → Fin c, (-1 : ℝ)^mono K (mix W f g) : ℝ) : ℂ) := by simp
  rw [he] at hh
  simp only [norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, ha, hz,
    ← Finset.mul_sum] at hh
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hs (s : Fin c → Bool) : |sig s| ≤ c := calc
    _ ≤ ∑ i : Fin c, |if s i then (1 : ℝ) else -1| := Finset.abs_sum_le_sum_abs _ _
    _ = _ := by simp [apply_ite abs]
  have hb (s : Fin c → Bool) : |sig s|^W.card ≤ (c : ℝ)^W.card * (|sig s| / c)^d := calc
    _ = (c : ℝ)^W.card * (|sig s| / c)^W.card := by rw [← mul_pow]; field_simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_of_le_one (by positivity) ((div_le_one hc').mpr (hs s)) hd
  apply (mul_le_mul_iff_right₀ (show (0 : ℝ) < 2^c by positivity)).mp
  calc
    _ ≤ _ := hh
    _ ≤ Real.sqrt 2 ^ c * ∑ s, ((c : ℝ)^W.card * (|sig s| / c)^d) := by
      gcongr with s
      exact hb s
    _ = _ := by rw [← Finset.mul_sum]; unfold beta; field_simp

private theorem fiberBound {q c d : ℕ} (hc : 0 < c) (K W : Finset (Fin q)) (hW : W ⊆ K)
    (hd : d ≤ W.card) (f : {i // i ∉ W} → Fin c) (r : ℕ) :
    (∑ g : W → Fin c, if mono K (mix W f g) % 2 = r % 2 then (1 : ℝ) else 0) ≤
      (c : ℝ)^W.card * ((1 + beta c d)/2) := by
  have hs (a : ℕ) : 2 * (if a % 2 = r % 2 then (1 : ℝ) else 0) =
      1 + (-1 : ℝ)^r * (-1 : ℝ)^a := by
    rw [neg_one_pow_eq_pow_mod_two r, neg_one_pow_eq_pow_mod_two a]
    rcases Nat.mod_two_eq_zero_or_one a with h|h <;>
      rcases Nat.mod_two_eq_zero_or_one r with h'|h' <;> norm_num [h,h']
  have hh : 2 * (∑ g : W → Fin c, if mono K (mix W f g) % 2 = r % 2 then (1 : ℝ) else 0) =
      (c : ℝ)^W.card + (-1 : ℝ)^r * ∑ g : W → Fin c, (-1 : ℝ)^mono K (mix W f g) := by
    rw [Finset.mul_sum]
    simp only [hs, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp
  have hb := bias hc K W hW hd f
  have hh' : (-1 : ℝ)^r * (∑ g : W → Fin c, (-1 : ℝ)^mono K (mix W f g)) ≤
      (c : ℝ)^W.card * beta c d := by
    apply (le_abs_self _).trans
    simpa [abs_mul] using hb
  linarith

private def depends {q c : ℕ} (U : Finset (Fin q)) (P : Set (Fin q → Fin c)) :=
  ∀ x y, (∀ i ∈ U, x i = y i) → (x ∈ P ↔ y ∈ P)

private theorem mono_congr {q c : ℕ} (K : Finset (Fin q)) {x y : Fin q → Fin c}
    (h : ∀ i ∈ K, x i = y i) : mono K x = mono K y := by
  unfold mono
  congr 1
  apply Finset.filter_congr
  intro p hp
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hp
  rw [h _ ha,h _ hb]

private theorem cardSum {α : Type} [Fintype α] (P : Set α) [DecidablePred (· ∈ P)] :
    (P.ncard : ℝ) = ∑ x, if x ∈ P then 1 else 0 := by
  classical
  rw [Finset.sum_boole, Set.ncard_eq_toFinset_card']
  congr 2
  ext
  simp

private theorem impose {q c d : ℕ} (hc : 0 < c) (x₀ : Fin q → Fin c)
    (U K : Finset (Fin q)) (hd : d ≤ (K \ U).card) (P : Set (Fin q → Fin c))
    (hP : depends U P) (r : ℕ) :
    (({x ∈ P | mono K x % 2 = r % 2} : Set _).ncard : ℝ) ≤ P.ncard * ((1 + beta c d)/2) := by
  classical
  let W := K \ U
  rw [cardSum, cardSum, splitSum W, splitSum W (fun x => if x ∈ P then (1 : ℝ) else 0),
    Finset.sum_mul]
  apply Finset.sum_le_sum
  intro f _
  let g₀ : W → Fin c := fun i => x₀ i
  have he (g : W → Fin c) : mix W f g ∈ P ↔ mix W f g₀ ∈ P := by
    apply hP
    intro i hi
    have hn : i ∉ W := fun h => (Finset.mem_sdiff.mp h).2 hi
    simp [mix, hn]
  by_cases hf : mix W f g₀ ∈ P
  · simpa [he, hf] using
      (fiberBound hc K W Finset.sdiff_subset hd f r)
  · simp [he, hf]

private theorem chooseRatio (q k d : ℕ) (hk : k ≤ q) (hd : d ≤ k) :
    (q-d).choose (k-d) * q^d ≤ q.choose k * k^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hd' : d < k := hd
    have hp : 0 < q-d := by omega
    have he := Nat.add_one_mul_choose_eq (q-(d+1)) (k-(d+1))
    rw [show q-(d+1)+1 = q-d by omega, show k-(d+1)+1 = k-d by omega] at he
    have hc : (k-d)*q ≤ (q-d)*k := by
      rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_comm k q]
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_left d hk) _
    apply Nat.le_of_mul_le_mul_left _ hp
    calc
      _ = ((q-d) * (q-(d+1)).choose (k-(d+1))) * q^d * q := by rw [pow_succ]; ring
      _ = ((q-d).choose (k-d) * q^d) * ((k-d)*q) := by rw [he]; ring
      _ ≤ (q.choose k * k^d) * ((q-d)*k) := Nat.mul_le_mul (ih (by omega)) hc
      _ = _ := by rw [pow_succ]; ring

private theorem coverCount {q k : ℕ} (U : Finset (Fin q)) (F : Finset (Finset (Fin q)))
    (hF : ∀ K ∈ F, K.card = k ∧ 5 ≤ (K ∩ U).card) :
    F.card ≤ U.card.choose 5 * (q-5).choose (k-5) := by
  classical
  let blocks (B : Finset (Fin q)) := (Bᶜ.powersetCard (k-5)).image (B ∪ ·)
  have sub : F ⊆ (U.powersetCard 5).biUnion blocks := by
    intro K hK
    obtain ⟨hs,ho⟩ := hF K hK
    obtain ⟨B,hB,hn⟩ := Finset.exists_subset_card_eq ho
    have hu : B ⊆ U := hB.trans Finset.inter_subset_right
    have ht : B ⊆ K := hB.trans Finset.inter_subset_left
    apply Finset.mem_biUnion.mpr
    refine ⟨B, Finset.mem_powersetCard.mpr ⟨hu,hn⟩, Finset.mem_image.mpr ⟨K \ B, ?_, ?_⟩⟩
    · apply Finset.mem_powersetCard.mpr
      refine ⟨fun i hi => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2, ?_⟩
      rw [Finset.card_sdiff_of_subset ht, hs, hn]
    · exact Finset.union_sdiff_of_subset ht
  calc
    _ ≤ _ := Finset.card_le_card sub
    _ ≤ _ := Finset.card_biUnion_le
    _ ≤ ∑ _B ∈ U.powersetCard 5, (q-5).choose (k-5) := by
      apply Finset.sum_le_sum
      intro B hB
      have hb := (Finset.mem_powersetCard.mp hB).2
      exact Finset.card_image_le.trans (by simp [Finset.card_powersetCard, Finset.card_compl, hb])
    _ = _ := by simp [Finset.card_powersetCard]

private theorem selectSet {q k m : ℕ} (F : Finset (Finset (Fin q)))
    (hsize : ∀ K ∈ F, K.card = k) (hk : 5 ≤ k)
    (hh : (Real.exp 1 * (m : ℝ) * (k : ℝ)^2)^5 * q.choose k <
      (5*(q : ℝ))^5 * F.card) (U : Finset (Fin q)) (hu : U.card ≤ m*k) :
    ∃ K ∈ F, (K ∩ U).card ≤ 4 := by
  classical
  by_contra! hbad
  have hf := coverCount U F (fun K hK => ⟨hsize K hK, hbad K hK⟩)
  have hpos : 0 < F.card := by
    by_contra! hn
    rw [show F.card = 0 by omega] at hh
    simp only [Nat.cast_zero, mul_zero] at hh
    exact (not_lt_of_ge (by positivity)) hh
  obtain ⟨K,hK⟩ := Finset.card_pos.mp hpos
  have hkq : k ≤ q := by simpa [← hsize K hK] using K.card_le_univ
  have hratio : ((q-5).choose (k-5) : ℝ) * (q : ℝ)^5 ≤ q.choose k * (k : ℝ)^5 := by
    exact_mod_cast chooseRatio q k 5 hkq hk
  have hu' : (U.card.choose 5 : ℝ) ≤ ((m : ℝ)*k)^5/120 := by
    have h := (Nat.choose_le_pow_div (α := ℝ) 5 U.card)
    norm_num [Nat.factorial] at h
    apply h.trans
    gcongr
    exact_mod_cast hu
  have hf' : (F.card : ℝ) ≤ U.card.choose 5 * ((q-5).choose (k-5) : ℝ) := by exact_mod_cast hf
  apply (not_lt_of_ge ?_) hh
  calc
    (5*(q : ℝ))^5 * F.card ≤ (5*(q : ℝ))^5 * ((((m : ℝ)*k)^5/120) * ((q-5).choose (k-5) : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact hf'.trans (mul_le_mul_of_nonneg_right hu' (by positivity))
    _ = (5^5/120 * ((m : ℝ)*k)^5) * (((q-5).choose (k-5) : ℝ) * (q : ℝ)^5) := by ring
    _ ≤ (5^5/120 * ((m : ℝ)*k)^5) * (q.choose k * (k : ℝ)^5) := by gcongr
    _ ≤ (2 * (m : ℝ) * (k : ℝ)^2)^5 * q.choose k := by
      ring_nf
      gcongr; norm_num
    _ ≤ _ := by
      gcongr
      linarith [Real.exp_one_gt_d9]

private def family {q c : ℕ} (k : ℕ) (X : Set (Fin q → Fin c)) : Set (Finset (Fin q)) :=
  {K | K.card = k ∧ ∀ x ∈ X, ∀ y ∈ X, mono K x % 2 = mono K y % 2}

private theorem iterate {q k c m : ℕ} (X : Set (Fin q → Fin c)) (x₀ : Fin q → Fin c)
    (h₀ : x₀ ∈ X) (hc : 0 < c) (hm : 8*m ≤ k)
    (hh : (Real.exp 1 * (m : ℝ) * (k : ℝ)^2)^5 * q.choose k <
      (5*(q : ℝ))^5 * (family k X).ncard) (t : ℕ) (ht : t ≤ m) :
    ∃ (U : Finset (Fin q)) (P : Set (Fin q → Fin c)),
      U.card ≤ t*k ∧ X ⊆ P ∧ depends U P ∧
        (P.ncard : ℝ) ≤ (c : ℝ)^q * ((1 + beta c (k/2))/2)^t := by
  classical
  induction t with
  | zero =>
    refine ⟨∅, Set.univ, by simp, Set.subset_univ _, fun _ _ _ => Iff.rfl, ?_⟩
    simp
  | succ t ih =>
    obtain ⟨U,P,hu,hX,hdep,hcard⟩ := ih (by omega)
    let F := (family k X).toFinset
    have hf {K} (hK : K ∈ F) : K ∈ family k X := Set.mem_toFinset.mp hK
    rw [Set.ncard_eq_toFinset_card'] at hh
    obtain ⟨K,hK,hi⟩ := selectSet F (fun K hK => (hf hK).1) (by omega) hh U
      (hu.trans (Nat.mul_le_mul_right k (by omega)))
    have hK' := hf hK
    have hs := hK'.1
    have hd : k/2 ≤ (K \ U).card := by
      have := Finset.card_sdiff_add_card_inter K U
      omega
    let P' := {x ∈ P | mono K x % 2 = mono K x₀ % 2}
    refine ⟨U ∪ K, P', ?_, ?_, ?_, ?_⟩
    · calc
        _ ≤ _ := Finset.card_union_le U K
        _ ≤ t*k+k := Nat.add_le_add hu hs.le
        _ = _ := (Nat.succ_mul _ _).symm
    · intro x hx
      exact ⟨hX hx, hK'.2 x hx x₀ h₀⟩
    · intro x y hxy
      have hp := hdep x y (fun i hi => hxy i (Finset.mem_union_left K hi))
      have he := mono_congr K (fun i hi => hxy i (Finset.mem_union_right U hi))
      change (_ ∧ _) ↔ (_ ∧ _)
      rw [hp,he]
    · calc
        _ ≤ _ := impose hc x₀ U K hd P hdep (mono K x₀)
        _ ≤ ((c : ℝ)^q * ((1 + beta c (k/2))/2)^t) * ((1 + beta c (k/2))/2) := by
          apply mul_le_mul_of_nonneg_right hcard
          have := beta_pos c (k/2)
          positivity
        _ = _ := by rw [pow_succ, mul_assoc]

private theorem conclude (q k c m : ℕ) (X : Set (Fin q → Fin c)) (hm : 8*m ≤ k)
    (hh : (Real.exp 1 * (m : ℝ) * (k : ℝ)^2)^5 * q.choose k <
      (5*(q : ℝ))^5 * (family k X).ncard) :
    (X.ncard : ℝ) ≤ (c : ℝ)^q * ((1 + beta c (k/2))/2)^m := by
  classical
  have hb := beta_pos c (k/2)
  rcases X.eq_empty_or_nonempty with he | ⟨x₀,h₀⟩
  · rw [he, Set.ncard_empty, Nat.cast_zero]
    positivity
  have hq : 0 < q := by
    by_contra! hn
    have hz : q = 0 := by omega
    subst q
    simp only [Nat.cast_zero, mul_zero, zero_pow (by decide : 5 ≠ 0), zero_mul] at hh
    exact (not_lt_of_ge (by positivity)) hh
  have hc : 0 < c := (Nat.zero_le _).trans_lt (x₀ ⟨0,hq⟩).isLt
  obtain ⟨_,P,_,hX,_,hh'⟩ := iterate X x₀ h₀ hc hm hh m le_rfl
  exact (Nat.cast_le.mpr (Set.ncard_le_ncard hX)).trans hh'

end PEqualNP.Outside.L_clb_651

theorem PEqualNP.Outside.L_clb_651 : ∀ (q k c m : ℕ) (X : Set (Fin q → Fin c)),
  8 * m ≤ k →
  (Real.exp 1 * (m : ℝ) * (k : ℝ) ^ 2) ^ 5 * (q.choose k : ℝ) <
    (5 * (q : ℝ)) ^ 5 * ({K : Finset (Fin q) | K.card = k ∧ ∀ χ₁ ∈ X, ∀ χ₂ ∈ X,
      ((K ×ˢ K).filter (fun p : Fin q × Fin q => p.1 < p.2 ∧ χ₁ p.1 = χ₁ p.2)).card % 2 =
        ((K ×ˢ K).filter (fun p : Fin q × Fin q => p.1 < p.2 ∧ χ₂ p.1 = χ₂ p.2)).card % 2}.ncard : ℝ) →
  (X.ncard : ℝ) ≤ (c : ℝ) ^ q * ((1 + Real.sqrt 2 ^ c / 2 ^ c *
      ∑ σ : Fin c → Bool, (|∑ i : Fin c, (if σ i then (1 : ℝ) else -1)| / c) ^ (k / 2)) / 2) ^ m := by
  exact PEqualNP.Outside.L_clb_651.conclude
