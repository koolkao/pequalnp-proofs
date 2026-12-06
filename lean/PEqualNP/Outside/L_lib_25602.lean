import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25602
open Finset
variable {ι : Type*} [DecidableEq ι]
private def ch (x u : Finset ι) : ℤ := (-1) ^ (x ∩ u).card

private theorem ch_pm (x u : Finset ι) : ch x u = 1 ∨ ch x u = -1 := by
  exact neg_one_pow_eq_or ..

private theorem ch_comm (x u : Finset ι) : ch x u = ch u x := by
  simp [ch, inter_comm]

private theorem ch_pr (x u : Finset ι) :
    ch x u = ∏ i ∈ u, (if i ∈ x then (-1 : ℤ) else 1) := by
  rw [prod_ite_mem, prod_const, inter_comm]
  rfl

variable [Fintype ι]

private theorem orth (x y : Finset ι) :
    ∑ u, ch x u * ch y u = if x = y then (Fintype.card (Finset ι) : ℤ) else 0 := by
  simp_rw [ch_pr, ← prod_mul_distrib]
  rw [← powerset_univ, ← prod_one_add]
  by_cases he : x = y
  · subst y
    simp only [ite_true]
    have hh (i : ι) : (1 : ℤ) + (if i ∈ x then -1 else 1) * (if i ∈ x then -1 else 1) = 2 := by
      split <;> decide
    simp_rw [hh]
    simp
  · obtain ⟨i, hi⟩ : ∃ i, ¬(i ∈ x ↔ i ∈ y) := by
      by_contra! hn
      exact he (Finset.ext hn)
    simp only [he, ite_false]
    apply prod_eq_zero (mem_univ i)
    split <;> split <;> simp_all

private def val (P : Finset (Finset ι)) (x : Finset ι) : ℤ := if x ∈ P then -1 else 1

private def w (Z P : Finset (Finset ι)) (u : Finset ι) : ℤ :=
  ∑ x ∈ Z, val P x * ch x u

private def d (Z P : Finset (Finset ι)) (u : Finset ι) : ℕ :=
  (Z.filter (fun x => decide (x ∈ P) ≠ decide ((x ∩ u).card % 2 = 1))).card

omit [Fintype ι] in
private theorem wd (Z P : Finset (Finset ι)) (u : Finset ι) :
    w Z P u = Z.card - 2 * (d Z P u : ℤ) := by
  unfold w d
  rw [card_filter, Nat.cast_sum, Finset.mul_sum]
  rw [show (Z.card : ℤ) = ∑ _ ∈ Z, (1 : ℤ) by simp]
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  have hp := Nat.mod_add_div (x ∩ u).card 2
  unfold val ch
  generalize (x ∩ u).card = k at *
  conv_lhs =>
    rhs
    rw [← hp, pow_add, pow_mul]
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;>
    by_cases hx : x ∈ P <;> simp [hk, hx]

private theorem energy (Z P : Finset (Finset ι)) :
    ∑ u, (w Z P u)^2 = (Fintype.card (Finset ι) : ℤ) * Z.card := by
  unfold w
  simp_rw [pow_two, sum_mul, mul_sum]
  rw [sum_comm]
  have hh (a b u : Finset ι) : val P a * ch a u * (val P b * ch b u) =
      (val P a * val P b) * (ch a u * ch b u) := by ring
  simp_rw [hh]
  conv_lhs =>
    arg 2
    intro x
    rw [sum_comm]
  simp_rw [← mul_sum, orth]
  have hv (x : Finset ι) : val P x * val P x = 1 := by unfold val; split <;> decide
  simp [hv, sum_ite_eq, mul_comm]

private theorem bent (h : ℕ) : ∃ P : Finset (Finset (Fin (2*h))), ∀ u,
    w univ P u = (2:ℤ)^h ∨ w univ P u = -(2:ℤ)^h := by
  classical
  let E : Fin h ⊕ Fin h ≃ Fin (2*h) := finSumFinEquiv.trans (finCongr (by omega))
  let G : Finset (Fin h) × Finset (Fin h) ≃ Finset (Fin (2*h)) :=
    sumEquiv.toEquiv.symm.trans E.finsetCongr
  have cg (x u : Finset (Fin h) × Finset (Fin h)) :
      ch (G x) (G u) = ch x.1 u.1 * ch x.2 u.2 := by
    change (-1 : ℤ) ^ ((x.1.disjSum x.2).map _ ∩ (u.1.disjSum u.2).map _).card = _
    rw [← map_inter, card_map]
    have hi : x.1.disjSum x.2 ∩ u.1.disjSum u.2 = (x.1 ∩ u.1).disjSum (x.2 ∩ u.2) := by
      ext i
      cases i <;> simp
    rw [hi, card_disjSum, pow_add]
    rfl
  let P := univ.filter fun x => ch (G.symm x).1 (G.symm x).2 = -1
  refine ⟨P, fun u => ?_⟩
  obtain ⟨u, rfl⟩ := G.surjective u
  have vp (x) : val P (G x) = ch x.1 x.2 := by
    rcases ch_pm x.1 x.2 with hp | hp <;> simp [val, P, hp]
  have hw : w univ P (G u) = ch u.2 u.1 * (2:ℤ)^h := by
    unfold w
    rw [← G.sum_comp]
    simp_rw [vp, cg, Fintype.sum_prod_type]
    have hh (a b : Finset (Fin h)) : ch a b * (ch a u.1 * ch b u.2) =
        ch a u.1 * (ch a b * ch u.2 b) := by rw [ch_comm b u.2]; ring
    simp_rw [hh, ← mul_sum, orth]
    simp [mul_ite]
  rw [hw]
  rcases ch_pm u.2 u.1 with hp | hp <;> simp [hp]

private noncomputable def k : ℝ := Real.log 2 / 2
private noncomputable def curve (x : ℝ) := Real.cosh (k * Real.sqrt x)
private noncomputable def coef (n : ℕ) : ℝ := k ^ (2*n) / (2*n).factorial
private theorem kpos : 0 < k := by
  unfold k
  exact div_pos (Real.log_pos (by norm_num)) (by norm_num)

private theorem series {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun n => coef n * x ^ n) (curve x) := by
  apply (Real.hasSum_cosh (k * Real.sqrt x)).congr_fun
  intro n
  rw [mul_pow, pow_mul (Real.sqrt x), Real.sq_sqrt hx]
  unfold coef
  ring

private theorem curv : StrictConvexOn ℝ (Set.Ici 0) curve := by
  refine ⟨convex_Ici _, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  simp only [smul_eq_mul]
  have hs := series (add_nonneg (mul_nonneg ha.le hx) (mul_nonneg hb.le hy))
  have ht := ((series hx).mul_left a).add ((series hy).mul_left b)
  have hcoef (n : ℕ) : 0 < coef n := by unfold coef; have := kpos; positivity
  rw [← hs.tsum_eq, ← ht.tsum_eq]
  apply Summable.tsum_lt_tsum (i := 2) _ _ hs.summable ht.summable
  · intro n
    have hp := (convexOn_pow (𝕜 := ℝ) n).2 hx hy ha.le hb.le hab
    change (a*x+b*y)^n ≤ a*x^n+b*y^n at hp
    change coef n * _ ≤ _ + _
    linarith only [mul_le_mul_of_nonneg_left hp (hcoef n).le]
  · have hp := (strictConvexOn_pow (n := 2) le_rfl).2 hx hy hxy ha hb hab
    change (a*x+b*y)^2 < a*x^2+b*y^2 at hp
    change coef 2 * _ < _ + _
    linarith only [mul_lt_mul_of_pos_left hp (hcoef 2)]

private theorem chord {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ m t : ℝ, m*a+t = curve a ∧ m*b+t = curve b ∧
      ∀ x, 0 ≤ x → (x ≤ a ∨ b ≤ x) →
        m*x+t ≤ curve x ∧ (m*x+t = curve x ↔ x = a ∨ x = b) := by
  let m := (curve b - curve a) / (b-a)
  have hm : m*(b-a) = curve b - curve a := div_mul_cancel₀ _ (by linarith)
  refine ⟨m, curve a-m*a, by ring, by linarith, ?_⟩
  intro x hx hg
  rcases hg with hh | hh
  · rcases hh.lt_or_eq with hh | rfl
    · have hs := curv.slope_strict_mono_adjacent hx (ha.trans hab.le) hh hab
      change _ / _ < m at hs
      have ht := (div_lt_iff₀ (by linarith : 0 < a-x)).mp hs
      grind
    · simp
  · rcases hh.lt_or_eq with hh | rfl
    · have hs := curv.slope_strict_mono_adjacent ha hx hab hh
      change m < _ / _ at hs
      have ht := (lt_div_iff₀ (by linarith : 0 < x-b)).mp hs
      grind
    · have he : m*b+(curve a-m*a) = curve b := by linarith
      simp [he]

private noncomputable def scale (L : ℕ) : ℝ := 2 * Real.exp ((L:ℝ)*k)

private theorem pair_real (i j : ℕ) :
    (2:ℝ)^i + 2^j = scale (i+j) * curve (((i:ℝ)-j)^2) := by
  have ht (n : ℕ) : Real.exp (2 * (n:ℝ) * k) = (2:ℝ)^n := by
    rw [show 2 * (n:ℝ) * k = n * Real.log 2 by unfold k; ring,
      Real.exp_nat_mul, Real.exp_log (by norm_num)]
  unfold scale curve
  rw [Real.sqrt_sq_eq_abs, ← abs_of_pos kpos, ← abs_mul, Real.cosh_abs, Real.cosh_eq]
  rw [abs_of_pos kpos]
  push_cast
  rw [show ∀ x y z : ℝ, 2*x*((y+z)/2) = x*y+x*z by intros; ring, ← Real.exp_add, ← Real.exp_add]
  rw [show ((i:ℝ)+j)*k + k*(i-j) = 2*i*k by ring,
    show ((i:ℝ)+j)*k + -(k*(i-j)) = 2*j*k by ring, ht, ht]

private theorem mixture {T : Type*} [Fintype T] (v : T → ℕ) (a b l r : ℕ)
    (hab : a < b) (hc : Fintype.card T = l+r)
    (hm : ∑ u, (v u)^2 = l*a^2+r*b^2) (hg : ∀ u, v u ≤ a ∨ b ≤ v u) :
    let V := ∑ u, curve ((v u : ℝ)^2)
    let M := (l:ℝ)*curve ((a:ℝ)^2) + r*curve ((b:ℝ)^2)
    M ≤ V ∧ (V = M ↔ ∀ u, v u = a ∨ v u = b) := by
  dsimp only
  have hab' : (a:ℝ)^2 < (b:ℝ)^2 := by exact_mod_cast Nat.pow_lt_pow_left hab (by decide : 2 ≠ 0)
  obtain ⟨m,t,ha,hb,hs⟩ := chord (sq_nonneg (a:ℝ)) hab'
  have hpt (u : T) := hs ((v u : ℝ)^2) (sq_nonneg _) (by
    rcases hg u with h | h
    · left; gcongr
    · right; gcongr)
  have hmr : ∑ u, (v u : ℝ)^2 = (l:ℝ)*(a:ℝ)^2+r*(b:ℝ)^2 := by exact_mod_cast hm
  have hcr : (Fintype.card T : ℝ) = l + (r:ℝ) := by exact_mod_cast hc
  have hM : (l:ℝ)*curve ((a:ℝ)^2) + r*curve ((b:ℝ)^2) =
      ∑ u, (m*(v u : ℝ)^2+t) := by
    rw [sum_add_distrib, ← mul_sum, hmr, sum_const, card_univ, nsmul_eq_mul, hcr, ← ha, ← hb]
    ring
  rw [hM]
  have hl (u : T) (_ : u ∈ univ) := (hpt u).1
  refine ⟨sum_le_sum hl, ?_⟩
  rw [eq_comm, sum_eq_sum_iff_of_le hl]
  have hr (i j : ℕ) : (i:ℝ)^2 = (j:ℝ)^2 ↔ i = j := by
    rw [sq_eq_sq₀ (by positivity) (by positivity), Nat.cast_inj]
  simp only [mem_univ, forall_const, (hpt _).2, hr]

private theorem wmod (P : Finset (Finset ι)) (u : Finset ι)
    (h4 : 4 ∣ Fintype.card (Finset ι)) :
    w univ P u % 4 = (-2 * (P.card : ℤ)) % 4 := by
  have ho := orth u (∅ : Finset ι)
  have hzero (x : Finset ι) : ch ∅ x = 1 := by simp [ch]
  simp only [hzero, mul_one] at ho
  have hu : ∑ x, ch x u = if u = ∅ then (Fintype.card (Finset ι) : ℤ) else 0 := by
    conv_lhs => arg 2; intro x; rw [ch_comm]
    exact ho
  have hp := wd P ∅ u
  simp only [w, val, notMem_empty, ite_false, one_mul] at hp
  have hw : w univ P u = ∑ x, ch x u - 2 * ∑ x ∈ P, ch x u := by
    have heq : ∑ x ∈ P, ch x u = ∑ x, (if x ∈ P then ch x u else 0) := by
      rw [← sum_filter]; simp
    rw [heq]
    unfold w
    rw [Finset.mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    by_cases hx : x ∈ P <;> simp [val, hx]
    ring
  rw [hw, hp, hu]
  obtain ⟨k, hk⟩ := h4
  split <;> omega

private def spec (Z P : Finset (Finset ι)) (u : Finset ι) := (w Z P u).natAbs
private def level (P : Finset (Finset ι)) (s : ℕ) := ∀ u, spec univ P u = s
private def band (Z P : Finset (Finset ι)) (a b : ℕ) :=
  ∀ u, spec Z P u = a ∨ spec Z P u = b

private theorem fill (e : Finset ι) (P : Finset (Finset ι)) (u : Finset ι) :
    w univ (P.erase e) u = w (univ.erase e) P u + ch e u ∧
    w univ (insert e P) u = w (univ.erase e) P u - ch e u := by
  have aux (Q : Finset (Finset ι)) (hq : ∀ x, x ≠ e → (x ∈ Q ↔ x ∈ P)) :
      w univ Q u = w (univ.erase e) P u + val Q e * ch e u := by
    unfold w
    rw [← sum_erase_add _ _ (mem_univ e)]
    congr 1
    apply sum_congr rfl
    intro x hx
    simp [val, hq x (mem_erase.mp hx).1]
  constructor
  · rw [aux _ (by intro x hx; simp [hx])]
    simp [val]
  · rw [aux _ (by intro x hx; simp [hx])]
    simp [val, sub_eq_add_neg]

private theorem completion (e : Finset ι) (P : Finset (Finset ι)) (s : ℕ)
    (hs : 2 ≤ s) (he : s % 2 = 0) (h4 : 4 ∣ Fintype.card (Finset ι)) :
    (band (univ.erase e) P (s-1) (s+1) ↔ level (P.erase e) s ∨ level (insert e P) s) ∧
    ¬(level (P.erase e) s ∧ level (insert e P) s) := by
  have hf := fill e P
  simp only [band, level, spec, Int.natAbs_eq_iff] at *
  constructor
  · constructor
    · intro h
      by_cases hc : (-2 * ((P.erase e).card : ℤ)) % 4 = (s:ℤ) % 4
      · left
        intro u
        have hh := h u
        have hh' := wmod (P.erase e) u h4
        have hh'' := (hf u).1
        rcases ch_pm e u with ht | ht <;> omega
      · right
        intro u
        have hh := h u
        have hh' := wmod (P.erase e) u h4
        obtain ⟨hh₀,hh₁⟩ := hf u
        rcases ch_pm e u with ht | ht <;> omega
    · intro h u
      obtain ⟨hh₀,hh₁⟩ := hf u
      rcases h with h | h <;> specialize h u <;> rcases ch_pm e u with ht | ht <;> omega
  · rintro ⟨h₀,h₁⟩
    specialize h₀ e
    specialize h₁ e
    obtain ⟨hh₀,hh₁⟩ := hf e
    rcases ch_pm e e with ht | ht <;> omega

private def total (Z P : Finset (Finset ι)) : ℕ :=
  ∑ u, (2^(d Z P u) + 2^(Z.card - d Z P u))

private def pc (L a : ℕ) : ℕ := 2^((L+a)/2) + 2^((L-a)/2)

private theorem pc_real {L a : ℕ} (ha : a ≤ L) (hp : L % 2 = a % 2) :
    (pc L a : ℝ) = scale L * curve ((a:ℝ)^2) := by
  unfold pc
  push_cast
  rw [pair_real]
  have he : (L+a)/2 + (L-a)/2 = L := by omega
  have hd : ((((L+a)/2:ℕ):ℝ)-(((L-a)/2:ℕ):ℝ)) = a := by
    have he' : (L+a)/2 = a + (L-a)/2 := by omega
    rw [he']; push_cast; ring
  rw [he, hd]

omit [Fintype ι] in
private theorem spec_par (Z P : Finset (Finset ι)) (u : Finset ι) :
    spec Z P u % 2 = Z.card % 2 := by
  have hh := wd Z P u
  rcases Int.natAbs_eq (w Z P u) with ht | ht <;> unfold spec <;> omega

private theorem total_real (Z P : Finset (Finset ι)) :
    (total Z P : ℝ) = scale Z.card * ∑ u, curve ((spec Z P u : ℝ)^2) := by
  unfold total
  push_cast
  rw [mul_sum]
  apply sum_congr rfl
  intro u _
  have hle : d Z P u ≤ Z.card := card_filter_le .. 
  rw [pair_real, Nat.add_sub_of_le hle]
  congr 2
  have hh := wd Z P u
  have hdiff : (d Z P u : ℝ) - ((Z.card - d Z P u : ℕ) : ℝ) = -(w Z P u : ℝ) := by
    rw [Nat.cast_sub hle, hh]
    push_cast
    ring
  rw [hdiff, neg_sq]
  exact_mod_cast (Int.natAbs_sq (w Z P u)).symm

private theorem moment (Z P : Finset (Finset ι)) :
    ∑ u, (spec Z P u)^2 = Fintype.card (Finset ι) * Z.card := by
  have h := energy Z P
  unfold spec
  exact_mod_cast (show ∑ u, ((w Z P u).natAbs : ℤ)^2 = (Fintype.card (Finset ι):ℤ)*Z.card by simpa only [Int.natAbs_sq] using h)

private theorem opt (Z P : Finset (Finset ι)) (a b l r : ℕ) (hab : a < b)
    (hb : b ≤ Z.card) (pa : Z.card % 2 = a % 2) (pb : Z.card % 2 = b % 2)
    (hc : Fintype.card (Finset ι) = l+r)
    (hm : Fintype.card (Finset ι) * Z.card = l*a^2+r*b^2)
    (hg : ∀ u, spec Z P u ≤ a ∨ b ≤ spec Z P u) :
    let M := l*pc Z.card a+r*pc Z.card b
    M ≤ total Z P ∧ (total Z P = M ↔ band Z P a b) := by
  dsimp only
  have ⟨h₁,h₂⟩ := mixture (spec Z P) a b l r hab hc ((moment Z P).trans hm) hg
  have hpos : 0 < scale Z.card := by unfold scale; positivity
  have hm' : ((l*pc Z.card a+r*pc Z.card b:ℕ):ℝ) =
      scale Z.card * (l*curve ((a:ℝ)^2)+r*curve ((b:ℝ)^2)) := by
    push_cast
    rw [pc_real (hab.le.trans hb) pa, pc_real hb pb]
    ring
  constructor
  · exact_mod_cast (show ((l*pc Z.card a+r*pc Z.card b:ℕ):ℝ) ≤ (total Z P:ℝ) by
      rw [hm', total_real]; exact mul_le_mul_of_nonneg_left h₁ hpos.le)
  · rw [← Nat.cast_inj (R := ℝ), hm', total_real, mul_right_inj' hpos.ne']
    exact h₂

private theorem one_level (P : Finset (Finset ι)) (s : ℕ)
    (hc : Fintype.card (Finset ι) = s^2) :
    band univ P s (s+2) ↔ level P s := by
  constructor
  · intro h
    have hh (u : Finset ι) (_ : u ∈ univ) : s^2 ≤ (spec univ P u)^2 := by
      have hle : s ≤ spec univ P u := by rcases h u with he | he <;> omega
      exact Nat.pow_le_pow_left hle 2
    have he : ∑ _u : Finset ι, s^2 = ∑ u, (spec univ P u)^2 := by
      rw [moment]
      simp [hc]
    have hu := (sum_eq_sum_iff_of_le hh).mp he
    intro u
    exact (sq_eq_sq₀ (Nat.zero_le _) (Nat.zero_le _)).mp (hu u (mem_univ u)).symm
  · exact fun h u => Or.inl (h u)

private theorem levels (P : Finset (Finset ι)) {N s : ℕ}
    (hN : Fintype.card (Finset ι) = N) (hs : s ≤ N) :
    level P s ↔ ∀ u, 2*d univ P u = N-s ∨ 2*d univ P u = N+s := by
  unfold level spec
  simp only [Int.natAbs_eq_iff, wd, card_univ, hN]
  exact forall_congr' fun u => by omega

private theorem coefficients (s : ℕ) (hs : 2 ≤ s) (hp : s % 2 = 0) :
    let l := s*(s+1)/2
    let r := s*(s-1)/2
    s^2 = l+r ∧ s^2*(s^2-1) = l*(s-1)^2+r*(s+1)^2 := by
  dsimp only
  obtain ⟨k,hk⟩ : ∃ k, s = 2*(k+1) := ⟨s/2-1, by omega⟩
  have hsub : s - 1 = 2*k+1 := by omega
  have hl : s*(s+1)/2 = (k+1)*(s+1) := by
    conv_lhs => arg 1; lhs; rw [hk]
    rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
  have hr : s*(s-1)/2 = (k+1)*(s-1) := by
    conv_lhs => arg 1; lhs; rw [hk]
    rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
  have hN : s^2-1 = (2*k+1)*(s+1) := by
    have ht : 1 ≤ s^2 := by nlinarith
    have hh := Nat.sub_add_cancel ht
    rw [hk] at *
    nlinarith
  rw [hl, hr, hN, hsub, hk]
  constructor <;> ring

private theorem solve (h : ℕ) (hh : 0 < h) :
    let N := 2^(2*h)
    let s := 2^h
    let A := Finset (Fin (2*h))
    let U := (univ : Finset A)
    let E := (s*(s+1)/2)*pc (N-1) (s-1)+(s*(s-1)/2)*pc (N-1) (s+1)
    (∃ P : Finset A, level P s) ∧
    (∀ P : Finset A, N*pc N s ≤ total U P ∧ (total U P = N*pc N s ↔ level P s)) ∧
    ∀ e : A, (∃ P, total (U.erase e) P = E) ∧
      ∀ P, E ≤ total (U.erase e) P ∧
        (total (U.erase e) P = E ↔ level (P.erase e) s ∨ level (insert e P) s) ∧
        ¬(level (P.erase e) s ∧ level (insert e P) s) := by
  intros N s A U E
  have hN : Fintype.card A = N := by simp [A, N]
  have hU : U.card = N := by simpa only [U, card_univ] using hN
  have hsq : N = s^2 := by dsimp [s,N]; rw [← pow_mul, Nat.mul_comm]
  have hs : 2 ≤ s := by
    change 2^1 ≤ 2^h
    exact Nat.pow_le_pow_right (by decide) hh
  have heven : s % 2 = 0 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
    simp [s,pow_succ]
  have hn4 : 4 ∣ Fintype.card A := by
    rw [hN]
    exact Nat.pow_dvd_pow 2 (by omega : 2 ≤ 2*h)
  have hnpar : N % 2 = 0 := by rw [hsq, Nat.pow_mod]; simp [heven]
  have hb : s+2 ≤ N := by rw [hsq]; nlinarith
  obtain ⟨Q,hQ⟩ := bent h
  have hflat : level Q s := fun u => Int.natAbs_eq_iff.mpr (by exact_mod_cast hQ u)
  refine ⟨⟨Q,hflat⟩, ?_, ?_⟩
  · intro P
    have hh' := opt U P s (s+2) N 0 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by rw [hN, hU, ← hsq]; simp) (fun u => by have := spec_par U P u; omega)
    simp only [hU, zero_mul, add_zero] at hh'
    exact ⟨hh'.1, hh'.2.trans (one_level P s (hN.trans hsq))⟩
  · intro e
    let Z := U.erase e
    have hz : Z.card = N-1 := by rw [show Z = U.erase e from rfl, card_erase_of_mem (mem_univ e), hU]
    obtain ⟨hm₀,hm₁⟩ := coefficients s hs heven
    have hu (P : Finset A) :
        E ≤ total Z P ∧ (total Z P = E ↔ band Z P (s-1) (s+1)) := by
      have hh' := opt Z P (s-1) (s+1) (s*(s+1)/2) (s*(s-1)/2) (by omega)
        (by omega) (by omega) (by omega) (hN.trans (hsq.trans hm₀))
        (by rw [hN,hz,hsq]; exact hm₁) (fun u => by have := spec_par Z P u; omega)
      simpa only [hz] using hh'
    have hc (P : Finset A) := completion e P s hs heven hn4
    constructor
    · refine ⟨Q, (hu Q).2.mpr ((hc Q).1.mpr ?_)⟩
      by_cases hmem : e ∈ Q
      · right
        simpa [insert_eq_of_mem hmem] using hflat
      · left
        simpa [erase_eq_of_notMem hmem] using hflat
    · intro P
      exact ⟨(hu P).1, (hu P).2.trans (hc P).1, (hc P).2⟩

end PEqualNP.Outside.L_lib_25602

theorem PEqualNP.Outside.L_lib_25602 : letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ h : Nat, 0 < h →
let A := Finset (Fin (2*h))
let N := 2^(2*h)
let s := 2^h
let all : Finset A := Finset.univ
let dist := fun (Z P : Finset A) (u : A) =>
  (Z.filter (fun x => decide (x ∈ P) ≠ decide ((x ∩ u).card % 2 = 1))).card
let cost := fun (Z P : Finset A) =>
  ∑ u : A, (2^(dist Z P u) + 2^(Z.card - dist Z P u) : Nat)
let pairCost := fun (L a : Nat) => (2^((L+a)/2) + 2^((L-a)/2) : Nat)
let full := N * pairCost N s
let erased := (s*(s+1)/2) * pairCost (N-1) (s-1) +
  (s*(s-1)/2) * pairCost (N-1) (s+1)
let flat := fun (P : Finset A) => ∀ u : A,
  2 * dist all P u = N-s ∨ 2 * dist all P u = N+s
(∃ P : Finset A, flat P) ∧
(∀ P : Finset A, full ≤ cost all P ∧ (cost all P = full ↔ flat P)) ∧
∀ e : A,
  let Z := all.erase e
  (∃ P : Finset A, cost Z P = erased) ∧
  ∀ P : Finset A, erased ≤ cost Z P ∧
    (cost Z P = erased ↔ flat (P.erase e) ∨ flat (insert e P)) ∧
    ¬(flat (P.erase e) ∧ flat (insert e P)) := by
  intro h hh
  have fixInst (α : Type) [inst : DecidableEq α] : (fun (a b : α) => Classical.propDecidable (a=b)) = inst := Subsingleton.elim ..
  rw [fixInst (Fin (2*h))]
  intro A
  rw [fixInst A]
  intros N s all dist cost pairCost full erased flat
  have hd : dist = PEqualNP.Outside.L_lib_25602.d (ι := Fin (2*h)) := by
    funext Z P u
    unfold dist PEqualNP.Outside.L_lib_25602.d
    congr 1
    ext x
    simp only [Finset.mem_filter, ne_eq, decide_eq_decide]
  have cst : cost = PEqualNP.Outside.L_lib_25602.total (ι := Fin (2*h)) := by
    funext Z P
    simp only [cost, hd, PEqualNP.Outside.L_lib_25602.total]
    congr!
  dsimp only [flat, full, erased, all, pairCost]
  rw [hd, cst]
  have hN : Fintype.card (Finset (Fin (2*h))) = 2^(2*h) := by simp
  have hs : 2^h ≤ 2^(2*h) := Nat.pow_le_pow_right (by decide) (by omega)
  have sol := PEqualNP.Outside.L_lib_25602.solve h hh
  dsimp only at sol
  simp_rw [PEqualNP.Outside.L_lib_25602.levels _ hN hs] at sol
  exact sol
