import PEqualNP.Defs
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Data.Nat.Choose.Lucas

namespace PEqualNP.Outside.L_lib_2086_aux

open Finset Polynomial

theorem root_mod {R : Type*} [Monoid R] {z : R} {h} (hz : z^h=1) (i : Nat) : z^(i % h) = z^i := by
  nth_rw 2 [← Nat.mod_add_div i h]
  rw [pow_add,pow_mul,hz,one_pow,mul_one]

theorem fourier {h : Nat} [NeZero h] (w : Fin h → Prop) [DecidablePred w]
    (f : Fin h → ℂ) (z : ℂ) (hz : z^h=1)
    (hf : ∀ j : Fin h, (∑ a, if w (j-a) then f a else 0) = 0)
    (hn : (∑ j : Fin h, f j * z^j.val) ≠ 0) :
    (∑ d : Fin h, if w d then z^d.val else 0) = 0 := by
  have hz' (a d : Fin h) : z^(d+a).val = z^d.val * z^a.val := by
    rw [Fin.val_add,root_mod hz,pow_add]
  have col (a : Fin h) : (∑ j : Fin h, (if w (j-a) then f a else 0)*z^j.val) =
      f a*z^a.val * ∑ d : Fin h, if w d then z^d.val else 0 := by
    rw [← Equiv.sum_comp (Equiv.addRight a) (fun j : Fin h => (if w (j-a) then f a else 0)*z^j.val),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    simp only [Equiv.coe_addRight, add_sub_cancel_right, hz']
    split <;> ring
  have he : (∑ j : Fin h, (∑ a, if w (j-a) then f a else 0) * z^j.val) = 0 := by simp [hf]
  simp_rw [Finset.sum_mul] at he
  rw [Finset.sum_comm] at he
  simp_rw [col] at he
  rw [← Finset.sum_mul] at he
  exact (mul_eq_zero.mp he).resolve_left hn

theorem transfer {K : Type} [Field K] {z : ℂ} {y : K} {m : Nat} (hm : 0<m)
    (hz : IsPrimitiveRoot z m) (hy : IsPrimitiveRoot y m) [NeZero (m : K)]
    {h : Nat} (w : Fin h → Prop) [DecidablePred w] (hs : (∑ d : Fin h, if w d then z^d.val else 0) = 0) :
    (∑ d : Fin h, if w d then y^d.val else 0) = 0 := by
  let P : ℤ[X] := ∑ d : Fin h, if w d then X^d.val else 0
  have root (R : Type) [Field R] (v : R) : aeval v P = ∑ d : Fin h, if w d then v^d.val else 0 := by
    simp [P,apply_ite]
  have hd : cyclotomic m ℤ ∣ P := by
    rw [cyclotomic_eq_minpoly hz hm]
    exact minpoly.isIntegrallyClosed_dvd (hz.isIntegral hm) ((root ℂ z).trans hs)
  obtain ⟨Q,hQ⟩ := hd
  rw [← root K y,hQ,map_mul]
  have hh := hy.isRoot_cyclotomic hm
  rw [IsRoot.def] at hh
  simp [aeval_def,eval₂_eq_eval_map,map_cyclotomic,hh]

theorem geom {K : Type} [Field K] {h : Nat} {y : K} (hy : IsPrimitiveRoot y h) (a : Nat) :
    (∑ i ∈ range h, (y^a)^i) = if h ∣ a then (h:K) else 0 := by
  split
  next ha => rw [(hy.pow_eq_one_iff_dvd _).mpr ha]; simp
  next ha =>
    have hn : y^a-1 ≠ 0 := sub_ne_zero.mpr (fun he => ha ((hy.pow_eq_one_iff_dvd _).mp he))
    apply (mul_eq_zero.mp _).resolve_right hn
    rw [geom_sum_mul,← pow_mul,Nat.mul_comm,pow_mul,hy.pow_eq_one,one_pow,sub_self]

theorem field_calc {K : Type} [Field K] [Fintype K] {h : Nat} (hv : Fintype.card K = 2*h+1)
    (hh : Even h) (hp : 0<h) {y : K} (hy : IsPrimitiveRoot y h)
    (r : Nat) (hr : r<h)
    (hs : letI : ∀ q : Prop, Decidable q := Classical.propDecidable
          (∑ i ∈ range h, if ¬IsSquare (y^i-1) then (y^r)^i else 0) = 0) :
    0<r ∧ (-1:K)^r * (h.choose r : K) = 2 := by
  classical
  have hm : ringChar K ≠ 2 := fun hx => by
    have := FiniteField.even_card_of_char_two hx
    omega
  have he : Fintype.card K / 2 = h := by omega
  have delta (i : Nat) (hi : i<h) : y^i-1=0 ↔ i=0 := by
    rw [sub_eq_zero,hy.pow_eq_one_iff_dvd]
    constructor
    · intro hd
      by_contra hne
      have := Nat.le_of_dvd (by omega) hd
      omega
    · rintro rfl; simp
  have indic (i : Nat) (hi : i<h) :
      (if ¬IsSquare (y^i-1) then (2:K) else 0) =
      1-(y^i-1)^h-(if i=0 then 1 else 0) := by
    by_cases h₀ : i=0
    · simp [h₀,zero_pow hp.ne']
    · have hn : y^i-1 ≠ 0 := fun hx => h₀ ((delta i hi).mp hx)
      have hs := FiniteField.isSquare_iff hm hn
      have hd := FiniteField.pow_dichotomy hm hn
      rw [he] at hs hd
      by_cases sq : IsSquare (y^i-1)
      · simp [sq,hs.mp sq,h₀]
      · have ht := hd.resolve_left (fun eq => sq (hs.mpr eq))
        simp [sq,ht,h₀]; ring
  have eq : (∑ i ∈ range h, (y^r)^i) -
      (∑ i ∈ range h, (y^i-1)^h * (y^r)^i) - 1 = 0 := by
    have ht := congrArg (fun v : K => 2*v) hs
    simp only [mul_zero,Finset.mul_sum] at ht
    have term (i : Nat) (hi : i ∈ range h) :
        2*(if ¬IsSquare (y^i-1) then (y^r)^i else 0) =
        (y^r)^i - (y^i-1)^h*(y^r)^i - (if i=0 then 1 else 0)*(y^r)^i := by
      have hh' := indic i (mem_range.mp hi)
      by_cases sq : IsSquare (y^i-1) <;> simp only [sq,not_true_eq_false,not_false_eq_true,ite_true,ite_false,mul_zero] at hh' ⊢ <;>
        linear_combination hh' * (y^r)^i
    have hh' : (∑ i ∈ range h, 2*(if ¬IsSquare (y^i-1) then (y^r)^i else 0)) = 0 := by
      convert! ht using 12
    rw [Finset.sum_congr rfl term] at hh'
    simpa [Finset.sum_sub_distrib,ite_mul,hp] using hh'
  have expand : (∑ i ∈ range h, (y^i-1)^h*(y^r)^i) =
      ∑ d ∈ range (h+1), ((-1:K)^(h-d) * (h.choose d : K)) * (if h ∣ d+r then (h:K) else 0) := by
    simp_rw [sub_eq_add_neg,add_pow,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d _
    rw [← geom hy (d+r), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [pow_add,mul_pow,← pow_mul]
    ring_nf
  rw [expand,geom hy r] at eq
  have hc : 2*(h:K)+1=0 := by
    have hx := FiniteField.cast_card_eq_zero (K := K)
    rw [hv] at hx
    push_cast at hx
    exact hx
  by_cases hzero : r=0
  · subst r
    have cut (d : Nat) (hd : d ∈ range (h+1)) : h ∣ d+0 ↔ d=0 ∨ d=h := by
      simp only [add_zero]
      constructor
      · intro hx
        by_cases hz : d=0
        · exact Or.inl hz
        · have := Nat.le_of_dvd (by omega) hx
          simp at hd; omega
      · rintro (rfl | rfl) <;> simp
    have hsum : (∑ d ∈ range (h+1), (-1:K)^(h-d) * (h.choose d : K) * (if h ∣ d+0 then (h:K) else 0)) = h+h := by
      rw [Finset.sum_range_succ]
      have hc' (d : Nat) (hd : d ∈ range h) : h ∣ d+0 ↔ d=0 := by
        rw [cut _ (mem_range.mpr (by simp at hd; omega))]
        simp at hd
        omega
      rw [Finset.sum_eq_single 0]
      · simp [hh.neg_one_pow]
      · intro d hd hn
        have hnot : ¬h ∣ d+0 := fun hx => hn ((hc' d hd).mp hx)
        simp only [hnot,ite_false,mul_zero]
      · simp [hp]
    rw [hsum] at eq
    simp at eq
    exfalso
    apply one_ne_zero (α := K)
    linear_combination -hc - 2*eq
  · have hr' : 0<r := by omega
    have cut (d : Nat) (hd : d ∈ range (h+1)) : h ∣ d+r ↔ d=h-r := by
      simp at hd
      constructor
      · rintro ⟨k,hk⟩
        rcases k with _ | _ | k
        · simp at hk; omega
        · simp at hk; omega
        · rw [Nat.mul_succ,Nat.mul_succ] at hk; omega
      · rintro rfl
        rw [Nat.sub_add_cancel hr.le]
    have hd : ¬h ∣ r := fun h => (Nat.not_le_of_lt hr) (Nat.le_of_dvd hr' h)
    simp only [hd,ite_false] at eq
    rw [Finset.sum_eq_single (h-r)] at eq
    · have hc' : h ∣ h-r+r := by rw [Nat.sub_add_cancel hr.le]
      simp [hc',Nat.sub_sub_self hr.le,Nat.choose_symm hr.le] at eq
      refine ⟨hr',?_⟩
      linear_combination 2*eq + ((-1:K)^r*(h.choose r:K))*hc
    · intro d hd' hne
      have hnot : ¬h ∣ d+r := fun hx => hne ((cut d hd').mp hx)
      simp [hnot]
    · simp

def half (p e : Nat) := (p^e-1)/2

theorem digit_prod {K : Type} [Field K] (p : Nat) [Fact p.Prime] [CharP K p] (oddp : Odd p)
    (e r : Nat) (hr : r < p^e) :
    (∏ i ∈ range e, (-1:K)^(r / p^i % p) * (((p-1)/2).choose (r / p^i % p) : K)) =
      (-1)^r * ((half p e).choose r : K) := by
  have pos := (Fact.out : p.Prime).pos
  let d := (p-1)/2
  have hd : 2*d+1=p := by have := Nat.odd_iff.mp oddp; dsimp [d]; omega
  induction e generalizing r with
  | zero =>
    have : r=0 := by simpa using hr
    simp [this,half]
  | succ e ih =>
    have ht : 2*half p e+1=p^e := by
      have := Nat.odd_iff.mp (oddp.pow (n := e))
      dsimp [half]; omega
    have hc : half p (e+1) = d+p*(half p e) := by
      have hh : 2*(d+p*half p e)+1 = p^(e+1) := by rw [pow_succ, ← ht]; nlinarith
      change (p^(e+1)-1)/2 = d+p*half p e
      omega
    have hlt : d<p := by omega
    have modh : half p (e+1) % p = d := by rw [hc,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hlt]
    have divh : half p (e+1) / p = half p e := by rw [hc,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt hlt,zero_add]
    have hc' := (CharP.natCast_eq_natCast K p).mpr (Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (n := half p (e+1)) (k := r) (p := p))
    rw [modh, divh, Nat.cast_mul] at hc'
    rw [prod_range_succ']
    simp only [pow_zero,Nat.div_one]
    have he (i : Nat) : r / p^(i+1) = (r/p)/p^i := by rw [Nat.div_div_eq_div_mul,pow_succ,Nat.mul_comm]
    simp_rw [he]
    have hh : r/p < p^e := (Nat.div_lt_iff_lt_mul pos).mpr (by simpa [pow_succ] using hr)
    rw [ih _ hh,hc']
    have sign : (-1:K)^r = (-1:K)^(r % p) * (-1:K)^(r/p) := by
      nth_rw 1 [← Nat.mod_add_div r p]
      rw [pow_add,pow_mul,oddp.neg_one_pow]
    rw [sign]
    ring

theorem main {K : Type} [Field K] [Fintype K] [DecidableEq K] (p e : Nat) (hp : p.Prime) (he : 0<e)
    (vpow : Fintype.card K=p^e) (v5 : 5 ≤ Fintype.card K) (v4 : Fintype.card K % 4=1)
    (g : K) (hg : g≠0) (gen : ∀ t : K, t≠0 → ∃ a < Fintype.card K-1,g^a=t)
    (h : Nat) (hh : h=(Fintype.card K-1)/2) (z : ℂ) (hz : IsPrimitiveRoot z h) (f : Nat → ℤ)
    (hf : letI : ∀ q : Prop, Decidable q := Classical.propDecidable
          ∀ j<h, (∑ a ∈ (range h).filter (fun a => ¬IsSquare (g^(2*j)-g^(2*a))), f a)=0)
    (l : Nat) (hl : l<h) (hn : (∑ j ∈ range h, (f j:ℂ)*z^(l*j)) ≠ 0)
    (u : Nat) (hu : u.Coprime h) :
    let r := l*u % h
    0<r ∧ (∏ i ∈ range e, (-1:K)^(r / p^i % p)*(((p-1)/2).choose (r / p^i % p):K))=2 := by
  classical
  let _ : NeZero h := ⟨by omega⟩
  have hpos : 0<h := by omega
  have vh : Fintype.card K = 2*h+1 := by omega
  have hg' : IsPrimitiveRoot g (Fintype.card K-1) := by
    refine ⟨FiniteField.pow_card_sub_one_eq_one g hg,fun t ht => (FiniteField.forall_pow_eq_one_iff K t).mp ?_⟩
    intro x
    obtain ⟨a,_,hx⟩ := gen x x.ne_zero
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val,Units.val_one,← hx]
    rw [← pow_mul,Nat.mul_comm,pow_mul,ht,one_pow]
  let y := g^2
  have hy : IsPrimitiveRoot y h := hg'.pow (by omega) (by omega)
  let w := fun d : Fin h => ¬IsSquare (y^d.val-1)
  have shift (j a : Fin h) : w (j-a) ↔ ¬IsSquare (g^(2*j.val)-g^(2*a.val)) := by
    have add (d : Fin h) : y^(d+a).val = y^d.val*y^a.val := by rw [Fin.val_add,root_mod hy.pow_eq_one,pow_add]
    have eq := add (j-a)
    rw [sub_add_cancel] at eq
    have hs : IsSquare (y^a.val) := by
      change IsSquare ((g^2)^a.val)
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      exact IsSquare.sq _
    have hy0 := pow_ne_zero a.val (hy.ne_zero hpos.ne')
    change ¬IsSquare (y^(j-a).val-1) ↔ _
    rw [pow_mul,pow_mul]
    change _ ↔ ¬IsSquare (y^j.val-y^a.val)
    rw [eq,← sub_one_mul]
    exact not_congr ⟨fun h' => h'.mul hs,fun h' => IsSquare.of_mul_right hy0 h' hs⟩
  have hrow (j : Fin h) : (∑ a : Fin h, if w (j-a) then (f a.val : ℂ) else 0) = 0 := by
    simp only [shift]
    rw [Fin.sum_univ_eq_sum_range (fun a : Nat => if ¬IsSquare (g^(2*j.val)-g^(2*a)) then (f a : ℂ) else 0) h]
    have ht := hf j.val j.isLt
    rw [sum_filter] at ht
    exact_mod_cast ht
  have hnon : (∑ j : Fin h, (f j.val : ℂ)*(z^l)^j.val) ≠ 0 := by
    simp only [← pow_mul]
    rw [Fin.sum_univ_eq_sum_range (fun j : Nat => (f j : ℂ)*z^(l*j)) h]
    exact hn
  have hzl : (z^l)^h=1 := by rw [← pow_mul,Nat.mul_comm,pow_mul,hz.pow_eq_one,one_pow]
  have hw := fourier w _ _ hzl hrow hnon
  let m := h/h.gcd l
  have hd : h.gcd l ≠ 0 := (Nat.gcd_pos_of_pos_left _ hpos).ne'
  have hz' := hz.pow_div_gcd l hd
  have hy' := (hy.pow_of_coprime u hu).pow_div_gcd l hd
  have hm : 0<m := Nat.div_pos (Nat.le_of_dvd hpos (Nat.gcd_dvd_left _ _)) hd.pos
  have : NeZero m := ⟨hm.ne'⟩
  have hy'' : IsPrimitiveRoot (y^(l*u % h)) m := by
    rw [root_mod hy.pow_eq_one,Nat.mul_comm,pow_mul]
    exact hy'
  have : NeZero (m:K) := hy''.neZero'
  have hhK := transfer hm hz' hy'' w hw
  have hr := Nat.mod_lt (l*u) hpos
  have hfield := field_calc vh (show Even h from ⟨h/2,by omega⟩) hpos hy _ hr (by
    convert! hhK using 1
    unfold w
    convert! (Fin.sum_univ_eq_sum_range (fun i : Nat => if ¬IsSquare (y^i-1) then (y^(l*u % h))^i else 0) h).symm using 12)
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨c,hc,d,hc',hcq⟩ := FiniteField.card' K
  have hpc : p ∣ c^d.val := hcq ▸ vpow ▸ dvd_pow_self _ he.ne'
  have hcp : p=c := (Nat.prime_dvd_prime_iff_eq hp hc').mp (hp.dvd_of_dvd_pow hpc)
  subst c
  have hop : Odd p := by
    rcases hp.eq_two_or_odd with h₂ | ho
    · subst p
      have hd : 2 ∣ Fintype.card K := vpow ▸ dvd_pow_self _ he.ne'
      omega
    · exact Nat.odd_iff.mpr ho
  refine ⟨hfield.1,?_⟩
  rw [digit_prod p hop _ _ (by omega)]
  simpa [half,← vpow,← hh] using hfield.2

end PEqualNP.Outside.L_lib_2086_aux

theorem PEqualNP.Outside.L_lib_2086 :
∀ (K : Type) [Field K] [Fintype K] [DecidableEq K],
let v := Fintype.card K
∀ p e : Nat, Nat.Prime p → 0 < e → v = p^e → 5 ≤ v → v % 4 = 1 →
∀ g : K, g ≠ 0 → (∀ t : K, t ≠ 0 → ∃ e < v-1, g^e = t) →
letI : ∀ q : Prop, Decidable q := Classical.propDecidable
let h := (v-1)/2
let win := fun (j : Nat) => (Finset.range h).filter (fun a =>
  ¬IsSquare (g^(2*j)-g^(2*a)))
let A := fun (f : Nat → ℤ) (j : Nat) => ∑ a ∈ win j, f a
∀ (ζ : ℂ), ζ^h = 1 → (∀ t < h, 0 < t → ζ^t ≠ 1) →
∀ f : Nat → ℤ, (∀ j < h, A f j = 0) →
∀ l < h, (∑ j ∈ Finset.range h, (f j : ℂ) * ζ^(l*j)) ≠ 0 →
 ∀ u < h, Nat.Coprime u h →
  let r := (l*u) % h
  let D := fun (d : Nat) => (-1 : K)^d * (Nat.choose ((p-1)/2) d : K)
  0 < r ∧ (∏ i ∈ Finset.range e, D (r / p^i % p)) = ((2 : Nat) : K) := by
  intro K _ _ _ v p e hp he hv h₁ h₂ g hg gen
  dsimp only
  intro z hz hz' f hf l hl hnon u _ hu
  exact L_lib_2086_aux.main p e hp he hv h₁ h₂ g hg gen _ rfl z
    (IsPrimitiveRoot.mk_of_lt _ (by omega) hz (fun t h₃ h₄ => hz' t h₄ h₃)) f hf l hl hnon u hu
