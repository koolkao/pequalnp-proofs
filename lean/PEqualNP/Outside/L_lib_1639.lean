import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1639_aux

abbrev V (n : Nat) := Finset (Fin n)
variable {n : Nat}

def vol (s : V n) : ℤ := s.powerset.card
def mass (s : V n) (w : V n → ℤ) := ∑ x ∈ s.powerset, w x
def bd (s : V n) (w : V n → ℤ) (i : Fin n) := ∑ x ∈ s.powerset, |w x - w (insert i x)|
def tot (s : V n) (w : V n → ℤ) := ∑ i ∈ s, bd s w i

theorem vol_pos (s : V n) : 0 < vol s := by simp [vol]

theorem bd_nn (s : V n) (w : V n → ℤ) (i : Fin n) : 0 ≤ bd s w i :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem bsplit {s : V n} {i : Fin n} (hi : i ∉ s) (w : V n → ℤ) (j : Fin n) :
    bd (insert i s) w j = bd s w j + bd s (fun x => w (insert i x)) j := by
  unfold bd
  rw [Finset.sum_powerset_insert hi]
  simp_rw [Finset.insert_comm j i]

theorem bounds (s : V n) (w : V n → ℤ) (h : ∀ x, 0 ≤ w x ∧ w x ≤ 1) :
    0 ≤ mass s w ∧ mass s w ≤ vol s := by
  refine ⟨Finset.sum_nonneg (fun x _ => (h x).1), ?_⟩
  simpa [vol, mass] using Finset.sum_le_sum (s := s.powerset) (fun x _ => (h x).2)

def spec (s : V n) (w : V n → ℤ) := ∀ i ∈ s, bd s w i = 0 ∨ 2 * bd s w i = vol s

theorem binary (s : V n) (w : V n → ℤ) (h : ∀ x, 0 ≤ w x ∧ w x ≤ 1) :
    2 * mass s w * (vol s - mass s w) ≤ vol s * tot s w ∧
    (2 * mass s w * (vol s - mass s w) = vol s * tot s w → spec s w) := by
  classical
  induction s using Finset.induction_on generalizing w with
  | empty =>
    have hh := h ∅
    have hh' : w ∅ = 0 ∨ w ∅ = 1 := by omega
    rcases hh' with h' | h' <;> simp [mass, vol, tot, spec, h']
  | insert i s hi ih =>
    let w' := fun x : V n => w (insert i x)
    let a := mass s w
    let b := mass s w'
    let v := vol s
    let c := bd (insert i s) w i
    let p := tot s w
    let q := tot s w'
    have vp : 0 < v := vol_pos s
    have ⟨ha,ha'⟩ : 0 ≤ a ∧ a ≤ v := bounds s w h
    have ⟨hb,hb'⟩ : 0 ≤ b ∧ b ≤ v := bounds s w' (fun x => h _)
    have mh : mass (insert i s) w = a+b := Finset.sum_powerset_insert hi _
    have vh : vol (insert i s) = 2*v := by simp [vol, v, Finset.card_insert_of_notMem hi, pow_succ]; ring
    have ch : c = ∑ x ∈ s.powerset, |w x - w' x| := by simp [c, bd, Finset.sum_powerset_insert hi, w']
    have th : tot (insert i s) w = c + (p+q) := by
      simp only [tot, Finset.sum_insert hi, bsplit hi, Finset.sum_add_distrib, p, q, c, w']
    have hab : |a-b| ≤ c := by
      rw [ch]
      simpa [Finset.sum_sub_distrib, a,b,mass] using
        Finset.abs_sum_le_sum_abs (fun x => w x - w' x) s.powerset
    have hd : |a-b| ≤ v := abs_sub_le_iff.mpr ⟨by omega, by omega⟩
    have hd0 := abs_nonneg (a-b)
    have hsq := sq_abs (a-b)
    have h1 : 2*a*(v-a) ≤ v*p := (ih w h).1
    have h2 : 2*b*(v-b) ≤ v*q := (ih w' (fun x => h _)).1
    rw [mh,vh,th]
    constructor
    · nlinarith [mul_nonneg hd0 (sub_nonneg.mpr hd), mul_nonneg vp.le (sub_nonneg.mpr hab)]
    · intro he
      have prod : |a-b| * (v-|a-b|) = 0 := by
        nlinarith [mul_nonneg hd0 (sub_nonneg.mpr hd), mul_nonneg vp.le (sub_nonneg.mpr hab)]
      have hc : c = |a-b| := by
        by_contra hn
        nlinarith [mul_pos vp (show 0 < c-|a-b| by omega)]
      rcases mul_eq_zero.mp prod with hz | hext
      · have heq : ∀ x ∈ s.powerset, w x = w' x := by
          have hh := (Finset.sum_eq_zero_iff_of_nonneg
            (s := s.powerset) (f := fun x => |w x-w' x|) (by intros; positivity)).mp (ch ▸ hc.trans hz)
          intro x hx
          exact sub_eq_zero.mp (abs_eq_zero.mp (hh x hx))
        have hbd (j) (hj : j ∈ s) : bd s w j = bd s w' j := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [heq x hx, heq (insert j x) (Finset.mem_powerset.mpr (Finset.insert_subset hj (Finset.mem_powerset.mp hx)))]
        have hab' := sub_eq_zero.mp (abs_eq_zero.mp hz)
        have hh : 2*a*(v-a) = v*p := by rw [← hab'] at h2 he; rw [hc,hz] at he; nlinarith
        have ihs := (ih w h).2 hh
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact Or.inl (hc.trans hz)
        · rw [bsplit hi, show (fun x => w (insert i x)) = w' from rfl, ← hbd j hj, vh]
          rcases ihs j hj with ha | ha <;> omega
      · have hab' : a+b = v := by
          have := abs_choice (a-b)
          omega
        have hpq : p+q = 0 := by
          rw [hab', hc, show |a-b| = v by omega] at he
          have : v*(p+q) = 0 := by nlinarith
          exact (mul_eq_zero.mp this).resolve_left (by omega)
        have pqsum : ∑ j ∈ s, bd (insert i s) w j = 0 := by
          simpa only [bsplit hi, Finset.sum_add_distrib, p, q, tot, w'] using hpq
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · right
          change 2*c = _
          rw [vh]; omega
        · exact Or.inl ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => bd_nn _ _ j)).mp pqsum j hj)

theorem weighted (w : V n → ℤ) (hn : ∀ x, 0 ≤ w x) :
    let s : V n := Finset.univ
    2 * mass s w * (vol s - mass s w) ≤ vol s * tot s w ∧
    (2 * mass s w * (vol s - mass s w) = vol s * tot s w → spec s w) := by
  classical
  dsimp only
  by_cases h : ∀ x, w x ≤ 1
  · exact binary _ w (fun x => ⟨hn x, h x⟩)
  push Not at h
  obtain ⟨z,hz⟩ := h
  let u := fun x => min 1 (w x)
  let r := fun x => w x - u x
  have hu x : 0 ≤ u x ∧ u x ≤ 1 := ⟨le_min (by decide) (hn x), min_le_left _ _⟩
  have hr x : 0 ≤ r x := sub_nonneg.mpr (min_le_right _ _)
  let s : V n := Finset.univ
  have hm : mass s w = mass s u + mass s r := by simp [mass, r, Finset.sum_sub_distrib]
  have hmu : 0 < mass s u := by
    apply Finset.sum_pos' (fun x _ => (hu x).1)
    exact ⟨z, by simp [s], by dsimp [u]; omega⟩
  have hmr : 0 < mass s r := by
    apply Finset.sum_pos' (fun x _ => hr x)
    exact ⟨z, by simp [s], by dsimp [r,u]; omega⟩
  have hrec := (weighted r hr).1
  have bin := (binary s u hu).1
  have htot : tot s w = tot s u + tot s r := by
    unfold tot
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold bd
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    dsimp [r,u]
    simp only [abs_eq_max_neg]
    omega
  change 2*mass s r*(vol s-mass s r) ≤ vol s*tot s r at hrec
  change _ ≤ vol s * tot s w ∧ (_ = vol s * tot s w → _)
  change 2*mass s w*(vol s-mass s w) ≤ _ ∧ (2*mass s w*(vol s-mass s w) = _ → _)
  rw [hm,htot]
  have strict : 2*(mass s u+mass s r)*(vol s-(mass s u+mass s r)) <
      vol s*(tot s u+tot s r) := by nlinarith [mul_pos hmu hmr]
  exact ⟨strict.le, fun he => (strict.ne he).elim⟩
termination_by (mass Finset.univ w).toNat
decreasing_by change (mass s r).toNat < (mass s w).toNat; omega

def sides (i : Fin n) := Finset.univ.filter fun x : V n => i ∉ x

theorem paired (i : Fin n) (f : V n → ℤ) :
    ∑ x, f x = ∑ x ∈ sides i, (f x + f (insert i x)) := by
  classical
  rw [Finset.sum_add_distrib]
  have h := Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : V n => i ∉ x) f
  simp only [not_not] at h
  rw [← h]
  apply congrArg (_ + ·)
  refine Finset.sum_bij' (fun x _ => x.erase i) (fun x _ => insert i x) ?_ ?_ ?_ ?_ ?_
  · simp [sides]
  · simp
  · intro a ha
    exact Finset.insert_erase (Finset.mem_filter.mp ha).2
  · intro a ha
    exact Finset.erase_insert (Finset.mem_filter.mp ha).2
  · intro a ha
    rw [Finset.insert_erase (Finset.mem_filter.mp ha).2]

def flips (w : V n → Nat) (i : Fin n) := ∑ x ∈ sides i, min (w x) (w (insert i x))

theorem rowBound (hn : 4 ≤ n) (H : Nat) (hH : H = 2^(n-2)) (w : V n → Nat)
    (hw : ∑ x, w x = 2*H) :
    (∑ i, flips w i) ≤ (n-1)*H ∧
    ((∑ i, flips w i) = (n-1)*H → ∀ i, flips w i = 0 ∨ flips w i = H) := by
  let z := fun x => (w x : ℤ)
  let s : V n := Finset.univ
  have hv : vol s = 4 * (H : ℤ) := by
    simp only [vol, Finset.card_powerset, s, Finset.card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    rw [hH, Nat.cast_pow, Nat.cast_ofNat, show (2:ℤ)^n = 2^(n-2+2) by congr 1; omega, pow_add]
    ring
  have hm : mass s z = 2 * (H : ℤ) := by
    simp only [mass,s,Finset.powerset_univ,z,← Nat.cast_sum]
    exact_mod_cast hw
  have hbd (i : Fin n) : bd s z i = 2*(H : ℤ) - 2*(flips w i : ℤ) := by
    rw [← hm]
    unfold bd mass
    simp only [s, Finset.powerset_univ]
    rw [paired i, paired i z]
    unfold flips
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    simp only [Finset.insert_idem, sub_self, z, abs_eq_max_neg]
    omega
  have htot : tot s z = (n : ℤ) * (2*H) - 2*(∑ i, flips w i : Nat) := by
    unfold tot
    simp only [s] at hbd ⊢
    simp_rw [hbd]
    simp [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hhpos : 0 < H := by rw [hH]; positivity
  have hh : (0 : ℤ) < H := by exact_mod_cast hhpos
  have hh' := weighted z (by intro x; dsimp [z]; positivity)
  change _ ≤ vol s * tot s z ∧ (_ = vol s * tot s z → spec s z) at hh'
  change 2*mass s z*(vol s-mass s z) ≤ _ ∧ (2*mass s z*(vol s-mass s z) = _ → _) at hh'
  rw [hm, hv, htot] at hh'
  have hn' : ((n-1 : Nat) : ℤ) = n-1 := by omega
  constructor
  · by_contra! hnlt
    have hlt : ((n : ℤ)-1)*H < (∑ i, flips w i : Nat) := by rw [← hn']; exact_mod_cast hnlt
    nlinarith [mul_pos hh (sub_pos.mpr hlt), hh'.1]
  · intro he i
    have hcast : ((∑ i, flips w i : Nat) : ℤ) = ((n : ℤ)-1)*H := by rw [← hn']; exact_mod_cast he
    have hspec := hh'.2 (by rw [hcast]; ring) i (Finset.mem_univ _)
    rw [hbd, hv] at hspec
    omega

def quota (d H : Nat) (i : Fin (d+1)) := if i = Fin.last d then d else H-1
def works (d H L : Nat) (w : Fin L → V (d+1) → Nat) :=
  (∀ a, (∑ x, w a x) = 2*H) ∧ ∀ i, L * quota d H i ≤ ∑ a, flips (w a) i

theorem necessity {d H L : Nat} (hd : 3 ≤ d) (hH : H = 2^(d+1-2)) (hlt : d < H)
    (w : Fin L → V (d+1) → Nat) (hw : works d H L w) :
    H ∣ L ∧ (0 < L → d+1 ≤ (Finset.univ.image w).card) := by
  classical
  have hq : ∑ i, quota d H i = d*H := by
    rw [Fin.sum_univ_castSucc]
    simp [quota, Fin.castSucc_ne_last]
    rw [← Nat.mul_succ, show (H-1).succ = H by omega]
  have hr a := rowBound (by omega : 4 ≤ d+1) H hH (w a) (hw.1 a)
  simp only [Nat.add_one_sub_one] at hr
  have hb : (∑ a, ∑ i, flips (w a) i) ≤ L*(d*H) := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun a _ => (hr a).1)
  have ha : (∑ i, L*quota d H i) ≤ ∑ i, ∑ a, flips (w a) i :=
    Finset.sum_le_sum fun i _ => hw.2 i
  rw [← Finset.mul_sum, hq, Finset.sum_comm] at ha
  have he := le_antisymm hb ha
  have hrEq (a) : (∑ i, flips (w a) i) = d*H := by
    apply (Finset.sum_eq_sum_iff_of_le (fun a _ => (hr a).1)).mp _ a (Finset.mem_univ _)
    simpa using he
  have hcEq (i) : L*quota d H i = ∑ a, flips (w a) i := by
    apply (Finset.sum_eq_sum_iff_of_le (fun i _ => hw.2 i)).mp _ i (Finset.mem_univ _)
    rw [← Finset.mul_sum, hq, Finset.sum_comm, he]
  have bins a i := (hr a).2 (hrEq a) i
  have hdvd (i) : H ∣ L*quota d H i := by
    rw [hcEq]
    apply Finset.dvd_sum
    intro a _
    rcases bins a i with e | e <;> simp [e]
  constructor
  · let i : Fin (d+1) := ⟨0, by omega⟩
    have hi : i ≠ Fin.last d := by intro he; have := congrArg Fin.val he; dsimp [i] at this; omega
    have h₁ := hdvd i
    simp only [quota, hi, ↓reduceIte] at h₁
    have h₂ : H ∣ L*H := dvd_mul_left _ _
    have hs : L*(H-1) + L = L*H := by
      rw [← Nat.mul_succ, show (H-1).succ = H by omega]
    exact (Nat.dvd_add_right h₁).mp (hs ▸ h₂)
  · intro hL
    have hzero i : ∃ a, flips (w a) i = 0 := by
      by_contra! h
      have hpos a : flips (w a) i = H := (bins a i).resolve_left (h a)
      have h := hcEq i
      simp only [hpos, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
      have : quota d H i < H := by unfold quota; split <;> omega
      exact (Nat.mul_lt_mul_of_pos_left this hL).ne h
    choose rep hrep using hzero
    have uniqueZero (a) : ({i : Fin (d+1) | flips (w a) i = 0} : Finset _).card = 1 := by
      have hsum : (∑ i, flips (w a) i) = ∑ i, (if flips (w a) i ≠ 0 then H else 0) := by
        apply Finset.sum_congr rfl
        intro i _
        rcases bins a i with h | h <;> simp [h, show H ≠ 0 by omega]
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero] at hsum
      simp only [smul_eq_mul, hrEq] at hsum
      have hc := Nat.eq_of_mul_eq_mul_right (by omega : 0 < H) hsum
      have hcard := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (d+1))))
        (fun i => flips (w a) i = 0)
      simp only [Finset.card_univ, Fintype.card_fin] at hcard
      rw [← hc] at hcard
      omega
    have inj : Function.Injective (fun i => w (rep i)) := by
      intro i j hij
      have hh := Finset.card_le_one.mp (le_of_eq (uniqueZero (rep i)))
      apply hh
      · simp [hrep]
      · simp [hij, hrep]
    have := Finset.card_le_card_of_injOn (s := Finset.univ) (t := Finset.univ.image w)
      (fun i => w (rep i)) (fun i _ => Finset.mem_image_of_mem _ (Finset.mem_univ _)) inj.injOn
    simpa using this

def face {d : Nat} (i : Fin (d+1)) (x : V (d+1)) := if i ∈ x then 0 else 1

theorem faceMass {d : Nat} (i : Fin (d+1)) : ∑ x, face i x = 2^d := by
  have h (x : V (d+1)) : face i x = if x ∈ (Finset.univ.erase i).powerset then 1 else 0 := by
    simp [face, Finset.subset_erase, ite_not]
  simp_rw [h]
  rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  simp

theorem faceFlips {d : Nat} (i j : Fin (d+1)) :
    flips (face i) j = if j = i then 0 else 2^(d-1) := by
  classical
  unfold flips sides
  rw [Finset.sum_filter]
  by_cases he : j = i
  · subst j
    simp [face]
  simp only [he, ↓reduceIte]
  let S := (Finset.univ.erase i).erase j
  have h (x : V (d+1)) : (if j ∉ x then min (face i x) (face i (insert j x)) else 0) =
      if x ∈ S.powerset then 1 else 0 := by
    by_cases hi : i ∈ x <;> by_cases hj : j ∈ x <;>
      simp [face, Finset.subset_erase, S, hi, hj, Ne.symm he]
  simp_rw [h]
  rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  simp [S, Finset.card_erase_of_mem, he]

def missing {d H : Nat} (j : Fin H) : Fin (d+1) := ⟨min j.val d, by omega⟩

theorem period {d H : Nat} (hd : d < H) (hH : H = 2^(d-1)) (i : Fin (d+1)) :
    (∑ j : Fin H, flips (face (missing j : Fin (d+1))) i) = H * quota d H i := by
  simp_rw [faceFlips, ← hH]
  by_cases hl : i = Fin.last d
  · subst i
    simp only [quota, ↓reduceIte]
    have hh (j : Fin H) : (if Fin.last d = (missing j : Fin (d+1)) then 0 else H) =
        if j.val < d then H else 0 := by
      simp only [Fin.ext_iff, Fin.val_last, missing]
      split_ifs <;> omega
    simp_rw [hh]
    rw [Fin.sum_univ_eq_sum_range (fun v => if v < d then H else 0)]
    rw [← Finset.sum_filter]
    have hr : (Finset.range H).filter (fun j => j < d) = Finset.range d := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]; omega
    simp [hr, Nat.mul_comm]
  · have hi : i.val < d := by have := i.isLt; have : i.val ≠ d := fun h => hl (Fin.ext h); omega
    let j₀ : Fin H := ⟨i.val, by omega⟩
    have hh (j : Fin H) : (if i = missing j then 0 else H) = if j ≠ j₀ then H else 0 := by
      have eqv : i = missing j ↔ j = j₀ := by
        rw [Fin.ext_iff, Fin.ext_iff]
        change i.val = min j.val d ↔ j.val = i.val
        omega
      simp [eqv, ite_not]
    simp_rw [hh]
    rw [← Finset.sum_filter]
    simp [quota, hl, Finset.filter_ne', Nat.mul_comm]

theorem sufficiency {d H L : Nat} (hd : d < H) (hH : H = 2^(d-1)) (hdpos : 0 < d) (h : H ∣ L) :
    ∃ w, works d H L w := by
  obtain ⟨b,rfl⟩ := h
  let e := (finProdFinEquiv : Fin H × Fin b ≃ Fin (H*b))
  refine ⟨fun a => face (missing (e.symm a).1), ?_, ?_⟩
  · intro a
    rw [faceMass, hH, show d = (d-1)+1 by omega] 
    simp [pow_succ, Nat.mul_comm]
  · intro i
    rw [← e.sum_comp]
    simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum, period hd hH]
    simp [Nat.mul_left_comm, Nat.mul_assoc]

theorem expBound (d : Nat) (hd : 3 ≤ d) : d < 2^(d-1) := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ d hd ih =>
    rw [show d+1-1 = (d-1)+1 by omega, pow_succ]
    omega

theorem recorded_statement :
∀ (n L : Nat), 4 ≤ n →
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let W := Finset (Fin n)
  let H : Nat := 2^(n-2)
  let q := fun i : Fin n => if i.val+1 = n then n-1 else H-1
  let flips := fun (b : W → Nat) (i : Fin n) =>
    ((Finset.univ : Finset W).filter (fun x => i ∉ x)).sum (fun x => min (b x) (b (insert i x)))
  let works := fun w : Fin L → W → Nat =>
    (∀ a, (∑ x : W, w a x) = 2*H) ∧ ∀ i, L * q i ≤ ∑ a : Fin L, flips (w a) i
  ((∃ w, works w) ↔ H ∣ L) ∧
    (0 < L → ∀ w, works w → n ≤ ((Finset.univ : Finset (Fin L)).image w).card) := by
  intro n L hn
  cases n with
  | zero => omega
  | succ d =>
    dsimp only
    let H := 2^(d+1-2)
    have hd : 3 ≤ d := by omega
    have he : H = 2^(d-1) := by rfl
    have hlt : d < H := he ▸ expBound d hd
    have result : ((∃ w, works d H L w) ↔ H ∣ L) ∧
        (0 < L → ∀ w, works d H L w → d+1 ≤ (Finset.univ.image w).card) :=
      ⟨⟨fun ⟨w,hw⟩ => (necessity hd rfl hlt w hw).1,
        sufficiency hlt he (by omega)⟩, fun hL w hw => (necessity hd rfl hlt w hw).2 hL⟩
    simp only [works, quota, Fin.ext_iff, Fin.val_last, Nat.add_one_sub_one,
      Nat.add_left_inj, flips, sides, H] at result ⊢
    convert! result using 20

end PEqualNP.Outside.L_lib_1639_aux

theorem PEqualNP.Outside.L_lib_1639 :
∀ (n L : Nat), 4 ≤ n →
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let W := Finset (Fin n)
  let H : Nat := 2^(n-2)
  let q := fun i : Fin n => if i.val+1 = n then n-1 else H-1
  let flips := fun (b : W → Nat) (i : Fin n) =>
    ((Finset.univ : Finset W).filter (fun x => i ∉ x)).sum (fun x => min (b x) (b (insert i x)))
  let works := fun w : Fin L → W → Nat =>
    (∀ a, (∑ x : W, w a x) = 2*H) ∧ ∀ i, L * q i ≤ ∑ a : Fin L, flips (w a) i
  ((∃ w, works w) ↔ H ∣ L) ∧
    (0 < L → ∀ w, works w → n ≤ ((Finset.univ : Finset (Fin L)).image w).card) :=
  PEqualNP.Outside.L_lib_1639_aux.recorded_statement
