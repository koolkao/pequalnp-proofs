import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_295

theorem orthogonalBound {I D : Type} [Fintype I] [Fintype D] (c : D)
    (x : I → D → ℝ) (b : ℝ) (hc : ∀ i, x i c = 1)
    (ho : ∀ i j, i ≠ j → ∑ z, x i z * x j z = 0)
    (hb : ∀ i, ∑ z, x i z * x i z ≤ b) (hn : Nonempty I) :
    (Fintype.card I : ℝ) ≤ b := by
  classical
  let s := fun z => ∑ i, x i z
  have diag : ∀ i, ∑ j, ∑ z, x i z * x j z = ∑ z, x i z * x i z :=
    fun i => Fintype.sum_eq_single i fun j hj => ho i j (Ne.symm hj)
  have mass : ∑ z, s z * s z = ∑ i, ∑ z, x i z * x i z := by
    calc
      _ = ∑ z, ∑ i, ∑ j, x i z * x j z := by
        apply Finset.sum_congr rfl
        intro z _
        rw [show s z = ∑ i, x i z from rfl, Finset.sum_mul]
        simp only [Finset.mul_sum]
      _ = ∑ i, ∑ z, ∑ j, x i z * x j z := Finset.sum_comm
      _ = _ := by congr 1; funext i; rw [Finset.sum_comm, diag]
  have single := Finset.single_le_sum (s := Finset.univ) (f := fun z => s z * s z)
    (fun z _ => mul_self_nonneg (s z)) (Finset.mem_univ c)
  have total := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i)
  rw [mass] at single
  simp [s, hc] at single
  simp at total
  have pos : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  nlinarith

def pentAdj (i j : Fin 5) : Prop := j = i + 1 ∨ i = j + 1

theorem pentDouble : ∀ i j : Fin 5, i ≠ j → pentAdj i j ∨ pentAdj (2*i) (2*j) := by
  unfold pentAdj
  decide

theorem pentSmall : ∀ S : Finset (Fin 5),
    (∀ i ∈ S, ∀ j ∈ S, i ≠ j → pentAdj i j) → S.card ≤ 2 := by
  unfold pentAdj
  decide

theorem tensorDot {D : Type} [Fintype D] (a b c d : D → ℝ) :
    ∑ z : D × D, (a z.1 * b z.2) * (c z.1 * d z.2) =
      (∑ i, a i * c i) * ∑ j, b j * d j := by
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

def joinedPent {r : ℕ} (i j : Fin r × Fin 5) : Prop :=
  i.1 ≠ j.1 ∨ pentAdj i.2 j.2

theorem pentTheta {r d : ℕ} (hr : 0 < r) (c : Fin d)
    (x : Fin r × Fin 5 → Fin d → ℝ) (b : ℝ)
    (hc : ∀ i, x i c = 1)
    (ho : ∀ i j, joinedPent i j → ∑ z, x i z * x j z = 0)
    (hb : ∀ i, ∑ z, x i z * x i z ≤ b) :
    5 * (r : ℝ)^2 ≤ b^2 := by
  classical
  let : NeZero r := ⟨hr.ne'⟩
  let a (i : Fin r × Fin r × Fin 5) : Fin r × Fin 5 := (i.1, i.2.2)
  let f (i : Fin r × Fin r × Fin 5) : Fin r × Fin 5 := (i.2.1, 2 * i.2.2)
  let y (i : Fin r × Fin r × Fin 5) (z : Fin d × Fin d) := x (a i) z.1 * x (f i) z.2
  have alt (i j : Fin r × Fin r × Fin 5) (hne : i ≠ j) :
      joinedPent (a i) (a j) ∨ joinedPent (f i) (f j) := by
    rcases i with ⟨i,l,p⟩
    rcases j with ⟨j,m,q⟩
    by_cases hij : i = j
    · by_cases hl : l = m
      · subst j; subst m
        have hp : p ≠ q := by rintro rfl; exact hne rfl
        exact (pentDouble p q hp).imp Or.inr Or.inr
      · exact Or.inr (Or.inl hl)
    · exact Or.inl (Or.inl hij)
  have eqn (i j : Fin r × Fin r × Fin 5) :
      ∑ z, y i z * y j z =
      (∑ z, x (a i) z * x (a j) z) * ∑ z, x (f i) z * x (f j) z :=
    tensorDot .. 
  have val := orthogonalBound (c,c) y (b^2) (fun i => by simp [y,hc])
    (fun i j hij => by
      rw [eqn]
      rcases alt i j hij with h | h
      · rw [ho _ _ h, zero_mul]
      · rw [ho _ _ h, mul_zero])
    (fun i => by
      rw [eqn, pow_two]
      exact mul_le_mul (hb _) (hb _) (Finset.sum_nonneg fun z _ => mul_self_nonneg _) (le_trans (Finset.sum_nonneg fun z _ => mul_self_nonneg _) (hb (a i))))
    inferInstance
  simp at val
  nlinarith

theorem pentClique {r : ℕ} (S : Finset (Fin r × Fin 5))
    (h : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → joinedPent i j) : S.card ≤ 2*r := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (t := Finset.univ) (f := Prod.fst)
    (fun _ _ => Finset.mem_univ _)]
  have bound (i : Fin r) : (S.filter (fun p => p.1 = i)).card ≤ 2 := by
    let T := S.filter fun p => p.1 = i
    have inj : Set.InjOn Prod.snd (T : Set (Fin r × Fin 5)) := by
      intro p hp q hq he
      exact Prod.ext ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm) he
    change T.card ≤ 2
    rw [← Finset.card_image_of_injOn inj]
    apply pentSmall
    intro j hj l hl hjl
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hl
    exact (h _ (Finset.mem_filter.mp hp).1 _ (Finset.mem_filter.mp hq).1
      (fun e => hjl (congrArg Prod.snd e))).resolve_left
      (not_not_intro ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm))
  simpa [mul_comm] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => bound i)

def sgnBit (a b : Bool) : ℤ := if a && b then -1 else 1

def walsh {n : ℕ} (x y : Fin n → Bool) : ℤ := ∏ i, sgnBit (x i) (y i)

theorem walshAbs {n : ℕ} (x y : Fin n → Bool) : |walsh x y| = 1 := by
  simp [walsh, Finset.abs_prod, sgnBit, apply_ite abs]

theorem walshOrth {n : ℕ} (y z : Fin n → Bool) :
    ∑ x, walsh x y * walsh x z = if y = z then (2:ℤ)^n else 0 := by
  simp only [walsh, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i b => sgnBit b (y i) * sgnBit b (z i))]
  by_cases h : y = z
  · subst z
    have d (b : Bool) : ∑ a, sgnBit a b * sgnBit a b = 2 := by
      cases b <;> decide
    simp only [d, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ite_true]
  · simp only [h, ite_false]
    obtain ⟨i,hi⟩ : ∃ i, y i ≠ z i := Function.ne_iff.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    cases hy : y i <;> cases hz : z i <;> simp_all [sgnBit]

theorem walshEnergy {n : ℕ} (B : Finset (Fin n → Bool)) :
    ∑ x, (∑ y ∈ B, walsh x y)^2 = B.card * (2:ℤ)^n := by
  classical
  calc
    _ = ∑ x, ∑ y ∈ B, ∑ z ∈ B, walsh x y * walsh x z := by
      apply Finset.sum_congr rfl
      intro x _
      rw [pow_two, Finset.sum_mul]
      simp only [Finset.mul_sum]
    _ = ∑ y ∈ B, ∑ z ∈ B, ∑ x, walsh x y * walsh x z := by
      rw [Finset.sum_comm]
      congr 1; funext y; rw [Finset.sum_comm]
    _ = _ := by simp [walshOrth]

theorem walshRectangle {t : ℕ} (A B : Finset (Fin (4*t) → Bool)) :
    |∑ x ∈ A, ∑ y ∈ B, walsh x y| ≤ ((2:ℤ)^t)^6 := by
  let q := (2:ℤ)^t
  have cardAll : (Fintype.card (Fin (4*t) → Bool) : ℤ) = q^4 := by
    simp [q, mul_comm 4 t, pow_mul]
  have ca : (A.card : ℤ) ≤ q^4 := cardAll ▸ (by exact_mod_cast A.card_le_univ)
  have cb : (B.card : ℤ) ≤ q^4 := cardAll ▸ (by exact_mod_cast B.card_le_univ)
  have hb : (2:ℤ)^(4*t) = q^4 := by rw [mul_comm 4 t, pow_mul]
  let f x := ∑ y ∈ B, walsh x y
  have sub : ∑ x ∈ A, (f x)^2 ≤ ∑ x, (f x)^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  have est := Finset.sum_mul_sq_le_sq_mul_sq A (fun _ => (1:ℤ)) f
  simp at est
  have ener : ∑ x, (f x)^2 = B.card * q^4 := (walshEnergy B).trans (by rw [hb])
  rw [ener] at sub
  have total : (∑ x ∈ A, f x)^2 ≤ (q^6)^2 := calc
    _ ≤ A.card * ∑ x ∈ A, (f x)^2 := est
    _ ≤ q^4 * (q^4 * q^4) := by gcongr; exact sub.trans (by gcongr)
    _ = _ := by ring
  have pos : 0 ≤ q^6 := by positivity
  change |∑ x ∈ A, f x| ≤ q^6
  exact (sq_le_sq₀ (abs_nonneg _) pos).mp ((sq_abs _).le.trans total)

theorem nearSum {Y : Type} [Fintype Y] (f : Y → ℤ) (h : ∀ y, |f y| ≤ 1)
    (S T : Finset Y) (nest : S ⊆ T ∨ T ⊆ S) (b : ℕ) (hb : 0 < b)
    (he : S.card / b = T.card / b) :
    |∑ y ∈ S, f y - ∑ y ∈ T, f y| ≤ b := by
  classical
  have one (A B : Finset Y) (hs : A ⊆ B) (hd : A.card / b = B.card / b) :
      |∑ y ∈ B, f y - ∑ y ∈ A, f y| ≤ b := by
    have eq := Finset.sum_sdiff (f := f) hs
    rw [show ∑ y ∈ B, f y - ∑ y ∈ A, f y = ∑ y ∈ B \ A, f y by omega]
    calc
      _ ≤ ∑ y ∈ B \ A, |f y| := Finset.abs_sum_le_sum_abs .. 
      _ ≤ ∑ _ ∈ B \ A, (1:ℤ) := Finset.sum_le_sum fun y _ => h y
      _ ≤ b := by
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_sdiff_of_subset hs]
        have ha := Nat.mod_add_div A.card b
        have hc := Nat.mod_add_div B.card b
        have hm := Nat.mod_lt B.card hb
        rw [hd] at ha
        exact_mod_cast (show B.card - A.card ≤ b by omega)
  rcases nest with ht | ht
  · rw [abs_sub_comm]
    exact one S T ht he
  · exact one T S ht he.symm

theorem stairSum {t : ℕ} (K : (Fin (4*t) → Bool) → Finset (Fin (4*t) → Bool))
    (nested : ∀ x z, K x ⊆ K z ∨ K z ⊆ K x) :
    |∑ x, ∑ y ∈ K x, walsh x y| ≤ 3 * ((2:ℤ)^t)^7 := by
  classical
  let q := 2^t
  have hq : 0 < q := pow_pos (by decide) _
  have hc : Fintype.card (Fin (4*t) → Bool) = q^4 := by simp [q, mul_comm 4 t, pow_mul]
  have hdiv : q^4 / q^3 = q := by rw [show q^4 = q * q^3 by ring, Nat.mul_div_cancel _ (by positivity)]
  let idx (x : Fin (4*t) → Bool) : Fin (q+1) :=
    ⟨(K x).card / q^3, by
      have h : (K x).card / q^3 ≤ q^4 / q^3 := Nat.div_le_div_right ((K x).card_le_univ.trans hc.le)
      omega⟩
  let pick (i : Fin (q+1)) := if h : ∃ x, idx x = i then h.choose else fun _ => false
  have same (x) : idx (pick (idx x)) = idx x := by
    dsimp only [pick]
    have hex : ∃ z, idx z = idx x := ⟨x,rfl⟩
    rw [dite_eq_left hex]
    exact hex.choose_spec
  let g (x : Fin (4*t) → Bool) := ∑ y ∈ K (pick (idx x)), walsh x y
  let f (x : Fin (4*t) → Bool) := ∑ y ∈ K x, walsh x y
  have e (x) : |f x - g x| ≤ (q^3 : ℕ) :=
    nearSum _ (fun y => (walshAbs x y).le) _ _ (nested ..) _ (by positivity)
      (congrArg Fin.val (same x).symm)
  have err : |∑ x, (f x - g x)| ≤ (q:ℤ)^7 := calc
    _ ≤ ∑ x, |f x - g x| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _ : Fin (4*t) → Bool, ((q^3 : ℕ) : ℤ) := Finset.sum_le_sum fun x _ => e x
    _ = _ := by simp [hc]; ring
  let A (i : Fin (q+1)) := Finset.univ.filter fun x => idx x = i
  have regrp : ∑ x, g x = ∑ i, ∑ x ∈ A i, ∑ y ∈ K (pick i), walsh x y := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := idx) (fun _ _ => Finset.mem_univ _) g]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro x hx
    simp only [g, (Finset.mem_filter.mp hx).2]
  have piece : |∑ x, g x| ≤ ((q:ℤ)+1) * (q:ℤ)^6 := by
    rw [regrp]
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    have z := Finset.sum_le_sum (s := Finset.univ) (fun i _ => walshRectangle (A i) (K (pick i)))
    simpa [q] using z
  have z := abs_add_le (∑ x, (f x - g x)) (∑ x, g x)
  rw [Finset.sum_sub_distrib, sub_add_cancel] at z
  have q1 : (1:ℤ) ≤ q := by exact_mod_cast hq
  have qp : (q:ℤ)^6 ≤ (q:ℤ)^7 := by
    rw [pow_succ _ 6]; exact le_mul_of_one_le_right (by positivity) q1
  change |∑ x, f x| ≤ 3 * ((2:ℤ)^t)^7
  have castq : (q:ℤ) = (2:ℤ)^t := by simp [q]
  rw [← castq]
  rw [← Finset.sum_sub_distrib] at z
  linarith only [z, err, piece, qp, show ((q:ℤ)+1)*(q:ℤ)^6 = (q:ℤ)^7+(q:ℤ)^6 by ring]

theorem thresholdBound {t m : ℕ} (ht : 2 ≤ t)
    (c : Fin m → ℤ) (cut : ℤ)
    (a b : Bool → Fin m → (Fin (4*t) → Bool) → ℤ)
    (correct : ∀ flip x y,
      (cut ≤ ∑ j, c j * (if a flip j x ≤ b flip j y then 1 else 0)) ↔
      walsh x y = (if flip then -1 else 1)) :
    (2:ℤ)^t ≤ (2*(∑ j, |c j|)*((t:ℤ)+2))^2 := by
  classical
  let q := (2:ℤ)^t
  let C := ∑ j, |c j|
  let bit (f : Bool) (j) (x y : Fin (4*t) → Bool) : ℤ := if a f j x ≤ b f j y then 1 else 0
  let score (f : Bool) (x y : Fin (4*t) → Bool) := ∑ j, c j * bit f j x y
  have hmargin (x y) : 1 ≤ walsh x y * (score false x y - score true x y) := by
    have hh := walshAbs x y
    have hpos := correct false x y
    have hneg := correct true x y
    change (cut ≤ score false x y ↔ walsh x y = 1) at hpos
    change (cut ≤ score true x y ↔ walsh x y = -1) at hneg
    rcases le_total 0 (walsh x y) with h | h
    · rw [abs_of_nonneg h] at hh
      simp_all
      omega
    · rw [abs_of_nonpos h] at hh
      have he : walsh x y = -1 := by omega
      rw [he]; simp_all; omega
  let corr (f : Bool) (j : Fin m) := ∑ x, ∑ y, walsh x y * bit f j x y
  have gate (f j) : |corr f j| ≤ 3*q^7 := by
    let K x := Finset.univ.filter (fun y => a f j x ≤ b f j y)
    have nest (x z) : K x ⊆ K z ∨ K z ⊆ K x := by
      rcases le_total (a f j x) (a f j z) with h | h
      · exact Or.inr (fun _ hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.trans (Finset.mem_filter.mp hy).2⟩)
      · exact Or.inl (fun _ hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.trans (Finset.mem_filter.mp hy).2⟩)
    simpa [corr, K, Finset.sum_filter, bit, mul_ite] using stairSum K nest
  have total (f) : ∑ x, ∑ y, walsh x y * score f x y = ∑ j, c j * corr f j := by
    calc
      _ = ∑ x, ∑ y, ∑ j, c j * (walsh x y * bit f j x y) := by
        simp only [score, Finset.mul_sum, mul_left_comm]
      _ = ∑ x, ∑ j, ∑ y, c j * (walsh x y * bit f j x y) := by
        apply Finset.sum_congr rfl
        intro _ _
        exact Finset.sum_comm
      _ = _ := by simp only [corr, Finset.mul_sum]; exact Finset.sum_comm
  have bounded (f) : |∑ j, c j * corr f j| ≤ C * (3*q^7) := calc
    _ ≤ ∑ j, |c j * corr f j| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ j, |c j| * (3*q^7) := Finset.sum_le_sum fun j _ => by rw [abs_mul]; gcongr; exact gate f j
    _ = _ := (Finset.sum_mul ..).symm
  have mar := Finset.sum_le_sum (s := Finset.univ) (fun x _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun y _ => hmargin x y))
  simp only [mul_sub, Finset.sum_sub_distrib, total] at mar
  have card : (Fintype.card (Fin (4*t) → Bool) : ℤ) = q^4 := by simp [q, mul_comm 4 t, pow_mul]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, card] at mar
  have h1 := (abs_le.mp (bounded true)).1
  have h2 := (abs_le.mp (bounded false)).2
  have r : q*q^7 ≤ (6*C)*q^7 := by nlinarith only [mar,h1,h2]
  have pos : 0 < q^7 := by dsimp [q]; positivity
  have rr := (mul_le_mul_iff_left₀ pos).mp r
  have cpos : 1 ≤ C := by
    have h : 0 < q := pow_pos (by decide) _
    omega
  have ht' : (2:ℤ) ≤ t := by exact_mod_cast ht
  have big : 6*C ≤ 2*C*((t:ℤ)+2) := by nlinarith
  have sq : 2*C*((t:ℤ)+2) ≤ (2*C*((t:ℤ)+2))^2 := by
    have h : 1 ≤ 2*C*((t:ℤ)+2) := by nlinarith
    nlinarith
  exact rr.trans (big.trans sq)

def sign (b : Bool) : ℤ := if b then -1 else 1

theorem sign_xor (a b : Bool) : sign (a ^^ b) = sign a * sign b := by cases a <;> cases b <;> decide

def scan {n : ℕ} (x y : Fin n → Bool) : ℕ → Bool
  | 0 => false
  | i+1 => scan x y i ^^ (if h : i < n then x ⟨i,h⟩ && y ⟨i,h⟩ else false)

theorem scanSign {n : ℕ} (x y : Fin n → Bool) : sign (scan x y n) = walsh x y := by
  let a i := if h : i < n then sgnBit (x ⟨i,h⟩) (y ⟨i,h⟩) else 1
  have hh (m) : sign (scan x y m) = ∏ i ∈ Finset.range m, a i := by
    induction m with
    | zero => simp [scan,sign]
    | succ m ih =>
      rw [scan, sign_xor, Finset.prod_range_succ, ih]
      congr 1
      by_cases h : m < n <;> simp [a,h,sign,sgnBit]
  rw [hh, ← Fin.prod_univ_eq_prod_range]
  unfold walsh
  exact Finset.prod_congr rfl fun i _ => by simp [a]

abbrev Slot (n p : ℕ) := Fin n ⊕ Fin (p+2)
abbrev Core (n p : ℕ) := (Fin n × Bool × Bool × Bool) ⊕ Fin (p+2)

def slot {n p} : Core n p → Slot n p
  | .inl v => .inl v.1
  | .inr j => .inr j

def checkPart {n p : ℕ} (flip : Bool) (x y : Fin n → Bool)
    (v : Fin n × Bool × Bool × Bool) (j : Fin (p+2)) : Prop :=
  if j.val = 0 then
    v.2.1 = x v.1 ∧ (v.1.val = 0 → v.2.2.1 = false) ∧ (v.1.val + 1 = n → v.2.2.2 = flip)
  else if j.val = 1 then v.2.2.2 = (v.2.2.1 ^^ (v.2.1 && y v.1))
  else True

def coreAdj {n p : ℕ} (flip : Bool) (x y : Fin n → Bool) : Core n p → Core n p → Prop
  | .inl v, .inl w => v.1 ≠ w.1 ∧
    (v.1.val+1 = w.1.val → v.2.2.2 = w.2.2.1) ∧
    (w.1.val+1 = v.1.val → w.2.2.2 = v.2.2.1)
  | .inl v, .inr j => checkPart flip x y v j
  | .inr j, .inl v => checkPart flip x y v j
  | .inr i, .inr j => i ≠ j

theorem coreDiff {n p} {f x y} {v w : Core n p} (h : coreAdj f x y v w) : slot v ≠ slot w := by
  cases v <;> cases w <;> simp_all [slot, coreAdj]

theorem coreSelect {n p} (hn : 0 < n) (f : Bool) (x y : Fin n → Bool) :
    (∃ S : Finset (Core n p), S.card = n+(p+2) ∧
      ∀ v ∈ S, ∀ w ∈ S, v ≠ w → coreAdj f x y v w) ↔ walsh x y = sign f := by
  classical
  have sz : Fintype.card (Slot n p) = n+(p+2) := by simp [Slot]
  constructor
  · rintro ⟨S,hs,ha⟩
    let g (i : ↥S) := slot i.val
    have inj : Function.Injective g := by
      intro a b he
      by_contra hn
      exact coreDiff (ha a a.2 b b.2 (fun e => hn (Subtype.ext e))) he
    have sur := ((Fintype.bijective_iff_injective_and_card g).mpr
      ⟨inj, by simpa [sz] using hs⟩).2
    have hw (i : Fin n) : ∃ a b c : Bool, (.inl (i,a,b,c) : Core n p) ∈ S := by
      obtain ⟨⟨v,hv⟩,he⟩ := sur (.inl i)
      cases v with
      | inr j => cases he
      | inl v =>
        rcases v with ⟨j,a,b,c⟩
        have hij : j = i := Sum.inl.inj he
        subst j
        exact ⟨_,_,_,hv⟩
    choose a b c hmem using hw
    have mark (j : Fin (p+2)) : (.inr j : Core n p) ∈ S := by
      obtain ⟨⟨v,hv⟩,he⟩ := sur (.inr j)
      cases v with
      | inl v => cases he
      | inr v => simpa [Sum.inr.inj he] using hv
    have left (i) := ha _ (hmem i) _ (mark ⟨0,by omega⟩) (by simp)
    have right (i) := ha _ (hmem i) _ (mark ⟨1,by omega⟩) (by simp)
    simp only [coreAdj,checkPart,ite_true,one_ne_zero,ite_false] at left right
    have chain (i j : Fin n) (e : i.val+1 = j.val) : c i = b j := by
      have hne : i ≠ j := by rintro rfl; omega
      exact (ha _ (hmem i) _ (hmem j) (by simp [hne])).2.1 e
    have before (m : ℕ) (hm : m < n) : b ⟨m,hm⟩ = scan x y m := by
      induction m with
      | zero => exact (left _).2.1 rfl
      | succ m ih =>
        let i : Fin n := ⟨m,by omega⟩
        rw [← chain i ⟨m+1,hm⟩ rfl, right, (left i).1, scan]
        simp [i,ih (by omega), show m < n by omega]
    let last : Fin n := ⟨n-1,by omega⟩
    have e : last.val+1 = n := by dsimp [last]; omega
    have hx := (left last).2.2 e
    rw [← scanSign, ← congrArg (scan x y) e, scan]
    simp only [last.isLt, dite_true]
    rw [← before last.val last.isLt, ← (left last).1, ← right last, hx]
  · intro he
    have hs : scan x y n = f := by
      rw [← scanSign] at he
      cases h : scan x y n <;> cases f <;> simp_all [sign]
    let v : Slot n p → Core n p
      | .inl i => .inl (i,x i,scan x y i.val,scan x y (i.val+1))
      | .inr j => .inr j
    have sec (i) : slot (v i) = i := by cases i <;> rfl
    refine ⟨Finset.univ.image v, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (Function.LeftInverse.injective sec), Finset.card_univ, sz]
    · intro z hz w hw hne
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hw
      have part (i : Fin n) (j : Fin (p+2)) :
          checkPart f x y (i,x i,scan x y i.val,scan x y (i.val+1)) j := by
        unfold checkPart
        split
        · exact ⟨rfl,fun h => by rw [h]; rfl, fun h => (congrArg (scan x y) h).trans hs⟩
        · split
          · simp [scan,i.isLt]
          · trivial
      cases i with
      | inl i =>
        cases j with
        | inl j => exact ⟨fun (e : i = j) => hne (by rw [e]),fun (e : i.val+1 = j.val) => congrArg (scan x y) e, fun (e : j.val+1 = i.val) => congrArg (scan x y) e⟩
        | inr j => exact part i j
      | inr i =>
        cases j with
        | inl j => exact part j i
        | inr j => exact fun e => hne (by rw [e])

def hasSet {V : Type} (k : ℕ) (R : V → V → Prop) :=
  ∃ S : Finset V, S.card = k ∧ ∀ v ∈ S, ∀ w ∈ S, v ≠ w → R v w

def sumRel {V W : Type} (R : V → V → Prop) (T : W → W → Prop) : V ⊕ W → V ⊕ W → Prop
  | .inl i,.inl j => R i j
  | .inr i,.inr j => T i j
  | _,_ => False

theorem sumHas {V W : Type} (k : ℕ) (R : V → V → Prop) (T : W → W → Prop) :
    hasSet k (sumRel R T) ↔ hasSet k R ∨ hasSet k T := by
  classical
  constructor
  · rintro ⟨S,hs,h⟩
    have sz := S.card_toLeft_add_card_toRight
    by_cases hl : S.toLeft.Nonempty
    · obtain ⟨a,ha⟩ := hl
      have hr : S.toRight = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj =>
        h _ (Finset.mem_toLeft.mp ha) _ (Finset.mem_toRight.mp hj) (by simp)
      simp [hr,hs] at sz
      exact Or.inl ⟨_,sz,fun _ hi _ hj he =>
        h _ (Finset.mem_toLeft.mp hi) _ (Finset.mem_toLeft.mp hj) (by simpa using he)⟩
    · have hz := Finset.not_nonempty_iff_eq_empty.mp hl
      simp [hz,hs] at sz
      exact Or.inr ⟨_,sz,fun _ hi _ hj he =>
        h _ (Finset.mem_toRight.mp hi) _ (Finset.mem_toRight.mp hj) (by simpa using he)⟩
  · rintro (⟨S,hs,h⟩ | ⟨S,hs,h⟩)
    · refine ⟨S.map .inl,by simpa using hs,?_⟩
      intro a ha b hb he
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hb
      exact h _ hi _ hj (fun e => he (by rw [e]))
    · refine ⟨S.map .inr,by simpa using hs,?_⟩
      intro a ha b hb he
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hb
      exact h _ hi _ hj (fun e => he (by rw [e]))

def allEdges (V : Type) [Fintype V] := (Finset.univ : Finset V).powersetCard 2

noncomputable def edges {V : Type} [Fintype V] [DecidableEq V] (R : V → V → Prop) :
    Finset (Finset V) := by
  classical
  exact (allEdges V).filter fun e => ∀ i ∈ e, ∀ j ∈ e, i ≠ j → R i j

theorem edgePair {V : Type} [Fintype V] [DecidableEq V] (R : V → V → Prop)
    (i j : V) (hn : i ≠ j) : {i,j} ∈ edges R ↔ R i j ∧ R j i := by
  classical
  simp [edges, allEdges, Finset.mem_powersetCard, Finset.card_pair hn, hn, hn.symm]

theorem graphHas {V : Type} [Fintype V] [DecidableEq V] (g : Finset (Finset V)) (k : ℕ) :
    (∃ S ∈ (Finset.univ : Finset V).powersetCard k, S.powersetCard 2 ⊆ g) ↔
    hasSet k (fun a b => {a,b} ∈ g) := by
  constructor
  · rintro ⟨S,hS,h⟩
    exact ⟨S,(Finset.mem_powersetCard.mp hS).2,fun i hi j hj hn =>
      h (Finset.mem_powersetCard.mpr ⟨by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption, Finset.card_pair hn⟩)⟩
  · rintro ⟨S,hs,h⟩
    refine ⟨S,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hs⟩,?_⟩
    intro e he
    obtain ⟨sub,sz⟩ := Finset.mem_powersetCard.mp he
    obtain ⟨i,j,hn,rfl⟩ := Finset.card_eq_two.mp sz
    exact h i (sub (by simp)) j (sub (by simp)) hn

theorem coreSym {n p} (f x y) (v w : Core n p) : coreAdj f x y v w → coreAdj f x y w v := by
  cases v <;> cases w <;> simp [coreAdj] <;> tauto

theorem pentSym {r} (a b : Fin r × Fin 5) : joinedPent a b → joinedPent b a := by
  simp [joinedPent,pentAdj]; tauto

theorem sumSym {V W : Type} {R : V → V → Prop} {T : W → W → Prop}
    (hr : ∀ a b, R a b → R b a) (ht : ∀ a b, T a b → T b a)
    (i j : V ⊕ W) : sumRel R T i j → sumRel R T j i := by
  cases i <;> cases j <;> simp only [sumRel] <;> solve_by_elim

theorem padded {E : Type} [DecidableEq E] (A P : Finset E) (b : ℕ)
    (ha : A.card ≤ b) (hp : b ≤ P.card) (dis : Disjoint A P) :
    ∃ D ⊆ P, (A ∪ D).card = b := by
  obtain ⟨D,hd,hc⟩ := Finset.exists_subset_card_eq (show b-A.card ≤ P.card by omega)
  exact ⟨D,hd,by rw [Finset.card_union_of_disjoint (dis.mono_right hd), hc]; omega⟩

theorem separatedScore {E X Y : Type} [Fintype E] [DecidableEq E]
    (A : X → Finset E) (B : Y → Finset E) (h : ∀ x y, Disjoint (A x) (B y))
    (w : E → ℤ) (x y) :
    (∑ e, w e * (if e ∈ A x ∪ B y then 1 else 0)) =
      (∑ e ∈ A x, w e) + ∑ e ∈ B y, w e := by
  simp only [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_union (h x y), ← Finset.sum_filter]
  congr 1
  ext i
  simp

theorem pairEq {V : Type} [DecidableEq V] {a b c d : V} (ha : a ≠ b)
    (h : ({a,b} : Finset V) = {c,d}) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have h1 : a ∈ ({c,d} : Finset V) := h ▸ (show a ∈ ({a,b} : Finset V) by simp)
  have h2 : b ∈ ({c,d} : Finset V) := h ▸ (show b ∈ ({a,b} : Finset V) by simp)
  simp only [Finset.mem_insert,Finset.mem_singleton] at h1 h2
  grind

def resEdge {r : ℕ} (i : Fin 3 × Fin r × Fin r) : Finset (Fin 3 × Fin r) :=
  {(i.1,i.2.1),(i.1+1,i.2.2)}

theorem sideNe : ∀ i : Fin 3, i ≠ i+1 := by decide

theorem resInj {r : ℕ} : Function.Injective (@resEdge r) := by
  rintro ⟨i,a,b⟩ ⟨j,c,d⟩ he
  rcases pairEq (fun e => sideNe i (congrArg Prod.fst e)) he with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · simp only [Prod.mk.injEq] at h1 h2 ⊢; exact ⟨h1.1,h1.2,h2.2⟩
  · have h3 := congrArg Prod.fst h1
    have h4 := congrArg Prod.fst h2
    exact False.elim ((show ∀ i j : Fin 3, i = j+1 → i+1 ≠ j by decide) i j h3 h4)

def reservoir (r : ℕ) := Finset.univ.image (@resEdge r)

theorem resCard (r : ℕ) : (reservoir r).card = 3*r^2 := by
  rw [reservoir,Finset.card_image_of_injective _ resInj]
  simp [pow_two]

theorem resGood {r} (e : Finset (Fin 3 × Fin r)) (h : e ∈ reservoir r) :
    e.card = 2 ∧ ∀ i ∈ e, ∀ j ∈ e, i ≠ j → i.1 ≠ j.1 := by
  obtain ⟨⟨i,a,b⟩,_,rfl⟩ := Finset.mem_image.mp h
  have hn := sideNe i
  simp [resEdge,Finset.card_pair (show (i,a) ≠ (i+1,b) from fun e => hn (congrArg Prod.fst e)),hn,hn.symm]

theorem noReservoir {r k} (hk : 3 < k) (D : Finset (Finset (Fin 3 × Fin r)))
    (hd : D ⊆ reservoir r) : ¬hasSet k (fun i j => {i,j} ∈ D) := by
  rintro ⟨S,hs,h⟩
  have inj : Set.InjOn Prod.fst (↑S : Set (Fin 3 × Fin r)) := by
    intro i hi j hj he
    by_contra hn
    exact (resGood _ (hd (h _ hi _ hj hn))).2 _ (by simp) _ (by simp) hn he
  have u := (S.image Prod.fst).card_le_univ
  rw [Finset.card_image_of_injOn inj,hs] at u
  simpa using (not_le_of_gt hk u)

def liftEdges {V W : Type} (i : V ↪ W) (G : Finset (Finset V)) : Finset (Finset W) :=
  G.map ⟨Finset.map i, Finset.map_injective i⟩

theorem liftPair {V W : Type} [DecidableEq V] [DecidableEq W] (i : V ↪ W) (G : Finset (Finset V))
    (a b : V) : {i a,i b} ∈ liftEdges i G ↔ {a,b} ∈ G := by
  change _ ∈ G.map _ ↔ _
  rw [← Finset.map_singleton i b, ← Finset.map_insert i a]
  exact Finset.mem_map' _

theorem liftEndpoint {V W : Type} (i : V ↪ W) (G : Finset (Finset V)) {e : Finset W}
    (he : e ∈ liftEdges i G) (w : W) (hw : w ∈ e) : w ∈ Set.range i := by
  obtain ⟨s,_,rfl⟩ := Finset.mem_map.mp he
  obtain ⟨a,_,ha⟩ := Finset.mem_map.mp hw
  exact ⟨a,ha⟩

theorem liftCard {V W : Type} (i : V ↪ W) (G : Finset (Finset V)) : (liftEdges i G).card = G.card :=
  Finset.card_map _

theorem joinedGraph {V W : Type} [DecidableEq V] [DecidableEq W]
    (G : Finset (Finset V)) (D : Finset (Finset W)) (i j : V ⊕ W) :
    {i,j} ∈ liftEdges .inl G ∪ liftEdges .inr D ↔
    sumRel (fun a b => {a,b} ∈ G) (fun a b => {a,b} ∈ D) i j := by
  have hl (a : W) (e : Finset (V ⊕ W)) (ha : Sum.inr a ∈ e) : e ∉ liftEdges .inl G := by
    intro h
    obtain ⟨v,hv⟩ := liftEndpoint _ _ h _ ha
    cases hv
  have hr (a : V) (e : Finset (V ⊕ W)) (ha : Sum.inl a ∈ e) : e ∉ liftEdges .inr D := by
    intro h
    obtain ⟨v,hv⟩ := liftEndpoint _ _ h _ ha
    cases hv
  cases i with
  | inl i =>
    cases j with
    | inl j => exact Finset.mem_union.trans ((or_iff_left (hr i _ (by simp))).trans (liftPair .inl G i j))
    | inr j => simp [sumRel]; exact ⟨hl j _ (by simp),hr i _ (by simp)⟩
  | inr i =>
    cases j with
    | inl j => simp [sumRel]; exact ⟨hl i _ (by simp),hr j _ (by simp)⟩
    | inr j => exact Finset.mem_union.trans ((or_iff_right (hl i _ (by simp))).trans (liftPair .inr D i j))

def bob {n p} : Core n p → Core n p → Bool
  | .inl _,.inr j => decide (j.val = 1)
  | .inr j,.inl _ => decide (j.val = 1)
  | _,_ => false

theorem coreSplit {n p} (f : Bool) (x y : Fin n → Bool) (a b : Core n p) :
    coreAdj f x y a b ↔
    (bob a b = false ∧ coreAdj f x (fun _ => false) a b) ∨
    (bob a b = true ∧ coreAdj f (fun _ => false) y a b) := by
  cases a <;> cases b <;> simp [bob,coreAdj,checkPart] <;> split_ifs <;> (try simp_all) <;> grind

def leftRel {n p} (f : Bool) (x : Fin n → Bool) (a b : Core n p) :=
  bob a b = false ∧ coreAdj f x (fun _ => false) a b

def rightRel {n p} (f : Bool) (y : Fin n → Bool) (a b : Core n p) :=
  bob a b = true ∧ coreAdj f (fun _ => false) y a b

theorem leftSym {n p} (f x) (a b : Core n p) : leftRel f x a b → leftRel f x b a := by
  rintro ⟨h,h'⟩
  exact ⟨by cases a <;> cases b <;> exact h,coreSym _ _ _ _ _ h'⟩

theorem rightSym {n p} (f y) (a b : Core n p) : rightRel f y a b → rightRel f y b a := by
  rintro ⟨h,h'⟩
  exact ⟨by cases a <;> cases b <;> exact h,coreSym _ _ _ _ _ h'⟩

theorem edgeSymPair {V : Type} [Fintype V] [DecidableEq V] {R : V → V → Prop}
    (hs : ∀ i j, R i j → R j i) (i j : V) (hn : i ≠ j) :
    {i,j} ∈ edges R ↔ R i j := (edgePair _ _ _ hn).trans ⟨And.left,fun h => ⟨h,hs _ _ h⟩⟩

theorem edgeSize {V : Type} [Fintype V] [DecidableEq V] (R : V → V → Prop) (e) (h : e ∈ edges R) :
    e.card = 2 := by
  classical
  exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h).1).2

theorem splitDis {n p} (f : Bool) (x y : Fin n → Bool) :
    Disjoint (edges (@leftRel n p f x)) (edges (rightRel f y)) := by
  classical
  apply Finset.disjoint_left.mpr
  intro e ha hb
  have sz := edgeSize _ _ ha
  obtain ⟨i,j,hn,rfl⟩ := Finset.card_eq_two.mp sz
  have h := ((edgePair _ _ _ hn).mp ha).1.1
  have h' := ((edgePair _ _ _ hn).mp hb).1.1
  simp_all

theorem summandDis {V W : Type} (A : Finset (Finset V)) (B : Finset (Finset W))
    (h : ∀ e ∈ A, e.Nonempty) :
    Disjoint (liftEdges (W := V ⊕ W) .inl A) (liftEdges .inr B) := by
  apply Finset.disjoint_left.mpr
  intro e he hf
  obtain ⟨s,hs,rfl⟩ := Finset.mem_map.mp he
  obtain ⟨a,ha⟩ := h s hs
  obtain ⟨b,hb⟩ := liftEndpoint _ _ hf _ (Finset.mem_map_of_mem .inl ha)
  cases hb

theorem impossibleLow {k r : ℕ} {V : Type} [DecidableEq V] (g : Finset (Finset V))
    (a : Fin r × Fin 5 → V) (ha : Function.Injective a)
    (h : ∀ i j, joinedPent i j → {a i,a j} ∈ g)
    (hr : 0 < r) (hk : (k:ℝ)^2 ≤ 5*(r:ℝ)^2) :
    ¬ ∃ t : ℝ, t < (k:ℝ) ∧ ∃ d : ℕ, ∃ c : Fin d, ∃ x : V → Fin d → ℝ,
    (∀ i, x i c = 1) ∧ (∀ i j, i ≠ j → ({i,j} : Finset V) ∈ g → ∑ z, x i z * x j z = 0) ∧
    (∀ i, ∑ z, x i z * x i z ≤ t) := by
  rintro ⟨b,hb,d,c,x,hc,ho,hn⟩
  have ir : ∀ i : Fin 5, ¬ pentAdj i i := by unfold pentAdj; decide
  have z := pentTheta hr c (fun i => x (a i)) b (fun i => hc _) (fun i j hij =>
    ho _ _ (fun e => by
      have eh := ha e
      subst j
      exact hij.elim (fun h => h rfl) (ir _)) (h _ _ hij)) (fun i => hn _)
  have hp := (Finset.sum_nonneg fun z _ => mul_self_nonneg (x (a (⟨0,hr⟩,0)) z)).trans (hn _)
  nlinarith

theorem liftUnion {V W : Type} [DecidableEq V] [DecidableEq W] (i : V ↪ W) (G H : Finset (Finset V)) :
    liftEdges i (G ∪ H) = liftEdges i G ∪ liftEdges i H := Finset.map_union ..

theorem liftDis {V W : Type} (i : V ↪ W) {G H : Finset (Finset V)} (h : Disjoint G H) :
    Disjoint (liftEdges i G) (liftEdges i H) := by
  apply Finset.disjoint_left.mpr
  intro e he hf
  obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp he
  obtain ⟨b,hb,eq⟩ := Finset.mem_map.mp hf
  have equal : b = a := Finset.map_injective i eq
  exact Finset.disjoint_left.mp h ha (equal ▸ hb)

theorem makeLayer {V X Y : Type} [DecidableEq V] (r H : ℕ)
    (A : X → Finset (Finset V)) (B : Y → Finset (Finset V))
    (hdis : ∀ x y, Disjoint (A x) (B y))
    (ha : ∀ x, (A x).card ≤ H/2) (hb : ∀ y, (B y).card ≤ H-H/2)
    (hane : ∀ x e, e ∈ A x → e.Nonempty) (hbne : ∀ y e, e ∈ B y → e.Nonempty)
    (cap : H ≤ 3*r^2) :
    ∃ (L : X → Finset (Finset (V ⊕ Fin 3 × Fin r)))
      (M : Y → Finset (Finset (V ⊕ Fin 3 × Fin r))),
    ∀ x y, Disjoint (L x) (M y) ∧ (L x ∪ M y).card = H ∧
      ∃ D ⊆ reservoir r, L x ∪ M y = liftEdges .inl (A x ∪ B y) ∪ liftEdges .inr D := by
  classical
  let P := reservoir r
  have hc : H ≤ P.card := (resCard r).symm ▸ cap
  obtain ⟨T,hT,hTs⟩ := Finset.exists_subset_card_eq (show H/2 ≤ P.card by omega)
  have hS := Finset.card_sdiff_add_card_eq_card hT
  have family (b : ℕ) (K : Finset (Finset (Fin 3 × Fin r))) (hK : b ≤ K.card)
      (F : Finset (Finset V)) (hF : F.card ≤ b) (hne : ∀ e ∈ F, e.Nonempty) :
      ∃ D ⊆ K, (liftEdges (W := V ⊕ Fin 3 × Fin r) .inl F ∪ liftEdges .inr D).card = b := by
    obtain ⟨D,hd,hs⟩ := Finset.exists_subset_card_eq (show b-F.card ≤ K.card by omega)
    exact ⟨D,hd,by rw [Finset.card_union_of_disjoint (summandDis _ _ hne),liftCard,liftCard,hs]; omega⟩
  choose D hd hD using fun x => family (H/2) T hTs.ge (A x) (ha x) (hane x)
  choose J hj hJ using fun y => family (H-H/2) (P \ T) (by omega) (B y) (hb y) (hbne y)
  refine ⟨fun x => liftEdges .inl (A x) ∪ liftEdges .inr (D x),
    fun y => liftEdges .inl (B y) ∪ liftEdges .inr (J y),?_⟩
  intro x y
  have dd : Disjoint (D x) (J y) := Finset.disjoint_left.mpr fun _ h1 h2 =>
    (Finset.mem_sdiff.mp (hj y h2)).2 (hd x h1)
  have dis : Disjoint (liftEdges (W := V ⊕ Fin 3 × Fin r) .inl (A x) ∪ liftEdges .inr (D x))
      (liftEdges .inl (B y) ∪ liftEdges .inr (J y)) := by
    rw [Finset.disjoint_union_left,Finset.disjoint_union_right,Finset.disjoint_union_right]
    exact ⟨⟨liftDis _ (hdis x y),summandDis _ _ (hane x)⟩,⟨(summandDis _ _ (hbne y)).symm,liftDis _ dd⟩⟩
  refine ⟨dis,by rw [Finset.card_union_of_disjoint dis,hD,hJ]; omega,D x ∪ J y,?_,?_⟩
  · exact Finset.union_subset ((hd x).trans hT) ((hj y).trans Finset.sdiff_subset)
  · rw [liftUnion,liftUnion]; dsimp only; ac_rfl

theorem scoreReduction {V : Type} [Fintype V] [DecidableEq V] {t m : ℕ} (ht : 2 ≤ t)
    (c th : Fin m → ℤ) (w : Fin m → ↥(allEdges V) → ℤ) (cut : ℤ)
    (A B : Bool → (Fin (4*t) → Bool) → Finset (Finset V))
    (hdis : ∀ f x y, Disjoint (A f x) (B f y))
    (h : ∀ f x y, (cut ≤ ∑ j, c j * (if th j ≤ ∑ e, w j e *
      (if e.val ∈ A f x ∪ B f y then 1 else 0) then 1 else 0)) ↔ walsh x y = sign f) :
    (2:ℤ)^t ≤ (2*(∑ j, |c j|)*((t:ℤ)+2))^2 := by
  classical
  let score (j) (S : Finset (Finset V)) := ∑ e, w j e * (if e.val ∈ S then 1 else 0)
  apply thresholdBound ht c cut (fun f j x => th j - score j (A f x)) (fun f j y => score j (B f y))
  intro f x y
  have hs (j) : score j (A f x ∪ B f y) = score j (A f x) + score j (B f y) := by
    unfold score
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    have hd : e.val ∈ A f x → e.val ∉ B f y := fun he => Finset.disjoint_left.mp (hdis f x y) he
    by_cases ha : e.val ∈ A f x <;> by_cases hb : e.val ∈ B f y <;> simp_all
  have gate (j) : th j - score j (A f x) ≤ score j (B f y) ↔ th j ≤ score j (A f x ∪ B f y) := by rw [hs]; omega
  simpa only [gate,sign] using (show (cut ≤ ∑ j, c j * (if th j ≤ score j (A f x ∪ B f y) then 1 else 0)) ↔ walsh x y = sign f from h f x y)

abbrev Base (n p r z : ℕ) := Core n p ⊕ ((Fin r × Fin 5) ⊕ Fin z)

def baseL {n p r z} (f : Bool) (x : Fin n → Bool) : Base n p r z → Base n p r z → Prop :=
  sumRel (leftRel f x) (sumRel joinedPent fun _ _ => False)

def baseR {n p r z} (f : Bool) (y : Fin n → Bool) : Base n p r z → Base n p r z → Prop :=
  sumRel (rightRel f y) fun _ _ => False

theorem baseDis {n p r z} (f : Bool) (x y : Fin n → Bool) :
    Disjoint (edges (@baseL n p r z f x)) (edges (baseR f y)) := by
  classical
  apply Finset.disjoint_left.mpr
  intro e ha hb
  obtain ⟨i,j,hn,rfl⟩ := Finset.card_eq_two.mp (edgeSize _ _ ha)
  have hl := ((edgePair _ _ _ hn).mp ha).1
  have hr := ((edgePair _ _ _ hn).mp hb).1
  cases i <;> cases j <;> simp_all [baseL,baseR,sumRel,leftRel,rightRel]

open Classical in
theorem basePair {n p r z} (f : Bool) (x y : Fin n → Bool) (a b : Base n p r z) (hn : a ≠ b) :
    {a,b} ∈ edges (@baseL n p r z f x) ∪ edges (@baseR n p r z f y) ↔
    sumRel (coreAdj f x y) (sumRel joinedPent fun _ _ => False) a b := by
  classical
  have sl : ∀ a b : Base n p r z, baseL f x a b → baseL f x b a :=
    sumSym (leftSym f x) (sumSym pentSym (fun _ _ => id))
  have sr : ∀ a b : Base n p r z, baseR f y a b → baseR f y b a :=
    sumSym (rightSym f y) (fun _ _ => id)
  rw [Finset.mem_union,edgeSymPair sl _ _ hn,edgeSymPair sr _ _ hn]
  unfold baseL baseR
  cases a <;> cases b <;> simp [sumRel]; exact (coreSplit ..).symm

theorem hasCong {V : Type} {R T : V → V → Prop} (k : ℕ)
    (h : ∀ i j, i ≠ j → (R i j ↔ T i j)) : hasSet k R ↔ hasSet k T := by
  constructor <;> rintro ⟨s,hs,ha⟩
  · exact ⟨s,hs,fun i hi j hj hn => (h _ _ hn).mp (ha i hi j hj hn)⟩
  · exact ⟨s,hs,fun i hi j hj hn => (h _ _ hn).mpr (ha i hi j hj hn)⟩

open Classical in
theorem baseCliques {n p r z} (f : Bool) (x y : Fin n → Bool) (hn : 0 < n)
    (hk : 2*r < n+(p+2)) :
    hasSet (n+(p+2)) (fun i j : Base n p r z => {i,j} ∈ edges (@baseL n p r z f x) ∪ edges (@baseR n p r z f y))
    ↔ walsh x y = sign f := by
  rw [hasCong _ (basePair f x y),sumHas,sumHas]
  have hh : ¬hasSet (n+(p+2)) (@joinedPent r) := by
    rintro ⟨S,hS,hs⟩
    have h := pentClique S hs
    omega
  have he : ¬hasSet (n+(p+2)) (fun _ _ : Fin z => False) := by
    rintro ⟨S,hS,hs⟩
    have h := Finset.card_le_one.mpr (fun a ha b hb => by by_contra e; exact hs a ha b hb e)
    omega
  rw [or_iff_left (not_or.mpr ⟨hh,he⟩)]
  exact coreSelect hn f x y

theorem layerBudget (a : ℕ) (ha : 0 < a) :
    (4*a)^2 ≤ ((64*a).choose 2/2)/2 ∧ (64*a).choose 2/2 ≤ 3*(20*a)^2 := by
  rw [Nat.choose_two_right]
  have lo := Nat.mul_le_mul_left (64*a) (show 8*a ≤ 64*a-1 by omega)
  have hi := Nat.mul_le_mul_left (64*a) (Nat.sub_le (64*a) 1)
  generalize 64*a*(64*a-1) = h at *
  ring_nf at lo hi ⊢
  omega

theorem baseBudget {V : Type} [Fintype V] [DecidableEq V] (R : V → V → Prop) :
    (edges R).card ≤ (Fintype.card V)^2 := by
  classical
  calc
    _ ≤ (allEdges V).card := Finset.card_filter_le _ _
    _ = (Fintype.card V).choose 2 := by simp [allEdges,Finset.card_powersetCard]
    _ ≤ _ := Nat.choose_le_pow _ _

abbrev World (n p r z s : ℕ) := Base n p r z ⊕ Fin 3 × Fin s

theorem liftSize {V W : Type} (i : V ↪ W) (G : Finset (Finset V))
    (h : ∀ e ∈ G, e.card = 2) (e) (he : e ∈ liftEdges i G) : e.card = 2 := by
  obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp he
  exact (Finset.card_map _).trans (h b hb)

open Classical in
theorem graphFacts {n p r z s k : ℕ} (f : Bool) (x y : Fin n → Bool)
    (hn : 0 < n) (hsize : k = n+(p+2)) (hcl : 2*r < k) (hfour : 3 < k)
    (hr : 0 < r) (hθ : (k:ℝ)^2 ≤ 5*(r:ℝ)^2)
    (D : Finset (Finset (Fin 3 × Fin s))) (hD : D ⊆ reservoir s)
    (g : Finset (Finset (World n p r z s)))
    (hg : g = liftEdges .inl (edges (@baseL n p r z f x) ∪ edges (@baseR n p r z f y)) ∪
      liftEdges .inr D) :
    g ⊆ allEdges _ ∧
    (hasSet k (fun i j => {i,j} ∈ g) ↔ walsh x y = sign f) ∧
    ¬ ∃ t : ℝ, t < (k:ℝ) ∧ ∃ d : ℕ, ∃ c : Fin d, ∃ a : World n p r z s → Fin d → ℝ,
      (∀ i, a i c = 1) ∧ (∀ i j, i ≠ j → ({i,j} : Finset _) ∈ g → ∑ z, a i z * a j z = 0) ∧
      (∀ i, ∑ z, a i z * a i z ≤ t) := by
  classical
  subst g
  refine ⟨?_,?_,?_⟩
  · intro e he
    apply Finset.mem_powersetCard.mpr
    refine ⟨Finset.subset_univ _,?_⟩
    rcases Finset.mem_union.mp he with hl | hd
    · apply liftSize _ _ _ e hl
      intro b hb
      exact (Finset.mem_union.mp hb).elim (edgeSize _ _) (edgeSize _ _)
    · exact liftSize _ _ (fun b hb => (resGood b (hD hb)).1) e hd
  · subst k
    refine Iff.trans ?_ (baseCliques (z := z) f x y hn hcl)
    have bridge := hasCong (n+(p+2)) (fun i j _ => joinedGraph
      (edges (@baseL n p r z f x) ∪ edges (@baseR n p r z f y)) D i j)
    rw [sumHas,or_iff_left (noReservoir hfour D hD)] at bridge
    convert! bridge using 1
    congr!
  · let emb (i : Fin r × Fin 5) : World n p r z s := .inl (.inr (.inl i))
    apply impossibleLow _ emb (fun _ _ h => Sum.inl.inj (Sum.inr.inj (Sum.inl.inj h))) _ hr hθ
    intro i j hij
    have hne : i ≠ j := by
      rintro rfl
      rcases hij with h | h
      · exact h rfl
      · exact (show ∀ b : Fin 5, ¬pentAdj b b by unfold pentAdj; decide) _ h
    apply Finset.mem_union_left
    apply (liftPair .inl _ _ _).mpr
    exact (basePair f x y _ _ (fun h => hne (Sum.inl.inj (Sum.inr.inj h)))).mpr hij

end PEqualNP.Outside.L_clb_295

theorem PEqualNP.Outside.L_clb_295 : ∀ u : ℕ,
let k : ℕ := 2^(u+8)
let v : ℕ := 4*k^2
let t : ℕ := k/10
∃ (V : Type) (fv : Fintype V) (de : DecidableEq V),
letI : Fintype V := fv
letI : DecidableEq V := de
let U := (Finset.univ : Finset V).powersetCard 2
let clique := fun g : Finset (Finset V) =>
  ∃ S ∈ (Finset.univ : Finset V).powersetCard k, S.powersetCard 2 ⊆ g
let low := fun g : Finset (Finset V) =>
  ∃ t : ℝ, t < (k : ℝ) ∧ ∃ d : ℕ, ∃ c : Fin d, ∃ x : V → Fin d → ℝ,
    (∀ i, x i c = 1) ∧
    (∀ i j, i ≠ j → ({i,j} : Finset V) ∈ g →
      (Finset.univ.sum fun z => x i z * x j z) = 0) ∧
    (∀ i, (Finset.univ.sum fun z => x i z * x i z) ≤ t)
Fintype.card V = v ∧
∀ (m : ℕ) (c th : Fin m → ℤ) (w : Fin m → ↥U → ℤ) (cut : ℤ),
  (∀ g ∈ U.powersetCard (v.choose 2/2), ¬low g →
    ((cut ≤ ∑ j : Fin m, c j * (if th j ≤ ∑ e : ↥U, w j e * (if e.val∈g then 1 else 0) then 1 else 0)) ↔ clique g)) →
  (2:ℤ)^t ≤ (2*(∑ j : Fin m, |c j|)*((t:ℤ)+2))^2 := by
  classical
  intro u k v t
  let q := 2^u * 64
  have hq : 64 ≤ q := by
    have hp : 0 < 2^u := pow_pos (by decide) _
    dsimp only [q]
    omega
  have hk : k = 4*q := by dsimp [k,q]; rw [pow_add]; ring
  let n := 4*t
  let p := k-n-2
  let r := 2*q-1
  let a := q^2
  let s := 20*a
  let z := 4*a - (8*n+(p+2)+5*r)
  have hv : v = 64*a := by dsimp only [v,a]; rw [hk]; ring
  have ht : 2 ≤ t := by dsimp only [t]; omega
  have hn : 0 < n := by dsimp only [n]; omega
  have hnp : k = n+(p+2) := by dsimp only [p,n,t]; omega
  have hcl : 2*r < k := by dsimp only [r]; omega
  have hr : 0 < r := by dsimp only [r]; omega
  have hθ : (k:ℝ)^2 ≤ 5*(r:ℝ)^2 := by
    have hreq : r+1 = 2*q := by dsimp only [r]; omega
    have he : (r:ℝ)+1 = 2*(q:ℝ) := by exact_mod_cast hreq
    have hlarge : (64:ℝ) ≤ q := by exact_mod_cast hq
    rw [hk]
    push_cast
    nlinarith [mul_nonneg (by linarith : 0 ≤ (q:ℝ)-5) (by positivity : 0 ≤ (q:ℝ)),
      sq_nonneg ((r:ℝ) - (2*(q:ℝ)-1))]
  have hlarge : 64*q ≤ a := by
    simpa [a,pow_two] using Nat.mul_le_mul_right q hq
  have hfit : 8*n+(p+2)+5*r ≤ 4*a := by dsimp only [r,n,t] at *; omega
  have hbase : Fintype.card (PEqualNP.Outside.L_clb_295.Base n p r z) = 4*a := by
    simp [PEqualNP.Outside.L_clb_295.Base,PEqualNP.Outside.L_clb_295.Core,Fintype.card_sum,Fintype.card_prod,z]
    omega
  let V := PEqualNP.Outside.L_clb_295.World n p r z s
  refine ⟨V,inferInstance,inferInstance,?_⟩
  dsimp only
  constructor
  · change Fintype.card (PEqualNP.Outside.L_clb_295.Base n p r z ⊕ Fin 3 × Fin s) = v
    simp [Fintype.card_sum,Fintype.card_prod,hbase,s,hv]
    omega
  · intro m c th w cut hc
    let H := v.choose 2/2
    have budget := PEqualNP.Outside.L_clb_295.layerBudget a (by dsimp [a]; positivity)
    rw [← hv] at budget
    have bound (R : PEqualNP.Outside.L_clb_295.Base n p r z → PEqualNP.Outside.L_clb_295.Base n p r z → Prop) : (PEqualNP.Outside.L_clb_295.edges R).card ≤ H/2 := by
      exact (PEqualNP.Outside.L_clb_295.baseBudget R).trans (hbase ▸ budget.1)
    have ne (R : PEqualNP.Outside.L_clb_295.Base n p r z → PEqualNP.Outside.L_clb_295.Base n p r z → Prop) (e) (he : e ∈ PEqualNP.Outside.L_clb_295.edges R) : e.Nonempty :=
      Finset.card_pos.mp (by rw [PEqualNP.Outside.L_clb_295.edgeSize _ _ he]; decide)
    choose L M hLM using fun f => PEqualNP.Outside.L_clb_295.makeLayer s H
      (fun x => PEqualNP.Outside.L_clb_295.edges (@PEqualNP.Outside.L_clb_295.baseL n p r z f x)) (fun y => PEqualNP.Outside.L_clb_295.edges (@PEqualNP.Outside.L_clb_295.baseR n p r z f y))
      (PEqualNP.Outside.L_clb_295.baseDis f) (fun _ => bound _) (fun y => (bound (@PEqualNP.Outside.L_clb_295.baseR n p r z f y)).trans (by omega))
      (fun _ => ne _) (fun _ => ne _) budget.2
    apply PEqualNP.Outside.L_clb_295.scoreReduction (V := V) ht c th w cut L M (fun f x y => (hLM f x y).1)
    intro f x y
    obtain ⟨_,hcard,D,hD,hg⟩ := hLM f x y
    obtain ⟨hsub,hiff,hnot⟩ := PEqualNP.Outside.L_clb_295.graphFacts (n := n) (z := z) f x y hn hnp hcl (by omega) hr hθ D hD (L f x ∪ M f y) (by convert! hg using 1 <;> congr!)
    exact (hc _ (Finset.mem_powersetCard.mpr ⟨hsub,by convert! hcard using 1; congr!⟩) hnot).trans ((PEqualNP.Outside.L_clb_295.graphHas _ k).trans hiff)
