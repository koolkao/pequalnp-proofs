import PEqualNP.Defs
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Factorial.BigOperators

namespace PEqualNP.Outside.L_lib_2965_aux

open scoped Classical

def key {ι : Type} {h : ℕ} (f : Fin h → ι) : Sym ι h :=
  ⟨(List.ofFn f : Multiset ι),by simp⟩

theorem separate {N r h : ℕ} (U : Fin N → Fin (r+1) → ℚ)
    (B : Fin h → Fin N → Fin (r+1) → ℚ) :
    ∃ (X : Matrix (Fin N) (Sym (Fin (r+1)) h) ℚ) (Y : Matrix (Sym (Fin (r+1)) h) (Fin N) ℚ),
      ∀ i j, (X*Y) i j = ∏ t, ∑ b, U i b*B t j b := by
  classical
  let X (i : Fin N) (s : Sym (Fin (r+1)) h) := (s.toMultiset.map (U i)).prod
  let co (j : Fin N) (f : Fin h → Fin (r+1)) := ∏ t, B t j (f t)
  let Y (s : Sym (Fin (r+1)) h) (j : Fin N) := ∑ f, if key f = s then co j f else 0
  have ev (i : Fin N) (f : Fin h → Fin (r+1)) : X i (key f) = ∏ t, U i (f t) := by
    simp [X,key,List.map_ofFn,List.prod_ofFn]
  refine ⟨X,Y,?_⟩
  intro i j
  change (∑ s, X i s * Y s j) = _
  simp only [Y,Finset.mul_sum,mul_ite,mul_zero]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true,ev,co,← Finset.prod_mul_distrib]
  symm
  exact Fintype.prod_sum _

theorem product_rank {N r h} (W : Fin N → Fin N → ℚ)
    (L : Fin N → Fin r → ℚ) (R : Fin r → Fin N → ℚ)
    (fac : ∀ i j, W i j = ∑ a, L i a*R a j) (shift : Fin h → ℚ)
    (hd : Matrix.det (fun i j => ∏ t, (W i j+shift t)) ≠ 0) : N ≤ Nat.choose (r+h) h := by
  classical
  let U (i : Fin N) : Fin (r+1) → ℚ := Fin.cases 1 (L i)
  let B (t : Fin h) (j : Fin N) : Fin (r+1) → ℚ := Fin.cases (shift t) (fun a => R a j)
  obtain ⟨X,Y,hxy⟩ := separate U B
  have hh : (X*Y) = (fun i j => ∏ t, (W i j+shift t)) := by
    ext i j
    rw [hxy]
    apply Finset.prod_congr rfl
    intro t _
    rw [Fin.sum_univ_succ,fac]
    simp [U,B,add_comm]
  have hu : IsUnit (X*Y) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (by rw [hh]; exact hd))
  have hr := (Matrix.rank_mul_le_left X Y).trans (Matrix.rank_le_card_width X)
  rw [Matrix.rank_of_isUnit _ hu,Fintype.card_fin] at hr
  rw [Sym.card_sym_eq_choose,Fintype.card_fin,show r+1+h-1 = r+h by omega] at hr
  exact hr

def Z {N} (W : Fin N → Fin N → ℕ) : Matrix (Fin N) (Fin N) ℤ :=
  fun i j => if W i j = 0 then 1 else 0

theorem int_unit {N} {W : Fin N → Fin N → ℕ} (hd : (Z W).det.natAbs = 1) :
    (Z W).det = 1 ∨ (Z W).det = -1 := Int.natAbs_eq_iff.mp hd

theorem roots {N r} (W : Fin N → Fin N → ℕ)
    (L : Fin N → Fin r → ℚ) (R : Fin r → Fin N → ℚ)
    (fac : ∀ i j, (W i j : ℚ) = ∑ a, L i a*R a j) (hd : (Z W).det.natAbs = 1) :
    let T := ((Finset.univ : Finset (Fin N × Fin N)).image (fun ij => W ij.1 ij.2)).erase 0
    N ≤ (r+T.card).choose T.card := by
  classical
  intro T
  let e : Fin T.card ≃ T := (Fintype.equivFinOfCardEq (by simp)).symm
  let shift (t : Fin T.card) : ℚ := -(e t).val
  let c := ∏ t, shift t
  have hc : c ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun t _ => by
    have hn := (Finset.mem_erase.mp (e t).property).1
    simpa [shift] using hn)
  let D := (Z W).map (Int.castRingHom ℚ)
  have hD : D.det ≠ 0 := by
    have hh := (Int.castRingHom ℚ).map_det (Z W)
    change ((Z W).det : ℚ) = D.det at hh
    rw [← hh]
    rcases int_unit hd with hp|hp <;> simp [hp]
  apply product_rank (fun i j => (W i j : ℚ)) L R fac shift
  have he : (fun i j => ∏ t, ((W i j : ℚ)+shift t)) = c • D := by
    funext i j
    by_cases h : W i j = 0
    · simp [D,Z,h,c]
    · have hm : W i j ∈ T := Finset.mem_erase.mpr ⟨h,Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩⟩
      obtain ⟨t,ht⟩ := e.surjective ⟨W i j,hm⟩
      have hz : ∏ t, ((W i j : ℚ)+shift t) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ t) (by simp [shift,ht])
      simp [hz,D,Z,h]
  rw [he,Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ hc) hD

theorem det_congr' {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℤ} {d e : DecidableEq (Fin N)}
    (h : A = B) : @Matrix.det _ d _ _ _ A = @Matrix.det _ e _ _ _ B := by
  cases Subsingleton.elim d e
  rw [h]


theorem periodic (p : ℕ) [Fact p.Prime] (a : ℕ) :
    ∀ n k v : ℕ, k < p^a → (n+p^a*v).choose k ≡ n.choose k [MOD p] := by
  have hp := (Fact.out : p.Prime).pos
  induction a with
  | zero =>
    intro n k v hk
    have he : k = 0 := by simpa using hk
    simp [he,Nat.ModEq]
  | succ a ih =>
    intro n k v hk
    have he : p^(a+1)*v = p*(p^a*v) := by rw [pow_succ]; ring
    have hk' : k / p < p^a := (Nat.div_lt_iff_lt_mul hp).mpr (by simpa [pow_succ] using hk)
    apply Choose.choose_modEq_choose_mod_mul_choose_div_nat.trans
    rw [he,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ hp]
    exact ((ih (n/p) (k/p) v hk').mul_left _).trans
      Choose.choose_modEq_choose_mod_mul_choose_div_nat.symm

theorem marker (p a z : ℕ) [Fact p.Prime] (hn : ¬p^a ∣ z) :
    ((((z+(p^a-1)).choose (p^a-1) : ℕ) : ZMod p)) = 0 := by
  let P := p^a
  have hP : 0 < P := pow_pos (Fact.out : p.Prime).pos _
  let k := P-1
  let n := z+k
  have hk : k < P := by dsimp [k]; omega
  have hh := periodic p a (n % P) k (n/P) hk
  change ((n % P)+P*(n/P)).choose k ≡ _ [MOD p] at hh
  rw [Nat.mod_add_div] at hh
  have hl : n % P < k := by
    have hl := Nat.mod_lt n hP
    by_contra! h
    have he : n % P = k := by dsimp [k] at *; omega
    have hdiv : P ∣ n+1 := Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod,he]; simp [k,Nat.sub_add_cancel (by omega : 1 ≤ P),Nat.add_mod_mod])
    have he' : n+1 = z+P := by dsimp [n,k]; omega
    rw [he'] at hdiv
    exact hn ((Nat.dvd_add_left (dvd_refl P)).mp hdiv)
  rw [Nat.choose_eq_zero_of_lt hl] at hh
  exact (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.modEq_zero_iff_dvd.mp hh)

theorem binprod (z h : ℕ) :
    (∏ j : Fin h, ((z : ℚ)+((j.val : ℚ)+1))) = (h.factorial : ℚ)*((z+h).choose h : ℚ) := by
  have he : ∏ j : Fin h, (z+(j.val+1)) = h.factorial*(z+h).choose h := by
    rw [← Nat.ascFactorial_eq_factorial_mul_choose, Nat.ascFactorial_eq_prod_range]
    rw [← Fin.prod_univ_eq_prod_range]
    apply Finset.prod_congr rfl
    intro j _
    omega
  exact_mod_cast he

theorem divisibility {N r} (W : Fin N → Fin N → ℕ)
    (L : Fin N → Fin r → ℚ) (R : Fin r → Fin N → ℚ)
    (fac : ∀ i j, (W i j : ℚ) = ∑ t, L i t*R t j) (hd : (Z W).det.natAbs = 1)
    (g : ℕ) (hg : 0 < g) (gdiv : ∀ i j, g ∣ W i j)
    (p a : ℕ) (hp : Nat.Prime p) (hl : (r+(p^a-1)).choose (p^a-1) < N) :
    ∃ i j, 0 < W i j ∧ g*p^a ∣ W i j := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  by_contra! hn
  let h := p^a-1
  let w (i j : Fin N) := W i j / g
  have scale (i j) : g*w i j = W i j := Nat.mul_div_cancel' (gdiv i j)
  have fac' (i j) : (w i j : ℚ) = ∑ t, (L i t/(g : ℚ))*R t j := by
    have he : (g : ℚ)*(w i j : ℚ) = W i j := by exact_mod_cast scale i j
    rw [fac] at he
    have hz : (g : ℚ) ≠ 0 := by exact_mod_cast hg.ne'
    calc
      _ = (∑ t, L i t*R t j)/g := by rw [← he]; field_simp
      _ = _ := by simp only [div_eq_mul_inv,Finset.sum_mul]; apply Finset.sum_congr rfl; intro t _; ring
  let B : Matrix (Fin N) (Fin N) ℤ := fun i j => ((w i j+h).choose h : ℕ)
  have congrB : (Int.castRingHom (ZMod p)).mapMatrix B = (Int.castRingHom (ZMod p)).mapMatrix (Z W) := by
    ext i j
    change ((B i j : ℤ) : ZMod p) = ((Z W i j : ℤ) : ZMod p)
    by_cases he : W i j = 0
    · simp [B,Z,w,he]
    · have hnd : ¬p^a ∣ w i j := by
        intro hh
        exact hn i j (Nat.pos_of_ne_zero he) ((scale i j) ▸ Nat.mul_dvd_mul_left g hh)
      simpa [B,h,Z,he] using marker p a (w i j) hnd
  have hdet : B.det ≠ 0 := by
    intro hz
    have hh := congrArg Matrix.det congrB
    rw [← RingHom.map_det,← RingHom.map_det,hz] at hh
    rcases int_unit hd with he|he <;> simp [he] at hh
  let D := (Int.castRingHom ℚ).mapMatrix B
  have hD : D.det ≠ 0 := by
    change ((Int.castRingHom ℚ).mapMatrix B).det ≠ 0
    rw [← RingHom.map_det]
    change (B.det : ℚ) ≠ 0
    exact_mod_cast hdet
  apply (Nat.not_le_of_gt hl)
  apply product_rank (fun i j => (w i j : ℚ)) (fun i t => L i t/g) R fac' (fun j : Fin h => (j.val : ℚ)+1)
  have he : (fun i j => ∏ t : Fin h, ((w i j : ℚ)+((t.val : ℚ)+1))) = (h.factorial : ℚ) • D := by
    funext i j
    change _ = (h.factorial : ℚ) * (((((w i j+h).choose h : ℕ) : ℤ)) : ℚ)
    simpa only [Int.cast_natCast] using binprod (w i j) h
  rw [he,Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ (by positivity)) hD

theorem construct :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (N r : ℕ) (W : Fin N → Fin N → ℕ)
  (L : Fin N → Fin r → ℚ) (R : Fin r → Fin N → ℚ),
  (∀ i j, (W i j : ℚ) = ∑ t : Fin r, L i t * R t j) →
  (Matrix.det (fun i j : Fin N => if W i j = 0 then (1 : ℤ) else 0)).natAbs = 1 →
  let s := (((Finset.univ : Finset (Fin N × Fin N)).image
    (fun ij => W ij.1 ij.2)).erase 0).card
  N ≤ Nat.choose (r+s) s ∧
    ∀ g : ℕ, 0 < g → (∀ i j, g ∣ W i j) →
      ∀ p a : ℕ, Nat.Prime p → 0 < a →
        let h := p^a-1
        Nat.choose (r+h) h < N → ∃ i j, 0 < W i j ∧ g*p^a ∣ W i j := by
  classical
  intro N r W L R fac hd
  have hz : (Z W).det.natAbs = 1 := by
    convert hd using 1
    apply congrArg Int.natAbs
    apply det_congr'
    funext i j
    by_cases he : W i j = 0 <;> simp [Z,he]
  constructor
  · have hh := roots W L R fac hz
    dsimp only at hh ⊢
    convert! hh using 1; congr!
  · intro g hg hdiv p a hp _
    dsimp only
    intro hl
    exact divisibility W L R fac hz g hg hdiv p a hp hl

end PEqualNP.Outside.L_lib_2965_aux

theorem PEqualNP.Outside.L_lib_2965 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (N r : ℕ) (W : Fin N → Fin N → ℕ)
  (L : Fin N → Fin r → ℚ) (R : Fin r → Fin N → ℚ),
  (∀ i j, (W i j : ℚ) = ∑ t : Fin r, L i t * R t j) →
  (Matrix.det (fun i j : Fin N => if W i j = 0 then (1 : ℤ) else 0)).natAbs = 1 →
  let s := (((Finset.univ : Finset (Fin N × Fin N)).image
    (fun ij => W ij.1 ij.2)).erase 0).card
  N ≤ Nat.choose (r+s) s ∧
    ∀ g : ℕ, 0 < g → (∀ i j, g ∣ W i j) →
      ∀ p a : ℕ, Nat.Prime p → 0 < a →
        let h := p^a-1
        Nat.choose (r+h) h < N → ∃ i j, 0 < W i j ∧ g*p^a ∣ W i j := by
  exact PEqualNP.Outside.L_lib_2965_aux.construct
