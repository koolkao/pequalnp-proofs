import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1848_aux

def R (q : ℚ) (f : ℕ) := q^2 * (((q+1)/q)^f - 1) - q*f

theorem step {q : ℚ} (hq : 0 < q) (f : ℕ) :
    R q (f+1) = ((q+1)/q) * R q f + f := by
  unfold R
  rw [pow_succ ((q+1)/q) f]
  push_cast
  generalize ((q+1)/q)^f = u
  field_simp [ne_of_gt hq]
  ring

theorem low {q : ℚ} (hq : 0 < q) (f : ℕ) :
    (f : ℚ)*(f-1)/2 ≤ R q f ∧
    q*(f : ℚ)*(f-1)/2 + (f : ℚ)*(f-1)*(f-2)/6 ≤ q * R q f := by
  induction f with
  | zero => simp [R]
  | succ f ih =>
    rw [step hq]
    push_cast
    have he : q * (((q+1)/q)*R q f) = (q+1)*R q f := by field_simp
    have hn : 0 ≤ R q f := by
      cases f with
      | zero => simp [R]
      | succ f => push_cast at ih; nlinarith [ih.1, sq_nonneg (f : ℚ), Nat.cast_nonneg (α := ℚ) f]
    constructor
    · have hh : R q f ≤ ((q+1)/q)*R q f := by
        apply le_of_mul_le_mul_left (a := q)
        · rw [he]; linarith
        · exact hq
      linarith [ih.1]
    · nlinarith [ih.1, ih.2]

theorem upper {q : ℚ} (hq : 0 < q) (f : ℕ) (hl : (f : ℚ) ≤ 3*q) :
    (3*q-f+2)*R q f ≤ 3*q*((f : ℚ)*(f-1)/2) ∧
    (3 ≤ f → (3*q-f+2)*R q f < 3*q*((f : ℚ)*(f-1)/2)) := by
  induction f with
  | zero => simp [R]
  | succ f ih =>
    push_cast at hl ⊢
    have hi := (ih (by linarith)).1
    rw [step hq]
    let A := 3*q-(f : ℚ)+2
    have ha : 0 < A := by dsimp [A]; linarith
    have hb : 0 ≤ A-1 := by dsimp [A]; linarith
    let c := (f : ℚ)*(f-1)/2
    have hr : R q f ≤ 3*q*c/A := (le_div_iff₀ ha).2 (by dsimp [A,c]; linarith)
    have hu := mul_le_mul_of_nonneg_left
      (add_le_add_right (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ (q+1)/q)) (f : ℚ)) hb
    have he : (A-1)*((q+1)/q*(3*q*c/A)+f) =
        3*q*(((f : ℚ)+1)*((f+1)-1)/2) - c*(f+1)/A := by
      dsimp [A,c] at *
      field_simp [ne_of_gt hq, ne_of_gt ha]
      ring
    rw [add_comm (f : ℚ) _, add_comm (f : ℚ) _, he] at hu
    have hc : 0 ≤ c := by
      dsimp [c]
      cases f with
      | zero => norm_num
      | succ f => push_cast; nlinarith [sq_nonneg (f : ℚ), Nat.cast_nonneg (α := ℚ) f]
    have hterm : 0 ≤ c*(f+1)/A := by positivity
    dsimp [A] at hu
    constructor
    · linarith
    · intro hf
      have hf' : (2 : ℚ) ≤ f := by exact_mod_cast (show 2 ≤ f by omega)
      have hcp : 0 < c := by dsimp [c]; exact div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)
      have : 0 < c*(f+1)/A := by positivity
      linarith

theorem convertIneq (m f q : ℕ) (hm : 0 < m) (hf : f ≤ m) (hq : 2 ≤ q) :
    (q^(m-f)*(q+1)^f < q^m+(f+1)*q^(m-1)) ↔ R q f < q := by
  have hp : (0 : ℚ) < q := by exact_mod_cast (show 0 < q by omega)
  have he : (q : ℚ)^m = (q : ℚ)^(m-f)*q^f := by rw [← pow_add]; congr 1; omega
  have he' : (q : ℚ)^m = (q : ℚ)^(m-1)*q := by rw [← pow_succ]; congr 1; omega
  have hk : ((q : ℚ)^m) * (((q : ℚ)+1)/q)^f = (q : ℚ)^(m-f)*(q+1)^f := by
    rw [div_pow,he]; field_simp
  have hb : (q^(m-f)*(q+1)^f < q^m+(f+1)*q^(m-1)) ↔
      (q : ℚ)^(m-f)*(q+1)^f < (q : ℚ)^m+(f+1)*(q : ℚ)^(m-1) := by norm_cast
  rw [hb, ← hk]
  unfold R
  rw [he',mul_assoc]
  rw [mul_comm ((f : ℚ)+1), ← mul_add]
  rw [mul_lt_mul_iff_right₀ (by positivity)]
  constructor <;> intro h
  · nlinarith [mul_lt_mul_of_pos_left h hp]
  · apply lt_of_mul_lt_mul_left (a := (q : ℚ))
    · nlinarith
    · positivity

end PEqualNP.Outside.L_lib_1848_aux

theorem PEqualNP.Outside.L_lib_1848 :
∀ m d q : ℕ, d ≤ m → 2 ≤ q →
  ((∀ f ≤ d, q^(m - f) * (q + 1)^f < q^m + (f + 1) * q^(m - 1)) ↔
    d.choose 2 + d / 3 ≤ q) := by
  intro m d q hd hq
  by_cases hm : m = 0
  · subst m
    have : d = 0 := by omega
    subst d
    simp
  have hp : (0 : ℚ) < q := by exact_mod_cast (show 0 < q by omega)
  constructor
  · intro h
    have hlt := (PEqualNP.Outside.L_lib_1848_aux.convertIneq m d q (by omega) hd hq).mp (h d le_rfl)
    have lo := (PEqualNP.Outside.L_lib_1848_aux.low hp d).2
    by_contra! bad
    by_cases hs : d < 3
    · interval_cases d <;> norm_num [Nat.choose] at bad; omega
    let z : ℚ := (d/3 : ℕ)
    let c : ℚ := (d.choose 2 : ℕ)
    have hc : c = (d : ℚ)*(d-1)/2 := Nat.cast_choose_two ℚ d
    have hz : 1 ≤ z := by dsimp [z]; exact_mod_cast (show 1 ≤ d/3 by omega)
    have hd3 : 3*z ≤ (d : ℚ) := by dsimp [z]; exact_mod_cast (show 3*(d/3) ≤ d by omega)
    have hbad : (q : ℚ) ≤ c + z - 1 := by
      have hh : q + 1 ≤ d.choose 2 + d/3 := by omega
      have hv : (q : ℚ)+1 ≤ (d.choose 2 : ℕ) + ((d/3 : ℕ) : ℚ) := by exact_mod_cast hh
      dsimp [c,z]; linarith
    have hc0 : 0 ≤ c := by dsimp [c]; positivity
    have hprod := mul_nonneg (sub_nonneg.mpr hd3) (show 0 ≤ (d : ℚ)+3*z-1 by linarith)
    have hc3 : 3*(z-1)^2 ≤ c := by nlinarith [sq_nonneg (z-1),mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ z+3 by linarith)]
    have h1 := mul_le_mul_of_nonneg_right hbad (show 0 ≤ z-1 by linarith)
    have h2 := mul_le_mul_of_nonneg_left (show (q : ℚ)-c ≤ z-1 by linarith) hp.le
    have h3 := mul_le_mul_of_nonneg_left (show 3*(z-1)+1 ≤ (d : ℚ)-2 by linarith) hc0
    have hl : (q : ℚ)*c + c*(d-2)/3 ≤ q*PEqualNP.Outside.L_lib_1848_aux.R q d := by rw [hc]; linarith
    nlinarith [mul_lt_mul_of_pos_left hlt hp]
  · intro h f hf
    apply (PEqualNP.Outside.L_lib_1848_aux.convertIneq m f q (by omega) (by omega) hq).mpr
    by_cases hs : f < 3
    · have h0 : PEqualNP.Outside.L_lib_1848_aux.R q 0 = 0 := by simp [PEqualNP.Outside.L_lib_1848_aux.R]
      have h1 := PEqualNP.Outside.L_lib_1848_aux.step hp 0
      have h2 := PEqualNP.Outside.L_lib_1848_aux.step hp 1
      norm_num [h0] at h1
      norm_num [h1] at h2
      interval_cases f <;> simp [h0,h1,h2] <;> linarith [show (2 : ℚ) ≤ q by exact_mod_cast hq]
    have hm' : f.choose 2 ≤ d.choose 2 := Nat.choose_le_choose 2 hf
    have hc : ((f.choose 2 : ℕ) : ℚ) + (f/3 : ℕ) ≤ q := by exact_mod_cast (show f.choose 2 + f/3 ≤ q by omega)
    have hr : (f : ℚ)-2 ≤ 3*(f/3 : ℕ) := by
      have hh : (f : ℚ) ≤ 3*((f/3 : ℕ) : ℚ)+2 := by exact_mod_cast (show f ≤ 3*(f/3)+2 by omega)
      linarith
    have hc1 : (1 : ℚ) ≤ (f.choose 2 : ℕ) := by
      exact_mod_cast (show 1 ≤ f.choose 2 from Nat.choose_pos (by omega))
    have hu := (PEqualNP.Outside.L_lib_1848_aux.upper hp f (by linarith)).2 (by omega)
    rw [← Nat.cast_choose_two ℚ] at hu
    have hv := mul_le_mul_of_nonneg_left (show 3*((f.choose 2 : ℕ) : ℚ) ≤ 3*q-f+2 by linarith) hp.le
    by_contra! hn
    have ht := mul_le_mul_of_nonneg_left hn (show 0 ≤ 3*(q : ℚ)-f+2 by linarith)
    nlinarith
