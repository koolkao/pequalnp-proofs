import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1833_aux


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

theorem threshold :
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
    have hlt := (convertIneq m d q (by omega) hd hq).mp (h d le_rfl)
    have lo := (low hp d).2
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
    have hl : (q : ℚ)*c + c*(d-2)/3 ≤ q*R q d := by rw [hc]; linarith
    nlinarith [mul_lt_mul_of_pos_left hlt hp]
  · intro h f hf
    apply (convertIneq m f q (by omega) (by omega) hq).mpr
    by_cases hs : f < 3
    · have h0 : R q 0 = 0 := by simp [R]
      have h1 := step hp 0
      have h2 := step hp 1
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
    have hu := (upper hp f (by linarith)).2 (by omega)
    rw [← Nat.cast_choose_two ℚ] at hu
    have hv := mul_le_mul_of_nonneg_left (show 3*((f.choose 2 : ℕ) : ℚ) ≤ 3*q-f+2 by linarith) hp.le
    by_contra! hn
    have ht := mul_le_mul_of_nonneg_left hn (show 0 ≤ 3*(q : ℚ)-f+2 by linarith)
    nlinarith

theorem twice_even (n : Nat) (h : n % 2 = 0) : n = 2*(n/2) := by omega

theorem twice_odd (n : Nat) (h : n % 2 ≠ 0) : n = 2*(n/2)+1 := by omega

theorem thresh_le (n : Nat) : n.choose 2 + n/3 ≤ n.choose 2 + n := by omega

def boolDec : DecidableEq Bool := inferInstance

section
variable [dec : ∀ P : Prop, Decidable P]

abbrev V (p : Nat) := Fin p
abbrev W (p : Nat) := Finset (V p)
abbrev E (p : Nat) := V p × V p

def degree {p} (D : Finset (E p)) (i : V p) := (D.filter (fun e => e.1 = i ∨ e.2 = i)).card
def valid {p} (A : W p) (D : Finset (E p)) := ∀ i : V p, i ∉ A → degree D i % 2 = 0
def cnt {p} (F : Finset (E p)) (A : W p) (j : Nat) :=
  (F.powerset.filter (fun D => D.card = j ∧ valid A D)).card
def mass {p} (m q : Nat) (F : Finset (E p)) (X : W p) :=
  q^(m-F.card) * F.prod (fun e => if e.1 ∈ X ↔ e.2 ∈ X then q+1 else q-1)
def raw {p} (m q : Nat) (F : Finset (E p)) (A : W p) :=
  (Finset.univ.filter (fun X => A ⊆ X)).sum (mass m q F)
def spin {p} (Y : W p) (e : E p) : ℤ :=
  ∏ i ∈ Y, if e.1 = i ∨ e.2 = i then (-1:ℤ) else 1

theorem spin_pair {p} (Y : W p) (e : E p) (he : e.1 ≠ e.2) :
    spin Y e = (if e.1 ∈ Y ↔ e.2 ∈ Y then 1 else -1) := by
  have eq (i : V p) : (if e.1 = i ∨ e.2 = i then (-1:ℤ) else 1) =
      (if i = e.1 then -1 else 1)*(if i = e.2 then -1 else 1) := by
    by_cases h : i = e.1 <;> by_cases k : i = e.2 <;> simp_all [eq_comm]
  unfold spin
  simp_rw [eq]
  rw [Finset.prod_mul_distrib]
  by_cases h : e.1 ∈ Y <;> by_cases k : e.2 ∈ Y <;> simp [h,k]

theorem expansion {p m q} (hq : 2 ≤ q) (F : Finset (E p)) (hf : F.card ≤ m)
    (order : ∀ e ∈ F, e.1 < e.2) (Y : W p) :
    (mass m q F Yᶜ : ℤ) = ∑ D ∈ F.powerset, (q:ℤ)^(m-D.card)*∏ e ∈ D, spin Y e := by
  have he (e) (h : e ∈ F) : ((if e.1 ∈ Yᶜ ↔ e.2 ∈ Yᶜ then q+1 else q-1 : Nat) : ℤ) =
      (spin Y e + q) := by
    rw [spin_pair Y e (order _ h).ne]
    by_cases a : e.1 ∈ Y <;> by_cases b : e.2 ∈ Y <;> simp [a,b,Nat.cast_sub (show 1 ≤ q by (let _ : DecidableEq Bool := boolDec; omega))] <;> ring
  unfold mass
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_prod]
  rw [Finset.prod_congr rfl he,Finset.prod_add,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro D hD
  have hs := Finset.mem_powerset.mp hD
  rw [Finset.prod_const,Finset.card_sdiff_of_subset hs]
  have ha : m-D.card = m-F.card + (F.card-D.card) := by have := Finset.card_le_card hs; (let _ : DecidableEq Bool := boolDec; omega)
  rw [ha,pow_add]
  ring

theorem spin_sum {p} (A : W p) (D : Finset (E p)) :
    (∑ Y ∈ Aᶜ.powerset, ∏ e ∈ D, spin Y e) =
      if valid A D then (2:ℤ)^(p-A.card) else 0 := by
  have ex (Y : W p) : (∏ e ∈ D, spin Y e) = ∏ i ∈ Y, (-1:ℤ)^degree D i := by
    unfold spin
    rw [Finset.prod_comm]
    simp only [← Finset.prod_filter,Finset.prod_const,degree]
  simp_rw [ex]
  have hh := Finset.prod_add (fun i : V p => (-1:ℤ)^degree D i) (fun _ => 1) Aᶜ
  simp only [Finset.prod_const_one,mul_one] at hh
  rw [← hh]
  by_cases h : valid A D
  · rw [ite_eq_left h]
    have hz (i) (hi : i ∈ Aᶜ) : (-1:ℤ)^degree D i+1 = 2 := by
      have he := h i (Finset.mem_compl.mp hi)
      rw [twice_even _ he,pow_mul]
      norm_num
    rw [Finset.prod_congr rfl hz,Finset.prod_const, Finset.card_compl,Fintype.card_fin]
  · rw [ite_eq_right h]
    unfold valid at h
    push Not at h
    obtain ⟨i,hi,hodd⟩ := h
    apply Finset.prod_eq_zero (Finset.mem_compl.mpr hi)
    rw [twice_odd _ hodd,pow_succ,pow_mul]
    norm_num

theorem raw_eq {p m q} (hq : 2 ≤ q) (F : Finset (E p)) (hf : F.card ≤ m)
    (order : ∀ e ∈ F, e.1 < e.2) (A : W p) :
    raw m q F A = 2^(p-A.card)*∑ D ∈ F.powerset.filter (valid A), q^(m-D.card) := by
  apply Int.ofNat_inj.mp
  unfold raw
  push_cast
  have bij : ∑ X ∈ Finset.univ.filter (fun X : W p => A ⊆ X), (mass m q F X : ℤ) =
      ∑ Y ∈ Aᶜ.powerset, (mass m q F Yᶜ : ℤ) := by
    refine Finset.sum_bij' (fun X _ => Xᶜ) (fun Y _ => Yᶜ) ?_ ?_ ?_ ?_ ?_
    · intro X hx; simpa using (Finset.mem_filter.mp hx).2
    · intro Y hy; apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _,?_⟩; intro x hx; apply Finset.mem_compl.mpr; intro hk; exact (Finset.mem_compl.mp ((Finset.mem_powerset.mp hy) hk)) hx
    · intros; simp
    · intros; simp
    · intros; simp
  rw [bij]
  simp_rw [expansion hq F hf order]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,spin_sum]
  rw [Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro D hD
  split_ifs <;> ring

theorem group {p m q} (F : Finset (E p)) (hf : F.card ≤ m) (A : W p) :
    (∑ D ∈ F.powerset.filter (valid A), q^(m-D.card)) =
      (Finset.range (m+1)).sum (fun j => cnt F A j * q^(m-j)) := by
  let S := F.powerset.filter (valid A)
  have huv (D : Finset (E p)) (hD : D ∈ S) : D.card ∈ Finset.range (m+1) := by
    have hh := Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hD).1)
    simp only [Finset.mem_range]; (let _ : DecidableEq Bool := boolDec; omega)
  rw [← Finset.sum_fiberwise_of_maps_to huv]
  apply Finset.sum_congr rfl
  intro j hj
  have he : S.filter (fun D => D.card = j) = F.powerset.filter (fun D => D.card = j ∧ valid A D) := by
    ext D; simp [S,and_comm,and_left_comm]
  rw [show (∑ D ∈ S.filter (fun D => D.card = j), q^(m-D.card)) =
      ∑ _D ∈ S.filter (fun D => D.card = j), q^(m-j) from Finset.sum_congr rfl (fun D hD => by rw [(Finset.mem_filter.mp hD).2])]
  simp [he,cnt]

theorem singleton_valid {p} (A : W p) (e : E p) : valid A {e} ↔ e.1 ∈ A ∧ e.2 ∈ A := by
  constructor
  · intro h
    constructor
    · by_contra hn
      simpa [degree,Finset.filter_singleton] using h _ hn
    · by_contra hn
      simpa [degree,Finset.filter_singleton] using h _ hn
  · rintro ⟨hl,hr⟩ i hi
    have h1 : e.1 ≠ i := fun h => hi (h ▸ hl)
    have h2 : e.2 ≠ i := fun h => hi (h ▸ hr)
    simp [degree,Finset.filter_singleton,h1,h2]

theorem sum_01 {p m q} (F : Finset (E p)) (A : W p) :
    let S := F.powerset.filter (valid A)
    let K := F.filter (fun e => e.1 ∈ A ∧ e.2 ∈ A)
    (∑ D ∈ S, q^(m-D.card)) = q^m + K.card*q^(m-1) +
      ∑ D ∈ S.filter (fun D => 2 ≤ D.card), q^(m-D.card) := by
  intro S K
  have split (D : Finset (E p)) : q^(m-D.card) = (if D = ∅ then q^m else 0) +
      (if D.card = 1 then q^(m-1) else 0) + (if 2 ≤ D.card then q^(m-D.card) else 0) := by
    by_cases he : D = ∅
    · simp [he]
    · have hp := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
      by_cases ho : D.card = 1 <;> simp [he,ho,show 2 ≤ D.card ↔ D.card ≠ 1 by (let _ : DecidableEq Bool := boolDec; omega)]
  have h0 : ∅ ∈ S := by simp [S,valid,degree]
  have he : S.filter (fun D => D.card = 1) = K.image (fun e => {e}) := by
    ext D
    simp only [Finset.mem_filter,Finset.mem_image]
    constructor
    · rintro ⟨hD,h1⟩
      obtain ⟨e,rfl⟩ := Finset.card_eq_one.mp h1
      obtain ⟨he,hv⟩ := Finset.mem_filter.mp hD
      exact ⟨e,Finset.mem_filter.mpr ⟨by simpa using he,(singleton_valid A e).mp hv⟩,rfl⟩
    · rintro ⟨e,he,rfl⟩
      obtain ⟨hf,hA⟩ := Finset.mem_filter.mp he
      exact ⟨Finset.mem_filter.mpr ⟨by simpa using hf,(singleton_valid A e).mpr hA⟩,Finset.card_singleton _⟩
  conv_lhs => arg 2; ext D; rw [split D]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter]
  have hz : S.filter (fun a => a = ∅) = {∅} := by ext; simp; rintro rfl; exact h0
  have inj : Function.Injective (fun e : E p => ({e} : Finset (E p))) := by intro a b hab; simpa using hab
  simp [he,hz,Finset.card_image_of_injective _ inj]

end

def polyN (q : Nat) (c : Nat → Nat) (m : Nat) := (Finset.range (m+1)).sum (fun j => c j*q^(m-j))

theorem digit {q : Nat} (hq : 0 < q) (c : Nat → Nat) (hc : ∀ j, c j < q) (m j : Nat) (hj : j ≤ m) :
    (polyN q c m / q^(m-j)) % q = c j := by
  induction m with
  | zero =>
    obtain rfl : j = 0 := by (let _ : DecidableEq Bool := boolDec; omega)
    simp [polyN,Nat.mod_eq_of_lt (hc 0)]
  | succ m ih =>
    have step : polyN q c (m+1) = c (m+1) + q*polyN q c m := by
      unfold polyN
      rw [Finset.sum_range_succ,Finset.mul_sum]
      simp only [Nat.sub_self,pow_zero,mul_one]
      rw [add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      have hh : m+1-k = (m-k)+1 := by have := Finset.mem_range.mp hk; (let _ : DecidableEq Bool := boolDec; omega)
      rw [hh,pow_succ]; ring
    rw [step]
    rcases eq_or_lt_of_le hj with rfl | h
    · simp [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hc _)]
    · have hj' : j ≤ m := by (let _ : DecidableEq Bool := boolDec; omega)
      have he : m+1-j = (m-j)+1 := by (let _ : DecidableEq Bool := boolDec; omega)
      rw [he,pow_succ', ← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ hq,Nat.div_eq_of_lt (hc _),zero_add]
      exact ih hj'


end PEqualNP.Outside.L_lib_1833_aux


theorem PEqualNP.Outside.L_lib_1833 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (p q : Nat), 2 ≤ q →
let V := Fin p
let Mask := Finset V
let Edge := V × V
let E := (Finset.univ : Finset Edge).filter (fun e => e.1 < e.2)
∀ M : Finset Edge, M ⊆ E → M.Nonempty →
let m := M.card
let mass := fun (F : Finset Edge) (X : Mask) =>
  q^(m-F.card) * F.prod (fun e => if (e.1 ∈ X ↔ e.2 ∈ X) then q+1 else q-1)
let raw := fun (F : Finset Edge) (A : Mask) => (Finset.univ.filter (fun X => A ⊆ X)).sum (mass F)
let norm := fun (F : Finset Edge) (A : Mask) => raw F A / 2^(p-A.card)
let cnt := fun (F : Finset Edge) (A : Mask) (j : Nat) =>
  (F.powerset.filter (fun D => D.card = j ∧ ∀ i : V, i ∉ A →
    (D.filter (fun e => e.1 = i ∨ e.2 = i)).card % 2 = 0)).card
let good := (q+1)^m < q^m + (m+1)*q^(m-1)
(∀ F ⊆ M, ∀ A : Mask, raw F A =
  2^(p-A.card) * (Finset.range (m+1)).sum (fun j => cnt F A j * q^(m-j))) ∧
((∀ F ⊆ M, ∀ A : Mask,
  norm F A / q^(m-1) - q = (F.filter (fun e => e.1 ∈ A ∧ e.2 ∈ A)).card) ↔ good) ∧
(2 ≤ m → good → Nat.choose m 2 < q) ∧
(Nat.choose m 2 + m ≤ q → good) ∧
(2^m < q → ∀ F ⊆ M, ∀ (A : Mask) (j : Nat), j ≤ m →
  (norm F A / q^(m-j)) % q = cnt F A j) := by
  let _ : ∀ P : Prop, Decidable P := Classical.propDecidable
  dsimp only
  intro p q hq M hM hn
  let m := M.card
  have hm : 0 < m := Finset.card_pos.mpr hn
  let base := q^(m-1)
  have hb : 0 < base := pow_pos (by (let _ : DecidableEq Bool := PEqualNP.Outside.L_lib_1833_aux.boolDec; omega)) _
  have eqbase : q^m = q*base := by dsimp [base]; rw [← pow_succ']; congr 1; (let _ : DecidableEq Bool := PEqualNP.Outside.L_lib_1833_aux.boolDec; omega)
  let norm (F : Finset (Fin p × Fin p)) (A : Finset (Fin p)) := PEqualNP.Outside.L_lib_1833_aux.raw m q F A / 2^(p-A.card)
  let rem (F : Finset (Fin p × Fin p)) (A : Finset (Fin p)) :=
    (F.powerset.filter (fun D => PEqualNP.Outside.L_lib_1833_aux.valid A D ∧ 2 ≤ D.card)).sum (fun D => q^(m-D.card))
  let cnt1 (F : Finset (Fin p × Fin p)) (A : Finset (Fin p)) := (F.filter (fun e => e.1 ∈ A ∧ e.2 ∈ A)).card
  have hraw (F) (hf : F ⊆ M) (A) := PEqualNP.Outside.L_lib_1833_aux.raw_eq hq F (Finset.card_le_card hf) (fun e he => (Finset.mem_filter.mp (hM (hf he))).2) A
  have normS (F) (hf : F ⊆ M) (A) : norm F A = ∑ D ∈ F.powerset.filter (PEqualNP.Outside.L_lib_1833_aux.valid A), q^(m-D.card) := by
    dsimp [norm]; rw [hraw F hf]; exact Nat.mul_div_cancel_left _ (by positivity)
  have rep (F) (hf : F ⊆ M) (A) : norm F A = (q+cnt1 F A)*base+rem F A := by
    rw [normS F hf,PEqualNP.Outside.L_lib_1833_aux.sum_01,eqbase,add_mul]
    simp [cnt1,rem,base,Finset.filter_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext; simp
  have full : norm M Finset.univ = (q+1)^m := by
    simp [norm,PEqualNP.Outside.L_lib_1833_aux.raw,m,Finset.univ_subset_iff]
    have hs : Finset.univ.filter (fun x : Finset (Fin p) => x = Finset.univ) = {Finset.univ} := by ext; simp
    rw [hs]; simp [PEqualNP.Outside.L_lib_1833_aux.mass]
  have countfull : cnt1 M Finset.univ = m := by simp [cnt1,m]
  have scale (F) (hf : F ⊆ M) (A) : rem F A ≤ rem M Finset.univ := by
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (by intros; (let _ : DecidableEq Bool := PEqualNP.Outside.L_lib_1833_aux.boolDec; omega))
    intro D hD
    obtain ⟨hs,_,hd⟩ := Finset.mem_filter.mp hD
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hs).trans hf),by simp [PEqualNP.Outside.L_lib_1833_aux.valid],hd⟩
  have fullrep := rep M (fun _ h => h) Finset.univ
  rw [full,countfull] at fullrep
  constructor
  · intro F hf A
    change PEqualNP.Outside.L_lib_1833_aux.raw m q F A = 2^(p-A.card)*∑ j ∈ Finset.range (m+1),PEqualNP.Outside.L_lib_1833_aux.cnt F A j*q^(m-j)
    rw [hraw F hf,PEqualNP.Outside.L_lib_1833_aux.group F (Finset.card_le_card hf)]
  constructor
  · constructor
    · intro h
      have hh := h M (fun _ h => h) Finset.univ
      change norm M Finset.univ / base - q = cnt1 M Finset.univ at hh
      rw [full,countfull] at hh
      have hq' : (q+1)^m/base < q+m+1 := by (let _ : DecidableEq Bool := PEqualNP.Outside.L_lib_1833_aux.boolDec; omega)
      have he := (Nat.div_lt_iff_lt_mul hb).mp hq'
      change (q+1)^m < q^m+(m+1)*base
      rw [eqbase]; nlinarith
    · intro h F hf A
      change norm F A / base - q = cnt1 F A
      rw [rep F hf A,Nat.mul_comm (q+cnt1 F A),Nat.mul_add_div hb]
      have hrem : rem F A < base := by
        change (q+1)^m < q^m+(m+1)*base at h
        rw [eqbase] at h
        nlinarith [scale F hf A]
      rw [Nat.div_eq_of_lt hrem]; (let _ : DecidableEq Bool := PEqualNP.Outside.L_lib_1833_aux.boolDec; omega)
  constructor
  · intro h2 h
    have hp : (0:ℚ) < q := by exact_mod_cast (show 0 < q by (let _ : DecidableEq Bool := PEqualNP.Outside.L_lib_1833_aux.boolDec; omega))
    have he := (PEqualNP.Outside.L_lib_1833_aux.convertIneq m m q hm le_rfl hq).mp (by simpa using h)
    have hl := (PEqualNP.Outside.L_lib_1833_aux.low hp m).1
    have hc := Nat.cast_choose_two ℚ m
    exact_mod_cast (show ((m.choose 2 : ℕ):ℚ) < q by linarith)
  constructor
  · intro h
    change m.choose 2 + m ≤ q at h
    have hh := (PEqualNP.Outside.L_lib_1833_aux.threshold m m q le_rfl hq).mpr ((PEqualNP.Outside.L_lib_1833_aux.thresh_le m).trans h) m le_rfl
    simpa using hh
  · intro h F hf A j hj
    change (norm F A / q^(m-j)) % q = PEqualNP.Outside.L_lib_1833_aux.cnt F A j
    rw [normS F hf,PEqualNP.Outside.L_lib_1833_aux.group F (Finset.card_le_card hf)]
    apply PEqualNP.Outside.L_lib_1833_aux.digit (by (let _ : DecidableEq Bool := PEqualNP.Outside.L_lib_1833_aux.boolDec; omega)) _ _ m j hj
    intro k
    have hc := Finset.card_le_card (Finset.filter_subset (fun D => D.card = k ∧ PEqualNP.Outside.L_lib_1833_aux.valid A D) F.powerset)
    rw [Finset.card_powerset] at hc
    exact lt_of_le_of_lt hc (lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (Finset.card_le_card hf)) h)
