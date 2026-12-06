import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25577

private abbrev Word (t : ℕ) := Fin (2 ^ t)
private def flip {t : ℕ} (x : Word t) (p : Fin t) : Word t :=
  ⟨x.val ^^^ (2 ^ p.val), Nat.xor_lt_two_pow x.isLt (Nat.pow_lt_pow_right (by decide) p.isLt)⟩

private theorem flip_invol {t : ℕ} (x : Word t) (p : Fin t) : flip (flip x p) p = x := by
  apply Fin.ext
  exact Nat.xor_xor_cancel_right _ _

private theorem flip_bit {t : ℕ} (x : Word t) (p : Fin t) (i : ℕ) :
    (flip x p).val.testBit i = (x.val.testBit i ^^ decide (p.val = i)) := by
  simp [flip, Nat.testBit_xor, Nat.testBit_two_pow]

private theorem bit_sum {n : ℕ} (a b c d : Fin n → Bool)
    (h : ∀ i, (a i).toNat + (b i).toNat = (c i).toNat + (d i).toNat) :
    Nat.ofBits a + Nat.ofBits b = Nat.ofBits c + Nat.ofBits d := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Nat.ofBits_succ]
    have hs := ih (a ∘ Fin.succ) (b ∘ Fin.succ) (c ∘ Fin.succ) (d ∘ Fin.succ) (fun i => h i.succ)
    have hz := h 0
    omega

private theorem flip_sum {t : ℕ} (x y : Word t) (p : Fin t)
    (h : x.val.testBit p ≠ y.val.testBit p) :
    (flip x p).val + (flip y p).val = x.val + y.val := by
  have rep (v : Word t) : Nat.ofBits (fun i : Fin t => v.val.testBit i) = v.val := by
    rw [Nat.ofBits_testBit, Nat.mod_eq_of_lt v.isLt]
  rw [← rep (flip x p), ← rep (flip y p), ← rep x, ← rep y]
  apply bit_sum
  intro i
  rw [flip_bit, flip_bit]
  by_cases hp : p.val = i.val
  · obtain rfl : p = i := Fin.ext hp
    simp only [decide_true, Bool.xor_true]
    cases hx : x.val.testBit p <;> cases hy : y.val.testBit p <;> simp_all
  · simp [hp]

private def joinWord {t s : ℕ} (x : Word t) (u : Word s) := x.val + 2 ^ t * u.val

private theorem join_lt {t s : ℕ} (x : Word t) (u : Word s) : joinWord x u < 2 ^ (t+s) := by
  rw [pow_add]
  unfold joinWord
  calc
    _ < 2 ^ t * (u.val + 1) := by rw [Nat.mul_succ]; have := x.isLt; omega
    _ ≤ _ := Nat.mul_le_mul_left _ u.isLt

private theorem join_bit {t s : ℕ} (x : Word t) (u : Word s) (i : ℕ) :
    (joinWord x u).testBit i = if i < t then x.val.testBit i else u.val.testBit (i-t) := by
  rw [joinWord, Nat.add_comm, Nat.testBit_two_pow_mul_add _ x.isLt]

private theorem join_flip_lo {t s : ℕ} (x : Word t) (u : Word s) (p : Fin t) :
    joinWord x u ^^^ (2 ^ p.val) = joinWord (flip x p) u := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor, Nat.testBit_two_pow, join_bit, flip_bit]
  split_ifs with h
  · rfl
  · have hn : p.val ≠ i := by have := p.isLt; omega
    simp [hn]

private theorem join_flip_hi {t s : ℕ} (x : Word t) (u : Word s) (p : Fin s) :
    joinWord x u ^^^ (2 ^ (t+p.val)) = joinWord x (flip u p) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor, Nat.testBit_two_pow, join_bit, flip_bit]
  split_ifs with h
  · have hn : t+p.val ≠ i := by omega
    simp [hn]
  · simp only [show (t+p.val = i) ↔ (p.val = i-t) by omega]

private def weight (k a b : ℕ) :=
  ((Finset.range k).filter (fun q => Nat.testBit (a ^^^ b) q = true)).card

private def signAt (k a b : ℕ) := (-1 : ℂ) ^ weight k a b

private theorem sign_sq (k a b : ℕ) : signAt k a b * signAt k a b = 1 := by
  unfold signAt
  rw [← mul_pow]
  norm_num

private theorem diff_lo {t s : ℕ} (x y : Word t) (u v : Word s) {i : ℕ} (hi : i < t) :
    ((joinWord x u) ^^^ (joinWord y v)).testBit i = (x.val ^^^ y.val).testBit i := by
  simp [Nat.testBit_xor, join_bit, hi]

private theorem diff_hi {t s : ℕ} (x y : Word t) (u v : Word s) (i : ℕ) :
    ((joinWord x u) ^^^ (joinWord y v)).testBit (t+i) = (u.val ^^^ v.val).testBit i := by
  simp [Nat.testBit_xor, join_bit]

private theorem weight_lo {t s : ℕ} (x y : Word t) (u v : Word s) {k : ℕ} (hk : k ≤ t) :
    weight k (joinWord x u) (joinWord y v) = weight k x y := by
  unfold weight
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  by_cases h : i < k
  · rw [diff_lo _ _ _ _ (by omega : i < t)]
  · simp [h]

private theorem sign_hi {t s : ℕ} (x y : Word t) (u v : Word s) (k : ℕ) :
    signAt (t+k) (joinWord x u) (joinWord y v) = signAt t x y * signAt k u v := by
  unfold signAt
  rw [← pow_add]
  congr 1
  rw [← weight_lo x y u v (Nat.le_refl t)]
  simp only [weight, Finset.card_filter, Finset.sum_range_add, diff_hi]

private def coeff (p a b : ℕ) : ℂ :=
  if (a ^^^ b).testBit p then signAt p a b else 0

private def entry (G : ℕ → ℂ) (a b p : ℕ) :=
  coeff p a b * G (a ^^^ (2 ^ p)) * G (b ^^^ (2 ^ p))

private def columns {t s : ℕ} (G : ℕ → ℂ) (u : Word s) (x : Word t) := G (joinWord x u)

private def space (t s : ℕ) (G : ℕ → ℂ) :=
  Submodule.span ℂ (Set.range (columns (t := t) (s := s) G))

private def mix {t : ℕ} (y : Word t) (f g : Word t → ℂ) (x : Word t) :=
  signAt t x y * ∑ p : Fin t, coeff p x y * f (flip x p) * g (flip y p)

private theorem split_sum {t s : ℕ} {G : ℕ → ℂ}
    (h : ∀ a b, a < 2 ^ (t+s) → b < 2 ^ (t+s) →
      ∑ p ∈ Finset.range (t+s), entry G a b p = 0)
    (x y : Word t) (u v : Word s) :
    mix y (columns G u) (columns G v) x =
      -(∑ p : Fin s, coeff p u v * columns G (flip u p) x * columns G (flip v p) y) := by
  have hh := h _ _ (join_lt x u) (join_lt y v)
  rw [Finset.sum_range_add, ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range] at hh
  have lo (p : Fin t) : entry G (joinWord x u) (joinWord y v) p =
      coeff p x y * columns G u (flip x p) * columns G v (flip y p) := by
    simp only [entry, coeff, diff_lo x y u v p.isLt, signAt, weight_lo x y u v p.isLt.le,
      join_flip_lo, columns]
  have hi (p : Fin s) : entry G (joinWord x u) (joinWord y v) (t+p.val) =
      signAt t x y * (coeff p u v * columns G (flip u p) x * columns G (flip v p) y) := by
    simp only [entry, coeff, diff_hi, sign_hi, join_flip_hi, columns]
    split <;> ring
  simp_rw [lo, hi] at hh
  rw [← Finset.mul_sum] at hh
  have hh' := congrArg (fun z : ℂ => signAt t x y * z) hh
  rw [mul_add, ← mul_assoc, sign_sq, one_mul, mul_zero] at hh'
  exact eq_neg_of_add_eq_zero_left hh'

private theorem mix_columns {t s : ℕ} {G : ℕ → ℂ}
    (h : ∀ a b, a < 2 ^ (t+s) → b < 2 ^ (t+s) →
      ∑ p ∈ Finset.range (t+s), entry G a b p = 0)
    (y : Word t) (u v : Word s) : mix y (columns G u) (columns G v) ∈ space t s G := by
  have he : mix y (columns G u) (columns G v) =
      -(∑ p : Fin s, (coeff p u v * columns G (flip v p) y) • columns G (flip u p)) := by
    funext x
    rw [split_sum h]
    simp only [Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [he]
  apply Submodule.neg_mem
  apply Submodule.sum_mem
  intro p _
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

private theorem mix_add_l {t : ℕ} (y : Word t) (f g b : Word t → ℂ) :
    mix y (f+g) b = mix y f b + mix y g b := by
  funext x
  simp [mix, mul_add, add_mul, Finset.sum_add_distrib]

private theorem mix_add_r {t : ℕ} (y : Word t) (f a b : Word t → ℂ) :
    mix y f (a+b) = mix y f a + mix y f b := by
  funext x
  simp [mix, mul_add, Finset.sum_add_distrib]

private theorem mix_smul_l {t : ℕ} (y : Word t) (c : ℂ) (f g : Word t → ℂ) :
    mix y (c • f) g = c • mix y f g := by
  funext x
  simp only [mix, Pi.smul_apply, smul_eq_mul]
  rw [mul_left_comm c, Finset.mul_sum _ _ c]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  ring

private theorem mix_smul_r {t : ℕ} (y : Word t) (c : ℂ) (f g : Word t → ℂ) :
    mix y f (c • g) = c • mix y f g := by
  funext x
  simp only [mix, Pi.smul_apply, smul_eq_mul]
  rw [mul_left_comm c, Finset.mul_sum _ _ c]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  ring

private theorem mix_mem {t s : ℕ} {G : ℕ → ℂ}
    (h : ∀ a b, a < 2 ^ (t+s) → b < 2 ^ (t+s) →
      ∑ p ∈ Finset.range (t+s), entry G a b p = 0)
    (y : Word t) {f g : Word t → ℂ} (hf : f ∈ space t s G) (hg : g ∈ space t s G) :
    mix y f g ∈ space t s G := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨u, rfl⟩ := hf
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨v, rfl⟩ := hg
      exact mix_columns h y u v
    | zero =>
      rw [show mix y (columns G u) 0 = 0 by funext x; simp [mix]]
      exact (space t s G).zero_mem
    | add a b _ _ ha hb => rw [mix_add_r]; exact (space t s G).add_mem ha hb
    | smul c b _ hb => rw [mix_smul_r]; exact (space t s G).smul_mem c hb
  | zero =>
    rw [show mix y 0 g = 0 by funext x; simp [mix]]
    exact (space t s G).zero_mem
  | add a b _ _ ha hb => rw [mix_add_l]; exact (space t s G).add_mem ha hb
  | smul c b _ hb => rw [mix_smul_l]; exact (space t s G).smul_mem c hb

private def leads {n : ℕ} (W : Submodule ℂ (Fin n → ℂ)) (a : Fin n) : Prop :=
  ∃ f ∈ W, f a ≠ 0 ∧ ∀ x, x < a → f x = 0

private theorem bit_diff (x y p : ℕ) :
    (x ^^^ y).testBit p = true ↔ x.testBit p ≠ y.testBit p := by
  rw [Nat.testBit_xor]
  cases x.testBit p <;> cases y.testBit p <;> decide

private theorem flip_distinct {t : ℕ} (a : Word t) {p q : Fin t} (hpq : q ≠ p) :
    flip (flip a p) q ≠ a := by
  intro h
  have hb := congrArg (fun z : Word t => z.val.testBit p.val) h
  have hn : q.val ≠ p.val := fun e => hpq (Fin.ext e)
  simp only [flip_bit, hn, decide_false, Bool.xor_false, decide_true, Bool.xor_true] at hb
  cases a.val.testBit p.val <;> simp_all

private theorem lead_exchange {t : ℕ} {W : Submodule ℂ (Word t → ℂ)}
    (hm : ∀ y, ∀ f ∈ W, ∀ g ∈ W, mix y f g ∈ W)
    {a b : Word t} (ha : leads W a) (hb : leads W b) (p : Fin t)
    (hd : a.val.testBit p ≠ b.val.testBit p) : leads W (flip a p) := by
  obtain ⟨f, hf, hfa, hfl⟩ := ha
  obtain ⟨g, hg, hgb, hgl⟩ := hb
  let u := flip a p
  let v := flip b p
  have hs : u.val + v.val = a.val + b.val := flip_sum _ _ _ hd
  have huv : u.val.testBit p ≠ v.val.testBit p := by
    simpa [u, v, flip_bit] using hd
  let term (x : Word t) (q : Fin t) := coeff q x v * f (flip x q) * g (flip v q)
  have bounds (x : Word t) (q : Fin t) (hz : term x q ≠ 0) :
      a.val ≤ (flip x q).val ∧ b.val ≤ (flip v q).val ∧
      (flip x q).val + (flip v q).val = x.val + v.val := by
    have hc : (x.val ^^^ v.val).testBit q = true := by
      by_contra hh
      apply hz
      unfold term coeff
      rw [ite_eq_right hh, zero_mul, zero_mul]
    refine ⟨?_, ?_, flip_sum _ _ _ ((bit_diff ..).mp hc)⟩
    · by_contra hh
      have he := hfl (flip x q) (by exact Nat.lt_of_not_ge hh)
      simp [term, he] at hz
    · by_contra hh
      have he := hgl (flip v q) (by exact Nat.lt_of_not_ge hh)
      simp [term, he] at hz
  refine ⟨mix v f g, hm _ _ hf _ hg, ?_, ?_⟩
  · change signAt t u v * (∑ q, term u q) ≠ 0
    rw [Finset.sum_eq_single p]
    · have hsign (k x y : ℕ) : signAt k x y ≠ 0 := pow_ne_zero _ (by norm_num : (-1 : ℂ) ≠ 0)
      unfold term coeff
      rw [ite_eq_left ((bit_diff _ _ _).mpr huv)]
      change signAt t u v * (signAt p u v * f (flip (flip a p) p) * g (flip (flip b p) p)) ≠ 0
      rw [flip_invol, flip_invol]
      exact mul_ne_zero (hsign _ _ _) (mul_ne_zero (mul_ne_zero (hsign _ _ _) hfa) hgb)
    · intro q _ hq
      by_contra hz
      obtain ⟨h₁,h₂,h₃⟩ := bounds u q hz
      apply flip_distinct a hq
      apply Fin.ext
      change (flip u q).val = a.val
      omega
    · simp
  · intro x hx
    change signAt t x v * (∑ q, term x q) = 0
    suffices ∑ q, term x q = 0 by rw [this, mul_zero]
    apply Finset.sum_eq_zero
    intro q _
    by_contra hz
    obtain ⟨h₁,h₂,h₃⟩ := bounds x q hz
    change x.val < u.val at hx
    omega

private theorem cube_card {t : ℕ} (S : Finset (Word t))
    (h : ∀ a ∈ S, ∀ b ∈ S, ∀ p : Fin t, a.val.testBit p ≠ b.val.testBit p → flip a p ∈ S) :
    S.card = 0 ∨ ∃ e : ℕ, S.card = 2 ^ e := by
  classical
  induction S using Finset.strongInductionOn
  rename_i S ih
  
  by_cases hz : S.card = 0
  · exact Or.inl hz
  right
  by_cases ho : S.card ≤ 1
  · exact ⟨0, by omega⟩
  have hn := mt Finset.card_le_one.mpr ho
  push Not at hn
  obtain ⟨a, ha, b, hb, hab⟩ := hn
  obtain ⟨i, hi⟩ := Nat.exists_testBit_ne_of_ne (show a.val ≠ b.val from fun e => hab (Fin.ext e))
  have hit : i < t := by
    by_contra! hh
    have bound (x : Word t) : x.val < 2 ^ i := x.isLt.trans_le (Nat.pow_le_pow_right (by decide) hh)
    exact hi ((Nat.testBit_lt_two_pow (bound a)).trans (Nat.testBit_lt_two_pow (bound b)).symm)
  let p : Fin t := ⟨i, hit⟩
  let P (x : Word t) := x.val.testBit i = a.val.testBit i
  let A := S.filter P
  let B := S.filter (fun x => ¬P x)
  have haA : a ∈ A := Finset.mem_filter.mpr ⟨ha, rfl⟩
  have toggle (x : Word t) : P (flip x p) ↔ ¬P x := by
    simp only [P, flip_bit, p, decide_true, Bool.xor_true]
    cases x.val.testBit i <;> cases a.val.testBit i <;> decide
  have stab (x : Word t) (hx : x ∈ S) : flip x p ∈ S := by
    by_cases hp : P x
    · exact h x hx b hb p (by change x.val.testBit i ≠ b.val.testBit i; unfold P at hp; rwa [hp])
    · exact h x hx a ha p hp
  have size : A.card = B.card := by
    apply Finset.card_bij (fun x _ => flip x p)
    · intro x hx
      obtain ⟨hs, hp⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨stab x hs, fun hn => (toggle x).mp hn hp⟩
    · intro x _ y _ e
      simpa only [flip_invol] using congrArg (fun z => flip z p) e
    · intro y hy
      obtain ⟨hs, hp⟩ := Finset.mem_filter.mp hy
      exact ⟨flip y p, Finset.mem_filter.mpr ⟨stab y hs, (toggle y).mpr hp⟩, flip_invol y p⟩
  have ss : A ⊂ S := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset .., ?_⟩
    intro he
    have hb' : b ∈ A := he ▸ hb
    exact hi (Finset.mem_filter.mp hb').2.symm
  have hc : ∀ x ∈ A, ∀ y ∈ A, ∀ q : Fin t, x.val.testBit q ≠ y.val.testBit q → flip x q ∈ A := by
    intro x hx y hy q hd
    obtain ⟨hxS,hxP⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyS,hyP⟩ := Finset.mem_filter.mp hy
    refine Finset.mem_filter.mpr ⟨h x hxS y hyS q hd, ?_⟩
    have hqi : q.val ≠ i := by
      intro he
      rw [he] at hd
      exact hd (hxP.trans hyP.symm)
    simpa only [P, flip_bit, hqi, decide_false, Bool.xor_false] using hxP
  have hpos := Finset.card_pos.mpr ⟨a, haA⟩
  obtain hz' | ⟨e, he⟩ := ih A ss hc
  · omega
  · have sum : A.card + B.card = S.card := Finset.card_filter_add_card_filter_not P
    exact ⟨e+1, by rw [pow_succ]; omega⟩

private def vanish {n : ℕ} (W : Submodule ℂ (Fin n → ℂ)) (k : ℕ) : Submodule ℂ (Fin n → ℂ)  :=
  { add_mem' := by
      rintro f g ⟨hf,h⟩ ⟨hg,h'⟩
      exact ⟨W.add_mem hf hg, fun i hi => by simp [h i hi, h' i hi]⟩
    carrier := {f | f ∈ W ∧ ∀ i : Fin n, i.val < k → f i = 0}
    zero_mem' := ⟨W.zero_mem, fun _ _ => rfl⟩
    smul_mem' := by
      rintro c f ⟨hf,h⟩
      exact ⟨W.smul_mem c hf, fun i hi => by simp [h i hi]⟩ }

open Classical in
private theorem dim_step {n : ℕ} (W : Submodule ℂ (Fin n → ℂ)) (i : Fin n) :
    Module.finrank ℂ (vanish W (i.val+1)) + (if leads W i then 1 else 0) =
      Module.finrank ℂ (vanish W i.val) := by
  classical
  let V := vanish W i.val
  let ev : V →ₗ[ℂ] ℂ := (LinearMap.proj i).comp V.subtype
  have hk : ev.ker.map V.subtype = vanish W (i.val+1) := by
    ext f
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hvz : v.val i = 0 := hv
      refine ⟨v.property.1, ?_⟩
      intro j hj
      by_cases hj' : j.val = i.val
      · change v.val j = 0
        rw [Fin.ext hj']
        exact hvz
      · exact v.property.2 j (by omega)
    · rintro ⟨hf,h⟩
      exact ⟨⟨f, hf, fun j hj => h j (by omega)⟩, h i (by omega), rfl⟩
  have hdim := ev.finrank_range_add_finrank_ker
  rw [← Submodule.finrank_map_subtype_eq V ev.ker, hk] at hdim
  rw [add_comm]
  by_cases h : leads W i
  · obtain ⟨f,hf,hfi,hfl⟩ := h
    have full : ev.range = ⊤ := by
      apply LinearMap.range_eq_top.mpr
      intro z
      refine ⟨(z / f i) • (⟨f, hf, hfl⟩ : V), ?_⟩
      change (z / f i) * f i = z
      exact div_mul_cancel₀ _ hfi
    rw [full] at hdim
    rw [ite_eq_left (show leads W i from ⟨f,hf,hfi,hfl⟩)]
    simpa using hdim
  · have zero : ev.range = ⊥ := by
      apply eq_bot_iff.mpr
      rintro _ ⟨v, rfl⟩
      change v.val i = 0
      by_contra hv
      exact h ⟨v.val,v.property.1,hv,v.property.2⟩
    rw [zero] at hdim
    simpa [h] using hdim

private theorem rank_pivots {n : ℕ} (W : Submodule ℂ (Fin n → ℂ)) (S : Finset (Fin n))
    (hs : ∀ i, i ∈ S ↔ leads W i) : Module.finrank ℂ W = S.card := by
  classical
  let step (j : ℕ) : ℕ := if h : j < n then if (⟨j,h⟩ : Fin n) ∈ S then 1 else 0 else 0
  have hsum (k : ℕ) (hk : k ≤ n) :
      Module.finrank ℂ (vanish W k) + ∑ j ∈ Finset.range k, step j = Module.finrank ℂ W := by
    induction k with
    | zero =>
      have he : vanish W 0 = W := by ext f; exact ⟨fun h => h.1, fun h => ⟨h, by simp⟩⟩
      rw [he]
      simp
    | succ k ih =>
      have hkn : k < n := by omega
      have hstep := dim_step W ⟨k,hkn⟩
      simp only [← hs] at hstep
      have hpre := ih (by omega)
      rw [Finset.sum_range_succ]
      have he : step k = (if (⟨k,hkn⟩ : Fin n) ∈ S then 1 else 0) := by simp [step, hkn]
      rw [he]
      change Module.finrank ℂ (vanish W (k+1)) + _ = _ at hstep
      omega
  have hend := hsum n (le_refl n)
  have he : vanish W n = ⊥ := by
    apply eq_bot_iff.mpr
    intro f hf
    apply show f = 0 → f ∈ (⊥ : Submodule ℂ (Fin n → ℂ)) from fun h => h ▸ Submodule.zero_mem _
    exact funext fun i => hf.2 i i.isLt
  rw [he] at hend
  have hc : (∑ i : Fin n, if i ∈ S then (1 : ℕ) else 0) = S.card := by simp
  rw [Finset.sum_fin_eq_sum_range] at hc
  simpa only [finrank_bot, zero_add, ← hc] using hend.symm

private theorem rank_cut (t s : ℕ) (G : ℕ → ℂ)
    (h : ∀ a b, a < 2 ^ (t+s) → b < 2 ^ (t+s) →
      ∑ p ∈ Finset.range (t+s), entry G a b p = 0) :
    let M := Matrix.of (fun (x : Word t) (u : Word s) => G (joinWord x u))
    M.rank = 0 ∨ ∃ e : ℕ, M.rank = 2 ^ e := by
  classical
  let W := space t s G
  let S := Finset.univ.filter (leads W)
  have hs (i : Word t) : i ∈ S ↔ leads W i := by simp [S]
  have hm : ∀ y, ∀ f ∈ W, ∀ g ∈ W, mix y f g ∈ W := fun y _ hf _ hg => mix_mem h y hf hg
  have hc := cube_card S (fun _ ha _ hb p hd => (hs _).mpr
    (lead_exchange hm ((hs _).mp ha) ((hs _).mp hb) p hd))
  dsimp only
  rw [Matrix.rank_eq_finrank_span_cols]
  change Module.finrank ℂ W = 0 ∨ ∃ e : ℕ, Module.finrank ℂ W = 2 ^ e
  rwa [rank_pivots W S hs]

end PEqualNP.Outside.L_lib_25577

theorem PEqualNP.Outside.L_lib_25577 : ∀ (N : ℕ) (G : ℕ → ℂ),
  let wt : ℕ → ℕ := fun x => ((Finset.range N).filter (fun q => Nat.testBit x q = true)).card;
  ((∀ x : ℕ, x < 2 ^ N → wt x % 2 = 1 → G x = 0) ∨ (∀ x : ℕ, x < 2 ^ N → wt x % 2 = 0 → G x = 0)) →
  (∀ x y : ℕ, x < 2 ^ N → y < 2 ^ N →
    (Finset.range N).sum (fun p =>
      if Nat.testBit (x ^^^ y) p = true then
        (-1 : ℂ) ^ (((Finset.range p).filter (fun q => Nat.testBit (x ^^^ y) q = true)).card)
          * G (x ^^^ (2 ^ p)) * G (y ^^^ (2 ^ p))
      else 0) = 0) →
  ∀ t : ℕ, 0 < t → t < N →
    (Matrix.of (fun (u : Fin (2 ^ t)) (w : Fin (2 ^ (N - t))) => G (u.val + 2 ^ t * w.val))).rank = 0 ∨
    ∃ e : ℕ, (Matrix.of (fun (u : Fin (2 ^ t)) (w : Fin (2 ^ (N - t))) => G (u.val + 2 ^ t * w.val))).rank = 2 ^ e := by
  intro N G
  dsimp only
  intro _ h t _ ht
  apply L_lib_25577.rank_cut
  have he : t + (N-t) = N := by omega
  rw [he]
  intro a b ha hb
  simpa only [L_lib_25577.entry, L_lib_25577.coeff, L_lib_25577.signAt, L_lib_25577.weight,
    ite_mul, zero_mul] using h a b ha hb
