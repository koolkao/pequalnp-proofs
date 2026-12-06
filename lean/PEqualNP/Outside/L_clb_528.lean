import Mathlib.Analysis.SpecialFunctions.Log.Base
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_528

private abbrev X (m : ℕ) := Fin m → Bool

private def agrees {m} (D : Finset (Fin m)) (s : X m) :=
  Fintype.piFinset (fun i => if i ∈ D then {s i} else Finset.univ)

private theorem agrees_card {m} (D : Finset (Fin m)) (s : X m) :
    (agrees D s).card = 2 ^ (m - D.card) := by
  classical
  rw [agrees, Fintype.card_piFinset]
  simp only [apply_ite Finset.card, Finset.card_singleton, Finset.card_univ, Fintype.card_bool]
  rw [Finset.prod_ite]
  simp [← Finset.compl_eq_univ_sdiff, Finset.filter_notMem_eq_sdiff, Finset.card_compl]

private theorem probBound {m w n : ℕ} (hm : 2 ≤ m) (hw : 1 ≤ w)
    (hn : n = Nat.ceil ((2 : ℝ)^w * w * Real.log (2*m))) :
    ((2*m : ℕ)^w : ℝ) * (1 - 1/(2:ℝ)^w)^n < 1 := by
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0:ℝ) < 2^w := by positivity
  have hp' : (1:ℝ) ≤ 2^w := one_le_pow₀ (by norm_num)
  have hl : 0 < Real.log (2*(m:ℝ)) := Real.log_pos (by linarith)
  have hc : (2:ℝ)^w * w * Real.log (2*m) ≤ n := hn ▸ Nat.le_ceil _
  have hn' : 0 < n := by
    by_contra! h
    have : n = 0 := by omega
    rw [this, Nat.cast_zero] at hc
    have : 0 < (2:ℝ)^w * w * Real.log (2*m) := by positivity
    linarith
  have he : 1 - 1/(2:ℝ)^w < Real.exp (-(1/(2:ℝ)^w)) := by
    linarith [Real.add_one_lt_exp (x := -(1/(2:ℝ)^w)) (neg_ne_zero.mpr (one_div_ne_zero (ne_of_gt hp)))]
  have hpow := pow_lt_pow_left₀ he (sub_nonneg.mpr ((div_le_one hp).2 hp')) hn'.ne'
  have hnle : (n:ℝ) * (-(1/(2:ℝ)^w)) ≤ -((w:ℝ)*Real.log (2*m)) := by
    have := (le_div_iff₀ hp).2 (show (w:ℝ) * Real.log (2*m) * 2^w ≤ n by linarith)
    simp only [one_div, mul_neg, ← div_eq_mul_inv, neg_le_neg_iff]
    exact this
  rw [← Real.exp_nat_mul] at hpow
  have h := hpow.trans_le (Real.exp_le_exp.mpr hnle)
  rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by positivity)] at h
  push_cast
  calc
    _ < (2 * (m:ℝ))^w * ((2*(m:ℝ))^w)⁻¹ := mul_lt_mul_of_pos_left h (by positivity)
    _ = 1 := mul_inv_cancel₀ (by positivity)

private theorem covering {m w : ℕ} (hm : 2 ≤ m) (hw : 1 ≤ w) :
    ∃ U : Finset (X m),
      U.card ≤ Nat.ceil ((2:ℝ)^w * w * Real.log (2*m)) ∧ U.Nonempty ∧
      ∀ (D : Finset (Fin m)), D.card ≤ w → ∀ s : X m, ∃ u ∈ U, ∀ i ∈ D, u i = s i := by
  classical
  let n := Nat.ceil ((2:ℝ)^w * w * Real.log (2*m))
  let I := Fin w → Fin m × Bool
  let dom (a : I) := Finset.univ.image (fun j => (a j).1)
  let val (a : I) (i : Fin m) := decide (∃ j, a j = (i,true))
  let bad (a : I) := (agrees (dom a) (val a))ᶜ
  let miss (a : I) := Fintype.piFinset (fun _ : Fin n => bad a)
  let allBad := Finset.univ.biUnion miss
  let q := (2:ℝ)^m
  let p := 1 - 1/(2:ℝ)^w
  have hq : 0 < q := by dsimp [q]; positivity
  have hp : 0 ≤ p := sub_nonneg.mpr ((div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num)))
  have hbad (a : I) : ((bad a).card : ℝ) ≤ q*p := by
    have hd : (dom a).card ≤ w := Finset.card_image_le.trans_eq (by simp)
    have hd' : (dom a).card ≤ m := (Finset.card_le_univ _).trans_eq (by simp)
    have hcard : (agrees (dom a) (val a)).card + (bad a).card = 2^m := by
      simp [bad]
    rw [agrees_card] at hcard
    have hreal : (2:ℝ)^(m-(dom a).card) + (bad a).card = q := by dsimp [q]; exact_mod_cast hcard
    have hpow : q / (2:ℝ)^w ≤ 2^(m-(dom a).card) := by
      apply (div_le_iff₀ (by positivity)).2
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    dsimp [p]
    rw [mul_sub, mul_one, ← mul_div_assoc, mul_one]
    linarith
  have hmiss (a : I) : ((miss a).card : ℝ) ≤ (q*p)^n := by
    simp only [miss, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast
    exact pow_le_pow_left₀ (by positivity) (hbad a) _
  have hcount : (allBad.card : ℝ) ≤ ((2*m:ℕ)^w:ℝ) * (q*p)^n := by
    calc
      _ ≤ ((∑ a : I, (miss a).card : ℕ) : ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _a : I, (q*p)^n := by push_cast; exact Finset.sum_le_sum (fun a _ => hmiss a)
      _ = _ := by simp [I, mul_comm]
  have hlt : allBad.card < Fintype.card (Fin n → X m) := by
    have h := mul_lt_mul_of_pos_right (probBound hm hw (n := n) rfl) (pow_pos hq n)
    rw [one_mul] at h
    rw [mul_pow] at hcount
    have h' : (allBad.card : ℝ) < q^n := by nlinarith only [hcount,h]
    dsimp [q] at h'
    simpa [X] using (show allBad.card < (2^m)^n by exact_mod_cast h')
  obtain ⟨f, hf⟩ : ∃ f, f ∉ allBad := by
    by_contra! h
    have : allBad = Finset.univ := Finset.eq_univ_of_forall h
    simp [this] at hlt
  have hit (a : I) : ∃ j, f j ∈ agrees (dom a) (val a) := by
    by_contra! h
    apply hf
    exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, Fintype.mem_piFinset.mpr
      (fun j => Finset.mem_compl.mpr (h j))⟩
  let i₀ : Fin m := ⟨0, by omega⟩
  obtain ⟨j₀, _⟩ := hit (fun _ => (i₀,false))
  refine ⟨Finset.univ.image f, Finset.card_image_le.trans_eq (by simp [n]),
    ⟨f j₀, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩, ?_⟩
  intro D hD s
  let k (j : Fin w) : Fin m := if h : j.val < D.card then (D.orderEmbOfFin rfl ⟨j,h⟩) else i₀
  let a (j : Fin w) := (k j, s (k j))
  have hk (i) (hi : i ∈ D) : ∃ j, k j = i := by
    obtain ⟨b, hb⟩ := (D.orderIsoOfFin rfl).surjective ⟨i,hi⟩
    exact ⟨⟨b, by omega⟩, by simpa [k, b.isLt] using congrArg Subtype.val hb⟩
  obtain ⟨j,hj⟩ := hit a
  refine ⟨f j, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
  intro i hi
  obtain ⟨l,hl⟩ := hk i hi
  have hd : i ∈ dom a := Finset.mem_image.mpr ⟨l, Finset.mem_univ _, hl⟩
  have he := Fintype.mem_piFinset.mp hj i
  simp only [hd, ite_true, Finset.mem_singleton] at he
  rw [he]
  cases hs : s i
  · simp only [val, decide_eq_false_iff_not]
    rintro ⟨t,ht⟩
    have ht₁ : k t = i := congrArg Prod.fst ht
    have ht₂ : s (k t) = true := congrArg Prod.snd ht
    simp [ht₁,hs] at ht₂
  · exact decide_eq_true ⟨l, by simp [a,hl,hs]⟩


private def ix {m} (i : Fin m) (b : Bool) : Fin (2*m) :=
  ⟨2*i.val + (if b then 1 else 0), by split <;> omega⟩

private theorem ix_inj {m} {i j : Fin m} {b d} (h : ix i b = ix j d) : i = j ∧ b = d := by
  have hv := congrArg Fin.val h
  cases b <;> cases d <;> simp [ix] at hv ⊢ <;> first | exact Fin.ext (by omega) | omega

private theorem readIx {m} (y : X (2*m)) (i : Fin m) (b : Bool) :
    (List.ofFn y).getD (2 * i.val + (if b = true then 1 else 0)) false = y (ix i b) := by
  rw [List.getD_eq_getElem, List.getElem_ofFn]
  · rfl
  · simpa only [ix, List.length_ofFn] using (ix i b).isLt

private theorem readLo {m} (y : X (2*m)) (i : Fin m) :
    (List.ofFn y).getD (2*i.val) false = y (ix i false) := by
  simpa using readIx y i false

private theorem readHi {m} (y : X (2*m)) (i : Fin m) :
    (List.ofFn y).getD (2*i.val+1) false = y (ix i true) := readIx y i true

private def litVal {m} (u : X m) (y : X (2*m)) (i : Fin m) :=
  if u i then y (ix i true) else !(y (ix i false))

private def both {m} (y : X (2*m)) :=
  Finset.univ.filter (fun i => y (ix i false) = true ∧ y (ix i true) = true)

private theorem budget {m w} {y : X (2*m)} {s : X m} (hs : ∀ i, y (ix i (s i)) = true)
    (hw : (Finset.univ.filter (fun p => y p = true)).card ≤ m+w) : (both y).card ≤ w := by
  classical
  let T := Finset.univ.filter (fun p => y p = true)
  let f (i : Fin m) : T := ⟨ix i (s i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs i⟩⟩
  let g (i : both y) : T := ⟨ix i.val (!(s i.val)), by
    obtain ⟨h₁,h₂⟩ := (Finset.mem_filter.mp i.property).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    cases s i.val <;> assumption⟩
  have hf : Function.Injective (Sum.elim f g) := by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (ix_inj (congrArg Subtype.val h)).1
    · obtain ⟨h₁,h₂⟩ := ix_inj (congrArg Subtype.val h)
      change i = j.val at h₁
      change s i = !(s j.val) at h₂
      simp [h₁] at h₂
    · obtain ⟨h₁,h₂⟩ := ix_inj (congrArg Subtype.val h)
      change i.val = j at h₁
      change (!(s i.val)) = s j at h₂
      simp [h₁] at h₂
    · exact congrArg Sum.inr (Subtype.ext (ix_inj (congrArg Subtype.val h)).1)
  have h := Fintype.card_le_of_injective _ hf
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe] at h
  dsimp [T] at h
  omega

private theorem characterize {m w} {Φ : X m → Bool} {U : Finset (X m)}
    (hit : ∀ D : Finset (Fin m), D.card ≤ w → ∀ s : X m, ∃ u ∈ U, ∀ i ∈ D, u i = s i)
    (y : X (2*m)) (hw : (Finset.univ.filter (fun p => y p = true)).card ≤ m+w) :
    (∃ s, Φ s = true ∧ ∀ i, y (ix i (s i)) = true) ↔
    (∀ i, y (ix i false) = true ∨ y (ix i true) = true) ∧ ∃ u ∈ U, Φ (litVal u y) = true := by
  constructor
  · rintro ⟨s, hΦ, hs⟩
    obtain ⟨u,hu,he⟩ := hit _ (budget hs hw) s
    constructor
    · intro i
      have h := hs i
      cases h₀ : s i <;> rw [h₀] at h <;> first | exact Or.inl h | exact Or.inr h
    · refine ⟨u,hu, ?_⟩
      suffices litVal u y = s by rwa [this]
      funext i
      have h := hs i
      have e := he i
      cases h₁ : y (ix i false) <;> cases h₂ : y (ix i true) <;>
        cases h₃ : s i <;> cases h₄ : u i <;> simp_all [litVal,both]
  · rintro ⟨hd,u,hu,he⟩
    refine ⟨litVal u y,he,fun i => ?_⟩
    have h := hd i
    cases h₁ : y (ix i false) <;> cases h₂ : y (ix i true) <;>
      cases h₃ : u i <;> simp_all [litVal]

open MetaComplexity

private def plug {m} (u : X m) : DMFormula m → DMFormula (2*m)
  | .lit i b => .lit (ix i (u i)) (if u i then b else !b)
  | .and a b => .and (plug u a) (plug u b)
  | .or a b => .or (plug u a) (plug u b)

private theorem plug_size {m} (u : X m) (f : DMFormula m) : (plug u f).leaves = f.leaves := by
  induction f <;> simp_all [plug, DMFormula.leaves]

private theorem plug_eval {m} (u : X m) (f : DMFormula m) (y : X (2*m)) :
    (plug u f).eval y = f.eval (litVal u y) := by
  induction f with
  | lit i b => cases h : u i <;> cases b <;> simp [plug, DMFormula.eval,litVal,h]
  | and _ _ ha hb => simp [plug, DMFormula.eval, ha, hb]
  | or _ _ ha hb => simp [plug, DMFormula.eval, ha, hb]

private theorem combine {α : Type} {n k} (S : Finset α) (hS : S.Nonempty)
    (F : α → DMFormula n) (hF : ∀ i, (F i).leaves ≤ k) (b : Bool) :
    ∃ f : DMFormula n, f.leaves ≤ S.card*k ∧ ∀ y, f.eval y = true ↔
      (if b then ∀ i ∈ S, (F i).eval y = true else ∃ i ∈ S, (F i).eval y = true) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp at hS
  | @insert i S hi ih =>
    by_cases h : S.Nonempty
    · obtain ⟨f,hf,he⟩ := ih h
      refine ⟨if b then .and (F i) f else .or (F i) f, ?_, ?_⟩
      · cases b <;> simp [DMFormula.leaves, hi, Nat.add_mul] <;> have := hF i <;> omega
      · intro y
        cases b <;> simp_all [DMFormula.eval]
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]
      refine ⟨F i, by simpa using hF i, fun y => ?_⟩
      cases b <;> simp

end PEqualNP.Outside.L_clb_528

open PEqualNP.Outside.L_clb_528 in
theorem PEqualNP.Outside.L_clb_528 : ∀ (m w L : ℕ) (Φ : (Fin m → Bool) → Bool),
  2 ≤ m → 1 ≤ w →
  (∀ y y' : Fin (2 * m) → Bool, (∀ p : Fin (2 * m), y p = true → y' p = true) →
    (∃ s : Fin m → Bool, Φ s = true ∧
      ∀ c : Fin m, (List.ofFn y).getD (2 * (c : ℕ) + (if s c = true then 1 else 0)) false = true) →
    (∃ s : Fin m → Bool, Φ s = true ∧
      ∀ c : Fin m, (List.ofFn y').getD (2 * (c : ℕ) + (if s c = true then 1 else 0)) false = true)) ∧
  ∃ U : Finset (Fin m → Bool),
    U.card ≤ Nat.ceil ((2 : ℝ) ^ w * (w : ℝ) * Real.log (2 * (m : ℝ))) + 1 ∧
    (∀ y : Fin (2 * m) → Bool,
      m ≤ (Finset.univ.filter (fun p : Fin (2 * m) => y p = true)).card →
      (Finset.univ.filter (fun p : Fin (2 * m) => y p = true)).card ≤ m + w →
      ((∃ s : Fin m → Bool, Φ s = true ∧
          ∀ c : Fin m, (List.ofFn y).getD (2 * (c : ℕ) + (if s c = true then 1 else 0)) false = true) ↔
        (∀ c : Fin m, (List.ofFn y).getD (2 * (c : ℕ)) false = true ∨
            (List.ofFn y).getD (2 * (c : ℕ) + 1) false = true) ∧
          ∃ u ∈ U, Φ (fun c : Fin m => if u c = true then (List.ofFn y).getD (2 * (c : ℕ) + 1) false
            else !((List.ofFn y).getD (2 * (c : ℕ)) false)) = true)) ∧
    (PEqualNP.MetaComplexity.HasLeafSize m Φ L →
      ∃ φ : PEqualNP.MetaComplexity.DMFormula (2 * m),
        φ.leaves ≤ 2 * m + U.card * L ∧
        ∀ y : Fin (2 * m) → Bool,
          m ≤ (Finset.univ.filter (fun p : Fin (2 * m) => y p = true)).card →
          (Finset.univ.filter (fun p : Fin (2 * m) => y p = true)).card ≤ m + w →
          (φ.eval y = true ↔ ∃ s : Fin m → Bool, Φ s = true ∧
            ∀ c : Fin m, (List.ofFn y).getD (2 * (c : ℕ) + (if s c = true then 1 else 0)) false = true)) := by
  classical
  intro m w L Φ hm hw
  simp only [readIx, readLo, readHi]
  constructor
  · rintro y z h ⟨s,he,hs⟩
    exact ⟨s,he,fun i => h _ (hs i)⟩
  obtain ⟨U, hU, hne, hit⟩ := covering hm hw
  refine ⟨U, by omega, fun y _ hy => characterize hit y hy, ?_⟩
  rintro ⟨f,hf,he⟩
  let pair (i : Fin m) : MetaComplexity.DMFormula (2*m) :=
    .or (.lit (ix i false) true) (.lit (ix i true) true)
  obtain ⟨a, ha, ea⟩ := combine (Finset.univ : Finset (Fin m))
    ⟨⟨0,by omega⟩, Finset.mem_univ _⟩ pair (k := 2) (fun _ => le_rfl) true
  obtain ⟨b,hb,eb⟩ := combine U hne (fun u => plug u f) (k := L)
    (fun u => (plug_size u f).le.trans hf) false
  refine ⟨.and a b, ?_, ?_⟩
  · simp only [Finset.card_univ, Fintype.card_fin] at ha
    change a.leaves + b.leaves ≤ _
    omega
  · intro y _ hy
    rw [characterize hit y hy]
    simp [MetaComplexity.DMFormula.eval, ea, eb, plug_eval, he, pair]
