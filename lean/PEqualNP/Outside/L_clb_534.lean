import Mathlib.Tactic
import Mathlib.Data.Rat.Floor
import Mathlib.Data.NNRat.Floor
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Combinatorics.SetFamily.Shadow
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Probability.ProbabilityMassFunction.Basic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_534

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


private abbrev G (m : ℕ) := X (m*m)

private def row {m} (x : G m) (u : Fin m) :=
  Finset.univ.filter (fun v : Fin m => x (finProdFinEquiv (u,v)) = true)

private def nbr {m} (x : G m) (S : Finset (Fin m)) := S.biUnion (row x)

private def heavy {m} (x : G m) (S : Finset (Fin m)) :=
  Finset.univ.filter (fun u => u ∉ S ∧ 2 ≤ (row x u).card)

private def wt {m} (x : G m) := (Finset.univ.filter (fun p => x p = true)).card

private theorem rowRead {m} (x : G m) (u v : Fin m) :
    (List.ofFn x).getD (u.val * m + v.val) false = x (finProdFinEquiv (u,v)) := by
  have he : u.val * m + v.val = (finProdFinEquiv (u,v)).val := by
    change _ = v.val + m * u.val
    ac_rfl
  rw [he, List.getD_eq_getElem, List.getElem_ofFn]
  simpa only [List.length_ofFn] using (finProdFinEquiv (u,v)).isLt

private theorem nbr_eq {m} (x : G m) (S : Finset (Fin m)) :
    Finset.univ.filter (fun v => ∃ u ∈ S, x (finProdFinEquiv (u,v)) = true) = nbr x S := by
  ext v
  simp [nbr,row]

private theorem sum_row {m} (x : G m) : ∑ u, (row x u).card = wt x := by
  simp only [row, wt, Finset.card_filter]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]

private theorem minimalCount {m} (x : G m) (S : Finset (Fin m))
    (hrow : ∀ u, (row x u).Nonempty) (hd : (nbr x S).card < S.card)
    (hmin : ∀ T, T ⊂ S → T.card ≤ (nbr x T).card) :
    S.card + (heavy x S).card + m ≤ wt x + 2 := by
  classical
  have eraseEq (u) (hu : u ∈ S) : nbr x (S.erase u) = nbr x S := by
    apply Finset.eq_of_subset_of_card_le (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.erase_subset ..))
    have h := hmin _ (Finset.erase_ssubset hu)
    rw [Finset.card_erase_of_mem hu] at h
    change (nbr x S).card ≤ (nbr x (S.erase u)).card
    omega
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  have he := hmin _ (Finset.erase_ssubset hi)
  rw [eraseEq i hi, Finset.card_erase_of_mem hi] at he
  have pair (v) (hv : v ∈ nbr x S) : 2 ≤ (S.filter (fun u => v ∈ row x u)).card := by
    obtain ⟨u,hu,hv'⟩ := Finset.mem_biUnion.mp hv
    have hw : v ∈ nbr x (S.erase u) := by rwa [eraseEq u hu]
    obtain ⟨z,hz,hz'⟩ := Finset.mem_biUnion.mp hw
    exact Finset.one_lt_card.mpr ⟨z, Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hz).2,hz'⟩,
      u,Finset.mem_filter.mpr ⟨hu,hv'⟩,(Finset.mem_erase.mp hz).1⟩
  have hinside : (nbr x S).card * 2 ≤ ∑ u ∈ S, (row x u).card := by
    calc
      _ = ∑ _v ∈ nbr x S, 2 := by simp
      _ ≤ ∑ v ∈ nbr x S, (S.filter (fun u => v ∈ row x u)).card := Finset.sum_le_sum pair
      _ ≤ ∑ v, (S.filter (fun u => v ∈ row x u)).card := Finset.sum_le_univ_sum_of_nonneg (by simp)
      _ = _ := by
        simp only [Finset.card_filter, row, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Finset.sum_comm]
  have hout : Sᶜ.card + (heavy x S).card ≤ ∑ u ∈ Sᶜ, (row x u).card := by
    have eq : Sᶜ.filter (fun u => 2 ≤ (row x u).card) = heavy x S := by ext; simp [heavy]
    calc
      _ = ∑ u ∈ Sᶜ, (1 + if 2 ≤ (row x u).card then 1 else 0) := by
        simp [Finset.sum_add_distrib, Finset.sum_boole, eq]
      _ ≤ _ := Finset.sum_le_sum (fun u _ => by
        have := Finset.card_pos.mpr (hrow u)
        split <;> omega)
  have ht := S.sum_compl_add_sum (fun u => (row x u).card)
  rw [sum_row] at ht
  have hsc := Finset.card_add_card_compl S
  simp only [Fintype.card_fin] at hsc
  omega

private theorem enlarge {m} (x : G m) (S B : Finset (Fin m)) (h : S ⊆ B)
    (hd : (nbr x S).card < S.card) (hl : ∀ u ∈ B, u ∉ S → (row x u).card < 2) :
    (nbr x B).card < B.card := by
  classical
  let T := B \ S
  have he : nbr x B = nbr x S ∪ nbr x T := by
    unfold nbr
    rw [← Finset.union_biUnion, Finset.union_sdiff_of_subset h]
  have ht : (nbr x T).card ≤ T.card := by
    calc
      _ ≤ ∑ u ∈ T, (row x u).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ T, 1 := Finset.sum_le_sum (fun u hu => by
        obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp hu
        have := hl u ha hb
        omega)
      _ = _ := by simp
  rw [he]
  have := Finset.card_union_le (nbr x S) (nbr x T)
  have : T.card + S.card = B.card := Finset.card_sdiff_add_card_eq_card h
  omega

private def perfect {m} (x : G m) := ∃ σ : Equiv.Perm (Fin m), ∀ u, σ u ∈ row x u

private theorem hallIff {m} (x : G m) : perfect x ↔ ∀ S, S.card ≤ (nbr x S).card := by
  classical
  constructor
  · rintro ⟨σ,hσ⟩ S
    exact Finset.card_le_card_of_injOn σ (fun u hu => Finset.mem_biUnion.mpr ⟨u,hu,hσ u⟩)
      σ.injective.injOn
  · intro h
    have hh : (∀ S : Finset (Fin m), S.card ≤ (S.biUnion (row x)).card) ↔
        ∃ f : Fin m → Fin m, Function.Injective f ∧ ∀ u, f u ∈ row x u := Finset.all_card_le_biUnion_card_iff_existsInjective' (row x)
    obtain ⟨f,hf,hr⟩ := hh.mp h
    exact ⟨Equiv.ofBijective f ⟨hf,Finite.injective_iff_surjective.mp hf⟩, hr⟩

private theorem findSmall {m} (x : G m) (hp : ¬perfect x) :
    ∃ S, (nbr x S).card < S.card ∧ ∀ T, T ⊂ S → T.card ≤ (nbr x T).card := by
  classical
  have hn := mt (hallIff x).mpr hp
  push Not at hn
  obtain ⟨T,hT⟩ := hn
  let V := Finset.univ.filter (fun S => (nbr x S).card < S.card)
  obtain ⟨S,hS,hle⟩ := Finset.exists_min_image V Finset.card ⟨T,by simpa [V] using hT⟩
  refine ⟨S,(Finset.mem_filter.mp hS).2,fun A hA => ?_⟩
  by_contra! hbad
  have := hle A (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hbad⟩)
  have := Finset.card_lt_card hA
  omega

private def chosen {m} (a : X m) := Finset.univ.filter (fun u => a u = true)

private def pass {m} (U : Finset (X m)) (x : G m) :=
  (∀ i, (row x i).Nonempty) ∧ ∀ a ∈ U, (chosen a).card ≤ (nbr x (chosen a)).card

private theorem accept {m} (U : Finset (X m)) (x : G m) (h : perfect x) : pass U x := by
  exact ⟨fun i => ⟨h.choose i,h.choose_spec i⟩,fun a _ => (hallIff x).mp h (chosen a)⟩

private theorem reject {m r} {U : Finset (X m)} (x : G m)
    (hit : ∀ D : Finset (Fin m), D.card ≤ r+2 → ∀ s : X m, ∃ u ∈ U, ∀ i ∈ D, u i = s i)
    (h : ¬perfect x) (hw : wt x ≤ m+r) : ¬pass U x := by
  rintro ⟨hr,ha⟩
  obtain ⟨S,hd,hmin⟩ := findSmall x h
  have hc := minimalCount x S hr hd hmin
  have hb : (S ∪ heavy x S).card ≤ r+2 :=
    (Finset.card_union_le ..).trans (by omega)
  obtain ⟨a, hU, hag⟩ := hit _ hb (fun i => decide (i ∈ S))
  have hS : S ⊆ chosen a := by
    intro i hi
    have he := hag i (Finset.mem_union_left _ hi)
    simp [chosen, he, hi]
  have hlo (i) (hi : i ∈ chosen a) (hne : i ∉ S) : (row x i).card < 2 := by
    by_contra! h
    have hh : i ∈ heavy x S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hne,h⟩
    have he := hag i (Finset.mem_union_right _ hh)
    have ht := (Finset.mem_filter.mp hi).2
    simp [hne,ht] at he
  exact (enlarge x S _ hS hd hlo).not_ge (ha a hU)
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section
private def step (w : List Bool) (g : Gate) :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

variable {X : Type} {n : ℕ} (v : X → Fin n → Bool)
private def vals (gs : List Gate) (x : X) := gs.foldl step (List.ofFn (v x))
private lemma val_len (gs : List Gate) (x : X) : (vals v gs x).length = n + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [vals]
  | append_singleton gs g ih => simpa [vals, List.foldl_append, step, ← Nat.add_assoc] using (congrArg (fun k : ℕ => k + 1) ih)

private def Has (gs : List Gate) (f : X → Bool) :=
  ∃ i < n + gs.length, ∀ x, (vals v gs x).getD i false = f x

private lemma keep {gs : List Gate} {f} (hf : Has v gs f) (more : List Gate) :
    Has v (gs ++ more) f := by
  obtain ⟨i, hi, he⟩ := hf
  refine ⟨i, by simp; omega, fun x => ?_⟩
  induction more using List.reverseRecOn with
  | nil => simpa using he x
  | append_singleton more g ih =>
    have hh : i < (vals v (gs ++ more) x).length := by rw [val_len]; simp; omega
    rw [← List.append_assoc]
    simp only [vals, List.foldl_append, List.foldl_cons, List.foldl_nil, step] at ⊢
    simp only [vals, List.foldl_append] at hh ih
    simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left hh] using ih

private def invs (gs : List Gate) := (gs.filter fun g => g.op.eval [true] = false).length
private def good (gs : List Gate) := Monotone2 ⟨gs, 0⟩
private def Build (gs : List Gate) (a b : ℕ) (P : List Gate → Prop) :=
  ∃ ds : List Gate, ds.length ≤ a ∧ invs ds ≤ b ∧ good ds ∧ P (gs ++ ds)

private lemma pureB {gs : List Gate} {P : List Gate → Prop} {a b} (hp : P gs) : Build gs a b P :=
  ⟨[], by simp, by simp [invs], by simp [good, Monotone2], by simpa using hp⟩

private lemma bindB {gs a b c d A B} {P Q : List Gate → Prop} (h : Build gs a b P)
    (k : ∀ ds, P (gs ++ ds) → Build (gs ++ ds) c d Q)
    (ha : a + c ≤ A) (hb : b + d ≤ B) : Build gs A B Q := by
  obtain ⟨ds, h1,h2,h3,h4⟩ := h
  obtain ⟨es, j1,j2,j3,j4⟩ := k ds h4
  refine ⟨ds ++ es, by simp; omega, ?_, ?_, by simpa [List.append_assoc] using j4⟩
  · simp only [invs, List.filter_append, List.length_append] at *
    omega
  · intro g hg
    rcases List.mem_append.mp hg with h | h
    · exact h3 g h
    · exact j3 g h

private lemma one {gs : List Gate} (op : GateOp) (l : List ℕ)
    (hop : op ∈ ({GateOp.and, GateOp.or} : Set GateOp)) (hl : l.length ≤ 2)
    (b : ℕ) (hb : invs [⟨op,l⟩] ≤ b) :
    Build gs 1 b (fun ts => Has v ts (fun x => op.eval (l.map fun i => (vals v gs x).getD i false))) := by
  refine ⟨[⟨op,l⟩], by simp, hb, ?_, n + gs.length, by simp, fun x => ?_⟩
  · intro g hg
    have : g = ⟨op,l⟩ := by simpa using hg
    subst g
    exact ⟨hop, hl⟩
  · rw [← val_len v gs x]
    simp [vals, List.foldl_append, step, List.getD_eq_getElem?_getD]

private lemma adjust {gs a b c d} {P Q : List Gate → Prop} (h : Build gs a b P)
    (k : ∀ ds, P (gs ++ ds) → Q (gs ++ ds)) (ha : a ≤ c := by omega)
    (hb : b ≤ d := by omega) : Build gs c d Q := by
  obtain ⟨ds,h1,h2,h3,h4⟩ := h
  exact ⟨ds, by omega, by omega, h3, k ds h4⟩

private lemma binary {gs f g} (hf : Has v gs f) (hg : Has v gs g) (o : Bool) :
    Build gs 1 0 (fun ts => Has v ts (fun x => if o then f x || g x else f x && g x)) := by
  obtain ⟨i,_,hi⟩ := hf
  obtain ⟨j,_,hj⟩ := hg
  cases o
  · apply adjust (one v (gs := gs) .and [i,j] (by simp) (by simp) 0 (by rfl))
    intro ds h
    simp only [List.map_cons, List.map_nil, hi, hj] at h
    simpa [GateOp.eval] using h
  · apply adjust (one v (gs := gs) .or [i,j] (by simp) (by simp) 0 (by rfl))
    intro ds h
    simp only [List.map_cons, List.map_nil, hi, hj] at h
    simpa [GateOp.eval] using h

private lemma consts (gs : List Gate) :
    Build gs 2 0 (fun ts => ∀ b : Bool, Has v ts (fun _ => b)) := by
  apply bindB (c := 1) (d := 0) (one v (gs := gs) .and [] (by simp) (by simp) 0 (by rfl)) _ (by decide) (by decide)
  intro ds h
  apply adjust (one v (gs := gs ++ ds) .or [] (by simp) (by simp) 0 (by rfl))
  intro es j b
  cases b
  · exact j
  · exact keep v h es

private lemma batch {gs : List Gate} (l : List Y) (F : Y → X → Bool) {a b}
    (make : ∀ ds i, i ∈ l → Build (gs ++ ds) a b (fun ts => Has v ts (F i))) :
    Build gs (l.length * a) (l.length * b) (fun ts => ∀ i ∈ l, Has v ts (F i)) := by
  induction l with
  | nil => exact pureB (by simp)
  | cons i l ih =>
    apply bindB (c := a) (d := b) (ih (fun ds j hj => make ds j (by simp [hj]))) _ (by simp [Nat.succ_mul]) (by simp [Nat.succ_mul])
    intro ds h
    apply adjust (make ds i (by simp))
    intro es j k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact j
    · exact keep v (h k hk) es

private lemma allFin {gs : List Gate} (m : ℕ) (F : Fin m → X → Bool) {a b}
    (make : ∀ ds i, Build (gs ++ ds) a b (fun ts => Has v ts (F i))) :
    Build gs (m*a) (m*b) (fun ts => ∀ i, Has v ts (F i)) := by
  simpa using batch v (List.finRange m) F (fun ds i _ => make ds i)

private lemma twoStep {gs f g h} (hf : Has v gs f) (hg : Has v gs g) (hh : Has v gs h) :
    Build gs 2 0 (fun ts => Has v ts (fun x => (f x && g x) || h x)) := by
  apply bindB (c := 1) (d := 0) (binary v hf hg false) _ (by decide) (by decide)
  intro ds hfg
  exact binary v hfg (keep v hh ds) true

private lemma inputH (gs : List Gate) (i : Fin n) : Has v gs (fun x => v x i) := by
  have h : Has v [] (fun x => v x i) := by
    refine ⟨i, by simp, fun x => ?_⟩
    simp [vals, List.getD_eq_getElem?_getD, i.isLt]
  simpa using keep v h gs

private lemma thresh {gs : List Gate} (l : List (X → Bool)) (d : ℕ)
    (hc : ∀ b : Bool, Has v gs (fun _ => b)) (hl : ∀ f ∈ l, Has v gs f) :
    Build gs (l.length * (d*2)) 0 (fun ts => ∀ j ≤ d,
      Has v ts (fun x => decide (j ≤ (l.map (fun f => f x)).count true))) := by
  induction l with
  | nil =>
    apply pureB
    intro j _
    simpa using hc (decide (j ≤ 0))
  | cons f l ih =>
    apply bindB (c := d*2) (d := 0) (ih (fun g hg => hl g (by simp [hg]))) _
      (by simp [Nat.succ_mul]) (by decide)
    intro ds h
    let F := fun (j : Fin d) x => decide (j.val+1 ≤ ((f::l).map (fun g => g x)).count true)
    apply adjust (allFin v d F (a := 2) (b := 0) ?_)
    · intro es hh j hj
      cases j with
      | zero => simpa using keep v (keep v (hc true) ds) es
      | succ j => exact hh ⟨j, by omega⟩
    intro es j
    have h₁ := keep v (keep v (hl f (by simp)) ds) es
    have h₂ := keep v (h j (by omega)) es
    have h₃ := keep v (h (j.val+1) (by omega)) es
    apply adjust (twoStep v h₁ h₂ h₃)
    intro rs h'
    convert h' using 2 with x
    cases hx : f x <;> simp [F,hx]; omega


end

private noncomputable def aggregate {A Y : Type} (o : Bool) (S : Finset A) (F : A → Y → Bool) : Y → Bool := by
  classical
  exact fun x => if o then decide (∃ i ∈ S, F i x = true) else decide (∀ i ∈ S, F i x = true)

private theorem gather {A Y : Type} {n} (v : Y → Fin n → Bool) (gs : List Gate)
    (hc : ∀ b : Bool, Has v gs (fun _ => b)) (S : Finset A) (F : A → Y → Bool) (o : Bool)
    (hi : ∀ i ∈ S, Has v gs (F i)) :
    Build gs (S.card-1) 0 (fun ts => Has v ts (aggregate o S F)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    apply pureB
    convert hc (!o) using 2 with x
    cases o <;> simp [aggregate]
  | @insert i S hnot ih =>
    by_cases hs : S.Nonempty
    · have hpos := Finset.card_pos.mpr hs
      apply bindB (c := 1) (d := 0) (ih (fun j hj => hi j (Finset.mem_insert_of_mem hj))) _
        (by simp [hnot]; omega) (by decide)
      intro ds hh
      apply adjust (binary v (keep v (hi i (Finset.mem_insert_self ..)) ds) hh o)
      intro es h
      convert h using 2 with x
      cases o <;> simp [aggregate]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs] at hi ⊢
      apply pureB
      convert hi i (Finset.mem_insert_self ..) using 1
      funext x
      cases o <;> simp [aggregate]

private abbrev inp (m : ℕ) (x : G m) := x

private theorem rowBuild {m} (gs : List Gate) (hc : ∀ b : Bool, Has (inp m) gs (fun _ => b)) (i : Fin m) :
    Build gs (m-1) 0 (fun ts => Has (inp m) ts (fun x => decide ((row x i).Nonempty))) := by
  let F (j : Fin m) (x : G m) := x (finProdFinEquiv (i,j))
  apply adjust (gather (inp m) gs hc Finset.univ F true (fun j _ => inputH (inp m) gs _)) _ ?_
  · intro ds h
    convert h using 2 with x
    simp [aggregate,row,Finset.Nonempty,F]
  · simp

private theorem isoBuild {m} (hm : 2 ≤ m) (gs : List Gate) (hc : ∀ b : Bool, Has (inp m) gs (fun _ => b)) :
    Build gs (m^2-1) 0 (fun ts => Has (inp m) ts (fun x => decide (∀ i, (row x i).Nonempty))) := by
  let F (i : Fin m) (x : G m) := decide (row x i).Nonempty
  apply bindB (c := m-1) (d := 0) (allFin (inp m) m F (a := m-1) (b := 0)
    (fun ds i => rowBuild _ (fun b => keep _ (hc b) ds) i)) _ ?_ (by simp)
  · intro ds h
    apply adjust (gather (inp m) _ (fun b => keep _ (hc b) ds) Finset.univ F false (fun i _ => h i)) _ ?_
    · intro es h'
      convert h' using 2 with x
      simp [aggregate,F]
    · simp
  · have he : m-1+1=m := by omega
    have hh := congrArg (m * ·) he
    simp only [Nat.mul_add,Nat.mul_one] at hh
    rw [pow_two]
    omega

private theorem colBuild {m} (gs : List Gate) (hc : ∀ b : Bool, Has (inp m) gs (fun _ => b))
    (S : Finset (Fin m)) (j : Fin m) :
    Build gs (m-1) 0 (fun ts => Has (inp m) ts (fun x => decide (j ∈ nbr x S))) := by
  let F (i : Fin m) (x : G m) := x (finProdFinEquiv (i,j))
  apply adjust (gather (inp m) gs hc S F true (fun i _ => inputH (inp m) gs _)) _ ?_
  · intro ds h
    convert h using 2 with x
    simp [aggregate,F,nbr,row]
  · have h : S.card ≤ m := (Finset.card_le_univ S).trans_eq (by simp)
    omega

private theorem testBuild {m} (hm : 2 ≤ m) (gs : List Gate) (hc : ∀ b : Bool, Has (inp m) gs (fun _ => b))
    (S : Finset (Fin m)) :
    Build gs (3*m^2-2) 0 (fun ts => Has (inp m) ts (fun x => decide (S.card ≤ (nbr x S).card))) := by
  let F (j : Fin m) (x : G m) := decide (j ∈ nbr x S)
  let l := List.ofFn F
  apply bindB (c := m*(m*2)) (d := 0) (allFin (inp m) m F (a := m-1) (b := 0)
    (fun ds i => colBuild _ (fun b => keep _ (hc b) ds) S i)) _ ?_ (by simp)
  · intro ds h
    have hl : ∀ f ∈ l, Has (inp m) (gs++ds) f := by
      intro f hf
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hf
      exact h i
    apply adjust (thresh (inp m) l m (fun b => keep _ (hc b) ds) hl) _ ?_
    · intro es hh
      have hS : S.card ≤ m := (Finset.card_le_univ S).trans_eq (by simp)
      have hh' := hh _ hS
      convert hh' using 2 with x
      simp [l,F,List.map_ofFn,Function.comp_def,List.count_ofFn]
    · simp [l]
  · have he : m-1+1=m := by omega
    have hh := congrArg (m * ·) he
    simp only [Nat.mul_add,Nat.mul_one] at hh
    rw [pow_two, ← Nat.mul_assoc]
    omega

private theorem circuit {m} (hm : 2 ≤ m) (U : Finset (X m)) (hu : U.Nonempty) :
    ∃ M : Circuit, Monotone2 M ∧ M.size ≤ (3*m^2+1)*U.card + m^2 ∧
      ∀ x : G m, M.eval (List.ofFn x) = true ↔ pass U x := by
  classical
  let F (a : X m) (x : G m) := decide ((chosen a).card ≤ (nbr x (chosen a)).card)
  let cost := (3*m^2+1)*U.card + m^2
  let result (x : G m) := decide (∀ i, (row x i).Nonempty) && aggregate false U F x
  have mk : Build [] cost 0 (fun ts => Has (inp m) ts result) := by
    apply bindB (consts (inp m) []) (c := (m^2-1) + U.card*(3*m^2-2) + (U.card-1) + 1) (d := 0) _ ?_ (by decide)
    · intro cs hc
      apply bindB (isoBuild hm _ hc) (c := U.card*(3*m^2-2) + (U.card-1) + 1) (d := 0) _ (by omega) (by decide)
      intro ds hn
      apply bindB (batch (inp m) U.toList F (a := 3*m^2-2) (b := 0)
        (fun es i _ => testBuild hm _ (fun b => keep _ (keep _ (hc b) ds) es) (chosen i)))
        (c := (U.card-1)+1) (d := 0) _ (by simp; omega) (by simp)
      intro es hs
      apply bindB (gather (inp m) _ (fun b => keep _ (keep _ (hc b) ds) es) U F false
        (fun a ha => hs a (by simpa using ha))) (c := 1) (d := 0) _ (by omega) (by decide)
      intro rs hr
      apply adjust (binary (inp m) (keep _ (keep _ hn es) rs) hr false)
      exact fun _ hz => hz
    · have hu' := Finset.card_pos.mpr hu
      have hl : 2 ≤ 3*m^2 := by nlinarith
      have h := congrArg (U.card * ·) (show 3*m^2-2+2=3*m^2 by omega)
      simp only [Nat.mul_add] at h
      dsimp [cost]
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (3*m^2)]
      omega
  obtain ⟨gs,hg,_,hok,i,_,hi⟩ := mk
  refine ⟨⟨gs,i⟩,hok,hg,fun x => ?_⟩
  have he : (Circuit.mk gs i).eval (List.ofFn x) = result x := hi x
  rw [he]
  simp [result, pass, aggregate, F]

end PEqualNP.Outside.L_clb_534

open PEqualNP.Outside.L_clb_534 in
theorem PEqualNP.Outside.L_clb_534 : (∀ (m r' : ℕ) (x : Fin (m * m) → Bool) (S : Finset (Fin m)),
  (Finset.univ.filter (fun p : Fin (m * m) => x p = true)).card = m + r' →
  ¬ (∃ σ : Equiv.Perm (Fin m), ∀ u : Fin m,
      (List.ofFn x).getD ((u : ℕ) * m + (σ u : ℕ)) false = true) →
  (∀ u : Fin m, ∃ v : Fin m, (List.ofFn x).getD ((u : ℕ) * m + (v : ℕ)) false = true) →
  (Finset.univ.filter (fun v : Fin m =>
      ∃ u ∈ S, (List.ofFn x).getD ((u : ℕ) * m + (v : ℕ)) false = true)).card < S.card →
  (∀ S' : Finset (Fin m), S' ⊂ S →
    S'.card ≤ (Finset.univ.filter (fun v : Fin m =>
      ∃ u ∈ S', (List.ofFn x).getD ((u : ℕ) * m + (v : ℕ)) false = true)).card) →
  S.card + (Finset.univ.filter (fun u : Fin m => u ∉ S ∧
      2 ≤ (Finset.univ.filter (fun v : Fin m =>
        (List.ofFn x).getD ((u : ℕ) * m + (v : ℕ)) false = true)).card)).card ≤ r' + 2 ∧
  ∀ B : Finset (Fin m), S ⊆ B →
    (∀ u ∈ B, u ∉ S → (Finset.univ.filter (fun v : Fin m =>
        (List.ofFn x).getD ((u : ℕ) * m + (v : ℕ)) false = true)).card < 2) →
    (Finset.univ.filter (fun v : Fin m =>
      ∃ u ∈ B, (List.ofFn x).getD ((u : ℕ) * m + (v : ℕ)) false = true)).card < B.card) ∧
(∀ m r : ℕ, 2 ≤ m →
  ∃ M : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 M ∧
    M.size ≤ (3 * m ^ 2 + 1) *
      Nat.ceil ((2 : ℝ) ^ (r + 2) * ((r : ℝ) + 2) * Real.log (2 * (m : ℝ))) + m ^ 2 ∧
    ∀ x : Fin (m * m) → Bool,
      ((∃ σ : Equiv.Perm (Fin m), ∀ u : Fin m,
          (List.ofFn x).getD ((u : ℕ) * m + (σ u : ℕ)) false = true) →
        M.eval (List.ofFn x) = true) ∧
      (¬ (∃ σ : Equiv.Perm (Fin m), ∀ u : Fin m,
          (List.ofFn x).getD ((u : ℕ) * m + (σ u : ℕ)) false = true) →
        (Finset.univ.filter (fun p : Fin (m * m) => x p = true)).card ≤ m + r →
        M.eval (List.ofFn x) = false)) := by
  classical
  simp only [rowRead, nbr_eq]
  constructor
  · intro m e x S hw _ hr hd hmin
    have hrow (u : Fin m) : (row x u).Nonempty := by
      obtain ⟨v,hv⟩ := hr u
      exact ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩⟩
    have hc := minimalCount x S hrow hd hmin
    change wt x = m + e at hw
    constructor
    · change S.card + (heavy x S).card ≤ e + 2
      omega
    · intro B hB hl
      exact enlarge x S B hB hd hl
  · intro m r hm
    obtain ⟨U,hu,hne,hit⟩ := covering (w := r+2) hm (by omega)
    obtain ⟨M,hM,hcost,he⟩ := circuit hm U hne
    refine ⟨M,hM,hcost.trans ?_,fun x => ?_⟩
    · push_cast at hu
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hu) _
    · have eq : perfect x ↔ ∃ σ : Equiv.Perm (Fin m), ∀ u, x (finProdFinEquiv (u,σ u)) = true := by
        simp [perfect,row]
      constructor
      · intro hp
        exact (he x).mpr (accept U x (eq.mpr hp))
      · intro hn hw
        have h := reject x hit (fun hp => hn (eq.mp hp)) hw
        cases hv : M.eval (List.ofFn x)
        · rfl
        · exact (h ((he x).mp hv)).elim
