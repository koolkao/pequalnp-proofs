import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Combinatorics.SetFamily.Shadow
import Mathlib.Probability.ProbabilityMassFunction.Basic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_714.P567

private def close {n : ℕ} (S : Finset (Fin n)) (x : Fin n) (d : ℕ) : Prop :=
  x.val + 1 ≤ d ∨ ∃ a ∈ S, a < x ∧ x.val ≤ a.val + d

private def clears {n : ℕ} : ℕ → ℕ → Finset (Fin n) → Prop
  | 0, _, S => S = ∅
  | m + 1, f, S => ∃ x ∈ S, close S x (2 ^ f) ∧ clears m (f + 1) (S.erase x)

private theorem near_erase {n d : ℕ} {S : Finset (Fin n)} {x p : Fin n}
    (hx : close S x d) (hp : close S p d) : close (S.erase p) x (d * 2) := by
  rcases hx with hx | ⟨a, ha, hax, hxa⟩
  · exact Or.inl (by omega)
  by_cases h : a = p
  · subst a
    rcases hp with hp | ⟨b, hb, hbp, hpb⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨b, Finset.mem_erase.mpr ⟨ne_of_lt hbp, hb⟩, lt_trans hbp hax, by omega⟩
  · exact Or.inr ⟨a, Finset.mem_erase.mpr ⟨h, ha⟩, hax, by omega⟩

private theorem clears_erase {n m f : ℕ} {S : Finset (Fin n)} {p : Fin n}
    (hc : clears (m+1) f S) (hp : p ∈ S) (hn : close S p (2^f)) :
    clears m (f+1) (S.erase p) := by
  induction m generalizing f S with
  | zero =>
    obtain ⟨x, _, _, h⟩ := hc
    change S.erase x = ∅ at h
    by_cases he : p = x
    · simpa [he, clears] using h
    · have hh := Finset.mem_erase.mpr ⟨he, hp⟩
      rw [h] at hh
      exact False.elim (Finset.notMem_empty _ hh)
  | succ m ih =>
    obtain ⟨x, hx, hnx, h⟩ := hc
    by_cases he : p = x
    · simpa [he] using h
    · refine ⟨x, Finset.mem_erase.mpr ⟨Ne.symm he, hx⟩, ?_, ?_⟩
      · simpa [pow_succ] using near_erase hnx hn
      · rw [Finset.erase_right_comm]
        apply ih h (Finset.mem_erase.mpr ⟨he, hp⟩)
        simpa [pow_succ] using near_erase hn hnx

private theorem position_bound {n m f : ℕ} {S : Finset (Fin n)}
    (hc : clears m f S) (p : Fin n) (hp : p ∈ S) :
    p.val + 1 + 2^f ≤ 2^(f+m) := by
  induction m generalizing S p f with
  | zero =>
    change S = ∅ at hc
    simp [hc] at hp
  | succ m ih =>
    obtain ⟨x, hx, hn, h⟩ := hc
    have hpow : f + (m+1) = f+1+m := by omega
    rw [hpow]
    by_cases he : p = x
    · subst p
      rcases hn with hn | ⟨a, ha, hax, hxa⟩
      · have hle : 2^(f+1) ≤ 2^(f+1+m) := Nat.pow_le_pow_right (by decide) (by omega)
        rw [pow_succ] at hle
        omega
      · have hi := ih h a (Finset.mem_erase.mpr ⟨ne_of_lt hax, ha⟩)
        rw [pow_succ] at hi
        omega
    · have hi := ih h p (Finset.mem_erase.mpr ⟨he, hp⟩)
      rw [pow_succ] at hi
      omega

private def good {n : ℕ} (t : ℕ) (S : Finset (Fin n)) : Prop :=
  S.card ≤ t ∧ clears S.card (t-S.card) S

private theorem good_toggle {n t : ℕ} {S : Finset (Fin n)} {p : Fin n}
    (hp : p ∈ S) (hc : S.card ≤ t) (hn : close S p 1) :
    good t S ↔ good t (S.erase p) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr ⟨p, hp⟩)
  have he : (S.erase p).card = m := by rw [Finset.card_erase_of_mem hp, hm]; omega
  have hf : t-m = (t-S.card)+1 := by omega
  have hn' : close S p (2^(t-S.card)) := by
    have h1 : 0 < 2^(t-S.card) := Nat.two_pow_pos _
    rcases hn with h | ⟨a, ha, hax, hxa⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨a, ha, hax, by omega⟩
  simp only [good, he, hf]
  constructor
  · rintro ⟨_, hh⟩
    refine ⟨by omega, ?_⟩
    apply clears_erase (p := p) _ hp hn'
    exact hm ▸ hh
  · rintro ⟨_, hh⟩
    refine ⟨hc, ?_⟩
    rw [hm]
    exact ⟨p, hp, by simpa only [← hm] using hn', by simpa only [← hm] using hh⟩

private noncomputable def weight (F : Type) [Field F] {n : ℕ} (t : ℕ)
    (P : Finset (Fin n)) : F := by
  classical
  exact if good t P then (-1)^P.card else 0

private noncomputable def kernelVal (F : Type) [Field F] {n : ℕ} (t : ℕ)
    (Z : Finset (Fin n)) : F :=
  ∑ P : Finset (Fin n), if Z ⊆ P then weight F t P else 0

private theorem weight_empty (F : Type) [Field F] {n : ℕ} (t : ℕ) :
    weight F t (∅ : Finset (Fin n)) = 1 := by
  simp [weight, good, clears]

private theorem last_zero (F : Type) [Field F] {t : ℕ} {Z : Finset (Fin (2^t))}
    {p : Fin (2^t)} (hl : p.val + 1 = 2^t) (hp : p ∈ Z) :
    kernelVal F t Z = 0 := by
  apply Finset.sum_eq_zero
  intro P _
  by_cases hs : Z ⊆ P
  · have hg : ¬ good t P := by
      rintro ⟨hh, h⟩
      have he := position_bound h p (hs hp)
      rw [Nat.sub_add_cancel hh, hl] at he
      have := Nat.two_pow_pos (t - P.card)
      omega
    simp [hs, weight, hg]
  · simp [hs]

private theorem local_sum (F : Type) [Field F] {n t : ℕ} {Z : Finset (Fin n)}
    {p : Fin n} (hp : p ∉ Z) (hn : close Z p 1) :
    kernelVal F t Z = ∑ P ∈ (Finset.univ.erase p).powersetCard t,
      if Z ⊆ insert p P then weight F t P else 0 := by
  classical
  let A := (Finset.univ : Finset (Fin n)).erase p
  let term := fun P : Finset (Fin n) => if Z ⊆ P then weight F t P else 0
  have ha : p ∉ A := Finset.notMem_erase _ _
  have hall : Finset.univ = (insert p A).powerset := by simp [A]
  unfold kernelVal
  change ∑ P, term P = _
  rw [hall, Finset.sum_powerset_insert ha, ← Finset.sum_add_distrib]
  change _ = ∑ P ∈ A.powersetCard t, _
  rw [Finset.powersetCard_eq_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro P hP
  have hpa : P ⊆ A := Finset.mem_powerset.mp hP
  have hnp : p ∉ P := fun h => ha (hpa h)
  have hi : (insert p P).card = P.card+1 := Finset.card_insert_of_notMem hnp
  have hsub : Z ⊆ insert p P ↔ Z ⊆ P := by
    constructor
    · intro h i hi'
      exact (Finset.mem_insert.mp (h hi')).resolve_left (fun hh => hp (hh ▸ hi'))
    · exact fun h => h.trans (Finset.subset_insert _ _)
  by_cases hz : Z ⊆ P
  · have hnear : close (insert p P) p 1 := by
      rcases hn with h | ⟨a, ha', hlt, hle⟩
      · exact Or.inl h
      · exact Or.inr ⟨a, Finset.mem_insert_of_mem (hz ha'), hlt, hle⟩
    by_cases hlt : P.card < t
    · have he := good_toggle (p := p) (Finset.mem_insert_self p P)
          (show (insert p P).card ≤ t by omega) hnear
      rw [Finset.erase_insert hnp] at he
      by_cases hg : good t P <;> simp [term, hz, hsub, weight, he, hi, pow_succ, Nat.ne_of_lt hlt, hg]
    · have hbad : ¬ good t (insert p P) := fun h => by have := h.1; omega
      by_cases he : P.card = t
      · simp [term, hz, hsub, he, weight, hbad]
      · have hb : ¬ good t P := fun h => by have := h.1; omega
        simp [term, hz, hsub, he, weight, hbad, hb]
  · simp [term, hz, hsub]

private def misses {n b : ℕ} (y : Fin n → Finset (Fin b)) (x : Fin n → Fin b) :=
  Finset.univ.filter fun i => x i ∈ y i

private theorem full_columns (F : Type) [Field F] {n b t : ℕ}
    (H : Submodule F ((Fin n → Fin b) → F))
    (hH : ∀ y : Fin n → Finset (Fin b), (fun x => kernelVal F t (misses y x)) ∈ H) :
    H = ⊤ := by
  classical
  have hdelta (a : Fin n → Fin b) : (fun x => if x = a then (1:F) else 0) ∈ H := by
    let z : Finset (Fin n) → (Fin n → Fin b) → F := fun Q x =>
      if ∀ i ∉ Q, x i = a i then weight F t Q else 0
    have hz (P : Finset (Fin n)) : z P ∈ H := by
      refine Finset.strongDownwardInductionOn (p := fun Q => z Q ∈ H) (n := n) P ?_ (by simpa using P.card_le_univ)
      intro P ih _
      let y : Fin n → Finset (Fin b) := fun i => if i ∈ P then Finset.univ else Finset.univ.erase (a i)
      have he (x) (Q : Finset (Fin n)) :
          misses y x ⊆ Q ↔ P ⊆ Q ∧ ∀ i ∉ Q, x i = a i := by
        simp only [misses, Finset.subset_iff, Finset.mem_filter, Finset.mem_univ, true_and, y]
        constructor
        · intro h
          refine ⟨fun i hi => h (by simp [hi]), ?_⟩
          intro i hi
          by_contra hne
          exact hi (h (by split_ifs <;> simp [hne]))
        · rintro ⟨h, h'⟩ i hi
          by_contra hn
          have hp : i ∉ P := fun hh => hn (h hh)
          simp [hp, h' i hn] at hi
      let A := Finset.univ.filter (fun Q : Finset (Fin n) => P ⊆ Q)
      have hsum : ∑ Q ∈ A, z Q ∈ H := by
        convert hH y using 1
        ext x
        simp only [kernelVal, Finset.sum_apply, A, Finset.sum_filter, he, z]
        apply Finset.sum_congr rfl
        intro Q _
        split_ifs <;> tauto
      have hp : P ∈ A := by simp [A]
      rw [← Finset.add_sum_erase A (fun Q => z Q) hp] at hsum
      exact (H.add_mem_iff_left (H.sum_mem (fun Q hQ => ih (by simpa using Q.card_le_univ) (by
        have h := Finset.mem_erase.mp hQ
        exact lt_of_le_of_ne (Finset.mem_filter.mp h.2).2 h.1.symm)))).mp hsum
    have he : (fun x => if x = a then (1:F) else 0) = z ∅ := by
      funext x
      simp [z, weight_empty, funext_iff]
    rw [he]
    exact hz ∅
  apply top_unique
  intro f _
  have hmem := H.sum_mem (t := Finset.univ) (fun a _ => H.smul_mem (f a) (hdelta a))
  convert hmem using 1
  ext x
  simp [Finset.sum_apply, mul_ite]

private theorem gate_factors (F : Type) [Field F] {X Y : Type} {s d : ℕ}
    (v : Fin s → (Fin d → F)) (τ : Fin d → F)
    (pos : X → Fin s → Prop) (neg : Y → Fin s → Prop)
    (acc : ∀ x, τ ∈ Submodule.span F (v '' {j | pos x j}))
    (rej : ∀ y, τ ∉ Submodule.span F (v '' {j | neg y j})) :
    ∃ (a : X → Fin s → F) (c : Y → Fin s → F),
      (∀ x y, ∑ j, a x j * c y j = 1) ∧ (∀ x j, a x j ≠ 0 → pos x j) ∧
        (∀ y j, c y j ≠ 0 → ¬ neg y j) := by
  classical
  have hpos (x) : ∃ a : Fin s → F, (∑ j, a j • v j = τ) ∧ ∀ j, a j ≠ 0 → pos x j := by
    let S := Finset.univ.filter (pos x)
    have hm : τ ∈ Submodule.span F (v '' (S : Set (Fin s))) := by simpa [S] using acc x
    obtain ⟨a, ha⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' F).mp hm
    refine ⟨fun j => if j ∈ S then a j else 0, ?_, ?_⟩
    · simpa [ite_smul, ← Finset.sum_filter] using ha
    · intro j hj
      by_contra hn
      exact hj (by simp [S, hn])
  choose a ha hapos using hpos
  have hneg (y) : ∃ f : (Fin d → F) →ₗ[F] F, f τ = 1 ∧ ∀ j, neg y j → f (v j) = 0 := by
    let W := Submodule.span F (v '' {j | neg y j})
    have ht : W.mkQ τ ≠ 0 := fun h => rej y ((Submodule.Quotient.mk_eq_zero W).mp h)
    obtain ⟨g, hg⟩ := Module.Projective.exists_dual_eq_one F ht
    refine ⟨g.comp W.mkQ, hg, fun j hj => ?_⟩
    have hz : W.mkQ (v j) = 0 := (Submodule.Quotient.mk_eq_zero W).mpr (Submodule.subset_span ⟨j, hj, rfl⟩)
    simp [hz]
  choose f hf hfzero using hneg
  refine ⟨a, fun y j => f y (v j), ?_, hapos, fun y j hn hj => hn (hfzero y j hj)⟩
  intro x y
  have he := congrArg (f y) (ha x)
  simpa [map_sum, hf] using he

private def choices {n : ℕ} (t : ℕ) (p : Fin n) :=
  (Finset.univ.erase p).powersetCard t

private def residual {n : ℕ} (p : Fin n) (P : Finset (Fin n)) :=
  (insert p P)ᶜ

private theorem residual_size {n t : ℕ} (p : Fin n) (P : ↥(choices t p)) :
    (residual p P.val).card = n-(t+1) := by
  have ⟨hs, hc⟩ := Finset.mem_powersetCard.mp P.property
  have hp : p ∉ P.val := fun h => Finset.notMem_erase _ _ (hs h)
  rw [residual, Finset.card_compl, Finset.card_insert_of_notMem hp, hc, Fintype.card_fin]

private theorem lift_bound (F : Type) [Field F] {n b t s : ℕ} (hb : 0 < b) (ht : t+1 ≤ n)
    (a : (Fin n → Fin b) → Fin s → F) (c : (Fin n → Finset (Fin b)) → Fin s → F)
    (p : Fin s → Fin n)
    (hsum : ∀ x y, ∑ j, a x j * c y j = 1)
    (hrect : ∀ j,
      (∀ x y, a x j * c y j ≠ 0 → kernelVal F t (misses y x) = 0) ∨
      (∀ x y, a x j * c y j ≠ 0 → p j ∉ misses y x ∧ close (misses y x) (p j) 1)) :
    b^(t+1) ≤ s * (n-1).choose t := by
  classical
  let I := (j : Fin s) × (P : ↥(choices t (p j))) × (↥(residual (p j) P.val) → Fin b)
  let gen : I → (Fin n → Fin b) → F := fun ⟨j, P, u⟩ x =>
    if (fun i : ↥(residual (p j) P.val) => x i) = u then a x j else 0
  let H := Submodule.span F (Set.range gen)
  have hlocal (j) (P : ↥(choices t (p j))) (y : Fin n → Finset (Fin b)) :
      (fun x => (if misses y x ⊆ insert (p j) P.val then weight F t P.val else 0) * a x j) ∈ H := by
    let R := residual (p j) P.val
    let g (u : ↥R → Fin b) : F := if ∀ i : ↥R, u i ∉ y i then weight F t P.val else 0
    have h := H.sum_mem (t := Finset.univ) (fun u _ => H.smul_mem (g u)
        (Submodule.subset_span (Set.mem_range_self (f := gen) ⟨j, P, u⟩)))
    convert h using 1
    ext x
    have he : misses y x ⊆ insert (p j) P.val ↔ ∀ i : ↥R, x i ∉ y i := by
      constructor
      · intro hs i hi
        exact (Finset.mem_compl.mp i.property) (hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))
      · intro hs i hi
        by_contra hn
        exact hs ⟨i, Finset.mem_compl.mpr hn⟩ (Finset.mem_filter.mp hi).2
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, gen]
    rw [Finset.sum_eq_single (fun i : ↥R => x i)]
    · rw [ite_eq_left (show (fun i : ↥(residual (p j) P.val) => x i) = (fun i : ↥R => x i) by rfl)]
      simp only [he, g]
    · intro u _ hu
      rw [ite_eq_right (show (fun i : ↥(residual (p j) P.val) => x i) ≠ u from Ne.symm hu), mul_zero]
    · simp

  have hterm (j) (y : Fin n → Finset (Fin b)) :
      (fun x => a x j * c y j * kernelVal F t (misses y x)) ∈ H := by
    rcases hrect j with h | h
    · convert H.zero_mem using 1
      ext x
      by_cases hz : a x j * c y j = 0
      · simp [hz]
      · simp [h x y hz]
    · have h' := H.smul_mem (c y j) (H.sum_mem (t := Finset.univ)
          (fun P _ => hlocal j P y))
      convert h' using 1
      ext x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_mul]
      by_cases hz : a x j * c y j = 0
      · rcases mul_eq_zero.mp hz with hz | hz <;> simp [hz]
      · obtain ⟨hp, hc⟩ := h x y hz
        rw [local_sum F hp hc]
        let B := fun P : Finset (Fin n) => if misses y x ⊆ insert (p j) P then weight F t P else 0
        change _ * (∑ P ∈ choices t (p j), B P) = c y j * ((∑ P : ↥(choices t (p j)), B P.val) * a x j)
        rw [Finset.sum_coe_sort (choices t (p j)) B]
        ring
  have htop : H = ⊤ := by
    apply full_columns F (t := t)
    intro y
    have h := H.sum_mem (t := Finset.univ) (fun j _ => hterm j y)
    convert h using 1
    ext x
    simp [Finset.sum_apply, ← Finset.sum_mul, hsum]
  have hdim := finrank_range_le_card (R := F) gen
  change Module.finrank F H ≤ Fintype.card I at hdim
  rw [htop] at hdim
  have hcard (j : Fin s) : Fintype.card (↥(choices t (p j))) = (n-1).choose t := by
    rw [Fintype.card_coe, choices, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  simp only [I, Fintype.card_sigma, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
    residual_size, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hdim
  simp only [finrank_top, Module.finrank_pi, Fintype.card_fun, Fintype.card_fin] at hdim
  change b^n ≤ ∑ j : Fin s, (choices t (p j)).card * b^(n-(t+1)) at hdim
  simp only [← Fintype.card_coe, hcard, Finset.sum_const,
    nsmul_eq_mul, ← Nat.mul_assoc] at hdim
  apply Nat.le_of_mul_le_mul_right (c := b^(n-(t+1))) _ (Nat.pow_pos hb)
  rw [← pow_add, Nat.add_sub_of_le ht]
  simpa using hdim

private def hole {n : ℕ} (Z : Finset (Fin n)) (i : ℕ) : ℕ :=
  if h : 0 < i ∧ i ≤ n then
    if (⟨i-1, by omega⟩ : Fin n) ∈ Z then i else i-1
  else i-1

private theorem hole_bounds {n : ℕ} (Z : Finset (Fin n)) (i : ℕ) :
    i-1 ≤ hole Z i ∧ hole Z i ≤ i := by
  unfold hole
  split_ifs <;> omega

private def indexAt {n : ℕ} (hn : 0 < n) (j : ℕ) : Fin n :=
  ⟨min (j-1) (n-1), by omega⟩

private theorem collision {n i j : ℕ} (hn : 0 < n) {Z : Finset (Fin n)}
    (hlt : i < j) (he : hole Z i = hole Z j) :
    if j ≤ n then indexAt hn j ∉ Z ∧ close Z (indexAt hn j) 1
    else ∃ p ∈ Z, p.val + 1 = n := by
  obtain ⟨hi₁, hi₂⟩ := hole_bounds Z i
  obtain ⟨hj₁, hj₂⟩ := hole_bounds Z j
  have hj : j = i+1 := by omega
  have hi : hole Z i = i := by omega
  have hr : hole Z j = j-1 := by omega
  have leftMem (h : 0 < i) : ∃ q ∈ Z, q.val+1 = i := by
    unfold hole at hi
    split at hi
    · rename_i h'
      split at hi
      · rename_i hh
        exact ⟨⟨i-1, by omega⟩, hh, by dsimp; omega⟩
      · omega
    · omega
  split
  · rename_i hn'
    have hh : 0 < j ∧ j ≤ n := ⟨by omega, hn'⟩
    have hv : (indexAt hn j).val = j-1 := by simp [indexAt, Nat.min_eq_left (by omega : j-1 ≤ n-1)]
    have hp : indexAt hn j ∉ Z := by
      rw [hole, dite_eq_left hh] at hr
      have eqp : indexAt hn j = ⟨j-1, by omega⟩ := Fin.ext hv
      rw [eqp]
      split at hr
      · omega
      · assumption
    refine ⟨hp, ?_⟩
    by_cases h : i = 0
    · exact Or.inl (by omega)
    · obtain ⟨q, hq, hvq⟩ := leftMem (by omega)
      exact Or.inr ⟨q, hq, (show q.val < (indexAt hn j).val by omega), by omega⟩
  · rename_i hh
    obtain ⟨q, hq, hvq⟩ := leftMem (by omega)
    exact ⟨q, hq, by have := q.isLt; omega⟩

private theorem collide_both {n i j : ℕ} (hn : 0 < n) {Z : Finset (Fin n)}
    (hne : i ≠ j) (he : hole Z i = hole Z j) :
    if max i j ≤ n then indexAt hn (max i j) ∉ Z ∧ close Z (indexAt hn (max i j)) 1
    else ∃ p ∈ Z, p.val+1 = n := by
  rcases lt_or_gt_of_ne hne with h | h
  · simpa only [max_eq_right h.le] using collision hn h he
  · simpa only [max_eq_left h.le] using collision hn h he.symm

private theorem completeMap {A B : Type} [Fintype B] (f g : A → B)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ e : Equiv.Perm B, ∀ u, e (f u) = g u := by
  classical
  let q := (Equiv.ofInjective f hf).symm.trans (Equiv.ofInjective g hg)
  let r : ↥((Set.range f)ᶜ) ≃ ↥((Set.range g)ᶜ) := Fintype.equivOfCardEq (by
    rw [Fintype.card_compl_set, Fintype.card_compl_set, Fintype.card_congr q])
  let e := (Equiv.Set.sumCompl (Set.range f)).symm.trans
    ((q.sumCongr r).trans (Equiv.Set.sumCompl (Set.range g)))
  refine ⟨e, fun u => ?_⟩
  have hf' := Equiv.Set.sumCompl_apply_inl (Set.range f) (Equiv.ofInjective f hf u)
  have h : (Equiv.Set.sumCompl (Set.range f)).symm (f u) =
      Sum.inl ((Equiv.ofInjective f hf) u) :=
    (Equiv.symm_apply_eq _).mpr hf'.symm
  change (Equiv.Set.sumCompl (Set.range g)) ((q.sumCongr r)
    ((Equiv.Set.sumCompl (Set.range f)).symm (f u))) = g u
  rw [h]
  change (q ((Equiv.ofInjective f hf) u)).val = g u
  simp [q]

private def ptr {n b : ℕ} (hb : 0 < b) (x : Fin n → Fin b) (g : ℕ) : Fin b :=
  if h : 0 < g ∧ g ≤ n then x ⟨g-1, by omega⟩ else ⟨0,hb⟩

private def digit {b : ℕ} (hb : 0 < b) (i : ℕ) : Fin b := ⟨i % b, Nat.mod_lt _ hb⟩

private theorem color_bound {n k b : ℕ} (hk : (n+2)*b ≤ k) (_hb : 0 < b)
    (Z : Finset (Fin n)) (i : Fin k) (a : Fin b) :
    hole Z (i.val / b) * b + a.val < k-1 := by
  let g := i.val / b
  have hi := i.isLt
  have ha := a.isLt
  have hnear := (hole_bounds Z g).2
  have hstep : hole Z g * b + a.val < (hole Z g + 1)*b := by
    rw [Nat.add_mul, one_mul]
    omega
  by_cases h : g ≤ n
  · have h₁ := Nat.mul_le_mul_right b (show hole Z g + 1 ≤ n+1 by omega)
    have h₂ : (n+2)*b = (n+1)*b + b := Nat.succ_mul _ _
    change hole Z g * b + _ < _
    omega
  · have he : hole Z g = g-1 := by simp [hole, h]
    have hd := Nat.div_add_mod' i.val b
    change g*b + _ = _ at hd
    rw [he, Nat.sub_add_cancel (by omega : 1 ≤ g)] at hstep
    change hole Z g * b + _ < _
    rw [he]
    omega

private theorem pair_eq {b h₁ h₂ : ℕ} (hb : 0 < b) {a₁ a₂ : Fin b}
    (he : h₁*b + a₁.val = h₂*b + a₂.val) : h₁ = h₂ ∧ a₁ = a₂ := by
  have hv := congrArg (fun z => z / b) he
  simp [Nat.add_comm, Nat.add_mul_div_right, hb, Nat.div_eq_of_lt a₁.isLt,
    Nat.div_eq_of_lt a₂.isLt] at hv
  refine ⟨hv, Fin.ext ?_⟩
  rwa [hv, Nat.add_left_cancel_iff] at he

private def colorCode {n k b : ℕ} (hb : 0 < b) (hk : (n+2)*b ≤ k)
    (y : Fin n → Finset (Fin b)) (i : Fin k) (u : Fin b) : Fin (k-1) :=
  let tag := u + digit hb i.val
  ⟨hole (misses y (fun _ => u)) (i.val / b) * b + tag.val, color_bound hk hb _ i tag⟩

private theorem encoded {n k b : ℕ} (hb : 0 < b) (hk : (n+2)*b ≤ k) :
    ∃ (C : (Fin n → Fin b) → Fin k → Fin (k-1))
      (χ : (Fin n → Finset (Fin b)) → Fin k × Fin (k-1) → Fin (k-1)),
      (∀ y i col, (Finset.univ.filter (fun u => χ y (i,u) = col)).card = 1) ∧
      ∀ x y i j, i ≠ j → χ y (i,C x i) = χ y (j,C x j) →
        i.val / b ≠ j.val / b ∧
        hole (misses y x) (i.val / b) = hole (misses y x) (j.val / b) := by
  classical
  let : NeZero b := ⟨by omega⟩
  have hbk : b ≤ k-1 := by
    have : 2*b ≤ (n+2)*b := Nat.mul_le_mul_right _ (by omega)
    omega
  let f (u : Fin b) : Fin (k-1) := Fin.castLE hbk u
  have hf : Function.Injective f := fun a c h => Fin.ext (congrArg (Fin.val (n := k-1)) h)
  have hinj (y : Fin n → Finset (Fin b)) (i : Fin k) :
      Function.Injective (colorCode hb hk y i) := by
    intro u w h
    have he := (pair_eq hb (congrArg Fin.val h)).2
    exact add_right_cancel he
  choose e he using fun y i => completeMap f (colorCode hb hk y i) hf (hinj y i)
  refine ⟨fun x i => f (ptr hb x (i.val / b)), fun y z => e y z.1 z.2, ?_, ?_⟩
  · intro y i col
    apply Finset.card_eq_one.mpr
    refine ⟨(e y i).symm col, ?_⟩
    ext u
    simp [(e y i).eq_symm_apply]
  · intro x y i j hij h
    change e y i (f (ptr hb x (i.val / b))) = e y j (f (ptr hb x (j.val / b))) at h
    rw [he, he] at h
    obtain ⟨hh, ht⟩ := pair_eq hb (congrArg Fin.val h)
    have hv (g : ℕ) : hole (misses y (fun _ => ptr hb x g)) g = hole (misses y x) g := by
      by_cases ha : 0 < g ∧ g ≤ n
      · simp [hole, ha, ptr, misses]
      · simp [hole, ha]
    refine ⟨?_, (hv _).symm.trans (hh.trans (hv _))⟩
    intro hg
    change ptr hb x (i.val / b) + digit hb i.val = ptr hb x (j.val / b) + digit hb j.val at ht
    rw [hg] at ht
    have hd := congrArg Fin.val (add_left_cancel ht)
    change i.val % b = j.val % b at hd
    apply hij
    apply Fin.ext
    have hi := Nat.div_add_mod' i.val b
    rw [hg, hd, Nat.div_add_mod'] at hi
    exact hi.symm

private theorem hardBound (k s d : ℕ) (v : Fin s → (Fin d → ZMod 2)) (τ : Fin d → ZMod 2)
  (ℓ : Fin s → (Fin k × Fin (k - 1)) × (Fin k × Fin (k - 1))) :
  (∀ j : Fin s, (ℓ j).1.1 ≠ (ℓ j).2.1) →
  (∀ c : Fin k → Fin (k - 1),
    τ ∈ Submodule.span (ZMod 2) (Set.image v {j : Fin s |
      c (ℓ j).1.1 = (ℓ j).1.2 ∧ c (ℓ j).2.1 = (ℓ j).2.2})) →
  (∀ χ : Fin k × Fin (k - 1) → Fin (k - 1),
    (∀ (i : Fin k) (col : Fin (k - 1)),
      (Finset.univ.filter (fun u : Fin (k - 1) => χ (i, u) = col)).card = 1) →
    τ ∉ Submodule.span (ZMod 2) (Set.image v {j : Fin s | χ (ℓ j).1 ≠ χ (ℓ j).2})) →
  ∀ (t b : ℕ), 0 < b → (2^t+2)*b ≤ k →
    b^(t+1) ≤ s * (2^t-1).choose t := by
  classical
  intro hdiff acc rej t b hb hk
  let n := 2^t
  have hn : 0 < n := Nat.two_pow_pos _
  obtain ⟨C, χ, hbal, hχ⟩ := encoded (n := n) hb hk
  let pos (x : Fin n → Fin b) (j : Fin s) :=
    C x (ℓ j).1.1 = (ℓ j).1.2 ∧ C x (ℓ j).2.1 = (ℓ j).2.2
  let neg (y : Fin n → Finset (Fin b)) (j : Fin s) := χ y (ℓ j).1 ≠ χ y (ℓ j).2
  obtain ⟨a, c, hsum, ha, hc⟩ := gate_factors (ZMod 2) v τ pos neg
    (fun x => acc (C x)) (fun y => rej (χ y) (hbal y))
  let r (j : Fin s) := max ((ℓ j).1.1.val / b) ((ℓ j).2.1.val / b)
  apply lift_bound (ZMod 2) (n := n) hb Nat.lt_two_pow_self a c
    (fun j => indexAt hn (r j)) hsum
  intro j
  have geom (x y) (h : a x j * c y j ≠ 0) := by
    obtain ⟨h₁,h₂⟩ := ha x j (left_ne_zero_of_mul h)
    have he : χ y (ℓ j).1 = χ y (ℓ j).2 := not_ne_iff.mp (hc y j (right_ne_zero_of_mul h))
    obtain ⟨hd, he'⟩ := hχ x y (ℓ j).1.1 (ℓ j).2.1 (hdiff j) (by
      simpa only [h₁,h₂] using he)
    exact collide_both hn hd he'
  by_cases hh : r j ≤ n
  · right
    intro x y h
    have hg := geom x y h
    change (if r j ≤ n then _ else _) at hg
    rw [ite_eq_left hh] at hg
    exact hg
  · left
    intro x y h
    have hg := geom x y h
    change (if r j ≤ n then _ else _) at hg
    rw [ite_eq_right hh] at hg
    obtain ⟨q,hq,hv⟩ := hg
    exact last_zero (ZMod 2) hv hq

end PEqualNP.Outside.L_clb_714.P567

namespace PEqualNP.Outside.L_clb_714

theorem P567 : ∀ C : ℕ, ∃ k₀ : ℕ, ∀ (k s d : ℕ) (v : Fin s → (Fin d → ZMod 2)) (τ : Fin d → ZMod 2)
  (ℓ : Fin s → (Fin k × Fin (k - 1)) × (Fin k × Fin (k - 1))),
  k₀ ≤ k → τ ≠ 0 →
  (∀ j : Fin s, (ℓ j).1.1 ≠ (ℓ j).2.1) →
  (∀ c : Fin k → Fin (k - 1),
    τ ∈ Submodule.span (ZMod 2) (Set.image v {j : Fin s |
      c (ℓ j).1.1 = (ℓ j).1.2 ∧ c (ℓ j).2.1 = (ℓ j).2.2})) →
  (∀ χ : Fin k × Fin (k - 1) → Fin (k - 1),
    (∀ (i : Fin k) (col : Fin (k - 1)),
      (Finset.univ.filter (fun u : Fin (k - 1) => χ (i, u) = col)).card = 1) →
    τ ∉ Submodule.span (ZMod 2) (Set.image v {j : Fin s | χ (ℓ j).1 ≠ χ (ℓ j).2})) →
  k ^ C < s := by
  intro C
  let m := 2^C+2
  let D := (2^C-1).choose C
  let A := (2*m)^C * D
  refine ⟨(A+1)*m, ?_⟩
  intro k s d v τ ℓ hk _ hdiff acc rej
  have hm : 0 < m := Nat.zero_lt_succ _
  let b := k / m
  have hA : A+1 ≤ b := (Nat.le_div_iff_mul_le hm).mpr hk
  have hb : 0 < b := by omega
  have hbound := L_clb_714.P567.hardBound k s d v τ ℓ hdiff acc rej C b hb (Nat.mul_div_le k m)
  change b^(C+1) ≤ s*D at hbound
  have hk' : k ≤ (2*m)*b := calc
    k ≤ m*(b+1) := (Nat.lt_mul_div_succ k hm).le
    _ ≤ m*(b+b) := Nat.mul_le_mul_left _ (by omega)
    _ = (2*m)*b := by ring
  by_contra! hs
  have hle : b^C*b ≤ b^C*A := calc
    b^C*b = b^(C+1) := (pow_succ _ _).symm
    _ ≤ s*D := hbound
    _ ≤ ((2*m)*b)^C * D := Nat.mul_le_mul_right _ (hs.trans (Nat.pow_le_pow_left hk' _))
    _ = b^C*A := by rw [mul_pow]; dsimp [A]; ring
  have := Nat.le_of_mul_le_mul_left hle (Nat.pow_pos hb)
  omega

end PEqualNP.Outside.L_clb_714

namespace PEqualNP.Outside.L_clb_714.P525

private def flower {α : Type} [DecidableEq α] (F : Finset (Finset α)) (p : ℕ) :=
  ∃ P ⊆ F, P.card = p ∧ ∃ C : Finset α, (∀ a ∈ P, C ⊆ a) ∧
    ∀ a ∈ P, ∀ b ∈ P, a ≠ b → a ∩ b = C

private theorem large_flower {α : Type} [DecidableEq α] (l p : ℕ) (hp : 2 ≤ p)
    (F : Finset (Finset α)) (hu : ∀ a ∈ F, a.card ≤ l)
    (ha : ∀ a ∈ F, ∀ b ∈ F, a ⊆ b → a = b)
    (h : l.factorial * (p-1)^l < F.card) : flower F p := by
  classical
  induction l generalizing F with
  | zero =>
    have hh : F ⊆ {∅} := by
      intro a hA
      simpa using Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hu _ hA))
    have := Finset.card_le_card hh
    simp at this h
    omega
  | succ l ih =>
    let pool := F.powerset.filter fun (B : Finset (Finset α)) => (↑B : Set (Finset α)).PairwiseDisjoint id
    obtain ⟨B, hB, hmax⟩ := Finset.exists_max_image pool Finset.card
      (show pool.Nonempty from ⟨∅, by simp [pool]⟩)
    obtain ⟨hBF', hd⟩ := Finset.mem_filter.mp hB
    have hBF := Finset.mem_powerset.mp hBF'
    by_cases hb : p ≤ B.card
    · obtain ⟨P, hP, hPc⟩ := Finset.exists_subset_card_eq hb
      refine ⟨P, hP.trans hBF, hPc, ∅, fun _ _ => Finset.empty_subset _, ?_⟩
      intro a hA b hB hab
      exact Finset.disjoint_iff_inter_eq_empty.mp (hd (hP hA) (hP hB) hab)
    let V := B.biUnion id
    have hv : V.card ≤ (l+1)*(p-1) := calc
      V.card ≤ ∑ a ∈ B, a.card := Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ B, (l+1) := Finset.sum_le_sum (fun a hA => hu a (hBF hA))
      _ ≤ _ := by simp [Nat.mul_comm (l+1)]; omega
    have hit (a : Finset α) (hA : a ∈ F) : ∃ x ∈ V, x ∈ a := by
      by_contra! he
      have hne : a.Nonempty := by
        by_contra! hh
        have hzero : a = ∅ := by simpa using hh
        have hs : F ⊆ {a} := fun b hbf => by
          simpa using (ha a hA b hbf (by simp [hzero])).symm
        have hc := Finset.card_le_card hs
        simp only [Finset.card_singleton] at hc
        have hp' : 0 < p - 1 := by omega
        have hpw := Nat.pow_pos hp' (n := l+1)
        have hf := Nat.factorial_pos (l+1)
        nlinarith
      have dis (b : Finset α) (hbB : b ∈ B) : Disjoint a b := by
        apply Finset.disjoint_left.mpr
        intro x hxa hxb
        exact he x (Finset.mem_biUnion.mpr ⟨b,hbB,hxb⟩) hxa
      have hn : a ∉ B := by
        intro hm
        obtain ⟨x,hx⟩ := hne
        exact Finset.disjoint_left.mp (dis a hm) hx hx
      have hin : insert a B ∈ pool := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_powerset.mpr (Finset.insert_subset hA hBF), ?_⟩
        intro b hbb c hcc hbc
        rcases Finset.mem_insert.mp hbb with rfl | hmem
        · rcases Finset.mem_insert.mp hcc with rfl | hcc
          · exact (hbc rfl).elim
          · exact dis c hcc
        · rcases Finset.mem_insert.mp hcc with rfl | hcc
          · exact (dis b hmem).symm
          · exact hd hmem hcc hbc
      have := hmax _ hin
      rw [Finset.card_insert_of_notMem hn] at this
      omega
    let group := fun x : α => F.filter fun a => x ∈ a
    have cover : F ⊆ V.biUnion group := by
      intro a hA
      obtain ⟨x,hx, hxa⟩ := hit a hA
      exact Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_filter.mpr ⟨hA,hxa⟩⟩
    obtain ⟨x, _, hx⟩ : ∃ x ∈ V, l.factorial * (p-1)^l < (group x).card := by
      by_contra! hh
      have hc := calc
        F.card ≤ (V.biUnion group).card := Finset.card_le_card cover
        _ ≤ ∑ x ∈ V, (group x).card := Finset.card_biUnion_le
        _ ≤ ∑ _x ∈ V, l.factorial * (p-1)^l := Finset.sum_le_sum hh
        _ ≤ ((l+1)*(p-1)) * (l.factorial * (p-1)^l) := by simpa using Nat.mul_le_mul_right (l.factorial * (p-1)^l) hv
      rw [Nat.factorial_succ, pow_succ] at h
      nlinarith only [h, hc]
    let G := (group x).image (fun a => a.erase x)
    have hinj : Set.InjOn (fun a : Finset α => a.erase x) ↑(group x) := by
      intro a hA b hB he
      simpa [Finset.insert_erase (Finset.mem_filter.mp hA).2,
        Finset.insert_erase (Finset.mem_filter.mp hB).2] using congrArg (insert x) he
    have liftG {a : Finset α} (hm : a ∈ G) : insert x a ∈ F ∧ x ∉ a := by
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨hbf,hxb⟩ := Finset.mem_filter.mp hb
      simp [Finset.insert_erase hxb,hbf]
    have huc (a : Finset α) (hm : a ∈ G) : a.card ≤ l := by
      obtain ⟨h1,h2⟩ := liftG hm
      have := hu _ h1
      rw [Finset.card_insert_of_notMem h2] at this
      omega
    have hac (a : Finset α) (hA : a ∈ G) (b : Finset α) (hb : b ∈ G) (hs : a ⊆ b) : a = b := by
      have he := ha _ (liftG hA).1 _ (liftG hb).1 (Finset.insert_subset_insert _ hs)
      simpa [(liftG hA).2,(liftG hb).2] using congrArg (fun s : Finset α => s.erase x) he
    obtain ⟨P,hP,hPc,C,hC,hI⟩ := ih G huc hac (by rwa [Finset.card_image_of_injOn hinj])
    refine ⟨P.image (insert x), ?_, ?_, insert x C, ?_, ?_⟩
    · intro a hm
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hm
      exact (liftG (hP hb)).1
    · rw [Finset.card_image_of_injOn, hPc]
      intro a hA b hb he
      simpa [(liftG (hP hA)).2,(liftG (hP hb)).2] using congrArg (fun s : Finset α => s.erase x) he
    · intro a hm
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hm
      exact Finset.insert_subset_insert _ (hC b hb)
    · intro a hA b hb hab
      obtain ⟨a',ha',rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨b',hb',rfl⟩ := Finset.mem_image.mp hb
      rw [← hI a' ha' b' hb' (fun he => hab (he ▸ rfl))]
      ext z
      simp
      tauto


private def wt {X : Type} (w : X → ℝ) (A : Finset X) := ∑ x ∈ A, w x

private theorem wt_mono {X : Type} {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) {A B : Finset X}
    (h : A ⊆ B) : wt w A ≤ wt w B :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun x _ _ => hw x)

private theorem wt_union {X : Type} [DecidableEq X] {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) (A B : Finset X) :
    wt w (A ∪ B) ≤ wt w A + wt w B := by
  have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := w)
  have hn : 0 ≤ ∑ x ∈ A ∩ B, w x := Finset.sum_nonneg (fun x _ => hw x)
  unfold wt
  linarith

private def up {α : Type} [DecidableEq α] (F : Finset (Finset α)) (K : Finset α) :=
  ∃ a ∈ F, a ⊆ K

private theorem shrink {α X : Type} [DecidableEq α] [DecidableEq X]
    (l p : ℕ) (hp : 2 ≤ p) (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (H : Finset α → Finset X) (hH : ∀ a b : Finset α, a ⊆ b → H b ⊆ H a)
    (r : ℝ) (hr : 0 ≤ r)
    (hf : ∀ P : Finset (Finset α), P.card = p → (∀ a ∈ P, a.card ≤ l) →
      ∀ C, (∀ a ∈ P, C ⊆ a) → (∀ a ∈ P, ∀ b ∈ P, a ≠ b → a ∩ b = C) →
        wt w (H C \ P.biUnion H) ≤ r)
    (F : Finset (Finset α)) (hu : ∀ a ∈ F, a.card ≤ l) :
    ∃ G : Finset (Finset α), G.card ≤ l.factorial * (p-1)^l ∧
      (∀ a ∈ G, a.card ≤ l) ∧ (∀ K, up F K → up G K) ∧
      wt w (G.biUnion H \ F.biUnion H) ≤ F.card * r := by
  classical
  by_cases hs : F.card ≤ l.factorial * (p-1)^l
  · refine ⟨F, hs, hu, fun _ h => h, ?_⟩
    simp [wt, mul_nonneg, hr]
  have step (G : Finset (Finset α)) (hcard : G.card < F.card)
      (hgu : ∀ a ∈ G, a.card ≤ l) (hup : ∀ K, up F K → up G K)
      (herr : wt w (G.biUnion H \ F.biUnion H) ≤ r) :
      ∃ A : Finset (Finset α), A.card ≤ l.factorial * (p-1)^l ∧
        (∀ a ∈ A, a.card ≤ l) ∧ (∀ K, up F K → up A K) ∧
        wt w (A.biUnion H \ F.biUnion H) ≤ F.card * r := by
    obtain ⟨A, hc, hA, hpA, heA⟩ := shrink l p hp w hw H hH r hr hf G hgu
    refine ⟨A, hc, hA, fun K h => hpA K (hup K h), ?_⟩
    apply le_trans (wt_mono hw (B := (A.biUnion H \ G.biUnion H) ∪ (G.biUnion H \ F.biUnion H)) ?_)
    · exact (wt_union hw _ _).trans ((add_le_add heA herr).trans (by
        have ht : (G.card : ℝ) + 1 ≤ F.card := by exact_mod_cast hcard
        nlinarith [mul_le_mul_of_nonneg_right ht hr]))
    · intro x hx
      simp only [Finset.mem_sdiff, Finset.mem_union] at hx ⊢
      tauto
  by_cases ha : ∀ a ∈ F, ∀ b ∈ F, a ⊆ b → a = b
  · obtain ⟨P,hP,hpc,C,hC,hI⟩ := large_flower l p hp F hu ha (by omega)
    have hpne : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a,haP⟩ := hpne
    apply step (insert C (F \ P))
    · have hc := Finset.card_insert_le C (F \ P)
      rw [Finset.card_sdiff_of_subset hP] at hc
      have := Finset.card_le_card hP
      omega
    · intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact (Finset.card_le_card (hC a haP)).trans (hu a (hP haP))
      · exact hu _ (Finset.mem_sdiff.mp hb).1
    · rintro K ⟨b,hb,hbk⟩
      by_cases hbp : b ∈ P
      · exact ⟨C,Finset.mem_insert_self ..,(hC b hbp).trans hbk⟩
      · exact ⟨b,Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hb,hbp⟩),hbk⟩
    · apply le_trans (wt_mono hw (B := H C \ P.biUnion H) ?_)
      · exact hf P hpc (fun b hb => hu _ (hP hb)) C hC hI
      · intro x hx
        obtain ⟨hm,hn⟩ := Finset.mem_sdiff.mp hx
        obtain ⟨b,hb,hxb⟩ := Finset.mem_biUnion.mp hm
        refine Finset.mem_sdiff.mpr ⟨?_, fun h => ?_⟩
        · rcases Finset.mem_insert.mp hb with rfl | hb
          · exact hxb
          · exact (hn (Finset.mem_biUnion.mpr ⟨b,(Finset.mem_sdiff.mp hb).1,hxb⟩)).elim
        · obtain ⟨a,ha,hxa⟩ := Finset.mem_biUnion.mp h
          exact hn (Finset.mem_biUnion.mpr ⟨a,hP ha,hxa⟩)
  · push Not at ha
    obtain ⟨a,ha,b,hb,hab,hn⟩ := ha
    apply step (F.erase b) (Finset.card_erase_lt_of_mem hb) (fun c hc => hu c (Finset.mem_of_mem_erase hc))
    · rintro K ⟨c,hc,hck⟩
      by_cases he : c = b
      · exact ⟨a,Finset.mem_erase.mpr ⟨hn,ha⟩,hab.trans (he ▸ hck)⟩
      · exact ⟨c,Finset.mem_erase.mpr ⟨he,hc⟩,hck⟩
    · have he : (F.erase b).biUnion H ⊆ F.biUnion H := Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.erase_subset ..)
      simp [Finset.sdiff_eq_empty_iff_subset.mpr he, wt,hr]
termination_by F.card


private abbrev Edge (N : ℕ) := ↥((Finset.univ : Finset (Fin N)).powersetCard 2)
private abbrev Bits (N : ℕ) := Fin (N * (N-1) / 2)
private abbrev Graph (N : ℕ) := Bits N → Bool
private abbrev Vert (N : ℕ) := Finset (Fin N)

private def idx {N : ℕ} (i j : Fin N) := j.val.choose 2 + i.val

private def code {N : ℕ} (s : Vert N) :=
  if h : s.Nonempty then idx (s.min' h) (s.max' h) else 0

private theorem sorted {N : ℕ} (e : Edge N) : ∃ i j : Fin N, i < j ∧ e.val = {i,j} := by
  obtain ⟨i,j,hij,he⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp e.property).2
  rcases lt_or_gt_of_ne hij with h | h
  · exact ⟨i,j,h,he⟩
  · exact ⟨j,i,h,he.trans (Finset.pair_comm ..)⟩

private theorem code_pair {N : ℕ} {i j : Fin N} (hij : i < j) : code {i,j} = idx i j := by
  simp [code, Finset.min'_insert i {j} (by simp), Finset.max'_insert i {j} (by simp),
    min_eq_left hij.le, max_eq_right hij.le]

private theorem idx_lt {N : ℕ} {i j : Fin N} (hij : i < j) : idx i j < (j.val+1).choose 2 := by
  have h := Nat.choose_succ_succ j.val 1
  simp [idx, Nat.choose_one_right] at *
  omega

private def encode {N : ℕ} (e : Edge N) : Bits N :=
  ⟨code e.val, by
    obtain ⟨i,j,h,he⟩ := sorted e
    rw [he,code_pair h,← Nat.choose_two_right]
    exact (idx_lt h).trans_le (Nat.choose_le_choose _ j.isLt)⟩

private noncomputable def numbering (N : ℕ) : Edge N ≃ Bits N :=
  Equiv.ofBijective encode ((Fintype.bijective_iff_injective_and_card _).2 ⟨by
    intro a b hab
    obtain ⟨i,j,hij,ha⟩ := sorted a
    obtain ⟨u,v,huv,hb⟩ := sorted b
    have he := congrArg Fin.val hab
    change code a.val = code b.val at he
    rw [ha,hb,code_pair hij,code_pair huv] at he
    have hjv : j = v := by
      rcases lt_trichotomy j v with h | h | h
      · have hl := (idx_lt hij).trans_le (Nat.choose_le_choose 2 (show j.val+1 ≤ v.val from h))
        unfold idx at *
        omega
      · exact h
      · have hl := (idx_lt huv).trans_le (Nat.choose_le_choose 2 (show v.val+1 ≤ j.val from h))
        unfold idx at *
        omega
    subst v
    have hiu : i = u := Fin.ext (Nat.add_left_cancel he)
    exact Subtype.ext (ha.trans (hiu ▸ hb.symm)), by simp [Nat.choose_two_right]⟩)

private noncomputable def clique {N : ℕ} (s : Vert N) : Finset (Graph N) :=
  Finset.univ.filter (fun x => ∀ e : Edge N, e.val ⊆ s → x (numbering N e) = true)

private theorem clique_antitone {N : ℕ} (a b : Vert N) (h : a ⊆ b) : clique b ⊆ clique a :=
  fun _ hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e he => (Finset.mem_filter.mp hx).2 e (he.trans h)⟩

private theorem clique_iff {N : ℕ} (s : Vert N) (x : Graph N) : x ∈ clique s ↔
    ∀ i ∈ s, ∀ j ∈ s, i.val < j.val →
      (List.ofFn x).getD (j.val * (j.val-1) / 2 + i.val) false = true := by
  simp only [clique, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h i hi j hj hij
    let e : Edge N := ⟨{i,j}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,Finset.card_pair (ne_of_lt (show i < j from hij))⟩⟩
    have he := h e (Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj))
    have hc : (numbering N e).val = j.val * (j.val-1) / 2 + i.val := by
      change code {i,j} = _
      rw [code_pair hij,idx,Nat.choose_two_right]
    simpa [← hc,List.getD_eq_getElem?_getD] using he
  · intro h e hs
    obtain ⟨i,j,hij,he⟩ := sorted e
    rw [he] at hs
    have hx := h i (hs (by simp)) j (hs (by simp)) hij
    have hc : (numbering N e).val = j.val * (j.val-1) / 2 + i.val := by
      change code e.val = _
      rw [he,code_pair hij,idx,Nat.choose_two_right]
    simpa [← hc,List.getD_eq_getElem?_getD] using hx

private noncomputable def planted {N : ℕ} (K : Vert N) : Graph N :=
  fun b => decide (((numbering N).symm b).val ⊆ K)

private theorem planted_mem {N : ℕ} (K : Vert N) : planted K ∈ clique K := by
  simp [clique,planted]

private abbrev bound (l p : ℕ) := l.factorial * (p-1)^l
private abbrev Ks (N k : ℕ) := (Finset.univ : Vert N).powersetCard k
private abbrev fam (N : ℕ) := Finset (Vert N)
private def good {N : ℕ} (l p : ℕ) (A : fam N) := A.card ≤ bound l p ∧ ∀ a ∈ A, a.card ≤ l
private def mix (t : Bool) (a b : Prop) := if t then a ∧ b else a ∨ b
private noncomputable def cap {N : ℕ} (A : fam N) := A.biUnion clique

private def compressible {N : ℕ} (l p : ℕ) (w : Graph N → ℝ) (r : ℝ) :=
  ∀ F : fam N, (∀ a ∈ F, a.card ≤ l) → ∃ G : fam N, good l p G ∧
    (∀ K, up F K → up G K) ∧ wt w (cap G \ cap F) ≤ F.card * r

private theorem bound_two (l p : ℕ) (hl : 2 ≤ l) (hp : 2 ≤ p) : 2 ≤ bound l p := by
  have hf := Nat.factorial_le (show 2 ≤ l from hl)
  have ht := Nat.pow_pos (show 0 < p-1 by omega) (n := l)
  norm_num at hf
  unfold bound
  nlinarith

private theorem binary {N l p costP : ℕ} {J : Type} [Fintype J] [DecidableEq J] {V : J → Vert N} (hl : 2 ≤ l) (hp : 2 ≤ p)
    (large : ∀ a : Vert N, l < a.card → (Finset.univ.filter (fun j => a ⊆ V j)).card ≤ costP)
    {w : Graph N → ℝ} {r : ℝ} (hr : 0 ≤ r) (hc : compressible l p w r)
    (A B : fam N) (hA : good l p A) (hB : good l p B) (t : Bool) :
    ∃ G : fam N, ∃ E : Finset J, ∃ Z : Finset (Graph N), good l p G ∧
      E.card ≤ bound l p ^ 2 * costP ∧ wt w Z ≤ (bound l p : ℝ)^2 * r ∧
      (∀ K, K ∉ E → mix t (up A (V K)) (up B (V K)) → up G (V K)) ∧
      (∀ x ∉ Z, x ∈ cap G → mix t (x ∈ cap A) (x ∈ cap B)) := by
  classical
  let F : fam N := if t then (A ×ˢ B).image (fun ab => ab.1 ∪ ab.2) else A ∪ B
  have hFc : F.card ≤ bound l p ^ 2 := by
    have hm := bound_two l p hl hp
    cases t
    · simp only [F, Bool.false_eq_true, ite_false]
      have := Finset.card_union_le A B
      have h1 := hA.1
      have h2 := hB.1
      nlinarith only [this,h1,h2,Nat.mul_le_mul_right (bound l p) hm]
    · simp only [F, ite_true]
      exact Finset.card_image_le.trans (by rw [Finset.card_product,pow_two]; exact Nat.mul_le_mul hA.1 hB.1)
  let small := F.filter (fun a => a.card ≤ l)
  let big := F.filter (fun a => l < a.card)
  let E := big.biUnion (fun a => Finset.univ.filter (fun K => a ⊆ V K))
  have he : E.card ≤ bound l p ^ 2 * costP := calc
    E.card ≤ _ := Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ big, costP := Finset.sum_le_sum fun a ha =>
      large a (Finset.mem_filter.mp ha).2
    _ ≤ _ := by simp only [Finset.sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ ((Finset.card_filter_le ..).trans hFc)
  obtain ⟨G,hG,hup,herr⟩ := hc small (fun _ ha => (Finset.mem_filter.mp ha).2)
  refine ⟨G,E,cap G \ cap small,hG,he, herr.trans (mul_le_mul_of_nonneg_right ?_ hr), ?_, ?_⟩
  · exact_mod_cast (Finset.card_filter_le ..).trans hFc
  · intro K hn hm
    have hh : up F (V K) := by
      cases t
      · rcases (show up A (V K) ∨ up B (V K) from hm) with ⟨a,ha,hs⟩ | ⟨a,ha,hs⟩
        · exact ⟨a,Finset.mem_union_left _ ha,hs⟩
        · exact ⟨a,Finset.mem_union_right _ ha,hs⟩
      · obtain ⟨⟨a,ha,hsa⟩,b,hb,hsb⟩ := (show up A (V K) ∧ up B (V K) from hm)
        exact ⟨a ∪ b,Finset.mem_image.mpr ⟨(a,b), Finset.mem_product.mpr ⟨ha,hb⟩,rfl⟩,Finset.union_subset hsa hsb⟩
    obtain ⟨a,ha,hs⟩ := hh
    apply hup (V K)
    refine ⟨a,Finset.mem_filter.mpr ⟨ha,?_⟩,hs⟩
    by_contra! h
    exact hn (Finset.mem_biUnion.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,h⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩⟩)
  · intro x hZ hx
    have hm : x ∈ cap small := by simpa [hx] using hZ
    obtain ⟨a,ha,hxa⟩ := Finset.mem_biUnion.mp hm
    have haF := (Finset.mem_filter.mp ha).1
    cases t
    · rcases Finset.mem_union.mp haF with hb | hb
      · exact Or.inl (Finset.mem_biUnion.mpr ⟨a,hb,hxa⟩)
      · exact Or.inr (Finset.mem_biUnion.mpr ⟨a,hb,hxa⟩)
    · obtain ⟨⟨b,c⟩,hbc,rfl⟩ := Finset.mem_image.mp haF
      obtain ⟨hb,hc'⟩ := Finset.mem_product.mp hbc
      exact ⟨Finset.mem_biUnion.mpr ⟨b,hb,clique_antitone _ _ Finset.subset_union_left hxa⟩,
        Finset.mem_biUnion.mpr ⟨c,hc',clique_antitone _ _ Finset.subset_union_right hxa⟩⟩

open CircuitLowerBounds

private def gateVal (g : Gate) (v : ℕ → Bool) := g.op.eval (g.inputs.map v)

private theorem gate_approx {N l p costP : ℕ} {J : Type} [Fintype J] [DecidableEq J] {V : J → Vert N} (hl : 2 ≤ l) (hp : 2 ≤ p)
    (large : ∀ a : Vert N, l < a.card → (Finset.univ.filter (fun j => a ⊆ V j)).card ≤ costP)
    {w : Graph N → ℝ} {r : ℝ} (hr : 0 ≤ r) (hc : compressible l p w r)
    (W : ℕ → fam N) (hW : ∀ i, good l p (W i)) (g : Gate)
    (hg : (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) :
    ∃ G : fam N, ∃ E : Finset J, ∃ Z : Finset (Graph N), good l p G ∧
      E.card ≤ bound l p ^ 2 * costP ∧ wt w Z ≤ (bound l p : ℝ)^2 * r ∧
      (∀ K, K ∉ E → ∀ v, (∀ i, v i = true → up (W i) (V K)) → gateVal g v = true → up G (V K)) ∧
      (∀ x ∉ Z, ∀ v, (∀ i, x ∈ cap (W i) → v i = true) → x ∈ cap G → gateVal g v = true) := by
  classical
  have hz : wt w ∅ ≤ (bound l p : ℝ)^2 * r := by simp only [wt,Finset.sum_empty]; positivity
  obtain ⟨op,ins⟩ := g
  obtain ⟨hop,hlen⟩ := hg
  change op = _ ∨ op = _ at hop
  change ins.length ≤ 2 at hlen
  cases ins with
  | nil =>
    rcases hop with rfl | rfl
    · refine ⟨{∅},∅,∅,⟨by simp; have := bound_two l p hl hp; omega,by simp⟩,by simp,hz,?_,?_⟩
      · intro K _ _ _ _
        exact ⟨∅,by simp,Finset.empty_subset _⟩
      · simp [gateVal,GateOp.eval]
    · refine ⟨∅,∅,∅,⟨by simp,by simp⟩,by simp,hz,?_,?_⟩ <;> simp [gateVal,GateOp.eval,cap]
  | cons i ins =>
    cases ins with
    | nil =>
      refine ⟨W i,∅,∅,hW i,by simp,hz,?_,?_⟩
      · intro K _ v hv h
        apply hv i
        rcases hop with rfl | rfl <;> simpa [gateVal,GateOp.eval] using h
      · intro x _ v hv h
        rcases hop with rfl | rfl <;> simpa [gateVal,GateOp.eval] using hv i h
    | cons j ins =>
      have he : ins = [] := by simpa using hlen
      subst ins
      let t := decide (op = GateOp.and)
      obtain ⟨G,E,Z,hG,hE,hZ,hpos,hneg⟩ := binary hl hp large hr hc (W i) (W j) (hW i) (hW j) t
      refine ⟨G,E,Z,hG,hE,hZ,?_,?_⟩
      · intro K hn v hv h
        apply hpos K hn
        rcases hop with rfl | rfl <;> simp [t,mix,gateVal,GateOp.eval] at h ⊢ <;> aesop
      · intro x hn v hv h
        have hh := hneg x hn h
        rcases hop with rfl | rfl <;> simp [t,mix,gateVal,GateOp.eval] at hh ⊢ <;> aesop


private abbrev Col (N m : ℕ) := Fin N → Fin m

private def rainbow {N m} (a : Vert N) (c : Col N m) := Set.InjOn c (a : Set (Fin N))

private theorem rainPair {N m} (i j : Fin N) (h : i ≠ j) (c : Col N m) :
    rainbow {i,j} c ↔ c i ≠ c j := by
  constructor
  · intro hr he
    exact h (hr (by simp) (by simp) he)
  · intro hn x hx y hy he
    simp only [Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> grind

private noncomputable def graphOf {N m} (c : Col N m) : Graph N := by
  classical
  exact fun b => decide (rainbow ((numbering N).symm b).val c)

private theorem graphClique {N m} (a : Vert N) (c : Col N m) :
    graphOf c ∈ clique a ↔ rainbow a c := by
  classical
  simp only [clique,Finset.mem_filter,Finset.mem_univ,true_and,graphOf,Equiv.symm_apply_apply,decide_eq_true_eq]
  constructor
  · intro h i hi j hj hij
    by_contra hn
    let e : Edge N := ⟨{i,j},Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,Finset.card_pair hn⟩⟩
    exact (rainPair i j hn c).mp (h e (Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj))) hij
  · intro h _ hs
    exact h.mono hs

private theorem colCount {N m} (S : Finset (Col N m)) (u v : Fin N) (huv : u ≠ v)
    (stable : ∀ c ∈ S, ∀ z, Function.update c u z ∈ S) :
    (S.filter (fun c => c u = c v)).card * m ≤ S.card := by
  classical
  let T := S.filter (fun c => c u = c v)
  let f (x : T × Fin m) : S := ⟨Function.update x.1.val u x.2,
    stable _ (Finset.mem_filter.mp x.1.property).1 _⟩
  have hf : Function.Injective f := by
    rintro ⟨⟨a,ha⟩,i⟩ ⟨⟨b,hb⟩,j⟩ he
    have he' : Function.update a u i = Function.update b u j := congrArg Subtype.val he
    have hv : a v = b v := by simpa [Function.update_of_ne huv.symm] using congrFun he' v
    refine Prod.ext (Subtype.ext (funext fun w => ?_)) (by simpa using congrFun he' u)
    by_cases hw : w = u
    · subst w
      exact (Finset.mem_filter.mp ha).2.trans (hv.trans (Finset.mem_filter.mp hb).2.symm)
    · simpa [Function.update_of_ne hw] using congrFun he' w
  simpa only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,T] using Fintype.card_le_of_injective f hf

open Classical in
private theorem failCount {N m} (S : Finset (Col N m)) (a C : Vert N)
    (hC : ∀ c ∈ S, rainbow C c)
    (stable : ∀ u ∈ a, u ∉ C → ∀ c ∈ S, ∀ z, Function.update c u z ∈ S) :
    (S.filter (fun c => ¬rainbow a c)).card * m ≤ (a.card.choose 2)*S.card := by
  classical
  let bad (e : Vert N) := S.filter fun c => ¬rainbow e c
  have he (e) (he : e ∈ a.powersetCard 2) : (bad e).card * m ≤ S.card := by
    obtain ⟨hes,hec⟩ := Finset.mem_powersetCard.mp he
    obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp hec
    have hi : i ∈ a := hes (by simp)
    have hj : j ∈ a := hes (by simp)
    by_cases hiC : i ∈ C
    · by_cases hjC : j ∈ C
      · have hh : bad {i,j} = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro c hc
          obtain ⟨hS,hn⟩ := Finset.mem_filter.mp hc
          exact hn ((hC c hS).mono (Finset.insert_subset hiC (Finset.singleton_subset_iff.mpr hjC)))
        simp [hh]
      · simpa [bad,rainPair i j hij,eq_comm] using colCount S j i hij.symm (stable j hj hjC)
    · simpa [bad,rainPair i j hij] using colCount S i j hij (stable i hi hiC)
  have hs : S.filter (fun c => ¬rainbow a c) ⊆ (a.powersetCard 2).biUnion bad := by
    intro c hc
    obtain ⟨hm,hn⟩ := Finset.mem_filter.mp hc
    unfold rainbow Set.InjOn at hn
    push Not at hn
    obtain ⟨i,hi,j,hj,heq,hij⟩ := hn
    exact Finset.mem_biUnion.mpr ⟨{i,j},Finset.mem_powersetCard.mpr
      ⟨Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj),Finset.card_pair hij⟩,
        Finset.mem_filter.mpr ⟨hm,fun h => (rainPair i j hij c).mp h heq⟩⟩
  calc
    _ ≤ (∑ e ∈ a.powersetCard 2, (bad e).card) * m :=
      Nat.mul_le_mul_right _ ((Finset.card_le_card hs).trans Finset.card_biUnion_le)
    _ ≤ ∑ _e ∈ a.powersetCard 2, S.card := by rw [Finset.sum_mul]; exact Finset.sum_le_sum he
    _ = _ := by simp

private theorem rainUpdate {N m} {a : Vert N} {u : Fin N} (h : u ∉ a) (c : Col N m) (z : Fin m) :
    rainbow a (Function.update c u z) ↔ rainbow a c := by
  have eq (i : Fin N) (hi : i ∈ a) : Function.update c u z i = c i :=
    Function.update_of_ne (show i ≠ u from fun he => h (he ▸ hi)) _ _
  constructor <;> intro H i hi j hj he
  · exact H hi hj (by simpa only [eq i hi,eq j hj] using he)
  · exact H hi hj (by simpa only [eq i hi,eq j hj] using he)

private noncomputable def failing {N m} (C : Vert N) (P : fam N) : Finset (Col N m) := by
  classical
  exact Finset.univ.filter (fun c => rainbow C c ∧ ∀ a ∈ P, ¬rainbow a c)

private noncomputable def weight (N m : ℕ) (x : Graph N) : ℝ :=
  ((Finset.univ.filter (fun c : Col N m => graphOf c = x)).card : ℝ) / Fintype.card (Col N m)

private theorem massEq {N m} (S : Finset (Graph N)) : wt (weight N m) S =
    ((Finset.univ.filter (fun c : Col N m => graphOf c ∈ S)).card : ℝ) / Fintype.card (Col N m) := by
  unfold wt weight
  simp only [div_eq_mul_inv,← Finset.sum_mul]
  rw [← Nat.cast_sum,Finset.sum_card_fiberwise_eq_card_filter]


private noncomputable abbrev eps (l m : ℕ) : ℝ := (l.choose 2 : ℝ) / m

private theorem fracFail {N m l} (hm : 0 < m) (S : Finset (Col N m)) (a C : Vert N)
    (ha : a.card ≤ l) (hC : ∀ c ∈ S, rainbow C c)
    (stable : ∀ u ∈ a, u ∉ C → ∀ c ∈ S, ∀ z, Function.update c u z ∈ S) :
    open Classical in
    ((S.filter (fun c => ¬rainbow a c)).card : ℝ) ≤ eps l m * S.card := by
  classical
  have H := (failCount S a C hC stable).trans (Nat.mul_le_mul_right S.card (Nat.choose_le_choose 2 ha))
  rw [eps,div_mul_eq_mul_div]
  apply (le_div_iff₀ (by exact_mod_cast hm)).mpr
  exact_mod_cast H

private theorem flowerFrac {N m l} (hm : 0 < m) (C : Vert N) (P : fam N)
    (ha : ∀ a ∈ P, a.card ≤ l)
    (hI : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → a ∩ b = C) :
    ((failing (m := m) C P).card : ℝ) ≤ (eps l m)^P.card * Fintype.card (Col N m) := by
  classical
  induction P using Finset.induction_on with
  | empty => simpa using (show ((failing (m := m) C ∅).card : ℝ) ≤ Fintype.card (Col N m) by exact_mod_cast Finset.card_le_univ _)
  | insert a P haP ih =>
    let S := failing (m := m) C P
    have h (p) (hp : p ∈ P) := Finset.mem_insert_of_mem (b := a) hp
    have hb := ih (fun p hp => ha p (h p hp)) (fun p hp q hq => hI p (h p hp) q (h q hq))
    have hi : failing (m := m) C (insert a P) = S.filter (fun c => ¬rainbow a c) := by
      ext c
      simp [failing,S,and_left_comm,and_comm]
    rw [hi,Finset.card_insert_of_notMem haP,pow_succ']
    have hf := fracFail hm S a C (ha a (Finset.mem_insert_self ..))
      (fun _ hc => (Finset.mem_filter.mp hc).2.1) (by
        intro u hu huC c hc z
        obtain ⟨hcC,hcP⟩ := (Finset.mem_filter.mp hc).2
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _,(rainUpdate huC c z).mpr hcC,fun p hp hr => hcP p hp ?_⟩
        apply (rainUpdate _ c z).mp hr
        intro hup
        apply huC
        rw [← hI a (Finset.mem_insert_self ..) p (h p hp) (fun he => haP (he ▸ hp))]
        exact Finset.mem_inter.mpr ⟨hu,hup⟩)
    rw [mul_assoc]
    exact hf.trans (mul_le_mul_of_nonneg_left hb (by dsimp [eps]; positivity))

private theorem compFrac {N m l p} (hm : 0 < m) (hp : 2 ≤ p) :
    compressible l p (weight N m) ((eps l m)^p) := by
  classical
  intro F hu
  apply Exists.imp _ (shrink l p hp (weight N m) (fun _ => by dsimp [weight]; positivity)
    clique clique_antitone ((eps l m)^p) (by dsimp [eps]; positivity) ?_ F hu)
  · intro G h
    exact ⟨⟨h.1,h.2.1⟩,h.2.2⟩
  · intro P hP ha C _ hI
    rw [massEq]
    have he : Finset.univ.filter (fun c : Col N m => graphOf c ∈ clique C \ P.biUnion clique) = failing C P := by
      ext c
      simp [failing,graphClique]
    rw [he]
    let _ : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
    apply (div_le_iff₀ (by exact_mod_cast Fintype.card_pos (α := Col N m))).mpr
    rw [← hP]
    exact flowerFrac hm C P ha hI

private def transV {k M} (P : Fin k → Fin M) : Vert (k*M) :=
  Finset.univ.image (fun i : Fin k => finProdFinEquiv (i,P i))

private theorem transMem {k M} (P : Fin k → Fin M) (u : Fin (k*M)) :
    u ∈ transV P ↔ P (finProdFinEquiv.symm u).1 = (finProdFinEquiv.symm u).2 := by
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective u
  simp [transV]

private theorem transCount {k M l} (a : Vert (k*M)) (ha : l < a.card) :
    (Finset.univ.filter (fun P : Fin k → Fin M => a ⊆ transV P)).card ≤ M^(k-(l+1)) := by
  classical
  obtain ⟨s,hs,hc⟩ := Finset.exists_subset_card_eq (show l+1 ≤ a.card from ha)
  let T := Finset.univ.filter (fun P : Fin k → Fin M => a ⊆ transV P)
  by_cases hn : T.Nonempty
  · obtain ⟨f,hf⟩ := hn
    let b (u : Fin (k*M)) := (finProdFinEquiv.symm u).1
    let S := s.image b
    have inj : Set.InjOn b s := by
      intro u hu v hv he
      apply finProdFinEquiv.symm.injective
      exact Prod.ext he (((transMem f u).mp ((Finset.mem_filter.mp hf).2 (hs hu))).symm.trans
        ((congrArg f he).trans ((transMem f v).mp ((Finset.mem_filter.mp hf).2 (hs hv)))))
    have hS : S.card = l+1 := (Finset.card_image_of_injOn inj).trans hc
    let map (P : T) (i : ↥(Sᶜ)) := P.val i.val
    have hi : Function.Injective map := by
      intro P Q he
      apply Subtype.ext
      funext i
      by_cases h : i ∈ S
      · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp h
        exact ((transMem _ _).mp ((Finset.mem_filter.mp P.property).2 (hs hu))).trans
          ((transMem _ _).mp ((Finset.mem_filter.mp Q.property).2 (hs hu))).symm
      · exact congrFun he ⟨i,Finset.mem_compl.mpr h⟩
    simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,Finset.card_compl,hS,T]
      using Fintype.card_le_of_injective map hi
  · simp [show Finset.univ.filter (fun P : Fin k → Fin M => a ⊆ transV P) = ∅ from
      Finset.not_nonempty_iff_eq_empty.mp hn]

private def tick (v : List Bool) (g : Gate) := v ++ [gateVal g (fun i => v.getD i false)]

private def run {N t : ℕ} (b : Fin t → Bool) (gs : List Gate) (x : Graph N) := gs.foldl tick (List.ofFn x ++ List.ofFn b)

private theorem run_len {N t : ℕ} (b : Fin t → Bool) (gs : List Gate) (x : Graph N) :
    (run b gs x).length = N*(N-1)/2 + t + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [run]
  | append_singleton gs g ih => simpa [run,List.foldl_append,tick,Nat.add_assoc] using (show (run b gs x).length + 1 = N*(N-1)/2 + t + gs.length + 1 from congrArg (· + 1) ih)

private theorem read_tick (v : List Bool) (g : Gate) (i : ℕ) :
    (tick v g).getD i false = if i = v.length then gateVal g (fun j => v.getD j false) else v.getD i false := by
  by_cases h : i < v.length
  · rw [tick,List.getD_append _ _ _ _ h,ite_eq_right (by omega)]
  · simp only [tick,List.getD_eq_getElem?_getD,List.getElem?_append,ite_eq_right h,List.getElem?_eq_none (by omega : v.length ≤ i)]
    by_cases he : i = v.length
    · simp [he]
    · have hpos : 0 < i - v.length := by omega
      cases hn : i - v.length with
      | zero => omega
      | succ j => simp [he]

private theorem circuit_approx {k M t l p : ℕ} (b : Fin t → Bool) (hl : 2 ≤ l) (hp : 2 ≤ p)
    {w : Graph (k*M) → ℝ} (hw : ∀ x, 0 ≤ w x) {r : ℝ} (hr : 0 ≤ r) (hc : compressible l p w r)
    (gs : List Gate) (hg : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) :
    ∃ W : ℕ → fam (k*M), ∃ E : Finset (Fin k → Fin M), ∃ Z : Finset (Graph (k*M)), (∀ i, good l p (W i)) ∧
      E.card ≤ gs.length * (bound l p ^ 2 * M^(k-(l+1))) ∧
      wt w Z ≤ gs.length * ((bound l p : ℝ)^2 * r) ∧
      (∀ K, K ∉ E → ∀ i, (run b gs (planted (transV K))).getD i false = true → up (W i) (transV K)) ∧
      (∀ x ∉ Z, ∀ i, x ∈ cap (W i) → (run b gs x).getD i false = true) := by
  classical
  induction gs using List.reverseRecOn with
  | nil =>
    let n := k*M*(k*M-1)/2
    let W (i : ℕ) : fam (k*M) := if h : i < n then {((numbering (k*M)).symm ⟨i,h⟩).val}
      else if (List.ofFn b).getD (i-n) false then {∅} else ∅
    refine ⟨W,∅,∅,?_,by simp,by simp [wt],?_,?_⟩
    · intro i
      dsimp only [W]
      split
      next h =>
        have he := (Finset.mem_powersetCard.mp ((numbering (k*M)).symm ⟨i,h⟩).property).2
        exact ⟨by simp; have := bound_two l p hl hp; omega,by simpa [he] using hl⟩
      next =>
        split
        · exact ⟨by simp; have := bound_two l p hl hp; omega,by simp⟩
        · exact ⟨by simp,by simp⟩
    · intro K _ i
      change (List.ofFn (planted (transV K)) ++ List.ofFn b).getD i false = true → _
      by_cases h : i < n
      · rw [List.getD_append _ _ _ _ (by simpa [n] using h)]
        simp [W,h,up,planted,List.getD_eq_getElem?_getD,n] at *
      · rw [List.getD_append_right _ _ _ _ (by simp [n] at *; omega)]
        simp only [List.length_ofFn]
        intro he
        change (List.ofFn b).getD (i-n) false = true at he
        exact ⟨∅,by simp only [W,dite_eq_right h,he,ite_true,Finset.mem_singleton],Finset.empty_subset _⟩
    · intro x _ i
      change x ∈ cap (W i) → (List.ofFn x ++ List.ofFn b).getD i false = true
      by_cases h : i < n
      · rw [List.getD_append _ _ _ _ (by simpa [n] using h)]
        intro hx
        have hh : x ∈ clique ((numbering (k*M)).symm ⟨i,h⟩).val := by simpa [cap,W,h] using hx
        simpa [List.getD_eq_getElem?_getD,show i < k*M*(k*M-1)/2 from h] using (Finset.mem_filter.mp hh).2 ((numbering (k*M)).symm ⟨i,h⟩) (by rfl)
      · rw [List.getD_append_right _ _ _ _ (by simp [n] at *; omega)]
        simp only [List.length_ofFn]
        by_cases he : (List.ofFn b).getD (i-n) false = true
        · exact fun _ => he
        · simp only [W,dite_eq_right h,ite_eq_right he,cap]
          simp
  | append_singleton gs g ih =>
    obtain ⟨W,E,Z,hW,hE,hZ,hP,hN⟩ := ih (fun a ha => hg a (by simp [ha]))
    obtain ⟨G,E',Z',hG,hE',hZ',hP',hN'⟩ := gate_approx hl hp transCount hr hc W hW g (hg g (by simp))
    let W' (i : ℕ) := if i = k*M*(k*M-1)/2 + t + gs.length then G else W i
    refine ⟨W',E ∪ E',Z ∪ Z',?_,?_,?_,?_,?_⟩
    · intro i
      dsimp [W']
      split <;> first | exact hG | exact hW i
    · exact (Finset.card_union_le ..).trans (by simpa [Nat.add_mul] using Nat.add_le_add hE hE')
    · exact (wt_union hw _ _).trans (by simpa [add_mul] using add_le_add hZ hZ')
    · intro K hn i
      have hKE : K ∉ E := fun he => hn (Finset.mem_union_left _ he)
      have hKE' : K ∉ E' := fun he => hn (Finset.mem_union_right _ he)
      have hrun : run b (gs ++ [g]) (planted (transV K)) = tick (run b gs (planted (transV K))) g := by simp [run,List.foldl_append]
      rw [hrun]
      simp only [read_tick,run_len,W']
      split
      · exact hP' K hKE' _ (hP K hKE)
      · exact hP K hKE i
    · intro x hn i
      have hxZ : x ∉ Z := fun he => hn (Finset.mem_union_left _ he)
      have hxZ' : x ∉ Z' := fun he => hn (Finset.mem_union_right _ he)
      change x ∈ cap (W' i) → (run b (gs ++ [g]) x).getD i false = true
      have hrun : run b (gs ++ [g]) x = tick (run b gs x) g := by simp [run,List.foldl_append]
      rw [hrun]
      simp only [read_tick,run_len,W']
      split
      · exact hN' x hxZ' _ (hN x hxZ)
      · exact hN x hxZ i





private theorem product_span {A B D : Type*}
    [AddCommGroup A] [Module (ZMod 2) A] [AddCommGroup B] [Module (ZMod 2) B]
    [AddCommGroup D] [Module (ZMod 2) D] (L : A × B →ₗ[ZMod 2] D) (X : Set A) (Y : Set B) :
    Submodule.span (ZMod 2) ((fun a => L (a, 0)) '' X ∪ (fun b => L (0, b)) '' Y) =
      ((Submodule.span (ZMod 2) X).prod (Submodule.span (ZMod 2) Y)).map L := by
  let p := LinearMap.inl (ZMod 2) A B
  let q := LinearMap.inr (ZMod 2) A B
  change Submodule.span (ZMod 2) ((L.comp p) '' X ∪ (L.comp q) '' Y) = _
  rw [Submodule.span_union, ← Submodule.map_span, ← Submodule.map_span]
  apply le_antisymm
  · apply sup_le
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨(x, 0), ⟨hx, Submodule.zero_mem _⟩, rfl⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨(0, y), ⟨Submodule.zero_mem _, hy⟩, rfl⟩
  · rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    apply Submodule.mem_sup.mpr
    exact ⟨L (p x), ⟨x, hx, rfl⟩, L (q y), ⟨y, hy, rfl⟩, by rw [← L.map_add]; simp [p, q]⟩

private abbrev Vec (d : ℕ) := Fin d → ZMod 2
private abbrev Inp (n : ℕ) := Fin n → Bool
private abbrev Rows (n d : ℕ) := List (Fin n × Vec d)
private def active {n d} (ls : Rows n d) (x : Inp n) : Set (Vec d) :=
  {y | ∃ e, (e,y) ∈ ls ∧ x e = true}
private def Rep {n} (cost : ℕ) (f : Inp n → Prop) :=
  ∃ (d : ℕ) (ls : Rows n d) (t : Vec d), ls.length ≤ cost ∧
    ∀ x, t ∈ Submodule.span (ZMod 2) (active ls x) ↔ f x

private theorem plug {d₁ d₂} (v₀ t : Vec d₁) (s : Vec d₂) :
    ∃ (d : ℕ) (l : Vec d₁ →ₗ[ZMod 2] Vec d) (r : Vec d₂ →ₗ[ZMod 2] Vec d),
    ∀ X Y, l t ∈ Submodule.span (ZMod 2) (l '' X ∪ r '' Y) ↔
      t ∈ Submodule.span (ZMod 2) (X ∪ {y | y = v₀ ∧ s ∈ Submodule.span (ZMod 2) Y}) := by
  classical
  let A := Fin d₁ → ZMod 2
  let B := Fin d₂ → ZMod 2
  let K := Submodule.span (ZMod 2) ({(v₀, s)} : Set (A × B))
  let b := Module.finBasis (ZMod 2) ((A × B) ⧸ K)
  let L := b.equivFun.toLinearMap.comp K.mkQ
  refine ⟨_, L.comp (LinearMap.inl _ A B), L.comp (LinearMap.inr _ A B),fun X Y => ?_⟩
  let P := Submodule.span (ZMod 2) X
  let Q := Submodule.span (ZMod 2) Y
  let T := Submodule.span (ZMod 2) (X ∪ {y | y = v₀ ∧ s ∈ Q})
  have hspan := product_span L X Y
  change L (t,0) ∈ Submodule.span (ZMod 2) ((fun a => L (a,0)) '' X ∪ (fun b => L (0,b)) '' Y) ↔ _
  rw [hspan]
  change L (t, 0) ∈ (P.prod Q).map L ↔ t ∈ T
  constructor
  · rintro ⟨⟨p, q⟩, ⟨hp, hq⟩, he⟩
    have he' : K.mkQ (p, q) = K.mkQ (t, 0) := b.equivFun.injective he
    have hmem : (p, q) - (t, 0) ∈ K := (Submodule.Quotient.eq K).mp he'
    obtain ⟨e, heq⟩ := Submodule.mem_span_singleton.mp hmem
    have h₁ : e • v₀ = p - t := congrArg Prod.fst heq
    have h₂ : e • s = q := by simpa using congrArg Prod.snd heq
    have hP : P ≤ T := Submodule.span_mono Set.subset_union_left
    by_cases hz : e = 0
    · subst e
      rw [zero_smul] at h₁
      exact sub_eq_zero.mp h₁.symm ▸ hP hp
    · have hs : s ∈ Q := by
        have h := Q.smul_mem e⁻¹ (h₂ ▸ hq : e • s ∈ Q)
        simpa [smul_smul, hz] using h
      have hv : v₀ ∈ T := Submodule.subset_span (Or.inr ⟨rfl, hs⟩)
      have ht := T.sub_mem (hP hp) (T.smul_mem e hv)
      rwa [h₁, sub_sub_cancel] at ht
  · intro ht
    let N := (P.prod Q).map L
    let l := L.comp (LinearMap.inl (ZMod 2) A B)
    have hle : T ≤ N.comap l := by
      apply Submodule.span_le.mpr
      rintro y (hy | ⟨hy, hs⟩)
      · exact ⟨(y, 0), ⟨Submodule.subset_span hy, Q.zero_mem⟩, rfl⟩
      · subst y
        refine ⟨(0, -s), ⟨P.zero_mem, Q.neg_mem hs⟩, ?_⟩
        apply congrArg b.equivFun
        apply (Submodule.Quotient.eq K).mpr
        change ((0 : A), -s) - (v₀, 0) ∈ K
        have hg : (v₀, s) ∈ K := Submodule.subset_span (Set.mem_singleton _)
        simpa [Prod.mk_sub_mk] using K.neg_mem hg
    exact hle ht

private def carry {n d e} (f : Vec d →ₗ[ZMod 2] Vec e) (ls : Rows n d) : Rows n e :=
  ls.map (fun p => (p.1,f p.2))

private theorem activeCarry {n d e} (f : Vec d →ₗ[ZMod 2] Vec e) (ls : Rows n d) (x : Inp n) :
    active (carry f ls) x = f '' active ls x := by
  ext y
  simp only [active,carry,Set.mem_ofPred_eq,List.mem_map,Set.mem_image]
  constructor
  · rintro ⟨i,⟨⟨j,u⟩,hu,h⟩,hi⟩
    cases h
    exact ⟨u,⟨j,hu,hi⟩,rfl⟩
  · rintro ⟨u,⟨j,hu,hj⟩,rfl⟩
    exact ⟨j,⟨(j,u),hu,rfl⟩,hj⟩

private theorem activeAppend {n d} (a b : Rows n d) (x : Inp n) :
    active (a++b) x = active a x ∪ active b x := by
  ext y
  simp only [active,Set.mem_union,Set.mem_ofPred_eq,List.mem_append]
  aesop

private def held {n d} (ls : List (Vec d × (Inp n → Prop))) (x : Inp n) : Set (Vec d) :=
  {y | ∃ f, (y,f) ∈ ls ∧ f x}

private theorem replaceRows {n C} (m : ℕ) {d} (ls : Rows n d)
    (todo : List (Vec d × (Inp n → Prop))) (hm : todo.length = m)
    (hc : ∀ q ∈ todo, Rep C q.2) (t : Vec d) :
    Rep (ls.length+m*C) (fun x => t ∈ Submodule.span (ZMod 2) (active ls x ∪ held todo x)) := by
  classical
  induction m generalizing d with
  | zero =>
    have he : todo = [] := List.length_eq_zero_iff.mp hm
    exact ⟨d,ls,t,by simp,fun x => by simp [he,held]⟩
  | succ m ih =>
    cases todo with
    | nil => simp at hm
    | cons q qs =>
      obtain ⟨d',inner,s,hsize,hrep⟩ := hc q (by simp)
      obtain ⟨D,L,R,hLR⟩ := plug q.1 t s
      let rem := qs.map (fun a => (L a.1,a.2))
      let base := carry L ls ++ carry R inner
      obtain ⟨dd,out,u,hlen,hout⟩ := ih base rem (by simpa [rem] using hm)
        (fun a h => by
          obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
          exact hc z (List.mem_cons_of_mem _ hz)) (L t)
      refine ⟨dd,out,u,?_,fun x => ?_⟩
      · simp only [base,carry,List.length_append,List.length_map] at hlen
        rw [Nat.succ_mul]
        omega
      · have hrem : held rem x = L '' held qs x := by
          ext y
          simp only [held,rem,Set.mem_ofPred_eq,List.mem_map,Set.mem_image]
          constructor
          · rintro ⟨f,⟨⟨v,g⟩,hv,he⟩,hh⟩
            cases he
            exact ⟨v,⟨g,hv,hh⟩,rfl⟩
          · rintro ⟨v,⟨g,hv,hg⟩,rfl⟩
            exact ⟨g,⟨(v,g),hv,rfl⟩,hg⟩
        rw [hout]
        dsimp only [base]
        rw [activeAppend,activeCarry,activeCarry,hrem,
          Set.union_right_comm,← Set.image_union,hLR,hrep]
        apply Iff.of_eq
        congr 2
        ext y
        simp only [Set.mem_union,held,Set.mem_ofPred_eq,List.mem_cons]
        rcases q with ⟨v,f⟩
        dsimp
        grind

private theorem repCongr {n C C'} {f g : Inp n → Prop} (h : Rep C f) (hC : C ≤ C')
    (he : ∀ x, f x ↔ g x) : Rep C' g := by
  obtain ⟨d,ls,t,hl,ht⟩ := h
  exact ⟨d,ls,t,hl.trans hC,fun x => (ht x).trans (he x)⟩

private theorem repSpan {n C d I} [Fintype I] (v : I → Vec d) (t : Vec d) (f : I → Inp n → Prop)
    (h : ∀ i, Rep C (f i)) :
    Rep (Fintype.card I*C) (fun x => t ∈ Submodule.span (ZMod 2) (v '' {i | f i x})) := by
  classical
  let ls := Finset.univ.toList.map (fun i => (v i,f i))
  apply repCongr (replaceRows (Fintype.card I) ([] : Rows n d) ls (by simp [ls])
    (fun q hq => by obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq; exact h i) t) (by simp)
  intro x
  have he : held ls x = v '' {i | f i x} := by
    ext y
    simp only [held,ls,List.mem_map,Finset.mem_toList,Finset.mem_univ,true_and,
      Set.mem_ofPred_eq,Set.mem_image,Prod.mk.injEq]
    grind
  simp [active,he]

private theorem repAny {n C I} [Fintype I] (f : I → Inp n → Prop) (h : ∀ i, Rep C (f i)) :
    Rep (Fintype.card I*C) (fun x => ∃ i, f i x) := by
  classical
  let u : Vec 1 := fun _ => 1
  apply repCongr (repSpan (fun _ => u) u f h) le_rfl
  intro x
  constructor
  · intro ht
    by_contra! hn
    have he : {i | f i x} = ∅ := by ext i; simp [hn]
    simp [he] at ht
    exact one_ne_zero (congrFun ht 0)
  · rintro ⟨i,hi⟩
    exact Submodule.subset_span ⟨i,hi,rfl⟩

private theorem repAll {n C I} [Fintype I] (f : I → Inp n → Prop) (h : ∀ i, Rep C (f i)) :
    Rep (Fintype.card I*C) (fun x => ∀ i, f i x) := by
  classical
  let e := Fintype.equivFin I
  let v (i : I) : Vec (Fintype.card I) := Pi.single (e i) 1
  let t : Vec (Fintype.card I) := fun _ => 1
  apply repCongr (repSpan v t f h) le_rfl
  intro x
  let S := Submodule.span (ZMod 2) (v '' {i | f i x})
  constructor
  · intro ht i
    by_contra hi
    let L := LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin (Fintype.card I) => ZMod 2) (e i)
    have hs : S ≤ L.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,hj,rfl⟩
      have hij : i ≠ j := fun he => hi (he ▸ hj)
      change Pi.single (M := fun _ => ZMod 2) (e j) 1 (e i) = 0
      simp [e.injective.ne hij]
    exact one_ne_zero (show t (e i) = 0 from hs ht)
  · intro hall
    have he : ∑ i, v i = t := by
      funext j
      rw [Finset.sum_apply]
      change ∑ i, Pi.single (M := fun _ => ZMod 2) (e i) 1 j = _
      rw [e.sum_comp (fun z => Pi.single (M := fun _ => ZMod 2) z 1 j)]
      simp [Pi.single_apply,t]
    rw [← he]
    exact S.sum_mem (fun i _ => Submodule.subset_span ⟨i,hall i,rfl⟩)

private theorem repAtom {n} (e : Fin n) : Rep 1 (fun x => x e = true) := by
  let t : Vec 1 := fun _ => 1
  refine ⟨1,[(e,t)],t,by simp,fun x => ⟨fun h => ?_,fun h => ?_⟩⟩
  · by_contra hn
    have he : active [(e,t)] x = ∅ := by ext y; simp [active,hn]
    simp [he] at h
    exact one_ne_zero (congrFun h 0)
  · exact Submodule.subset_span ⟨e,by simp,h⟩

private theorem repConst {n C} (b : Prop) : Rep C (fun _ : Inp n => b) := by
  classical
  by_cases hb : b
  · exact ⟨0,[],0,by simp,fun _ => ⟨fun _ => hb,fun _ => Submodule.zero_mem _⟩⟩
  · refine ⟨1,[],fun _ => 1,by simp,fun x => ?_⟩
    have hn : (fun _ : Fin 1 => (1 : ZMod 2)) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
    simp [active,hn,hb]

private theorem lookup {xs ys : List Bool} (h : List.Forall₂ (· ≤ ·) xs ys) (i : ℕ) :
    xs.getD i false ≤ ys.getD i false := by
  induction h generalizing i with
  | nil => exact le_rfl
  | cons hab _ ih => cases i with
    | zero => exact hab
    | succ i => exact ih i

private theorem inputs {n : ℕ} {x y : Fin n → Bool} (h : ∀ i, x i ≤ y i) :
    List.Forall₂ (· ≤ ·) (List.ofFn x) (List.ofFn y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ]
    exact .cons (h 0) (ih (fun i => h i.succ))

private def step (w : List Bool) (g : Gate) :=
  w ++ [g.op.eval (g.inputs.map (fun i => w.getD i false))]

private theorem gatesMono (gs : List Gate)
    (hm : ∀ g ∈ gs, g.op = .and ∨ g.op = .or) {x y : List Bool}
    (h : List.Forall₂ (· ≤ ·) x y) :
    List.Forall₂ (· ≤ ·) (gs.foldl step x) (gs.foldl step y) := by
  induction gs generalizing x y with
  | nil => exact h
  | cons g gs ih =>
    apply ih (fun k hk => hm k (List.mem_cons_of_mem _ hk))
    apply List.rel_append h
    apply List.Forall₂.cons _ .nil
    apply Bool.le_iff_imp.mpr
    rcases hm g (by simp) with ha | ho
    · simp [ha, GateOp.eval, List.all_eq_true]
      intro hall i hi
      exact Bool.le_iff_imp.mp (lookup h i) (hall i hi)
    · simp [ho, GateOp.eval, List.any_eq_true]
      intro i hi hv
      exact ⟨i, hi, Bool.le_iff_imp.mp (lookup h i) hv⟩

open CircuitLowerBounds

private theorem existsBits {n g r d} (M : Circuit) (hm : MetaComplexity.Monotone2 M)
    (lab : Fin g → Fin r → ℕ) (v : Fin g → Fin r → Fin d → ZMod 2) (t : Fin g → Fin d → ZMod 2)
    (x : Inp n) (u : Fin g → Bool)
    (hu : ∀ i, u i = true → t i ∈ Submodule.span (ZMod 2)
      (v i '' {j | (M.wires (List.ofFn x ++ List.ofFn u)).getD (lab i j) false = true})) :
    ∃ b : Fin g → Bool, u ≤ b ∧ ∀ i, b i = true ↔ t i ∈ Submodule.span (ZMod 2)
      (v i '' {j | (M.wires (List.ofFn x ++ List.ofFn b)).getD (lab i j) false = true}) := by
  classical
  let F : (Fin g → Bool) →o (Fin g → Bool) :=
    { toFun := fun b i => decide (t i ∈ Submodule.span (ZMod 2)
          (v i '' {j | (M.wires (List.ofFn x ++ List.ofFn b)).getD (lab i j) false = true}))
      monotone' := by
        intro a b hab i
        apply Bool.le_iff_imp.mpr
        simp only [decide_eq_true_eq]
        apply Set.mem_of_subset_of_mem
        apply SetLike.coe_subset_coe.mpr
        apply Submodule.span_mono
        apply Set.image_mono
        intro j
        apply Bool.le_iff_imp.mp
        apply lookup (gatesMono M.gates (fun G hG => by simpa using (hm G hG).1)
          (List.rel_append (inputs (x := x) (fun _ => le_rfl)) (inputs hab))) }
  refine ⟨F.gfp,F.le_gfp (fun i => Bool.le_iff_imp.mpr (fun h => decide_eq_true (hu i h))),fun i => ?_⟩
  conv_lhs => rw [← F.map_gfp]
  exact decide_eq_true_iff

private theorem repClique {N l} (a : Vert N) (ha : a.card ≤ l) :
    Rep (l.choose 2) (fun x : Graph N => x ∈ clique a) := by
  classical
  let S := a.powersetCard 2
  let e (s : S) : Edge N := ⟨s.val,Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ _,(Finset.mem_powersetCard.mp s.property).2⟩⟩
  apply repCongr (repAll (fun s : S => fun x => x (numbering N (e s)) = true)
    (fun s => repAtom _)) (by simpa only [S,Fintype.card_coe,Finset.card_powersetCard,Nat.mul_one] using Nat.choose_le_choose 2 ha)
  intro x
  simp only [clique,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro h u hu
    exact h ⟨u.val,Finset.mem_powersetCard.mpr ⟨hu,(Finset.mem_powersetCard.mp u.property).2⟩⟩
  · intro h s
    exact h (e s) (Finset.mem_powersetCard.mp s.property).1

private theorem repFamily {N l p} (A : fam N) (hA : good l p A) :
    Rep (bound l p*l.choose 2) (fun x : Graph N => x ∈ cap A) := by
  apply repCongr (repAny (fun a : A => fun x : Graph N => x ∈ clique a.val)
    (fun a => repClique a.val (hA.2 _ a.property))) (by simpa only [Fintype.card_coe] using Nat.mul_le_mul_right (l.choose 2) hA.1)
  intro x
  simp [cap]

private def posSpec {k M} (P : Fin k → Fin M) (x : Graph (k*M)) :=
  ∀ e, x e = decide (∃ i j : Fin (k*M), i.val < j.val ∧ j.val*(j.val-1)/2+i.val = e.val ∧
    i ∈ transV P ∧ j ∈ transV P)
private def negSpec {N m} (c : Col N m) (x : Graph N) :=
  ∀ e, x e = decide (∃ i j : Fin N, i.val < j.val ∧ j.val*(j.val-1)/2+i.val = e.val ∧ c i ≠ c j)

private theorem edgeSpec {N} {i j : Fin N} (h : i.val < j.val) (b : Bits N) :
    j.val*(j.val-1)/2+i.val = b.val ↔ ((numbering N).symm b).val = {i,j} := by
  let e : Edge N := ⟨{i,j},Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
    Finset.card_pair (ne_of_lt (show i < j from h))⟩⟩
  have he : (numbering N e).val = j.val*(j.val-1)/2+i.val := by
    change code {i,j} = _
    rw [code_pair h,idx,Nat.choose_two_right]
  rw [← he]
  constructor
  · intro H
    have H' : numbering N e = b := Fin.ext H
    rw [← H',Equiv.symm_apply_apply]
  · intro H
    have H' : (numbering N).symm b = e := Subtype.ext H
    exact congrArg Fin.val (by rw [← H',Equiv.apply_symm_apply] : numbering N e = b)

private theorem plantedSpec {k M} (P : Fin k → Fin M) : posSpec P (planted (transV P)) := by
  intro b
  apply Bool.eq_iff_iff.mpr
  simp only [planted,decide_eq_true_eq]
  constructor
  · intro h
    obtain ⟨i,j,hij,he⟩ := sorted ((numbering _).symm b)
    rw [he] at h
    exact ⟨i,j,hij,(edgeSpec hij b).mpr he,h (by simp),h (by simp)⟩
  · rintro ⟨i,j,hij,he,hi,hj⟩
    rw [(edgeSpec hij b).mp he]
    exact Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj)

private theorem colorSpec {N m} (c : Col N m) : negSpec c (graphOf c) := by
  intro b
  apply Bool.eq_iff_iff.mpr
  simp only [graphOf,decide_eq_true_eq]
  constructor
  · intro h
    obtain ⟨i,j,hij,he⟩ := sorted ((numbering _).symm b)
    rw [he] at h
    exact ⟨i,j,hij,(edgeSpec hij b).mpr he,(rainPair i j hij.ne c).mp h⟩
  · rintro ⟨i,j,hij,he,hn⟩
    rw [(edgeSpec hij b).mp he]
    exact (rainPair i j (ne_of_lt (show i < j from hij)) c).mpr hn

private theorem repWitness {N l p t r d} (W : (Fin t → Bool) → ℕ → fam N)
    (hW : ∀ b j, good l p (W b j)) (o : ℕ) (v : Fin t → Fin r → Vec d) (τ : Fin t → Vec d)
    (lab : Fin t → Fin r → ℕ) :
    Rep (2^t*(t*(r*(bound l p*l.choose 2)))) (fun x : Graph N => ∃ b : Fin t → Bool,
      (W b o).Nonempty ∧ ∀ i, b i = true → τ i ∈ Submodule.span (ZMod 2)
        (v i '' {j | x ∈ cap (W b (lab i j))})) := by
  classical
  let pass (b : Fin t → Bool) (i : Fin t) (x : Graph N) :=
    τ i ∈ Submodule.span (ZMod 2) (v i '' {j | x ∈ cap (W b (lab i j))})
  have block (b : Fin t → Bool) (i : Fin t) :
      Rep (r*(bound l p*l.choose 2)) (fun x => b i = true → pass b i x) := by
    by_cases h : b i = true
    · apply repCongr (repSpan (v i) (τ i) (fun j x => x ∈ cap (W b (lab i j)))
        (fun j => repFamily _ (hW _ _))) (by simp)
      simp [h,pass]
    · exact repCongr (repConst True) le_rfl (by simp [h])
  have group (b : Fin t → Bool) : Rep (t*(r*(bound l p*l.choose 2)))
      (fun x => (W b o).Nonempty ∧ ∀ i, b i = true → pass b i x) := by
    by_cases h : (W b o).Nonempty
    · apply repCongr (repAll _ (block b)) (by simp)
      simp [h]
    · exact repCongr (repConst False) le_rfl (by simp [h])
  exact repCongr (repAny _ group) (by simp) (fun _ => Iff.rfl)

private theorem unionCount {I X : Type} [Fintype I] [DecidableEq X] (A : I → Finset X) (v : ℝ)
    (hv : ∀ i, ((A i).card : ℝ) ≤ v) :
    ((Finset.univ.biUnion A).card : ℝ) ≤ Fintype.card I * v := by
  calc
    _ ≤ ((∑ i, (A i).card : ℕ) : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ = ∑ i, ((A i).card : ℝ) := by norm_cast
    _ ≤ ∑ _i : I, v := Finset.sum_le_sum (fun i _ => hv i)
    _ = _ := by simp

private def readWire {N t} (D : Circuit) (x : Graph N) (b : Fin t → Bool) (a : ℕ) :=
  (D.wires (List.ofFn x ++ List.ofFn b)).getD a false

private theorem approxWire {k M l p t} (hl : 2 ≤ l) (hk : l < k) (hp : 2 ≤ p)
    (D : Circuit) (hm : MetaComplexity.Monotone2 D) :
    ∃ (W : (Fin t → Bool) → ℕ → fam (k*M)) (E : Finset (Fin k → Fin M))
      (Z : Finset (Col (k*M) (k-1))),
      (∀ b i, good l p (W b i)) ∧
      (E.card : ℝ) ≤ (2:ℝ)^t * D.size * (bound l p : ℝ)^2 * (M:ℝ)^(k-(l+1)) ∧
      (Z.card : ℝ) ≤ ((2:ℝ)^t * D.size * (bound l p : ℝ)^2 * (eps l (k-1))^p +
        2^t * eps l (k-1)) * Fintype.card (Col (k*M) (k-1)) ∧
      (∀ P ∉ E, ∀ b i, readWire D (planted (transV P)) b i = true →
        up (W b i) (transV P)) ∧
      (∀ c ∉ Z, ∀ b i, graphOf c ∈ cap (W b i) → readWire D (graphOf c) b i = true) ∧
      (∀ c ∉ Z, ∀ b, (W b D.output).Nonempty → readWire D (graphOf c) b D.output = true) := by
  classical
  let m := k-1
  have hm' : 0 < m := by dsimp [m]; omega
  let T := Fintype.card (Col (k*M) m)
  let _ : Nonempty (Fin m) := ⟨⟨0,hm'⟩⟩
  have hT : 0 < (T : ℝ) := by exact_mod_cast Fintype.card_pos
  choose W E Z hW hE hZ hP hN using fun b : Fin t → Bool =>
    circuit_approx (k := k) (M := M) b hl hp (fun x => by dsimp [weight]; positivity)
      (show 0 ≤ (eps l m)^p by dsimp [eps]; positivity) (compFrac hm' hp) D.gates hm
  let a (b : Fin t → Bool) := if h : (W b D.output).Nonempty then h.choose else ∅
  have ha (b) (h : (W b D.output).Nonempty) : a b ∈ W b D.output := by
    simpa only [a,dite_eq_left h] using h.choose_spec
  have hsmall b : (a b).card ≤ l := by
    by_cases h : (W b D.output).Nonempty
    · exact (hW b D.output).2 _ (ha b h)
    · simp [a,h]
  let err b := Finset.univ.filter (fun c : Col (k*M) m => graphOf c ∈ Z b)
  let miss b := Finset.univ.filter (fun c : Col (k*M) m => ¬rainbow (a b) c)
  let bad b := err b ∪ miss b
  have hbad b : ((bad b).card : ℝ) ≤ ((D.size : ℝ)*(bound l p : ℝ)^2*(eps l m)^p+eps l m)*T := by
    have h₁ := hZ b
    rw [massEq] at h₁
    have hh := (div_le_iff₀ hT).mp h₁
    have h₂ := fracFail hm' Finset.univ (a b) ∅ (hsmall b) (by simp [rainbow]) (by simp)
    have hu : ((bad b).card : ℝ) ≤ (err b).card + ((miss b).card : ℝ) := by
      exact_mod_cast Finset.card_union_le (err b) (miss b)
    change ((err b).card : ℝ) ≤ D.size * ((bound l p : ℝ)^2*(eps l m)^p)*T at hh
    simp only [Finset.card_univ] at h₂
    change ((miss b).card : ℝ) ≤ eps l m*T at h₂
    nlinarith only [hu,hh,h₂]
  refine ⟨W,Finset.univ.biUnion E,Finset.univ.biUnion bad,hW,?_,?_,?_,?_,?_⟩
  · have h := unionCount E ((D.size : ℝ)*((bound l p : ℝ)^2*(M:ℝ)^(k-(l+1))))
      (fun b => by exact_mod_cast hE b)
    simpa [mul_assoc] using h
  · have h := unionCount bad _ hbad
    simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] at h
    convert h using 1
    dsimp only [T,m]
    ring
  · intro P h b i hi
    exact hP b P (fun he => h (Finset.mem_biUnion.mpr ⟨b,Finset.mem_univ _,he⟩)) i hi
  · intro c h b i hi
    apply hN b (graphOf c) _ i hi
    intro hz
    exact h (Finset.mem_biUnion.mpr ⟨b,Finset.mem_univ _,Finset.mem_union_left _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩)⟩)
  · intro c h b hn
    have hb : c ∉ bad b := fun hh => h (Finset.mem_biUnion.mpr ⟨b,Finset.mem_univ _,hh⟩)
    have hr : rainbow (a b) c := by
      by_contra hh
      exact hb (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩))
    refine hN b (graphOf c) ?_ D.output ?_
    · intro hh
      exact hb (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩))
    · exact Finset.mem_biUnion.mpr ⟨a b,ha b hn,(graphClique _ _).mpr hr⟩

private theorem countPos {k M l p t s : ℕ} (hl : l < k)
    (E : Finset (Fin k → Fin M))
    (hE : (E.card : ℝ) ≤ (2:ℝ)^t*s*(bound l p : ℝ)^2*(M:ℝ)^(k-(l+1))) :
    (E.card : ℝ) ≤ (s:ℝ)*(bound l p : ℝ)^2*4^t/(M:ℝ)^(l+1)*(M:ℝ)^k := by
  by_cases hM : M = 0
  · subst M
    have he : E = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro f _
      exact Fin.elim0 (f ⟨0,by omega⟩)
    rw [he]
    simp
  have hpos : 0 < (M:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hM
  apply hE.trans
  have he : (M:ℝ)^k = (M:ℝ)^(k-(l+1))*(M:ℝ)^(l+1) := by
    rw [← pow_add, Nat.sub_add_cancel hl]
  rw [he]
  have hpow : (2:ℝ)^t ≤ (4:ℝ)^t := by gcongr; norm_num
  calc
    _ ≤ (4:ℝ)^t*s*(bound l p : ℝ)^2*(M:ℝ)^(k-(l+1)) := by gcongr
    _ = _ := by field_simp [ne_of_gt hpos]

private theorem epsEq (l m : ℕ) (hm : 0 < m) : eps l m = ((l*(l-1) : ℕ) : ℝ)/(2*(m:ℝ)) := by
  have h : l.choose 2 * 2 = l*(l-1) := by simpa using Nat.choose_succ_right_eq l 1
  rw [← h,Nat.cast_mul,Nat.cast_ofNat,eps]
  field_simp

private theorem countNeg {N l p t s m : ℕ} (hm : 0 < m) (Z : Finset (Col N m))
    (hZ : (Z.card : ℝ) ≤ ((2:ℝ)^t*s*(bound l p : ℝ)^2*(eps l m)^p+2^t*eps l m)*
      Fintype.card (Col N m)) :
    (Z.card : ℝ) ≤ ((s:ℝ)*(bound l p : ℝ)^2*4^t*(((l*(l-1) : ℕ) : ℝ)/(2*m))^p+
      2^t*(((l*(l-1) : ℕ) : ℝ)/(2*m)))*(m:ℝ)^N := by
  rw [epsEq _ _ hm] at hZ
  simp only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow] at hZ
  apply hZ.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [mul_comm ((2:ℝ)^t) s,mul_assoc,mul_comm ((2:ℝ)^t),← mul_assoc]
  gcongr
  norm_num

private theorem listImage {n d} (ls : Rows n d) (x : Inp n) :
    (fun j : Fin ls.length => (ls.get j).2) '' {j | x (ls.get j).1 = true} = active ls x := by
  ext y
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact ⟨(ls.get j).1,List.getElem_mem _,hj⟩
  · rintro ⟨e,he,hx⟩
    obtain ⟨i,hi,hh⟩ := List.mem_iff_getElem.mp he
    exact ⟨⟨i,hi⟩,by simpa [List.get_eq_getElem,hh] using hx, congrArg Prod.snd hh⟩

private theorem cardCover {I : Type} [Fintype I] (S : Set I) (T : Finset I)
    (h : ∀ i, i ∈ S → i ∈ T) : (S.ncard : ℝ) ≤ T.card := by
  exact_mod_cast (Set.ncard_le_ncard (show S ⊆ (T : Set I) from h)).trans_eq (Set.ncard_coe_finset T)

private theorem upMem {N} {A : fam N} {K : Vert N} (h : up A K) : planted K ∈ cap A := by
  obtain ⟨a,ha,hs⟩ := h
  exact Finset.mem_biUnion.mpr ⟨a,ha,clique_antitone _ _ hs (planted_mem K)⟩

private theorem wireMono {N t} (D : Circuit) (hm : MetaComplexity.Monotone2 D) (x : Graph N)
    {a b : Fin t → Bool} (hab : a ≤ b) (i : ℕ) : readWire D x a i ≤ readWire D x b i :=
  lookup (gatesMono D.gates (fun G hG => by simpa using (hm G hG).1)
    (List.rel_append (inputs (x := x) (fun _ => le_rfl)) (inputs hab))) i


private noncomputable def av {A : Type} [Fintype A] (f : A → ℝ) :=
  (∑ a, f a) / Fintype.card A

private noncomputable def bit (p : Prop) : ℝ := @ite _ p (Classical.propDecidable _) 1 0

private theorem av_const {A : Type} [Fintype A] [Nonempty A] (x : ℝ) :
    av (fun _ : A => x) = x := by
  simp [av, Fintype.card_ne_zero]

private theorem av_mono {A : Type} [Fintype A] {f g : A → ℝ} (h : ∀ x, f x ≤ g x) :
    av f ≤ av g := div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i _ => h i)) (by positivity)

private theorem av_nonneg {A : Type} [Fintype A] {f : A → ℝ} (h : ∀ x, 0 ≤ f x) :
    0 ≤ av f := div_nonneg (Finset.sum_nonneg (fun i _ => h i)) (by positivity)

private theorem av_mul {A : Type} [Fintype A] (f : A → ℝ) (c : ℝ) :
    av (fun x => c * f x) = c * av f := by unfold av; rw [← Finset.mul_sum, mul_div_assoc]

private theorem av_sum {A I : Type} [Fintype A] [Fintype I] (f : I → A → ℝ) :
    av (fun x => ∑ i, f i x) = ∑ i, av (f i) := by
  simp only [av, ← Finset.sum_div]; exact congrArg (· / _) (Finset.sum_comm)

private theorem av_swap {A B : Type} [Fintype A] [Fintype B] (f : A → B → ℝ) :
    av (fun a => av (f a)) = av (fun b => av (fun a => f a b)) := by
  simp only [av, ← Finset.sum_div, div_div]
  rw [Finset.sum_comm, mul_comm]

private theorem av_equiv {A B : Type} [Fintype A] [Fintype B] (e : A ≃ B) (f : B → ℝ) :
    av (fun x => f (e x)) = av f := by simp [av,e.sum_comp,Fintype.card_congr e]

private theorem av_choose {A : Type} [Fintype A] [Nonempty A] (f : A → ℝ) :
    ∃ a, f a ≤ av f := by
  obtain ⟨a,_,ha⟩ := Finset.exists_le_of_sum_le (f := f) (g := fun _ => av f)
    Finset.univ_nonempty (by simp only [Finset.sum_const, Finset.card_univ,nsmul_eq_mul,av]; field_simp; rfl)
  exact ⟨a,ha⟩

private theorem av_pi {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] (f : I → A → ℝ) :
    av (fun x : I → A => ∏ i, f i (x i)) = ∏ i, av (f i) := by
  classical
  simp [av,← Fintype.prod_sum,Finset.prod_div_distrib]

private theorem bitnn (P : Prop) : 0 ≤ bit P := by by_cases h : P <;> simp [bit,h]
private theorem bitAll {I : Type} [Fintype I] (P : I → Prop) :
    bit (∀ i, P i) = ∏ i, bit (P i) := by
  classical
  by_cases h : ∀ i, P i
  · simp [bit,h]
  · obtain ⟨i,hi⟩ := not_forall.mp h
    rw [show bit (∀ j, P j) = 0 by simp [bit,h]]
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (show bit (P i) = 0 by simp [bit,hi])).symm

private theorem av_cover {X A : Type} [Fintype X] [Fintype A] [Nonempty A]
    (S : X → Prop) (bad : A → X → Prop) (n : ℕ)
    (hb : ∀ x, S x → av (fun a => bit (bad a x)) ≤ 1/2)
    (hn : (Fintype.card X : ℝ) < 2^n) :
    ∃ a : Fin n → A, ∀ x, S x → ∃ i, ¬ bad (a i) x := by
  classical
  let fail (a : Fin n → A) (x : X) := bit (S x ∧ ∀ i, bad (a i) x)
  have h x : av (fun a => fail a x) ≤ (1/2:ℝ)^n := by
    by_cases hx : S x
    · simp only [fail,hx,true_and,bitAll]
      rw [av_pi (fun (_ : Fin n) (b : A) => bit (bad b x))]
      simpa using pow_le_pow_left₀ (av_nonneg fun a => bitnn (bad a x)) (hb x hx) n
    · simp [fail,hx,bit,av_const]
  obtain ⟨a,ha⟩ := av_choose (fun a => ∑ x, fail a x)
  rw [av_sum (fun x a => fail a x)] at ha
  have hsum := ha.trans (Finset.sum_le_sum (fun x _ => h x))
  have hlt : (∑ x, fail a x) < 1 := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_pow,one_pow,
      mul_one_div] at hsum
    exact hsum.trans_lt ((div_lt_one (by positivity)).mpr hn)
  refine ⟨a,fun x hx => ?_⟩
  by_contra! hall
  have hle := Finset.single_le_sum (f := fail a) (fun z _ => bitnn _) (Finset.mem_univ x)
  have he : fail a x = 1 := by simp [fail,bit,hx,hall]
  linarith


private theorem av_coord {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [Nonempty A] (i : I) (f : A → ℝ) :
    av (fun x : I → A => f (x i)) = av f := by
  classical
  have h := av_pi (fun (j : I) a => if j = i then f a else 1)
  have eqv (j : I) : av (fun a => if j = i then f a else 1) = if j = i then av f else 1 := by
    by_cases hj : j = i <;> simp [hj,av_const]
  simpa only [eqv,Finset.prod_ite_eq',Finset.mem_univ,ite_true] using h

private abbrev Paint (k M m : ℕ) := Fin k → Fin M → Fin m

private def freq {M m} (f : Fin M → Fin m) (z : Fin m) :=
  (Finset.univ.filter (fun u => f u = z)).card

private def rich {k M m} (f : Paint k M m) := ∀ i z, M / (2*m) ≤ freq (f i) z

private theorem tailOne {M m : ℕ} (hm : 0 < m) (z : Fin m) :
    av (fun f : Fin M → Fin m => bit (freq f z < M / (2*m))) ≤
      Real.exp (-(M:ℝ)/(8*m)) := by
  classical
  let w (u : Fin m) : ℝ := if u = z then 1/2 else 1
  have hw : av w = 1-1/(2*m) := by
    have hh (u : Fin m) : w u = 1 - (if u = z then 1/2 else 0) := by
      by_cases hu : u = z <;> simp [w,hu] ; norm_num
    simp [av,hh,Finset.sum_sub_distrib]
    field_simp

  have hprod (f : Fin M → Fin m) : (∏ j, w (f j)) = (1/2:ℝ)^(freq f z) := by
    simp [w,Finset.prod_ite,freq]
  let b := M / (2*m)
  have hmark (f : Fin M → Fin m) : bit (freq f z < b) ≤ (2:ℝ)^b * ∏ j, w (f j) := by
    rw [hprod]
    by_cases h : freq f z < b
    · simp only [bit,ite_eq_left h,div_pow,one_pow,mul_one_div]
      exact (one_le_div₀ (by positivity)).mpr (pow_le_pow_right₀ (by norm_num) h.le)
    · simp only [bit,ite_eq_right h]
      positivity
  have hav := av_mono hmark
  rw [av_mul,av_pi (fun (_ : Fin M) => w)] at hav
  simp only [hw,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hav
  refine hav.trans ?_
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hb : (b:ℝ)*(2*m) ≤ M := by exact_mod_cast Nat.div_mul_le_self M (2*m)
  have hp : 0 ≤ 1 - 1/(2*(m:ℝ)) := by
    have : (1:ℝ) ≤ m := by exact_mod_cast hm
    exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))
  calc
    _ ≤ (2:ℝ)^b * Real.exp (-(1/(2*(m:ℝ))))^M := by
      gcongr
      exact Real.one_sub_le_exp_neg _
    _ = Real.exp ((b:ℝ)*Real.log 2 + (M:ℝ)*(-(1/(2*(m:ℝ))))) := by
      rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num), Real.exp_nat_mul]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hh : Real.log 2 ≤ 3/4 := by linarith [Real.log_two_lt_d9]
      have h₁ := mul_le_mul_of_nonneg_left hh (show 0 ≤ (b:ℝ) by positivity)
      field_simp at h₁ hb ⊢
      nlinarith [mul_nonneg (sub_nonneg.mpr h₁) hm'.le]

private theorem poorBound {k M m : ℕ} (hk : 0 < k) (hm : 0 < m)
    (hM : 8*(m:ℝ)*Real.log (3*(k:ℝ)*m) ≤ M) :
    av (fun f : Paint k M m => bit (¬rich f)) ≤ 1/3 := by
  classical
  let _ : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let bad (f : Paint k M m) i z := bit (freq (f i) z < M / (2*m))
  have hh (f : Paint k M m) : bit (¬rich f) ≤ ∑ i, ∑ z, bad f i z := by
    by_cases h : rich f
    · simp only [bit,not_not.mpr h,ite_false]
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun z _ => bitnn _
    · obtain ⟨i,z,hz⟩ := (show ∃ i z, freq (f i) z < M/(2*m) by simpa [rich] using h)
      have h₁ := Finset.single_le_sum (f := bad f i) (fun _ _ => bitnn _) (Finset.mem_univ z)
      have h₂ := Finset.single_le_sum (f := fun i => ∑ z, bad f i z)
        (fun i _ => Finset.sum_nonneg fun _ _ => bitnn _) (Finset.mem_univ i)
      simpa [bit,bad,h,hz] using h₁.trans h₂
  have hav := av_mono hh
  simp only [av_sum] at hav
  have hsingle (i : Fin k) (z : Fin m) : av (fun f => bad f i z) ≤ Real.exp (-(M:ℝ)/(8*m)) := by
    rw [show av (fun f => bad f i z) = _ from av_coord i (fun row => bit (freq row z < M/(2*m)))]
    exact tailOne hm z
  have hsum := hav.trans (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun z _ => hsingle i z)))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  refine hsum.trans ?_
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have hneg : -(M:ℝ)/(8*m) ≤ -Real.log (3*(k:ℝ)*m) := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have he := Real.exp_le_exp.mpr hneg
  rw [Real.exp_neg,Real.exp_log (by positivity)] at he
  calc
    _ ≤ (k:ℝ)*(m*(3*(k:ℝ)*m)⁻¹) := by gcongr
    _ = _ := by field_simp

private abbrev Shifts (k M : ℕ) := Fin k → Equiv.Perm (Fin M)
private abbrev Point (k M : ℕ) := Fin k → Fin M

private def moveP {k M} (g : Shifts k M) (P : Point k M) : Point k M := fun i => g i (P i)
private def moveC {k M m} (g : Shifts k M) (C : Paint k M m) : Paint k M m :=
  fun i u => C i ((g i).symm u)

private theorem posMean {k M} (f : Point k M → ℝ) (P : Point k M) :
    av (fun g => f (moveP g P)) = av f := by
  classical
  let _ : Nonempty (Point k M) := ⟨P⟩
  have same (Q : Point k M) : av (fun g => f (moveP g Q)) = av (fun g => f (moveP g P)) := by
    let h : Shifts k M := fun i => Equiv.swap (P i) (Q i)
    have he (g : Shifts k M) : moveP (g*h) P = moveP g Q := by
      funext i
      simp [moveP,h]
    exact (congrArg av (funext (fun g => congrArg f (he g).symm))).trans
      (av_equiv (Equiv.mulRight h) (fun g => f (moveP g P)))
  have swap := av_swap (fun (Q : Point k M) (g : Shifts k M) => f (moveP g Q))
  have inner (g : Shifts k M) : av (fun Q => f (moveP g Q)) = av f :=
    av_equiv (Equiv.piCongrRight g) f
  simpa only [same,inner,av_const] using swap

private theorem paintMean {k M m} (g : Shifts k M) (f : Paint k M m → ℝ) :
    av (fun C => f (moveC g C)) = av f :=
  av_equiv (Equiv.piCongrRight (fun i => (g i).arrowCongr (Equiv.refl (Fin m)))) f

private theorem av_add {A : Type} [Fintype A] (f g : A → ℝ) :
    av (fun a => f a + g a) = av f + av g := by simp [av,Finset.sum_add_distrib,add_div]

private theorem amplify {k M m T a : ℕ} (hk : 0 < k) (hm : 0 < m) (hM : 0 < M)
    (hlarge : 8*(m:ℝ)*Real.log (3*(k:ℝ)*m) ≤ M)
    (neg : Paint k M m → Prop) (miss : Point k M → Prop)
    (hn : av (fun C => bit (neg C)) ≤ 1/4)
    (hp : (a:ℝ)*av (fun P => bit (miss P)) ≤ 1/2)
    (hT : (M:ℝ)^k < 2^T) (ha : (m:ℝ)^(k*M) < 2^a) :
    ∃ (C : Paint k M m) (s : Fin a → Shifts k M) (q : Fin T → Shifts k M),
      rich C ∧ (∀ P, ∃ i, ∀ j, ¬miss (moveP (s j*q i) P)) ∧
      ∀ g : Shifts k M, ∀ i, ∃ j, ¬neg (moveC (s j*q i*g) C) := by
  classical
  let _ : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let _ : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
  let err (C : Paint k M m) := av (fun g => bit (neg (moveC g C)))
  have he : av err = av (fun C => bit (neg C)) := by
    rw [show av err = _ from av_swap (fun C g => bit (neg (moveC g C)))]
    simp only [paintMean _ (fun C => bit (neg C)),av_const]
  obtain ⟨C,hC⟩ := av_choose (fun C => err C + 3/4*bit (¬rich C))
  rw [av_add,av_mul,he] at hC
  have hpoor := poorBound hk hm hlarge
  have hhalf : err C + 3/4*bit (¬rich C) ≤ 1/2 := by linarith
  have hr : rich C := by
    by_contra h
    simp only [bit,ite_eq_left h,mul_one] at hhalf
    linarith [av_nonneg (fun (g : Shifts k M) => bitnn (neg (moveC g C)))]
  have hhalf' : err C ≤ 1/2 := by simpa [bit,hr] using hhalf
  let orbit (Y : Paint k M m) := ∃ g, Y = moveC g C
  have hcomp (g h : Shifts k M) : moveC g (moveC h C) = moveC (g*h) C := rfl
  have horb (Y) (hy : orbit Y) : av (fun g => bit (neg (moveC g Y))) ≤ 1/2 := by
    obtain ⟨g,rfl⟩ := hy
    simp only [hcomp]
    exact (av_equiv (Equiv.mulRight g) (fun h => bit (neg (moveC h C)))).le.trans hhalf'
  obtain ⟨s,hs⟩ := av_cover orbit (fun g Y => neg (moveC g Y)) a horb
    (by simpa [Paint,Fintype.card_fun,← pow_mul,Nat.mul_comm] using ha)
  let fail (P : Point k M) := ∃ j, miss (moveP (s j) P)
  have hfail (P : Point k M) : bit (fail P) ≤ ∑ j, bit (miss (moveP (s j) P)) := by
    by_cases h : fail P
    · obtain ⟨j,hj⟩ := (show ∃ j, _ from h)
      have hle := Finset.single_le_sum (f := fun j => bit (miss (moveP (s j) P)))
        (fun j _ => bitnn _) (Finset.mem_univ j)
      simpa [bit,h,hj] using hle
    · simp [bit,h]
  have hpos (P : Point k M) (_ : True) : av (fun g => bit (fail (moveP g P))) ≤ 1/2 := by
    rw [posMean (fun P => bit (fail P))]
    have hle := av_mono hfail
    rw [av_sum] at hle
    have heq j : av (fun P => bit (miss (moveP (s j) P))) = av (fun P => bit (miss P)) :=
      av_equiv (Equiv.piCongrRight (s j)) (fun P => bit (miss P))
    simp only [heq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hle
    exact hle.trans hp
  obtain ⟨q,hq⟩ := av_cover (fun _ => True) (fun g P => fail (moveP g P)) T hpos
    (by simpa [Point,Fintype.card_fun] using hT)
  refine ⟨C,s,q,hr,fun P => ?_,fun g i => ?_⟩
  · obtain ⟨i,hi⟩ := hq P trivial
    exact ⟨i,fun j hj => hi ⟨j,hj⟩⟩
  · obtain ⟨j,hj⟩ := hs (moveC (q i*g) C) ⟨_,rfl⟩
    exact ⟨j,by simpa only [hcomp,mul_assoc] using hj⟩

private def width (M m : ℕ) := M/(2*m)*m

private def incl (M m : ℕ) : Fin (width M m) ↪ Fin M :=
  Fin.castLEEmb ((Nat.mul_le_mul_left (M/(2*m)) (by omega : m ≤ 2*m)).trans (Nat.div_mul_le_self ..))

private theorem extendPaint {k M m} (C : Paint k M m) (hC : rich C)
    (χ : Fin k × Fin (width M m) → Fin m)
    (hχ : ∀ i z, freq (fun u => χ (i,u)) z = M/(2*m)) :
    ∃ g : Shifts k M, ∀ i u, moveC g C i (incl M m u) = χ (i,u) := by
  classical
  have he (i : Fin k) (z : Fin m) :
      Nonempty ({u : Fin (width M m) // χ (i,u) = z} ↪ {v : Fin M // C i v = z}) := by
    apply Function.Embedding.nonempty_iff_card_le.mpr
    simpa only [Fintype.card_subtype,freq] using
      (show freq (fun u => χ (i,u)) z ≤ freq (C i) z by rw [hχ]; exact hC i z)
  let E (i : Fin k) (z : Fin m) := (he i z).some
  let f (i : Fin k) (u : Fin (width M m)) := (E i (χ (i,u)) ⟨u,rfl⟩).val
  have hcolor i u : C i (f i u) = χ (i,u) := (E i _ _).property
  have hi (i : Fin k) : Function.Injective (f i) := by
    intro u v huv
    have hz : χ (i,u) = χ (i,v) := (hcolor i u).symm.trans ((congrArg (C i) huv).trans (hcolor i v))
    generalize hzu : χ (i,u) = z at hz
    have hzv := hz.symm
    have hf (a : Fin (width M m)) (c : Fin m) (hh : χ (i,a) = c) : f i a = (E i c ⟨a,hh⟩).val := by subst c; rfl
    have h₁ : f i u = (E i z ⟨u,hzu⟩).val := hf u z hzu
    have h₂ : f i v = (E i z ⟨v,hzv⟩).val := hf v z hzv
    exact congrArg Subtype.val ((E i z).injective (Subtype.ext (h₁.symm.trans (huv.trans h₂))))
  choose g hg using fun i => Equiv.Perm.exists_extending_pair (f i) (incl M m) (hi i) (incl M m).injective
  exact ⟨g,fun i u => by simp only [moveC,← hg i u,Equiv.symm_apply_apply,hcolor]⟩


private abbrev BVert (k n : ℕ) := Fin k × Fin n
private abbrev PairRow (k n : ℕ) := {z : BVert k n × BVert k n // z.1.1 ≠ z.2.1}
private abbrev slots (k n : ℕ) := Fintype.card (PairRow k n)
private noncomputable def key (k n : ℕ) := Fintype.equivFin (PairRow k n)

private def pushV {k M m} (g : Shifts k M) (u : BVert k (width M m)) : Fin (k*M) :=
  finProdFinEquiv (u.1, g u.1 (incl M m u.2))

private def fitRow {k M m} (g : Shifts k M) (e : Bits (k*M)) (u : PairRow k (width M m)) :=
  ((numbering _).symm e).val = {pushV g u.val.1,pushV g u.val.2}

private noncomputable def lifted {k M m} (g : Shifts k M) (x : Inp (slots k (width M m))) :
    Graph (k*M) := by
  classical
  exact fun e => if h : ∃ u, fitRow (m := m) g e u then x (key _ _ h.choose) else false

private noncomputable def smallP {k n} (P : Point k n) : Inp (slots k n) := fun b =>
  let L := ((key k n).symm b).val
  decide (P L.1.1 = L.1.2 ∧ P L.2.1 = L.2.2)

private noncomputable def smallC {k n m} (χ : BVert k n → Fin m) : Inp (slots k n) := fun b =>
  let L := ((key k n).symm b).val
  decide (χ L.1 ≠ χ L.2)

private theorem liftPos {k M m} (g : Shifts k M) (P : Point k (width M m)) (e : Bits (k*M))
    (h : planted (transV (moveP g (fun i => incl M m (P i)))) e = true) :
    lifted g (smallP P) e = true := by
  classical
  let Q := moveP g (fun i => incl M m (P i))
  let edge := (numbering (k*M)).symm e
  have hs : edge.val ⊆ transV Q := of_decide_eq_true h
  obtain ⟨u,v,huv,he⟩ := sorted edge
  have hpair : ∃ z, fitRow (m := m) g e z := by
    have h₁ := hs (show u ∈ edge.val by simp [he])
    have h₂ := hs (show v ∈ edge.val by simp [he])
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h₁
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h₂
    have hij : i ≠ j := by rintro rfl; exact huv.ne (hi.symm.trans hj)
    exact ⟨⟨((i,P i),(j,P j)),hij⟩,he.trans (by rw [← hi,← hj]; rfl)⟩
  simp only [lifted,dite_eq_left hpair,smallP,Equiv.symm_apply_apply,decide_eq_true_eq]
  let z := hpair.choose
  have hh : edge.val = {pushV g z.val.1,pushV g z.val.2} := hpair.choose_spec
  have hit (a : BVert k (width M m)) (ha : pushV g a ∈ edge.val) : P a.1 = a.2 := by
    have H := (transMem Q _).mp (hs ha)
    simp only [pushV,Equiv.symm_apply_apply,Q,moveP] at H
    exact (incl M m).injective ((g a.1).injective H)
  exact ⟨hit z.val.1 (by simp [hh]),hit z.val.2 (by simp [hh])⟩

private def flat {k M m} (C : Paint k M m) : Col (k*M) m := fun u =>
  C (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2

private theorem liftNeg {k M m} (g h : Shifts k M) (C : Paint k M m)
    (χ : BVert k (width M m) → Fin m) (he : ∀ i u, moveC h C i (incl M m u) = χ (i,u))
    (e : Bits (k*M)) (hb : lifted g (smallC χ) e = true) :
    graphOf (flat (moveC (g*h) C)) e = true := by
  classical
  by_cases H : ∃ z, fitRow (m := m) g e z
  · let z := H.choose
    have hh : ((numbering _).symm e).val = {pushV g z.val.1,pushV g z.val.2} := H.choose_spec
    have hd : pushV g z.val.1 ≠ pushV g z.val.2 := by
      intro heq
      have vv := congrArg (fun y : Fin (k*M) => (finProdFinEquiv.symm y).1) heq
      exact z.property (by simpa only [pushV,Equiv.symm_apply_apply] using vv)
    have hdiff : χ z.val.1 ≠ χ z.val.2 := by
      simpa only [lifted,dite_eq_left H,smallC,Equiv.symm_apply_apply,decide_eq_true_eq] using hb
    have hco (a : BVert k (width M m)) : flat (moveC (g*h) C) (pushV g a) = χ a := by
      simp only [flat,pushV,Equiv.symm_apply_apply]
      change C a.1 ((h a.1).symm ((g a.1).symm ((g a.1) _))) = _
      rw [Equiv.symm_apply_apply]
      exact he a.1 a.2
    apply decide_eq_true
    rw [hh,rainPair _ _ hd,hco,hco]
    exact hdiff
  · simp [lifted,H] at hb

private theorem repMono' {n B} {F : Inp n → Prop} (hF : Rep B F) {x y : Inp n}
    (hxy : ∀ e, x e = true → y e = true) (hx : F x) : F y := by
  obtain ⟨d,ls,t,_,ht⟩ := hF
  apply (ht y).mp
  apply Submodule.span_mono _ ((ht x).mpr hx)
  rintro _ ⟨e,hm,he⟩
  exact ⟨e,hm,hxy e he⟩

private theorem repLift {k M m B} {F : Graph (k*M) → Prop} (hF : Rep B F) (g : Shifts k M) :
    Rep B (fun x : Inp (slots k (width M m)) => F (lifted g x)) := by
  classical
  obtain ⟨d,ls,t,hlen,ht⟩ := hF
  let f (j : Fin ls.length) (x : Inp (slots k (width M m))) := lifted g x (ls.get j).1 = true
  have hj j : Rep 1 (f j) := by
    by_cases H : ∃ z, fitRow (m := m) g (ls.get j).1 z
    · exact repCongr (repAtom (key _ _ H.choose)) le_rfl (by intro x; simp only [f,lifted,dite_eq_left H])
    · exact repCongr (repConst False) le_rfl (by intro x; simp only [f,lifted,dite_eq_right H,Bool.false_eq_true])
  apply repCongr (repSpan (fun j : Fin ls.length => (ls.get j).2) t f hj) (by simpa using hlen)
  intro x
  simpa only [f,listImage] using ht (lifted g x)

private theorem av_bound {X : Type} [Fintype X] [Nonempty X] (S : X → Prop) (Z : Finset X)
    (h : ∀ x, S x → x ∈ Z) (v : ℝ) (hz : (Z.card : ℝ) ≤ v * Fintype.card X) :
    av (fun x => bit (S x)) ≤ v := by
  classical
  unfold av
  apply (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr
  simp only [bit, Finset.sum_boole]
  apply le_trans _ hz
  exact_mod_cast Finset.card_le_card (fun x hx => h x (Finset.mem_filter.mp hx).2)

private theorem flatAvg {k M m} (f : Col (k*M) m → ℝ) :
    av (fun C => f (flat C)) = av f := by
  let e : Paint k M m ≃ Col (k*M) m :=
    (Equiv.curry (Fin k) (Fin M) (Fin m)).symm.trans (finProdFinEquiv.arrowCongr (Equiv.refl _))
  exact av_equiv e f

private noncomputable abbrev rounds (k M : ℕ) := Nat.ceil ((k:ℝ)*Real.logb 2 (M:ℝ)) + 2
private noncomputable abbrev tests (k M m : ℕ) := Nat.ceil ((241/100:ℝ)*(((k*M:ℕ):ℝ)*Real.logb 2 (m:ℝ) +
  Real.logb 2 ((rounds k M : ℕ):ℝ) + 1))

private theorem caps {k M m : ℕ} (hM : 0 < M) (hm : 0 < m) :
    (M:ℝ)^k < 2^(rounds k M) ∧ (m:ℝ)^(k*M) < 2^(tests k M m) := by
  have posM : 0 < (M:ℝ) := by exact_mod_cast hM
  have posm : 0 < (m:ℝ) := by exact_mod_cast hm
  have logm := Real.logb_nonneg (by norm_num : (1:ℝ) < 2) (show (1:ℝ) ≤ m by exact_mod_cast hm)
  have hT : 1 ≤ rounds k M := by unfold rounds; omega
  have logT := Real.logb_nonneg (by norm_num : (1:ℝ) < 2) (show (1:ℝ) ≤ rounds k M by exact_mod_cast hT)
  constructor
  · rw [← Real.rpow_natCast (2:ℝ),← Real.logb_lt_iff_lt_rpow (by norm_num : (1:ℝ) < 2) (by positivity),Real.logb_pow]
    unfold rounds
    push_cast
    linarith [Nat.le_ceil ((k:ℝ)*Real.logb 2 (M:ℝ))]
  · rw [← Real.rpow_natCast (2:ℝ),← Real.logb_lt_iff_lt_rpow (by norm_num : (1:ℝ) < 2) (by positivity),Real.logb_pow]
    apply lt_of_lt_of_le _ (Nat.le_ceil _)
    have hp := mul_nonneg (show 0 ≤ ((k*M:ℕ):ℝ) by positivity) logm
    linarith

end PEqualNP.Outside.L_clb_714.P525

namespace PEqualNP.Outside.L_clb_714

theorem P525 : ∀ (k M l p t r d Δ : ℕ) (D : PEqualNP.CircuitLowerBounds.Circuit)
  (v : Fin t → Fin r → (Fin d → ZMod 2)) (τ : Fin t → (Fin d → ZMod 2))
  (lab : Fin t → Fin r → ℕ) (pos : Fin t → ℕ) (level : Fin t → ℕ),
  2 ≤ l → l < k → 2 ≤ p → 1 ≤ t →
  PEqualNP.MetaComplexity.Monotone2 D →
  (∀ i : Fin t, level i < Δ) →
  (∀ (i : Fin t) (j : Fin r), lab i j < pos i) →
  (∀ (i : Fin t) (j : Fin r) (i' : Fin t),
    lab i j = k * M * (k * M - 1) / 2 + (i' : ℕ) → level i' < level i) →
  (∀ i : Fin t, ∀ G ∈ D.gates.take (pos i - (k * M * (k * M - 1) / 2 + t)), ∀ i' : Fin t,
    k * M * (k * M - 1) / 2 + (i' : ℕ) ∈ G.inputs → level i' < level i) →
  (∀ (P : Fin k → Fin M) (x : Fin (k * M * (k * M - 1) / 2) → Bool) (b : Fin t → Bool),
    (∀ e : Fin (k * M * (k * M - 1) / 2), x e = decide (∃ u₁ u₂ : Fin (k * M),
      (u₁ : ℕ) < (u₂ : ℕ) ∧ (u₂ : ℕ) * ((u₂ : ℕ) - 1) / 2 + (u₁ : ℕ) = (e : ℕ) ∧
      u₁ ∈ Finset.univ.image (fun i : Fin k => finProdFinEquiv (i, P i)) ∧
      u₂ ∈ Finset.univ.image (fun i : Fin k => finProdFinEquiv (i, P i)))) →
    (∀ i : Fin t, b i = true ↔ τ i ∈ Submodule.span (ZMod 2) (Set.image (v i)
      {j : Fin r | (D.wires (List.ofFn x ++ List.ofFn b)).getD (lab i j) false = true})) →
    D.eval (List.ofFn x ++ List.ofFn b) = true) →
  (∀ (χ : Fin (k * M) → Fin (k - 1)) (x : Fin (k * M * (k * M - 1) / 2) → Bool) (b : Fin t → Bool),
    (∀ e : Fin (k * M * (k * M - 1) / 2), x e = decide (∃ u₁ u₂ : Fin (k * M),
      (u₁ : ℕ) < (u₂ : ℕ) ∧ (u₂ : ℕ) * ((u₂ : ℕ) - 1) / 2 + (u₁ : ℕ) = (e : ℕ) ∧ χ u₁ ≠ χ u₂)) →
    (∀ i : Fin t, b i = true ↔ τ i ∈ Submodule.span (ZMod 2) (Set.image (v i)
      {j : Fin r | (D.wires (List.ofFn x ++ List.ofFn b)).getD (lab i j) false = true})) →
    D.eval (List.ofFn x ++ List.ofFn b) = false) →
  (2 : ℝ) ^ t * (((l * (l - 1) : ℕ) : ℝ) / (2 * ((k - 1 : ℕ) : ℝ))) ≤ 1 / 8 →
  (D.size : ℝ) * ((Nat.factorial l * (p - 1) ^ l : ℕ) : ℝ) ^ 2 * 4 ^ t *
      (((l * (l - 1) : ℕ) : ℝ) / (2 * ((k - 1 : ℕ) : ℝ))) ^ p ≤ 1 / 8 →
  2 * (Nat.ceil ((241 / 100 : ℝ) * (((k * M : ℕ) : ℝ) * Real.logb 2 ((k - 1 : ℕ) : ℝ) +
        Real.logb 2 ((Nat.ceil ((k : ℝ) * Real.logb 2 (M : ℝ)) + 2 : ℕ) : ℝ) + 1)) : ℝ) *
      ((D.size : ℝ) * ((Nat.factorial l * (p - 1) ^ l : ℕ) : ℝ) ^ 2 * 4 ^ t / (M : ℝ) ^ (l + 1)) ≤ 1 →
  8 * ((k - 1 : ℕ) : ℝ) * Real.log (3 * (k : ℝ) * ((k - 1 : ℕ) : ℝ)) ≤ (M : ℝ) →
  ∃ (s d' : ℕ) (v' : Fin s → (Fin d' → ZMod 2)) (τ' : Fin d' → ZMod 2)
    (ℓ : Fin s → (Fin k × Fin (M / (2 * (k - 1)) * (k - 1))) × (Fin k × Fin (M / (2 * (k - 1)) * (k - 1)))),
    s ≤ (Nat.ceil ((k : ℝ) * Real.logb 2 (M : ℝ)) + 2) *
        Nat.ceil ((241 / 100 : ℝ) * (((k * M : ℕ) : ℝ) * Real.logb 2 ((k - 1 : ℕ) : ℝ) +
          Real.logb 2 ((Nat.ceil ((k : ℝ) * Real.logb 2 (M : ℝ)) + 2 : ℕ) : ℝ) + 1)) *
        (l.choose 2 * (r * (Nat.factorial l * (p - 1) ^ l) * 2 ^ t * (t + 1)) ^ Δ) ∧
    (∀ j : Fin s, (ℓ j).1.1 ≠ (ℓ j).2.1) ∧
    (∀ c : Fin k → Fin (M / (2 * (k - 1)) * (k - 1)),
      τ' ∈ Submodule.span (ZMod 2) (Set.image v' {j : Fin s |
        c (ℓ j).1.1 = (ℓ j).1.2 ∧ c (ℓ j).2.1 = (ℓ j).2.2})) ∧
    (∀ χ : Fin k × Fin (M / (2 * (k - 1)) * (k - 1)) → Fin (k - 1),
      (∀ (i : Fin k) (col : Fin (k - 1)),
        (Finset.univ.filter (fun u : Fin (M / (2 * (k - 1)) * (k - 1)) => χ (i, u) = col)).card =
          M / (2 * (k - 1))) →
      τ' ∉ Submodule.span (ZMod 2) (Set.image v' {j : Fin s | χ (ℓ j).1 ≠ χ (ℓ j).2})) := by
  open PEqualNP.Outside.L_clb_714.P525 in
  classical
  intro k M l p t r d Δ D v τ lab _ level hl hk hp ht hm hlevel _ _ _ hpos hneg he₁ he₂ he₃ hlarge
  let m := k-1
  let T := rounds k M
  let a := tests k M m
  have hkm : 0 < m := by dsimp [m]; omega
  have hkk : 0 < k := by omega
  have hm₁ : (1:ℝ) ≤ m := by exact_mod_cast hkm
  have hk₁ : (1:ℝ) ≤ k := by exact_mod_cast hkk
  have hlog : 0 < Real.log (3*(k:ℝ)*m) := Real.log_pos (by nlinarith)
  have hM : 0 < M := by
    have hz : (0:ℝ) < 8*m*Real.log (3*(k:ℝ)*m) := by positivity
    exact_mod_cast hz.trans_le hlarge
  let _ : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
  let _ : Nonempty (Fin m) := ⟨⟨0,hkm⟩⟩
  obtain ⟨W,E,Z,hW,hE,hZ,hP,hN,ho⟩ := approxWire (t := t) (M := M) hl hk hp D hm
  let F (x : Graph (k*M)) := ∃ b : Fin t → Bool, (W b D.output).Nonempty ∧
    ∀ i, b i = true → τ i ∈ Submodule.span (ZMod 2) (v i '' {j | x ∈ cap (W b (lab i j))})
  let B := l.choose 2 * (r * (bound l p) * 2 ^ t * (t + 1)) ^ Δ
  have hF : Rep B F := by
    apply repCongr (repWitness W hW D.output v τ lab) _ (fun _ => Iff.rfl)
    have hΔ : 0 < Δ := (Nat.zero_le _).trans_lt (hlevel ⟨0,ht⟩)
    apply le_trans _ (Nat.mul_le_mul_left _ (Nat.le_pow hΔ))
    change 2^t*(t*(r*(bound l p*l.choose 2))) ≤ l.choose 2*(r*bound l p*2^t*(t+1))
    calc
      _ = l.choose 2*(r*bound l p*2^t*t) := by ring
      _ ≤ _ := by gcongr; omega
  let miss (P : Point k M) := ¬F (planted (transV P))
  let neg (C : Paint k M m) := F (graphOf (flat C))
  have hmiss (P : Point k M) (hh : miss P) : P ∈ E := by
    by_contra hn
    let x := planted (transV P)
    obtain ⟨b,_,hb⟩ := existsBits D hm lab v τ x (fun _ => false) (by simp)
    have out := hpos P x b (plantedSpec P) hb
    have hu := hP P hn b D.output out
    apply hh
    refine ⟨b,?_,fun i hi => ?_⟩
    · obtain ⟨w,hw,_⟩ := hu
      exact ⟨w,hw⟩
    · apply Submodule.span_mono (Set.image_mono ?_) ((hb i).mp hi)
      intro j hj
      exact upMem (hP P hn b (lab i j) hj)
  have hbad (c : Col (k*M) m) (hh : F (graphOf c)) : c ∈ Z := by
    by_contra hn
    obtain ⟨b,ha,rows⟩ := hh
    let x := graphOf c
    have hs i (hi : b i = true) : τ i ∈ Submodule.span (ZMod 2) (v i ''
        {j | readWire D x b (lab i j) = true}) := by
      apply Submodule.span_mono (Set.image_mono ?_) (rows i hi)
      intro j hj
      exact hN c hn b (lab i j) hj
    obtain ⟨b',hab,hb⟩ := existsBits D hm lab v τ x b hs
    have hout := Bool.le_iff_imp.mp (wireMono D hm x hab D.output) (ho c hn b ha)
    have hf := hneg c x b' (colorSpec c) hb
    exact Bool.noConfusion (hout.symm.trans hf)
  have hpa : (a:ℝ)*av (fun P => bit (miss P)) ≤ 1/2 := by
    have hfrac := av_bound miss E hmiss _ (by simpa only [Point,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow] using countPos hk E hE)
    apply le_trans (mul_le_mul_of_nonneg_left hfrac (Nat.cast_nonneg a))
    change 2*(a:ℝ)*_ ≤ 1 at he₃
    linarith
  have hna : av (fun C => bit (neg C)) ≤ 1/4 := by
    rw [show av (fun C => bit (neg C)) = _ from flatAvg (fun c => bit (F (graphOf c)))]
    apply av_bound _ Z hbad
    have hc := countNeg hkm Z hZ
    simp only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
    apply hc.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith only [he₁,he₂]
  obtain ⟨hT,ha⟩ := caps (k := k) hM hkm
  obtain ⟨C,s,q,hr,hyes,hno⟩ := amplify (T := T) (a := a) hkk hkm hM hlarge neg miss hna hpa hT ha
  let n := width M m
  let Q (x : Inp (slots k n)) := ∃ i, ∀ j, F (lifted (s j*q i) x)
  have rep : Rep (T*a*B) Q := by
    apply repCongr (repAny _ (fun i => repAll _ (fun j => repLift (m := m) hF (s j*q i)))) _
      (fun _ => Iff.rfl)
    simp [Nat.mul_assoc]
  obtain ⟨d',ls,u,hlen,hrep⟩ := rep
  let L (j : Fin ls.length) := (key k n).symm (ls.get j).1
  refine ⟨ls.length,d',fun j => (ls.get j).2,u,fun j => (L j).val,hlen,fun j => (L j).property,?_,?_⟩
  · intro P
    have hx : Q (smallP P) := by
      obtain ⟨i,hi⟩ := hyes (fun z => incl M m (P z))
      exact ⟨i,fun j => repMono' hF (liftPos (s j*q i) P) (not_not.mp (hi j))⟩
    have mem := (hrep _).mpr hx
    rw [← listImage] at mem
    simp only [smallP,decide_eq_true_eq] at mem
    exact mem
  · intro χ hχ mem
    obtain ⟨g,hg⟩ := extendPaint C hr χ hχ
    have mem' : u ∈ Submodule.span (ZMod 2) (active ls (smallC χ)) := by
      rw [← listImage]
      simpa only [smallC,decide_eq_true_eq,L] using mem
    obtain ⟨i,hi⟩ := (hrep _).mp mem'
    obtain ⟨j,hj⟩ := hno g i
    exact hj (repMono' hF (liftNeg (s j*q i) g C χ hg) (hi j))

end PEqualNP.Outside.L_clb_714

namespace PEqualNP.Outside.L_clb_714.P663

private def foldPos {b n : ℕ} (u : Fin (b * n)) : Fin n :=
  (finProdFinEquiv.symm u).2

private theorem countFold {b n : ℕ} (p : Fin n → Prop) [DecidablePred p] :
    (Finset.univ.filter (fun u : Fin (b * n) => p (foldPos u))).card =
      b * (Finset.univ.filter p).card := by
  calc
    _ = ((Finset.univ : Finset (Fin b)) ×ˢ (Finset.univ.filter p)).card := by
      apply Finset.card_equiv finProdFinEquiv.symm
      intro u
      simp [foldPos]
    _ = _ := by simp

end PEqualNP.Outside.L_clb_714.P663

namespace PEqualNP.Outside.L_clb_714

theorem P663 : ∀ (k b s d : ℕ) (v : Fin s → (Fin d → ZMod 2)) (τ : Fin d → ZMod 2)
  (ℓ : Fin s → (Fin k × Fin (b * (k - 1))) × (Fin k × Fin (b * (k - 1)))),
  1 ≤ b →
  (∀ j : Fin s, (ℓ j).1.1 ≠ (ℓ j).2.1) →
  (∀ c : Fin k → Fin (b * (k - 1)),
    τ ∈ Submodule.span (ZMod 2) (Set.image v {j : Fin s |
      c (ℓ j).1.1 = (ℓ j).1.2 ∧ c (ℓ j).2.1 = (ℓ j).2.2})) →
  (∀ χ : Fin k × Fin (b * (k - 1)) → Fin (k - 1),
    (∀ (i : Fin k) (col : Fin (k - 1)),
      (Finset.univ.filter (fun u : Fin (b * (k - 1)) => χ (i, u) = col)).card = b) →
    τ ∉ Submodule.span (ZMod 2) (Set.image v {j : Fin s | χ (ℓ j).1 ≠ χ (ℓ j).2})) →
  ∃ (s' d' : ℕ) (v' : Fin s' → (Fin d' → ZMod 2)) (τ' : Fin d' → ZMod 2)
    (ℓ' : Fin s' → (Fin k × Fin (k - 1)) × (Fin k × Fin (k - 1))),
    s' ≤ s ∧ τ' ≠ 0 ∧
    (∀ j : Fin s', (ℓ' j).1.1 ≠ (ℓ' j).2.1) ∧
    (∀ c : Fin k → Fin (k - 1),
      τ' ∈ Submodule.span (ZMod 2) (Set.image v' {j : Fin s' |
        c (ℓ' j).1.1 = (ℓ' j).1.2 ∧ c (ℓ' j).2.1 = (ℓ' j).2.2})) ∧
    (∀ χ : Fin k × Fin (k - 1) → Fin (k - 1),
      (∀ (i : Fin k) (col : Fin (k - 1)),
        (Finset.univ.filter (fun u : Fin (k - 1) => χ (i, u) = col)).card = 1) →
      τ' ∉ Submodule.span (ZMod 2) (Set.image v' {j : Fin s' | χ (ℓ' j).1 ≠ χ (ℓ' j).2})) := by
  classical
  intro k b s d v τ ℓ hb hd ha hr
  let pr (x : Fin k × Fin (b * (k - 1))) := (x.1, PEqualNP.Outside.L_clb_714.P663.foldPos x.2)
  let emb (u : Fin (k - 1)) := finProdFinEquiv ((⟨0, hb⟩ : Fin b), u)
  have hfold (u : Fin (k - 1)) : PEqualNP.Outside.L_clb_714.P663.foldPos (emb u) = u := by
    simp [PEqualNP.Outside.L_clb_714.P663.foldPos, emb]
  refine ⟨s, d, v, τ, fun j => (pr (ℓ j).1, pr (ℓ j).2), le_rfl, ?_, hd, ?_, ?_⟩
  · intro hz
    apply hr (fun x => PEqualNP.Outside.L_clb_714.P663.foldPos x.2) ?_
    · rw [hz]
      exact Submodule.zero_mem _
    · intro i col
      have h : Finset.univ.filter (fun u : Fin (k - 1) => u = col) = {col} := by
        ext u
        simp
      exact (PEqualNP.Outside.L_clb_714.P663.countFold (b := b) (fun u => u = col)).trans
        (by rw [h, Finset.card_singleton, Nat.mul_one])
  · intro c
    apply Submodule.span_mono (Set.image_mono ?_) (ha (fun i => emb (c i)))
    intro j hj
    obtain ⟨h₁, h₂⟩ := hj
    change c (ℓ j).1.1 = PEqualNP.Outside.L_clb_714.P663.foldPos (ℓ j).1.2 ∧ c (ℓ j).2.1 = PEqualNP.Outside.L_clb_714.P663.foldPos (ℓ j).2.2
    rw [← h₁, ← h₂]
    exact ⟨(hfold _).symm, (hfold _).symm⟩
  · intro χ hχ
    apply hr (fun x => χ (pr x))
    intro i col
    calc
      _ = b * (Finset.univ.filter (fun u => χ (i, u) = col)).card :=
        PEqualNP.Outside.L_clb_714.P663.countFold (fun u => χ (i, u) = col)
      _ = _ := by rw [hχ, Nat.mul_one]

end PEqualNP.Outside.L_clb_714

namespace PEqualNP.Outside.L_clb_714

theorem main664 : ∀ C : ℕ, ∃ k₀ : ℕ, ∀ (k M l p t r d Δ : ℕ) (D : PEqualNP.CircuitLowerBounds.Circuit)
  (v : Fin t → Fin r → (Fin d → ZMod 2)) (τ : Fin t → (Fin d → ZMod 2))
  (lab : Fin t → Fin r → ℕ) (pos : Fin t → ℕ) (level : Fin t → ℕ),
  k₀ ≤ k → 2 ≤ l → l < k → 2 ≤ p → 1 ≤ t →
  PEqualNP.MetaComplexity.Monotone2 D →
  (∀ i : Fin t, level i < Δ) →
  (∀ (i : Fin t) (j : Fin r), lab i j < pos i) →
  (∀ (i : Fin t) (j : Fin r) (i' : Fin t),
    lab i j = k * M * (k * M - 1) / 2 + (i' : ℕ) → level i' < level i) →
  (∀ i : Fin t, ∀ G ∈ D.gates.take (pos i - (k * M * (k * M - 1) / 2 + t)), ∀ i' : Fin t,
    k * M * (k * M - 1) / 2 + (i' : ℕ) ∈ G.inputs → level i' < level i) →
  (∀ (P : Fin k → Fin M) (x : Fin (k * M * (k * M - 1) / 2) → Bool) (b : Fin t → Bool),
    (∀ e : Fin (k * M * (k * M - 1) / 2), x e = decide (∃ u₁ u₂ : Fin (k * M),
      (u₁ : ℕ) < (u₂ : ℕ) ∧ (u₂ : ℕ) * ((u₂ : ℕ) - 1) / 2 + (u₁ : ℕ) = (e : ℕ) ∧
      u₁ ∈ Finset.univ.image (fun i : Fin k => finProdFinEquiv (i, P i)) ∧
      u₂ ∈ Finset.univ.image (fun i : Fin k => finProdFinEquiv (i, P i)))) →
    (∀ i : Fin t, b i = true ↔ τ i ∈ Submodule.span (ZMod 2) (Set.image (v i)
      {j : Fin r | (D.wires (List.ofFn x ++ List.ofFn b)).getD (lab i j) false = true})) →
    D.eval (List.ofFn x ++ List.ofFn b) = true) →
  (∀ (χ : Fin (k * M) → Fin (k - 1)) (x : Fin (k * M * (k * M - 1) / 2) → Bool) (b : Fin t → Bool),
    (∀ e : Fin (k * M * (k * M - 1) / 2), x e = decide (∃ u₁ u₂ : Fin (k * M),
      (u₁ : ℕ) < (u₂ : ℕ) ∧ (u₂ : ℕ) * ((u₂ : ℕ) - 1) / 2 + (u₁ : ℕ) = (e : ℕ) ∧ χ u₁ ≠ χ u₂)) →
    (∀ i : Fin t, b i = true ↔ τ i ∈ Submodule.span (ZMod 2) (Set.image (v i)
      {j : Fin r | (D.wires (List.ofFn x ++ List.ofFn b)).getD (lab i j) false = true})) →
    D.eval (List.ofFn x ++ List.ofFn b) = false) →
  (2 : ℝ) ^ t * (((l * (l - 1) : ℕ) : ℝ) / (2 * ((k - 1 : ℕ) : ℝ))) ≤ 1 / 8 →
  (D.size : ℝ) * ((Nat.factorial l * (p - 1) ^ l : ℕ) : ℝ) ^ 2 * 4 ^ t *
      (((l * (l - 1) : ℕ) : ℝ) / (2 * ((k - 1 : ℕ) : ℝ))) ^ p ≤ 1 / 8 →
  2 * (Nat.ceil ((241 / 100 : ℝ) * (((k * M : ℕ) : ℝ) * Real.logb 2 ((k - 1 : ℕ) : ℝ) +
        Real.logb 2 ((Nat.ceil ((k : ℝ) * Real.logb 2 (M : ℝ)) + 2 : ℕ) : ℝ) + 1)) : ℝ) *
      ((D.size : ℝ) * ((Nat.factorial l * (p - 1) ^ l : ℕ) : ℝ) ^ 2 * 4 ^ t / (M : ℝ) ^ (l + 1)) ≤ 1 →
  8 * ((k - 1 : ℕ) : ℝ) * Real.log (3 * (k : ℝ) * ((k - 1 : ℕ) : ℝ)) ≤ (M : ℝ) →
  k ^ C < (Nat.ceil ((k : ℝ) * Real.logb 2 (M : ℝ)) + 2) *
    Nat.ceil ((241 / 100 : ℝ) * (((k * M : ℕ) : ℝ) * Real.logb 2 ((k - 1 : ℕ) : ℝ) +
      Real.logb 2 ((Nat.ceil ((k : ℝ) * Real.logb 2 (M : ℝ)) + 2 : ℕ) : ℝ) + 1)) *
    (l.choose 2 * (r * (Nat.factorial l * (p - 1) ^ l) * 2 ^ t * (t + 1)) ^ Δ) := by
  intro C
  obtain ⟨k₀, h567⟩ := PEqualNP.Outside.L_clb_714.P567 C
  refine ⟨k₀, ?_⟩
  intro k M l p t r d Δ D v τ lab pos level hk hl2 hlk hp ht hmono hlev hlab hlab2 htake hacc hrej h1 h2 h3 h4
  obtain ⟨s, d', v', τ', ℓ, hs, hne, hA, hR⟩ := PEqualNP.Outside.L_clb_714.P525 k M l p t r d Δ D v τ lab pos level
    hl2 hlk hp ht hmono hlev hlab hlab2 htake hacc hrej h1 h2 h3 h4
  have hk3 : 3 ≤ k := by omega
  have hc1 : (2 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k - 1)
  have hkr : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
  have hlog : Real.log 2 ≤ Real.log (3 * (k : ℝ) * ((k - 1 : ℕ) : ℝ)) := by
    apply Real.log_le_log (by norm_num)
    nlinarith
  have hq : (1 : ℝ) / 4 ≤ Real.log (3 * (k : ℝ) * ((k - 1 : ℕ) : ℝ)) := by
    have := Real.log_two_gt_d9
    linarith
  have hM : (2 : ℝ) * ((k - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by
    have := mul_le_mul_of_nonneg_left hq (by positivity : (0 : ℝ) ≤ 8 * ((k - 1 : ℕ) : ℝ))
    linarith
  have hMn : 2 * (k - 1) ≤ M := by exact_mod_cast hM
  have hb : 1 ≤ M / (2 * (k - 1)) := (Nat.one_le_div_iff (by omega)).mpr hMn
  obtain ⟨s', d'', v'', τ'', ℓ', hs', hτ, hne', hA', hR'⟩ :=
    PEqualNP.Outside.L_clb_714.P663 k (M / (2 * (k - 1))) s d' v' τ' ℓ hb hne hA hR
  have hfin := h567 k s' d'' v'' τ'' ℓ' hk hτ hne' hA' hR'
  exact lt_of_lt_of_le hfin (le_trans hs' hs)

end PEqualNP.Outside.L_clb_714

namespace PEqualNP.Outside.L_clb_714.A713

noncomputable def T (k : ℕ) := Nat.ceil ((k : ℝ) * Real.logb 2 ((k ^ 2 : ℕ) : ℝ)) + 2

noncomputable def A (k : ℕ) := Nat.ceil ((241 / 100 : ℝ) * (((k * k ^ 2 : ℕ) : ℝ) *
    Real.logb 2 ((k - 1 : ℕ) : ℝ) + Real.logb 2 (T k : ℝ) + 1))

private theorem logs (k : ℕ) (hk : 131072 ≤ k) :
    T k ≤ k ^ 2 ∧ A k ≤ k ^ 4 ∧
    8 * ((k - 1 : ℕ) : ℝ) * Real.log (3 * (k : ℝ) * ((k - 1 : ℕ) : ℝ)) ≤
      ((k ^ 2 : ℕ) : ℝ) := by
  have hk' : (131072 : ℝ) ≤ k := by exact_mod_cast hk
  have kp : 0 < (k : ℝ) := by linarith
  have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hlog : Real.log k ≤ (k : ℝ) / 128 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (k : ℝ) / 256 by positivity)
    rw [Real.log_div (ne_of_gt kp) (by norm_num)] at h
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 256 by norm_num)]
  have hbase : 1 / 2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (1 : ℝ) / 2 by norm_num)
    rw [Real.log_div one_ne_zero (by norm_num), Real.log_one] at h
    linarith
  have h2 : Real.logb 2 ((k ^ 2 : ℕ) : ℝ) ≤ (k : ℝ) / 16 := by
    rw [Nat.cast_pow, Real.logb, Real.log_pow, div_le_iff₀ (by linarith)]
    norm_num
    nlinarith [mul_le_mul_of_nonneg_left hbase kp.le]
  have ht : T k ≤ k ^ 2 := by
    unfold T
    have hsq : 2 ≤ k ^ 2 := by nlinarith
    suffices Nat.ceil ((k : ℝ) * Real.logb 2 ((k ^ 2 : ℕ) : ℝ)) ≤ k ^ 2 - 2 by omega
    apply Nat.ceil_le.mpr
    rw [Nat.cast_sub hsq]
    push_cast at h2 ⊢
    calc
      _ ≤ (k : ℝ) * (k / 16) := mul_le_mul_of_nonneg_left h2 kp.le
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hk' kp.le]
  have hlower : Real.logb 2 ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) / 16 := by
    apply le_trans _ h2
    apply Real.logb_le_logb_of_le (by norm_num)
    · rw [hsub]
      linarith
    · exact_mod_cast (show k - 1 ≤ k ^ 2 by nlinarith [Nat.sub_le k 1])
  have hT : Real.logb 2 (T k : ℝ) ≤ (k : ℝ) / 16 := by
    apply le_trans _ h2
    apply Real.logb_le_logb_of_le (by norm_num)
    · exact_mod_cast (show 0 < T k by unfold T; omega)
    · exact_mod_cast ht
  refine ⟨ht, ?_, ?_⟩
  · apply Nat.ceil_le.mpr
    push_cast
    have h3 : (k : ℝ) ≤ (k : ℝ) ^ 3 := by
      exact_mod_cast (Nat.le_pow (a := k) (by decide : 0 < 3))
    nlinarith only [mul_le_mul_of_nonneg_left hlower (show 0 ≤ (k : ℝ) ^ 3 by positivity),
      hT, h3, mul_le_mul_of_nonneg_left h3 kp.le, hk', mul_le_mul_of_nonneg_left hk' kp.le]
  · rw [Nat.cast_pow, hsub]
    have hmono : Real.log (3 * (k : ℝ) * (k - 1)) ≤ Real.log (3 * (k : ℝ) ^ 2) := by
      apply Real.log_le_log
      · have : 0 < (k : ℝ) - 1 := by linarith
        positivity
      · nlinarith
    rw [Real.log_mul (x := 3) (y := (k : ℝ) ^ 2) (by norm_num) (by positivity), Real.log_pow] at hmono
    have hsmall : Real.log (3 * (k : ℝ) * (k - 1)) ≤ (k : ℝ) / 8 := by
      norm_num at hmono
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_left hsmall (show 0 ≤ (k : ℝ) - 1 by linarith)]

private theorem fractionBounds (C k t s M B : ℕ) (hk : 2 ≤ k)
    (hb : B = (C + 3) ^ 2) (hp : 8 * B * 2 ^ t ≤ k)
    (hs : s ≤ k ^ C) (hlarge : 8 * M ^ 2 * B ^ (C + 3) ≤ k) :
    let e := (((C + 3) * (C + 3 - 1) : ℕ) : ℝ) / (2 * ((k - 1 : ℕ) : ℝ))
    (2 : ℝ) ^ t * e ≤ 1 / 8 ∧ (s : ℝ) * (M : ℝ) ^ 2 * 4 ^ t * e ^ (C + 3) ≤ 1 / 8 := by
  dsimp only
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have kp : 0 < (k : ℝ) := by linarith
  have hn : (C + 3) * (C + 3 - 1) ≤ B := by
    rw [hb, pow_two]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have he : (((C + 3) * (C + 3 - 1) : ℕ) : ℝ) / (2 * ((k - 1 : ℕ) : ℝ)) ≤
      (B : ℝ) / k := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    apply (div_le_div_iff₀ (by linarith) kp).mpr
    exact mul_le_mul (by exact_mod_cast hn) (by linarith) kp.le (by positivity)
  have hp' : 8 * (B : ℝ) * 2 ^ t ≤ k := by exact_mod_cast hp
  have hb1 : 1 ≤ B := by rw [hb]; nlinarith
  have ht : 2 ^ t ≤ k := by
    calc
      2 ^ t ≤ (8 * B) * 2 ^ t := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ k := hp
  constructor
  · calc
      _ ≤ (2 : ℝ) ^ t * (B / (k : ℝ)) := by gcongr
      _ ≤ _ := by rw [← mul_div_assoc, div_le_iff₀ kp]; linarith only [hp']
  · have hf : (4 : ℝ) ^ t ≤ (k : ℝ) ^ 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, Nat.mul_comm, pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast ht) 2
    have hs' : (s : ℝ) ≤ (k : ℝ) ^ C := by exact_mod_cast hs
    calc
      _ ≤ (k : ℝ) ^ C * (M : ℝ) ^ 2 * (k : ℝ) ^ 2 * (B / (k : ℝ)) ^ (C + 3) := by gcongr
      _ ≤ _ := by
        rw [div_pow, ← mul_div_assoc, div_le_iff₀ (pow_pos kp _)]
        have hL : 8 * (M : ℝ) ^ 2 * (B : ℝ) ^ (C + 3) ≤ k := by exact_mod_cast hlarge
        have hh := mul_le_mul_of_nonneg_right hL (show 0 ≤ (k : ℝ) ^ (C + 2) by positivity)
        rw [pow_add (k : ℝ) C 2] at hh
        rw [pow_add (k : ℝ) C 3]
        linarith only [hh]

private theorem sizeBound (C k t s M : ℕ) (hk : 2 ≤ k) (hM : 2 * M ≤ k)
    (ha : A k ≤ k ^ 4) (hs : s ≤ k ^ C) (ht : 2 ^ t ≤ k) :
    2 * (A k : ℝ) * ((s : ℝ) * (M : ℝ) ^ 2 * 4 ^ t / ((k ^ 2 : ℕ) : ℝ) ^ (C + 3 + 1)) ≤ 1 := by
  have hf : 4 ^ t ≤ k ^ 2 := by
    rw [show 4 = 2 ^ 2 by decide, ← pow_mul, Nat.mul_comm, pow_mul]
    exact Nat.pow_le_pow_left ht _
  have kp : 0 < k := by omega
  rw [← mul_div_assoc, div_le_iff₀ (by positivity), one_mul]
  have hm2 : 2 * M ^ 2 ≤ k ^ 2 := by
    simpa [pow_two, Nat.mul_assoc] using Nat.mul_le_mul hM (show M ≤ k by omega)
  exact_mod_cast (show 2 * A k * (s * M ^ 2 * 4 ^ t) ≤ (k ^ 2) ^ (C + 3 + 1) by
    calc
      _ = A k * (s * (2 * M ^ 2) * 4 ^ t) := by ring
      _ ≤ k ^ 4 * (k ^ C * k ^ 2 * k ^ 2) := by gcongr
      _ = k ^ (C + 8) := by rw [pow_add]; ring
      _ ≤ (k ^ 2) ^ (C + 3 + 1) := by
        rw [← pow_mul]
        exact Nat.pow_le_pow_right kp (by omega))

private theorem countBound (C Δ k t r M : ℕ) (hM : M ≤ k) (ht : 2 ^ t ≤ k)
    (hr : r ≤ k ^ C) (hc : (C + 3).choose 2 ≤ k) (hT : T k ≤ k ^ 2) (ha : A k ≤ k ^ 4) :
    T k * A k * ((C + 3).choose 2 * (r * M * 2 ^ t * (t + 1)) ^ Δ) ≤ k ^ ((C + 3) * Δ + 7) := by
  have ht' : t + 1 ≤ k := le_trans (Nat.lt_two_pow_self (n := t)) ht
  have hin : r * M * 2 ^ t * (t + 1) ≤ k ^ (C + 3) := by
    calc
      _ ≤ k ^ C * k * k * k := by gcongr
      _ = _ := by rw [pow_add]; ring
  calc
    _ ≤ k ^ 2 * k ^ 4 * (k * (k ^ (C + 3)) ^ Δ) := by gcongr
    _ = _ := by rw [pow_add _ ((C + 3) * Δ), pow_mul]; ring

end PEqualNP.Outside.L_clb_714.A713

namespace PEqualNP.Outside.L_clb_714

theorem main713 : ∀ C Δ : ℕ, ∃ k₁ : ℕ, ∀ (k t r s : ℕ),
  k₁ ≤ k → 1 ≤ t → 8 * (C + 3) ^ 2 * 2 ^ t ≤ k → s ≤ k ^ C → r ≤ k ^ C →
  2 ≤ C + 3 ∧ C + 3 < k ∧
  (2 : ℝ) ^ t * ((((C + 3) * (C + 3 - 1) : ℕ) : ℝ) / (2 * ((k - 1 : ℕ) : ℝ))) ≤ 1 / 8 ∧
  (s : ℝ) * ((Nat.factorial (C + 3) * (C + 3 - 1) ^ (C + 3) : ℕ) : ℝ) ^ 2 * 4 ^ t *
      ((((C + 3) * (C + 3 - 1) : ℕ) : ℝ) / (2 * ((k - 1 : ℕ) : ℝ))) ^ (C + 3) ≤ 1 / 8 ∧
  2 * (Nat.ceil ((241 / 100 : ℝ) * (((k * k ^ 2 : ℕ) : ℝ) * Real.logb 2 ((k - 1 : ℕ) : ℝ) +
        Real.logb 2 ((Nat.ceil ((k : ℝ) * Real.logb 2 ((k ^ 2 : ℕ) : ℝ)) + 2 : ℕ) : ℝ) + 1)) : ℝ) *
      ((s : ℝ) * ((Nat.factorial (C + 3) * (C + 3 - 1) ^ (C + 3) : ℕ) : ℝ) ^ 2 * 4 ^ t /
        ((k ^ 2 : ℕ) : ℝ) ^ (C + 3 + 1)) ≤ 1 ∧
  8 * ((k - 1 : ℕ) : ℝ) * Real.log (3 * (k : ℝ) * ((k - 1 : ℕ) : ℝ)) ≤ ((k ^ 2 : ℕ) : ℝ) ∧
  (Nat.ceil ((k : ℝ) * Real.logb 2 ((k ^ 2 : ℕ) : ℝ)) + 2) *
    Nat.ceil ((241 / 100 : ℝ) * (((k * k ^ 2 : ℕ) : ℝ) * Real.logb 2 ((k - 1 : ℕ) : ℝ) +
      Real.logb 2 ((Nat.ceil ((k : ℝ) * Real.logb 2 ((k ^ 2 : ℕ) : ℝ)) + 2 : ℕ) : ℝ) + 1)) *
    ((C + 3).choose 2 * (r * (Nat.factorial (C + 3) * (C + 3 - 1) ^ (C + 3)) * 2 ^ t * (t + 1)) ^ Δ) ≤
    k ^ ((C + 3) * Δ + 7) := by
  intro C Δ
  let M := Nat.factorial (C + 3) * (C + 3 - 1) ^ (C + 3)
  let B := (C + 3) ^ 2
  refine ⟨131072 + (C + 4) + 2 * M + (C + 3).choose 2 + 8 * M ^ 2 * B ^ (C + 3), ?_⟩
  intro k t r s hk _ hp hs hr
  have hk2 : 2 ≤ k := by omega
  have hM : 2 * M ≤ k := by omega
  have hB : 1 ≤ B := by dsimp [B]; nlinarith
  have ht : 2 ^ t ≤ k := by
    calc
      _ ≤ 8 * B * 2 ^ t := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ _ := hp
  obtain ⟨hT, ha, hlog⟩ := PEqualNP.Outside.L_clb_714.A713.logs k (by omega)
  obtain ⟨h₁, h₂⟩ := PEqualNP.Outside.L_clb_714.A713.fractionBounds C k t s M B hk2 rfl hp hs (by omega)
  exact ⟨by omega, by omega, h₁, h₂,
    PEqualNP.Outside.L_clb_714.A713.sizeBound C k t s M hk2 hM ha hs ht, hlog,
    PEqualNP.Outside.L_clb_714.A713.countBound C Δ k t r M (by omega) ht hr (by omega) hT ha⟩

end PEqualNP.Outside.L_clb_714

theorem PEqualNP.Outside.L_clb_714 : ∀ C Δ : ℕ, ∃ k₀ : ℕ, ∀ (k t r d : ℕ) (D : PEqualNP.CircuitLowerBounds.Circuit)
  (v : Fin t → Fin r → (Fin d → ZMod 2)) (τ : Fin t → (Fin d → ZMod 2))
  (lab : Fin t → Fin r → ℕ) (pos : Fin t → ℕ) (level : Fin t → ℕ),
  k₀ ≤ k → 1 ≤ t → 8 * (C + 3) ^ 2 * 2 ^ t ≤ k →
  PEqualNP.MetaComplexity.Monotone2 D →
  (∀ i : Fin t, level i < Δ) →
  (∀ (i : Fin t) (j : Fin r), lab i j < pos i) →
  (∀ (i : Fin t) (j : Fin r) (i' : Fin t),
    lab i j = k * k ^ 2 * (k * k ^ 2 - 1) / 2 + (i' : ℕ) → level i' < level i) →
  (∀ i : Fin t, ∀ G ∈ D.gates.take (pos i - (k * k ^ 2 * (k * k ^ 2 - 1) / 2 + t)), ∀ i' : Fin t,
    k * k ^ 2 * (k * k ^ 2 - 1) / 2 + (i' : ℕ) ∈ G.inputs → level i' < level i) →
  (∀ (P : Fin k → Fin (k ^ 2)) (x : Fin (k * k ^ 2 * (k * k ^ 2 - 1) / 2) → Bool) (b : Fin t → Bool),
    (∀ e : Fin (k * k ^ 2 * (k * k ^ 2 - 1) / 2), x e = decide (∃ u₁ u₂ : Fin (k * k ^ 2),
      (u₁ : ℕ) < (u₂ : ℕ) ∧ (u₂ : ℕ) * ((u₂ : ℕ) - 1) / 2 + (u₁ : ℕ) = (e : ℕ) ∧
      u₁ ∈ Finset.univ.image (fun i : Fin k => finProdFinEquiv (i, P i)) ∧
      u₂ ∈ Finset.univ.image (fun i : Fin k => finProdFinEquiv (i, P i)))) →
    (∀ i : Fin t, b i = true ↔ τ i ∈ Submodule.span (ZMod 2) (Set.image (v i)
      {j : Fin r | (D.wires (List.ofFn x ++ List.ofFn b)).getD (lab i j) false = true})) →
    D.eval (List.ofFn x ++ List.ofFn b) = true) →
  (∀ (χ : Fin (k * k ^ 2) → Fin (k - 1)) (x : Fin (k * k ^ 2 * (k * k ^ 2 - 1) / 2) → Bool) (b : Fin t → Bool),
    (∀ e : Fin (k * k ^ 2 * (k * k ^ 2 - 1) / 2), x e = decide (∃ u₁ u₂ : Fin (k * k ^ 2),
      (u₁ : ℕ) < (u₂ : ℕ) ∧ (u₂ : ℕ) * ((u₂ : ℕ) - 1) / 2 + (u₁ : ℕ) = (e : ℕ) ∧ χ u₁ ≠ χ u₂)) →
    (∀ i : Fin t, b i = true ↔ τ i ∈ Submodule.span (ZMod 2) (Set.image (v i)
      {j : Fin r | (D.wires (List.ofFn x ++ List.ofFn b)).getD (lab i j) false = true})) →
    D.eval (List.ofFn x ++ List.ofFn b) = false) →
  k ^ C < D.size ∨ k ^ C < r := by
  intro C Δ
  obtain ⟨k0, h664⟩ := PEqualNP.Outside.L_clb_714.main664 ((C + 3) * Δ + 7)
  obtain ⟨k1, h713⟩ := PEqualNP.Outside.L_clb_714.main713 C Δ
  refine ⟨max k0 k1, ?_⟩
  intro k t r d D v τ lab pos level hk ht h8 hmono hlev hlab h3 h4 hacc hrej
  by_contra hcon
  have hs : D.size ≤ k ^ C := by
    by_contra h
    exact hcon (Or.inl (lt_of_not_ge h))
  have hr : r ≤ k ^ C := by
    by_contra h
    exact hcon (Or.inr (lt_of_not_ge h))
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ :=
    h713 k t r D.size (le_trans (le_max_right k0 k1) hk) ht h8 hs hr
  have hfin := h664 k (k ^ 2) (C + 3) (C + 3) t r d Δ D v τ lab pos level
    (le_trans (le_max_left k0 k1) hk) a1 a2 a1 ht hmono hlev hlab h3 h4 hacc hrej a3 a4 a5 a6
  exact absurd a7 (not_le.mpr hfin)
