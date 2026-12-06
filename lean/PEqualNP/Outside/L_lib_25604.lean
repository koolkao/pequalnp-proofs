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

namespace PEqualNP.Outside.L_lib_25604

private abbrev Tests (V C : Type) := Finset (Finset V × (V → C))
private abbrev Graph (V : Type) := Finset (Finset V × Finset V)

private def good {V C : Type} [DecidableEq V] [DecidableEq C]
    (p : Finset V × Finset V) (E : Finset V) (c : V → C) : Prop :=
  ∃ x y : C, x ≠ y ∧ x ∉ (p.1 \ E).image c ∧ y ∉ (p.2 \ E).image c

private noncomputable def prof {V C : Type} [Fintype V] [Fintype C] [DecidableEq V]
    [DecidableEq C] (s : Nat) (G : Graph V) : Tests V C := by
  classical
  exact Finset.univ.filter fun t => t.1.card ≤ s ∧ ∀ p ∈ G, good p t.1 t.2

private def isSplit {V : Type} (d : Nat) (G : Graph V) : Prop :=
  ∃ side : Finset V, ∀ p ∈ G,
    p.1 ⊆ side ∧ Disjoint p.2 side ∧ p.1.card = d ∧ p.2.card = d

private noncomputable def profiles (V C : Type) [Fintype V] [Fintype C]
    [DecidableEq V] [DecidableEq C] (s d : Nat) : Finset (Tests V C) := by
  classical
  exact (Finset.univ.filter (isSplit d)).image (prof s)

private abbrev D (F I : Type) := Sum F I
-- A key fixes all right slots and the left slots indexed by I.
private abbrev Key (F I N : Type) := (I → N) × (D F I → N)
private abbrev Addr (F I N : Type) := (Sum (D F I) (D F I)) × N

section
variable {F I N V C : Type} [Fintype F] [Fintype I] [Fintype N] [Fintype V] [Fintype C]
  [DecidableEq F] [DecidableEq I] [DecidableEq N] [DecidableEq V] [DecidableEq C]
variable (e : Addr F I N ↪ V) (b : Option (D F I) ≃ C)

private def edge (h : Key F I N) (w : F → N) : Finset V × Finset V :=
  (Finset.univ.image (fun j : D F I => e (.inl j, Sum.elim w h.1 j)),
   Finset.univ.image (fun j : D F I => e (.inr j, h.2 j)))

private noncomputable def graph (A : Key F I N → Finset (F → N)) : Graph V := by
  classical
  exact Finset.univ.biUnion fun h => (A h).image (edge e h)

omit [Fintype V] [DecidableEq N] in
private theorem split_graph (A : Key F I N → Finset (F → N)) :
    isSplit (Fintype.card (D F I)) (graph e A) := by
  classical
  refine ⟨Finset.univ.image (fun t : D F I × N => e (.inl t.1, t.2)), ?_⟩
  intro p hp
  obtain ⟨h, _, hw⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hw
  unfold edge
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_image.mpr ⟨(_, _), Finset.mem_univ _, rfl⟩
  · apply Finset.disjoint_left.mpr
    rintro _ hv hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hu
    cases e.injective ht
  · rw [Finset.card_image_of_injective]
    · exact Finset.card_univ
    · intro j l hj
      simpa using congrArg Prod.fst (e.injective hj)
  · rw [Finset.card_image_of_injective]
    · exact Finset.card_univ
    · intro j l hj
      simpa using congrArg Prod.fst (e.injective hj)

private def code (f₀ : F) (h : Key F I N) (g : F → N → F) : Addr F I N → Option (D F I)
  | (.inl (.inl f), v) => some (.inl (g f v))
  | (.inl (.inr i), v) => if v = h.1 i then some (.inr i) else some (.inl f₀)
  | (.inr j, v) => if v = h.2 j then some j else none

private noncomputable def paint (f₀ : F) (h : Key F I N) (g : F → N → F) : V → C :=
  Function.extend e (fun t => b (code f₀ h g t)) (fun _ => b none)

private def erase (f₀ : F) (t : Finset N) : Finset V :=
  t.image (fun v => e (.inl (.inl f₀), v))

omit [Fintype C] in
private theorem palette {J : Type} [Fintype J] [DecidableEq J] (c : Option J ≃ C)
    (X Y : Finset C) (hx : c none ∉ X) (hy : Y.card ≤ Fintype.card J) :
    (¬ ∃ x y, x ≠ y ∧ x ∉ X ∧ y ∉ Y) ↔
      (∀ j, c (some j) ∈ X) ∧ (∀ j, c (some j) ∈ Y) := by
  classical
  let S := Finset.univ.image (fun j : J => c (some j))
  have cardS : S.card = Fintype.card J := by
    exact (Finset.card_image_of_injective _ (fun _ _ he => Option.some.inj (c.injective he))).trans Finset.card_univ
  constructor
  · intro H
    have hy' (j : J) : c (some j) ∈ Y := by
      by_contra hj
      exact H ⟨_, _, by simp, hx, hj⟩
    have he : S = Y := Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.mpr fun j _ => hy' j) (cardS ▸ hy)
    have hn : c none ∉ Y := by rw [← he]; simp [S]
    refine ⟨fun j => ?_, hy'⟩
    by_contra hj
    exact H ⟨_, _, by simp, hj, hn⟩
  · rintro ⟨hX, hY⟩ ⟨x, y, ne, h1, h2⟩
    obtain ⟨i, rfl⟩ := c.surjective x
    obtain ⟨j, rfl⟩ := c.surjective y
    cases i <;> cases j <;> first | exact ne rfl | exact h1 (hX _) | exact h2 (hY _)

omit [Fintype N] [Fintype V] [Fintype C] in
private theorem memL (f₀ : F) (t : Finset N) (h l : Key F I N) (g : F → N → F)
    (w : F → N) (z : Option (D F I)) :
    b z ∈ ((edge e l w).1 \ erase e f₀ t).image (paint e b f₀ h g) ↔
    ∃ j : D F I, (j ≠ .inl f₀ ∨ Sum.elim w l.1 j ∉ t) ∧
      code f₀ h g (.inl j, Sum.elim w l.1 j) = z := by
  classical
  simp only [edge, erase, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨⟨j, rfl⟩, hn⟩, hc⟩
    refine ⟨j, ?_, ?_⟩
    · by_cases hj : j = .inl f₀
      · exact Or.inr fun hv => hn ⟨_, hv, by rw [hj]⟩
      · exact Or.inl hj
    · simpa [paint, e.injective.extend_apply] using hc
  · rintro ⟨j, hj, hc⟩
    refine ⟨_, ⟨⟨j, rfl⟩, ?_⟩, ?_⟩
    · rintro ⟨v, hv, he⟩
      have he' := e.injective he
      simp only [Prod.mk.injEq, Sum.inl.injEq] at he'
      exact hj.elim (fun h' => h' he'.1.symm) (fun h' => h' (he'.2 ▸ hv))
    · simp [paint, e.injective.extend_apply, hc]

omit [Fintype N] [Fintype V] [Fintype C] [DecidableEq F] [DecidableEq I] in
private theorem memR (f₀ : F) (t : Finset N) (h l : Key F I N) (g : F → N → F)
    (w : F → N) (j : D F I) :
    b (some j) ∈ ((edge e l w).2 \ erase e f₀ t).image (paint e b f₀ h g) ↔ l.2 j = h.2 j := by
  classical
  simp only [edge, erase, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨⟨i, rfl⟩, _⟩, hc⟩
    simp only [paint, e.injective.extend_apply, Equiv.apply_eq_iff_eq, code] at hc
    split at hc
    · cases hc
      assumption
    · contradiction
  · intro hj
    refine ⟨_, ⟨⟨j, rfl⟩, ?_⟩, ?_⟩
    · rintro ⟨_, _, he⟩
      cases e.injective he
    · simp [paint, e.injective.extend_apply, code, hj]

omit [Fintype N] [Fintype V] [Fintype C] in
private theorem detects (f₀ : F) (t : Finset N) (h l : Key F I N) (g : F → N → F)
    (w : F → N) :
    ¬ good (edge e l w) (erase e f₀ t) (paint e b f₀ h g) ↔
      l = h ∧ ∀ f, ∃ i, (i ≠ f₀ ∨ w i ∉ t) ∧ g i (w i) = f := by
  classical
  unfold good
  rw [palette b]
  · simp only [memL, memR]
    constructor
    · rintro ⟨hL, hR⟩
      have hl (i : I) : l.1 i = h.1 i := by
        obtain ⟨j, _, hj⟩ := hL (.inr i)
        cases j with
        | inl j => simp [code] at hj
        | inr j =>
          change (if l.1 j = h.1 j then some (.inr j : D F I) else some (.inl f₀)) = some (.inr i) at hj
          by_cases hEq : l.1 j = h.1 j
          · simp only [hEq, ite_true, Option.some.injEq, Sum.inr.injEq] at hj
            cases hj
            exact hEq
          · simp [hEq] at hj
      have heq : l = h := Prod.ext (funext hl) (funext hR)
      subst l
      refine ⟨rfl, fun f => ?_⟩
      obtain ⟨j, hs, hj⟩ := hL (.inl f)
      cases j with
      | inl j => exact ⟨j, by simpa using hs, by simpa [code] using hj⟩
      | inr j => simp [code] at hj
    · rintro ⟨rfl, hg⟩
      refine ⟨?_, fun _ => rfl⟩
      rintro (f | i)
      · obtain ⟨j, ht, hg⟩ := hg f
        exact ⟨.inl j, by simpa using ht, by simp [code, hg]⟩
      · exact ⟨.inr i, by simp, by simp [code]⟩
  · rw [memL]
    rintro ⟨j, _, hj⟩
    cases j with
    | inl _ => contradiction
    | inr j => by_cases hEq : l.1 j = h.1 j <;> simp [hEq, code] at hj
  · exact (Finset.card_image_le.trans (Finset.card_le_card Finset.sdiff_subset)).trans
      (Finset.card_image_le.trans Finset.card_univ.le)

private theorem test_graph (A : Key F I N → Finset (F → N))
    (f₀ : F) (t : Finset N) (h : Key F I N) (g : F → N → F) {s : Nat} (ht : t.card ≤ s) :
    (erase e f₀ t, paint e b f₀ h g) ∈ prof s (graph e A) ↔
      ¬ ∃ w ∈ A h, ∀ f, ∃ i, (i ≠ f₀ ∨ w i ∉ t) ∧ g i (w i) = f := by
  classical
  have hsize : (erase e f₀ t).card ≤ s := Finset.card_image_le.trans ht
  simp only [prof, Finset.mem_filter, Finset.mem_univ, true_and, hsize, graph,
    Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro H ⟨w, hw, hh⟩
    exact ((detects e b f₀ t h h g w).mpr ⟨rfl, hh⟩)
      (H _ ⟨h, w, hw, rfl⟩)
  · rintro H _ ⟨l, w, hw, rfl⟩
    by_contra hn
    obtain ⟨rfl, hh⟩ := (detects e b f₀ t h l g w).mp hn
    exact H ⟨w, hw, hh⟩

omit [DecidableEq N] in
private theorem count_graphs {Z : Type} [Fintype Z]
    (A : Z → Key F I N → Finset (F → N)) (s : Nat)
    (hin : Function.Injective (fun z => prof (C := C) s (graph e (A z)))) :
    Fintype.card Z ≤ (profiles V C s (Fintype.card (D F I))).card := by
  classical
  rw [← Finset.card_univ]
  apply Finset.card_le_card_of_injOn _ _ hin.injOn
  intro z _
  exact Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, split_graph e (A z)⟩, rfl⟩

end

private theorem card_limited {N : Type} [Fintype N] (s : Nat) :
    Fintype.card {t : Finset N // t.card ≤ s} =
    ∑ j ∈ Finset.range (min s (Fintype.card N) + 1), (Fintype.card N).choose j := by
  classical
  rw [Fintype.card_subtype]
  let slots := Finset.range (min s (Fintype.card N) + 1)
  have hfilter : (Finset.univ.filter (fun t : Finset N => t.card ≤ s)) =
      slots.biUnion (fun j => (Finset.univ : Finset N).powersetCard j) := by
    ext t
    simp only [slots, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · intro ht
      exact ⟨t.card, by have := t.card_le_univ; omega, rfl⟩
    · rintro ⟨_, hj, rfl⟩
      omega
  rw [hfilter, Finset.card_biUnion]
  · simp [slots]
  · intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro t hi hj
    exact hij ((Finset.mem_powersetCard.mp hi).2.symm.trans (Finset.mem_powersetCard.mp hj).2)

section
variable {I N V C : Type} [Fintype I] [Fintype N] [Fintype V] [Fintype C]
  [DecidableEq I] [DecidableEq N] [DecidableEq V] [DecidableEq C]

-- One free left slot stores a subset. Erasing that subset tests inclusion.
private theorem limited_bound (e : Addr Unit I N ↪ V) (b : Option (D Unit I) ≃ C) (s : Nat) :
    (∑ j ∈ Finset.range (min s (Fintype.card N) + 1), (Fintype.card N).choose j) ^
      Fintype.card (Key Unit I N) ≤ (profiles V C s (Fintype.card (D Unit I))).card := by
  classical
  let Z := Key Unit I N → {t : Finset N // t.card ≤ s}
  let A (z : Z) (h : Key Unit I N) := (z h).1.image (fun v (_ : Unit) => v)
  have ht (z : Z) (h : Key Unit I N) (t : Finset N) (hs : t.card ≤ s) :
      (erase e () t, paint e b () h (fun _ _ => ())) ∈ prof s (graph e (A z)) ↔ (z h).1 ⊆ t := by
    rw [test_graph _ _ _ _ _ _ _ hs]
    simp [A, Finset.subset_iff]
  rw [← card_limited (N := N), ← Fintype.card_fun]
  apply count_graphs e A s
  intro z u he
  dsimp only at he
  funext h
  apply Subtype.ext
  apply Finset.Subset.antisymm
  · apply (ht z h _ (u h).2).mp
    rw [he]
    exact (ht u h _ (u h).2).mpr (Finset.Subset.refl _)
  · apply (ht u h _ (z h).2).mp
    rw [← he]
    exact (ht z h _ (z h).2).mpr (Finset.Subset.refl _)

-- Two free left slots store a permutation. A two-colour test reads its value at x.
private theorem matching_bound (e : Addr Bool I N ↪ V) (b : Option (D Bool I) ≃ C) (s : Nat) :
    (Fintype.card N).factorial ^ Fintype.card (Key Bool I N) ≤
      (profiles V C s (Fintype.card (D Bool I))).card := by
  classical
  let Z := Key Bool I N → Equiv.Perm N
  let A (z : Z) (h : Key Bool I N) := Finset.univ.image fun v : N =>
    fun f : Bool => if f then z h v else v
  let g (x y : N) (f : Bool) (v : N) := decide (v = if f then y else x)
  have ht (z : Z) (h : Key Bool I N) (x y : N) :
      (erase e false ∅, paint e b false h (g x y)) ∈ prof s (graph e (A z)) ↔ z h x = y := by
    rw [test_graph _ _ _ _ _ _ _ (by simp)]
    constructor
    · intro H
      by_contra hn
      apply H
      refine ⟨_, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩, ?_⟩
      intro f
      cases f
      · exact ⟨true, by simp, by simp [g, hn]⟩
      · exact ⟨false, by simp, by simp [g]⟩
    · rintro he ⟨_, hw, hsur⟩
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hw
      by_cases hv : v = x
      · obtain ⟨i, _, hi⟩ := hsur false
        cases i <;> simp [g, hv, he] at hi
      · obtain ⟨i, _, hi⟩ := hsur true
        have hn : z h v ≠ y := fun hh => hv ((z h).injective (hh.trans he.symm))
        cases i <;> simp [g, hv, hn] at hi
  rw [← Fintype.card_perm (α := N), ← Fintype.card_fun]
  apply count_graphs e A s
  intro z u he
  dsimp only at he
  funext h
  apply Equiv.ext
  intro x
  apply (ht z h x (u h x)).mp
  rw [he]
  exact (ht u h x (u h x)).mpr rfl

end
private theorem lower (k q s : Nat) (hq : 3 ≤ q) :
    let a := 2*q-2
    let n := k/a
    max (n.factorial ^ (n^(a-2)))
      ((∑ j ∈ Finset.range (min s n + 1), n.choose j) ^ (n^(a-1))) ≤
      (profiles (Fin k) (Fin q) s (q-1)).card := by
  classical
  let a := 2*q-2
  let n := k/a
  change max _ _ ≤ _
  apply max_le
  · let I := Fin (q-3)
    have hd : Fintype.card (D Bool I) = q - 1 := by simp [D, I]; omega
    have ha : Fintype.card (Addr Bool I (Fin n)) ≤ Fintype.card (Fin k) := by
      simp only [Addr, Fintype.card_prod, Fintype.card_sum, hd, Fintype.card_fin]
      have he : q - 1 + (q - 1) = a := by dsimp [a]; omega
      rw [he, Nat.mul_comm]
      exact Nat.div_mul_le_self _ _
    let e := Classical.choice (Function.Embedding.nonempty_of_card_le ha)
    let b := Fintype.equivFinOfCardEq (α := Option (D Bool I)) (n := q) (by simp [hd]; omega)
    have hb := matching_bound e b s
    rw [hd] at hb
    have hh : Fintype.card (Key Bool I (Fin n)) = n ^ (a-2) := by
      simp only [Key, Fintype.card_prod, Fintype.card_fun, hd, Fintype.card_fin, I, ← pow_add]
      congr 1
      dsimp [a]
      omega
    simpa only [hh, Fintype.card_fin] using hb
  · let I := Fin (q-2)
    have hd : Fintype.card (D Unit I) = q - 1 := by simp [D, I]; omega
    have ha : Fintype.card (Addr Unit I (Fin n)) ≤ Fintype.card (Fin k) := by
      simp only [Addr, Fintype.card_prod, Fintype.card_sum, hd, Fintype.card_fin]
      have he : q - 1 + (q - 1) = a := by dsimp [a]; omega
      rw [he, Nat.mul_comm]
      exact Nat.div_mul_le_self _ _
    let e := Classical.choice (Function.Embedding.nonempty_of_card_le ha)
    let b := Fintype.equivFinOfCardEq (α := Option (D Unit I)) (n := q) (by simp [hd]; omega)
    have hb := limited_bound e b s
    rw [hd] at hb
    have hh : Fintype.card (Key Unit I (Fin n)) = n ^ (a-1) := by
      simp only [Key, Fintype.card_prod, Fintype.card_fun, hd, Fintype.card_fin, I, ← pow_add]
      congr 1
      dsimp [a]
      omega
    simpa only [hh, Fintype.card_fin] using hb



-- Each Vandermonde determinant term omits the colour at the slot of exponent zero.
-- At that slot the erasure polynomial needs only its coefficients of degrees zero through s.
private abbrev Index (k m s : Nat) := Fin (m+1) × (Fin m → Fin k) × Fin (s+1)

private def features {k m : Nat} (s : Nat) (t : Fin (m+1) → Fin k) : Index k m s → ℚ :=
  fun u => if u.2.1 = fun i => t (u.1.succAbove i) then ((t u.1).val : ℚ) ^ u.2.2.val else 0

private noncomputable def weight {k : Nat} (E : Finset (Fin k)) : Polynomial ℚ :=
  ∏ v ∈ E, (Polynomial.X - Polynomial.C (v.val : ℚ))

private theorem weight_nonzero {k : Nat} (E : Finset (Fin k)) (v : Fin k) :
    (weight E).eval (v.val : ℚ) ≠ 0 ↔ v ∉ E := by
  simp [weight, Polynomial.eval_prod, Finset.prod_ne_zero_iff, sub_ne_zero]
  constructor
  · intro h hv
    exact h v hv rfl
  · intro h i hi he
    exact h (Fin.ext he ▸ hi)

private noncomputable def functional {k m s : Nat} [Nonempty (Fin k)] (E : Finset (Fin k))
    (c : Fin (m+1) → Fin k → ℚ) : (Index k m s → ℚ) →ₗ[ℚ] ℚ := by
  classical
  let P := weight E
  exact ∑ σ : Equiv.Perm (Fin (m+1)), Equiv.Perm.sign σ •
    ∑ r : Fin m → Fin k, ∑ l : Fin (s+1),
      (P.coeff l * ∏ j : Fin m,
        let u := (σ 0).insertNth (α := fun _ => Fin k) (Classical.choice (inferInstance : Nonempty (Fin k))) r (σ j.succ)
        P.eval (u.val : ℚ) * c (σ j.succ) u ^ j.succ.val) •
        LinearMap.proj (R := ℚ) (φ := fun _ : Index k m s => ℚ) (σ 0, r, l)

private theorem func_eval {k m s : Nat} [Nonempty (Fin k)] (E : Finset (Fin k))
    (hE : E.card ≤ s) (c : Fin (m+1) → Fin k → ℚ) (t : Fin (m+1) → Fin k) :
    functional E c (features s t) =
      (∏ i, (weight E).eval ((t i).val : ℚ)) * (Matrix.vandermonde (fun i => c i (t i))).det := by
  classical
  let P := weight E
  have hdeg : P.natDegree < s+1 := by
    have hd := Polynomial.natDegree_prod_le E (fun v => Polynomial.X - Polynomial.C (v.val : ℚ))
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, nsmul_eq_mul, mul_one] at hd
    exact hd.trans_lt (Nat.lt_succ_of_le hE)
  rw [Matrix.det_apply, Finset.mul_sum]
  simp only [functional, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [Units.smul_def, LinearMap.smul_apply]
  rw [mul_smul_comm]
  congr 1
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul,
    features, mul_ite, mul_zero]
  rw [Finset.sum_eq_single (fun i => t ((σ 0).succAbove i))]
  · simp only [ite_true]
    have hchoose (j : Fin m) :
        (σ 0).insertNth (α := fun _ => Fin k) (Classical.choice (inferInstance : Nonempty (Fin k)))
            (fun i => t ((σ 0).succAbove i)) (σ j.succ) = t (σ j.succ) := by
      obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq (show σ j.succ ≠ σ 0 by simp)
      rw [← hi, Fin.insertNth_apply_succAbove]
    simp only [hchoose, Matrix.vandermonde_apply]
    have hpol := Polynomial.eval_eq_sum_range' (p := P) hdeg ((t (σ 0)).val : ℚ)
    rw [← Fin.sum_univ_eq_sum_range] at hpol
    have hprod : (∏ i, P.eval ((t i).val : ℚ)) =
        P.eval ((t (σ 0)).val : ℚ) * ∏ j : Fin m, P.eval ((t (σ j.succ)).val : ℚ) := by
      rw [← Equiv.prod_comp σ (fun i => P.eval ((t i).val : ℚ)), Fin.prod_univ_succ]
    change _ = (∏ i, P.eval ((t i).val : ℚ)) * _
    rw [hprod, Fin.prod_univ_succ (fun i : Fin (m+1) => c (σ i) (t (σ i)) ^ i.val)]
    simp only [Fin.val_zero, pow_zero, one_mul, Finset.prod_mul_distrib]
    rw [hpol, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l _
    ring
  · intro r _ hr
    simp [hr]
  · simp


private theorem reduce_rows {W J : Type} [Fintype J] (A : Finset W) (v : W → J → ℚ) :
    ∃ B ⊆ A, B.card ≤ Fintype.card J ∧ ∀ L : (J → ℚ) →ₗ[ℚ] ℚ,
      (∃ t ∈ A, L (v t) ≠ 0) ↔ ∃ t ∈ B, L (v t) ≠ 0 := by
  classical
  let S := A.image v
  obtain ⟨b, hb, hc, hspan, _⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℚ (S : Set (J → ℚ))
  have hex (u : ↥b) : ∃ w ∈ A, v w = u.val := Finset.mem_image.mp (hb u.2)
  choose g hg hvg using hex
  let B := Finset.univ.image g
  have hBA : B ⊆ A := Finset.image_subset_iff.mpr fun u _ => hg u
  refine ⟨B, hBA, ?_, fun L => ⟨?_, ?_⟩⟩
  · calc
      B.card ≤ Fintype.card ↥b := Finset.card_image_le.trans Finset.card_univ.le
      _ = Module.finrank ℚ ↥(Submodule.span ℚ (↑S : Set (J → ℚ))) := by simpa using hc
      _ ≤ _ := (Submodule.finrank_le _).trans (Module.finrank_pi ℚ).le
  · rintro ⟨w, hw, hn⟩
    by_contra! hall
    have hker : Submodule.span ℚ (↑b : Set (J → ℚ)) ≤ LinearMap.ker L := by
      apply Submodule.span_le.mpr
      intro u hu
      let i : ↥b := ⟨u, hu⟩
      change L i.val = 0
      rw [← hvg i]
      exact hall (g i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    rw [hspan] at hker
    exact hn (hker (Submodule.subset_span (Finset.mem_image.mpr ⟨w, hw, rfl⟩ : v w ∈ S)))
  · rintro ⟨w, hw, hn⟩
    exact ⟨w, hBA hw, hn⟩

private def hits {k m : Nat} (E : Finset (Fin k)) (c : Fin m → Fin k → ℚ)
    (t : Fin m → Fin k) := (∀ i, t i ∉ E) ∧ Function.Injective (fun i => c i (t i))

private theorem compress {W : Type} {k m : Nat} (s : Nat) (A : Finset W) (t : W → Fin (m+1) → Fin k) :
    ∃ B ⊆ A, B.card ≤ (s+1) * ((m+1) * k^m) ∧
      ∀ E : Finset (Fin k), E.card ≤ s → ∀ c : Fin (m+1) → Fin k → ℚ,
        (∃ w ∈ A, hits E c (t w)) ↔ ∃ w ∈ B, hits E c (t w) := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | ⟨w, _⟩
  · exact ⟨∅, by simp, by simp, by simp⟩
  have : Nonempty (Fin k) := ⟨t w 0⟩
  obtain ⟨B, hb, hc, h⟩ := reduce_rows A (fun w => features s (t w))
  refine ⟨B, hb, ?_, ?_⟩
  · simpa [Index, Fintype.card_fun, Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using hc
  · intro E hE c
    have he (w : W) : functional E c (features s (t w)) ≠ 0 ↔ hits E c (t w) := by
      rw [func_eval E hE, mul_ne_zero_iff, Matrix.det_vandermonde_ne_zero_iff]
      simp [hits, Finset.prod_ne_zero_iff, weight_nonzero]
    simpa only [he] using h (functional E c)



private abbrev Piece (k r : Nat) := {t : Finset (Fin k) // t.card = r}

private noncomputable def enumP {k r : Nat} (p : Piece k r) : Fin r → Fin k :=
  fun i => ((Finset.equivFinOfCardEq p.2).symm i).val

private theorem enum_inj {k r : Nat} (p : Piece k r) : Function.Injective (enumP p) :=
  Subtype.val_injective.comp (Finset.equivFinOfCardEq p.2).symm.injective

private theorem enum_mem {k r : Nat} (p : Piece k r) (v : Fin k) :
    v ∈ p.val ↔ ∃ i, enumP p i = v := by
  constructor
  · intro h
    exact ⟨Finset.equivFinOfCardEq p.2 ⟨v,h⟩, by simp [enumP]⟩
  · rintro ⟨i,rfl⟩
    exact ((Finset.equivFinOfCardEq p.2).symm i).property

private def colors {k q : Nat} (t E : Finset (Fin k)) (c : Fin k → Fin q) :=
  (t \ E).image c

private theorem extract_piece {k q : Nat} (t E : Finset (Fin k)) (c : Fin k → Fin q)
    (Y : Finset (Fin q)) (h : Y ⊆ colors t E c) :
    ∃ u : Piece k Y.card, u.val ⊆ t ∧ colors u.val E c = Y := by
  classical
  have hex (y : ↥Y) : ∃ v ∈ t \ E, c v = y.val := Finset.mem_image.mp (h y.2)
  choose g hg hc using hex
  let u := Finset.univ.image g
  have hu : u.card = Y.card := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro x y he
      exact Subtype.ext ((hc x).symm.trans ((congrArg c he).trans (hc y)))
  refine ⟨⟨u,hu⟩, Finset.image_subset_iff.mpr (fun i _ => (Finset.mem_sdiff.mp (hg i)).1), ?_⟩
  apply Finset.Subset.antisymm
  · intro y hy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hv).1
    exact hc i ▸ i.property
  · intro y hy
    let i : ↥Y := ⟨y,hy⟩
    exact Finset.mem_image.mpr ⟨g i, Finset.mem_sdiff.mpr
      ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, (Finset.mem_sdiff.mp (hg i)).2⟩, hc i⟩

private theorem regular {k q r : Nat} (p : Piece k r) (E : Finset (Fin k)) (c : Fin k → Fin q) :
    (colors p.val E c).card = r ↔
    (∀ i, enumP p i ∉ E) ∧ Function.Injective (fun i => c (enumP p i)) := by
  classical
  have hsub : p.val \ E ⊆ p.val := Finset.sdiff_subset
  constructor
  · intro H
    have h1 : p.val \ E = p.val := Finset.eq_of_subset_of_card_le hsub
      (p.2.le.trans (H.ge.trans Finset.card_image_le))
    have hi : Set.InjOn c (↑p.val : Set (Fin k)) := by
      apply Finset.card_image_iff.mp
      simpa [colors, h1, p.2] using H
    have hm i : enumP p i ∈ p.val := (enum_mem p _).mpr ⟨i,rfl⟩
    exact ⟨fun i => (Finset.mem_sdiff.mp ((by rw [h1]; exact hm i) : enumP p i ∈ p.val \ E)).2,
      fun i j h => enum_inj p (hi (hm i) (hm j) h)⟩
  · rintro ⟨hn, hi⟩
    have h1 : p.val \ E = p.val := Finset.Subset.antisymm hsub (by
      intro v hv
      obtain ⟨i, rfl⟩ := (enum_mem p _).mp hv
      exact Finset.mem_sdiff.mpr ⟨hv,hn i⟩)
    rw [colors, h1]
    apply Eq.trans _ p.2
    apply Finset.card_image_iff.mpr
    rintro x hx y hy he
    obtain ⟨i,rfl⟩ := (enum_mem p _).mp hx
    obtain ⟨j,rfl⟩ := (enum_mem p _).mp hy
    exact congrArg _ (hi he)

private theorem present {k q r : Nat} (p : Piece k r) (E : Finset (Fin k)) (c : Fin k → Fin q)
    (hn : ∀ i, enumP p i ∉ E) (z : Fin q) :
    z ∈ colors p.val E c ↔ ∃ i, c (enumP p i) = z := by
  constructor
  · rintro hz
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨i,rfl⟩ := (enum_mem p _).mp (Finset.mem_sdiff.mp hv).1
    exact ⟨i,rfl⟩
  · rintro ⟨i,rfl⟩
    exact Finset.mem_image.mpr ⟨_, Finset.mem_sdiff.mpr
      ⟨(enum_mem p _).mpr ⟨i,rfl⟩, hn i⟩,rfl⟩


private def alive {J O : Type} {k : Nat} (E : Finset (Fin k)) (c : J → Fin k → O)
    (t : J → Fin k) := (∀ i, t i ∉ E) ∧ Function.Injective (fun i => c i (t i))

private theorem compressJ {J W O : Type} [Fintype J] [Fintype O] {k : Nat} (s : Nat)
    (A : Finset W) (t : W → J → Fin k) (hj : 0 < Fintype.card J) :
    ∃ B ⊆ A, B.card ≤ (s+1) * (Fintype.card J * k^(Fintype.card J-1)) ∧
      ∀ E : Finset (Fin k), E.card ≤ s → ∀ c : J → Fin k → O,
        (∃ w ∈ A, alive E c (t w)) ↔ ∃ w ∈ B, alive E c (t w) := by
  classical
  let m := Fintype.card J - 1
  have hm : Fintype.card J = m+1 := by dsimp [m]; omega
  let u := (Fintype.equivFinOfCardEq hm).symm
  let f (x : O) : ℚ := ((Fintype.equivFin O x).val : ℚ)
  have hf : Function.Injective f := by
    intro i j he
    apply (Fintype.equivFin O).injective
    apply Fin.ext
    dsimp [f] at he
    exact_mod_cast he
  obtain ⟨B,hb,hc,H⟩ := compress s A (fun w i => t w (u i))
  refine ⟨B,hb,?_,?_⟩
  · rwa [← hm] at hc
  · intro E hE c
    have he (w : W) : hits E (fun i v => f (c (u i) v)) (fun i => t w (u i)) ↔ alive E c (t w) := by
      change ((∀ i, _) ∧ Function.Injective ((f ∘ (fun i => c i (t w i))) ∘ u)) ↔ _
      rw [Equiv.injective_comp]
      constructor
      · rintro ⟨hn,hi⟩
        exact ⟨fun i => (u.apply_symm_apply i) ▸ hn (u.symm i), fun _ _ eq => hi (congrArg f eq)⟩
      · rintro ⟨hn,hi⟩
        exact ⟨fun i => hn (u i), hf.comp hi⟩
    simpa only [he] using H E hE (fun i v => f (c (u i) v))

private abbrev Duo (k q : Nat) := Piece k (q-1) × Piece k (q-1)
private abbrev Positions (q : Nat) := Fin (q-1) ⊕ Fin (q-1)
private noncomputable def pairWord {k q : Nat} (p : Duo k q) : Positions q → Fin k :=
  Sum.elim (enumP p.1) (enumP p.2)

-- Swapping two distinguished colours across the halves turns a common missing colour
-- into a rainbow test on the combined tuple.
private def rightTag {q : Nat} (x y v : Fin q) : Fin q ⊕ Fin q :=
  if v = x then .inl y else if v = y then .inl x else .inr v

private def tag {k q : Nat} (x y : Fin q) (c : Fin k → Fin q) :
    Positions q → Fin k → (Fin q ⊕ Fin q)
  | .inl _, v => .inl (c v)
  | .inr _, v => rightTag x y (c v)

private def both {q : Nat} (X Y : Finset (Fin q)) :=
  ∃ m, ∀ z, z ≠ m → z ∈ X ∧ z ∈ Y

private theorem pair_blocks {k q : Nat} (hq : 3 ≤ q) (p : Duo k q)
    (E : Finset (Fin k)) (c : Fin k → Fin q) :
    both (colors p.1.val E c) (colors p.2.val E c) ↔
    ∃ x y, x ≠ y ∧ alive E (tag x y c) (pairWord p) := by
  classical
  let X := colors p.1.val E c
  let Y := colors p.2.val E c
  have bounds (u : Piece k (q-1)) : (colors u.val E c).card ≤ q-1 :=
    Finset.card_image_le.trans ((Finset.card_le_card Finset.sdiff_subset).trans u.2.le)
  have size (m : Fin q) : (Finset.univ.erase m).card = q-1 := by simp
  have fill (m : Fin q) (Z : Finset (Fin q)) (hz : Z.card = q-1) (hm : m ∉ Z) :
      ∀ z, z ≠ m → z ∈ Z := by
    have he : Z = Finset.univ.erase m := Finset.eq_of_subset_of_card_le
      (fun v hv => Finset.mem_erase.mpr ⟨fun h => hm (h ▸ hv), Finset.mem_univ _⟩)
      (by rw [size, hz])
    simp [he]
  constructor
  · rintro ⟨x,h⟩
    have he (u : Piece k (q-1)) (hu : ∀ z, z ≠ x → z ∈ colors u.val E c) :
        Finset.univ.erase x = colors u.val E c := Finset.eq_of_subset_of_card_le
      (fun z hz => hu z (Finset.mem_erase.mp hz).1) ((size x).symm ▸ bounds u)
    have hX := he p.1 (fun z hz => (h z hz).1)
    have hY := he p.2 (fun z hz => (h z hz).2)
    obtain ⟨hL,hi⟩ := (regular p.1 E c).mp (hX ▸ size x)
    obtain ⟨hR,hj⟩ := (regular p.2 E c).mp (hY ▸ size x)
    have hnx (i) : c (enumP p.1 i) ≠ x := by
      intro hh
      have hh' := (present p.1 E c hL x).mpr ⟨i,hh⟩
      simp [← hX] at hh'
    have hny (i) : c (enumP p.2 i) ≠ x := by
      intro hh
      have hh' := (present p.2 E c hR x).mpr ⟨i,hh⟩
      simp [← hY] at hh'
    have : Nontrivial (Fin q) := Fin.nontrivial_iff_two_le.mpr (by omega)
    obtain ⟨y,hy⟩ := exists_ne x
    refine ⟨x,y,hy.symm,?_,?_⟩
    · exact fun i => Sum.rec hL hR i
    · rintro (i|i) (j|j) hh <;> simp only [pairWord, Sum.elim_inl, Sum.elim_inr, tag] at hh
      · exact congrArg Sum.inl (hi (Sum.inl.inj hh))
      · by_cases he : c (enumP p.2 j) = y <;> simp [rightTag, hny, he, hy, hnx] at hh
      · by_cases he : c (enumP p.2 i) = y <;> simp [rightTag, hny, he, hy, Ne.symm (hnx j)] at hh
      · apply congrArg Sum.inr
        apply hj
        by_cases he : c (enumP p.2 i) = y <;> by_cases he' : c (enumP p.2 j) = y <;>
          simp_all [rightTag]
  · rintro ⟨x,y,hxy,hn,hin⟩
    have hL (i) := hn (Sum.inl i)
    have hR (i) := hn (Sum.inr i)
    have hi : Function.Injective (fun i => c (enumP p.1 i)) := by
      intro i j hh
      exact Sum.inl.inj (hin (a₁ := .inl i) (a₂ := .inl j) (by simp [tag,pairWord,hh]))
    have hj : Function.Injective (fun i => c (enumP p.2 i)) := by
      intro i j hh
      exact Sum.inr.inj (hin (a₁ := .inr i) (a₂ := .inr j) (by simp [tag,pairWord,hh]))
    have hxcard := (regular p.1 E c).mpr ⟨hL,hi⟩
    have hycard := (regular p.2 E c).mpr ⟨hR,hj⟩
    have cross {v w} (hv : v ∈ X) (hw : w ∈ Y) (he : (v = x ∧ w = y) ∨ (v = y ∧ w = x)) : False := by
      obtain ⟨i, hi'⟩ := (present p.1 E c hL v).mp hv
      obtain ⟨j, hj'⟩ := (present p.2 E c hR w).mp hw
      have hh : (Sum.inl i : Positions q) = .inr j := hin (by
        change Sum.inl (c (enumP p.1 i)) = rightTag x y (c (enumP p.2 j))
        rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [rightTag, hi',hj',hxy.symm])
      contradiction
    by_cases hxx : x ∈ X
    · have hyy : y ∉ Y := fun hy => cross hxx hy (Or.inl ⟨rfl,rfl⟩)
      have hyx := fill y Y hycard hyy
      have hxy' : y ∉ X := fun hy => cross hy (hyx x hxy) (Or.inr ⟨rfl,rfl⟩)
      exact ⟨y, fun z hz => ⟨fill y X hxcard hxy' z hz, hyx z hz⟩⟩
    · have hl := fill x X hxcard hxx
      have hr : x ∉ Y := fun hx => cross (hl y hxy.symm) hx (Or.inr ⟨rfl,rfl⟩)
      exact ⟨x,fun z hz => ⟨hl z hz,fill x Y hycard hr z hz⟩⟩

private theorem good_iff {k q : Nat} (p : Finset (Fin k) × Finset (Fin k))
    (E : Finset (Fin k)) (c : Fin k → Fin q) :
    ¬good p E c ↔ colors p.1 E c = Finset.univ ∨ colors p.2 E c = Finset.univ ∨
      both (colors p.1 E c) (colors p.2 E c) := by
  classical
  let X := colors p.1 E c
  let Y := colors p.2 E c
  change (¬ ∃ x y, x ≠ y ∧ x ∉ X ∧ y ∉ Y) ↔ X = _ ∨ Y = _ ∨ both X Y
  constructor
  · intro h
    by_cases hx : ∀ x, x ∈ X
    · exact Or.inl (Finset.eq_univ_iff_forall.mpr hx)
    by_cases hy : ∀ y, y ∈ Y
    · exact Or.inr (Or.inl (Finset.eq_univ_iff_forall.mpr hy))
    push Not at hx hy
    obtain ⟨x,hx⟩ := hx
    obtain ⟨y,hy⟩ := hy
    have he : x = y := by by_contra hn; exact h ⟨x,y,hn,hx,hy⟩
    subst y
    refine Or.inr (Or.inr ⟨x, fun z hz => ⟨?_,?_⟩⟩)
    · by_contra hh
      exact h ⟨z,x,hz,hh,hy⟩
    · by_contra hh
      exact h ⟨x,z,hz.symm,hx,hh⟩
  · rintro (h|h|⟨m,hm⟩) ⟨x,y,hn,hx,hy⟩
    · simp [h] at hx
    · simp [h] at hy
    · by_cases hh : x = m
      · exact hy (hm y (hh ▸ hn.symm)).2
      · exact hx (hm x hh).1

private theorem pull {k q r : Nat} (t E : Finset (Fin k)) (c : Fin k → Fin q)
    (Y : Finset (Fin q)) (hr : Y.card = r) (h : Y ⊆ colors t E c) :
    ∃ u : Piece k r, u.val ⊆ t ∧ colors u.val E c = Y := by
  obtain ⟨u,hs,hu⟩ := extract_piece t E c Y h
  exact ⟨⟨u.val, u.2.trans hr⟩,hs,hu⟩

private theorem colors_mono {k q : Nat} {t u : Finset (Fin k)} (h : t ⊆ u) (E : Finset (Fin k))
    (c : Fin k → Fin q) : colors t E c ⊆ colors u E c :=
  Finset.image_subset_image (Finset.sdiff_subset_sdiff_left E h)

private def single {k q : Nat} (G : Graph (Fin k)) (u : Piece k q) :=
  ∃ p ∈ G, u.val ⊆ p.1 ∨ u.val ⊆ p.2

private def paired {k q : Nat} (G : Graph (Fin k)) (u : Duo k q) :=
  ∃ p ∈ G, u.1.val ⊆ p.1 ∧ u.2.val ⊆ p.2

private theorem witnesses {k q : Nat} (G : Graph (Fin k)) (E : Finset (Fin k)) (c : Fin k → Fin q) :
    (∃ p ∈ G, ¬good p E c) ↔
    (∃ u : Piece k q, single G u ∧ colors u.val E c = Finset.univ) ∨
    ∃ u : Duo k q, paired G u ∧ both (colors u.1.val E c) (colors u.2.val E c) := by
  classical
  constructor
  · rintro ⟨p,hp,hg⟩
    rcases (good_iff p E c).mp hg with h | h | ⟨m,hm⟩
    · obtain ⟨u,hs,hu⟩ := pull p.1 E c Finset.univ (by simp : (Finset.univ : Finset (Fin q)).card = q) h.ge
      exact Or.inl ⟨u,⟨p,hp,Or.inl hs⟩,hu⟩
    · obtain ⟨u,hs,hu⟩ := pull p.2 E c Finset.univ (by simp : (Finset.univ : Finset (Fin q)).card = q) h.ge
      exact Or.inl ⟨u,⟨p,hp,Or.inr hs⟩,hu⟩
    · let Y := Finset.univ.erase m
      have hsize : Y.card = q-1 := by simp [Y]
      obtain ⟨l,hs,hl⟩ := pull p.1 E c Y hsize (fun z hz => (hm z (Finset.mem_erase.mp hz).1).1)
      obtain ⟨r,ht,hr⟩ := pull p.2 E c Y hsize (fun z hz => (hm z (Finset.mem_erase.mp hz).1).2)
      exact Or.inr ⟨(l,r),⟨p,hp,hs,ht⟩,m,fun z hz => by simp [hl,hr,Y,hz]⟩
  · rintro (⟨u,⟨p,hp,h⟩,hu⟩|⟨u,⟨p,hp,hl,hr⟩,m,hm⟩)
    · refine ⟨p,hp,(good_iff p E c).mpr ?_⟩
      rcases h with h|h
      · exact Or.inl (Finset.univ_subset_iff.mp (hu ▸ colors_mono h E c))
      · exact Or.inr (Or.inl (Finset.univ_subset_iff.mp (hu ▸ colors_mono h E c)))
    · exact ⟨p,hp,(good_iff p E c).mpr (Or.inr (Or.inr
        ⟨m,fun z hz => ⟨colors_mono hl E c (hm z hz).1,colors_mono hr E c (hm z hz).2⟩⟩))⟩

private theorem full_iff {k q : Nat} (u : Piece k q) (E : Finset (Fin k)) (c : Fin k → Fin q) :
    colors u.val E c = Finset.univ ↔ alive E (fun _ => c) (enumP u) := by
  rw [← Finset.card_eq_iff_eq_univ]
  simpa [alive] using regular u E c

private abbrev Atom (k q : Nat) := Piece k q ⊕ Duo k q

private noncomputable def decode {k q : Nat} (s : Nat) (S : Finset (Atom k q)) : Tests (Fin k) (Fin q) := by
  classical
  exact Finset.univ.filter fun t => t.1.card ≤ s ∧
    ¬((∃ u : Piece k q, Sum.inl u ∈ S ∧ colors u.val t.1 t.2 = Finset.univ) ∨
      ∃ u : Duo k q, Sum.inr u ∈ S ∧ both (colors u.1.val t.1 t.2) (colors u.2.val t.1 t.2))

private theorem represent {k q : Nat} (hq : 3 ≤ q) (s : Nat) (G : Graph (Fin k)) :
    ∃ S : Finset (Atom k q), prof s G = decode s S ∧
    S.card ≤ (s+1)*(q*k^(q-1)+(2*q-2)*k^(2*q-2-1)) := by
  classical
  let A := Finset.univ.filter (single (q := q) G)
  let P := Finset.univ.filter (paired (q := q) G)
  obtain ⟨B,_,hb,H⟩ := compressJ (O := Fin q) s A enumP (by simp; omega)
  have hd : Fintype.card (Positions q) = 2*q-2 := by simp [Positions]; omega
  obtain ⟨D',_,hd',K⟩ := compressJ (O := Fin q ⊕ Fin q) s P pairWord (by rw [hd]; omega)
  refine ⟨B.disjSum D', ?_, ?_⟩
  · ext t
    simp only [prof, decode, Finset.mem_filter, Finset.mem_univ, true_and, Finset.inl_mem_disjSum,
      Finset.inr_mem_disjSum]
    apply and_congr_right
    intro ht
    rw [show (∀ p ∈ G, good p t.1 t.2) ↔ ¬∃ p ∈ G, ¬good p t.1 t.2 by simp, witnesses]
    apply not_congr
    apply or_congr
    · simpa only [A, Finset.mem_filter, Finset.mem_univ, true_and, full_iff] using
        H t.1 ht (fun _ => t.2)
    · simp only [pair_blocks hq]
      constructor
      · rintro ⟨u,hu,x,y,hxy,hr⟩
        obtain ⟨v,hv,hv'⟩ := (K t.1 ht (tag x y t.2)).mp
          ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩,hr⟩
        exact ⟨v,hv,x,y,hxy,hv'⟩
      · rintro ⟨u,hu,x,y,hxy,hr⟩
        obtain ⟨v,hv,hv'⟩ := (K t.1 ht (tag x y t.2)).mpr ⟨u,hu,hr⟩
        exact ⟨v,(Finset.mem_filter.mp hv).2,x,y,hxy,hv'⟩
  · rw [Finset.card_disjSum, Nat.mul_add]
    rw [Fintype.card_fin] at hb
    rw [hd] at hd'
    exact Nat.add_le_add hb hd'

private theorem upper (k q s : Nat) (hq : 3 ≤ q) :
    let B := Nat.choose k q + (Nat.choose k (q-1))^2
    let a := 2*q-2
    let R := min B ((s+1)*(q*k^(q-1)+a*k^(a-1)))
    (Finset.univ.image (prof (V := Fin k) (C := Fin q) s)).card ≤
      ∑ j ∈ Finset.range (R+1), Nat.choose B j := by
  classical
  intro B a R
  have hc : Fintype.card (Atom k q) = B := by
    simp [Atom, Duo, Piece, Fintype.card_finset_len, B, pow_two]
  let Z := {S : Finset (Atom k q) // S.card ≤ R}
  have he : (Finset.univ.image (prof (V := Fin k) (C := Fin q) s)) ⊆
      Finset.univ.image (fun z : Z => decode s z.val) := by
    intro p hp
    obtain ⟨G,_,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨S,hs,hh⟩ := represent hq s G
    have hR : S.card ≤ R := le_min (S.card_le_univ.trans hc.le) hh
    exact Finset.mem_image.mpr ⟨⟨S,hR⟩, Finset.mem_univ _, hs.symm⟩
  calc
    _ ≤ _ := Finset.card_le_card he
    _ ≤ Fintype.card Z := Finset.card_image_le.trans Finset.card_univ.le
    _ = _ := by
      have hh : R ≤ B := min_le_left _ _
      simpa [Z, hc, min_eq_left hh] using card_limited (N := Atom k q) R

private theorem middle (k q s : Nat) :
    (profiles (Fin k) (Fin q) s (q-1)).card ≤
    (Finset.univ.image (prof (V := Fin k) (C := Fin q) s)).card := by
  classical
  exact Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset _ _))

end PEqualNP.Outside.L_lib_25604

theorem PEqualNP.Outside.L_lib_25604 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (k q s : Nat), 3 ≤ q →
let T := Finset (Fin k)
let profile := fun (G : Finset (T × T)) =>
  (Finset.univ : Finset (T × (Fin k → Fin q))).filter (fun test =>
    test.1.card ≤ s ∧ ∀ p ∈ G, ∃ x y : Fin q, x ≠ y ∧
      x ∉ (p.1 \ test.1).image test.2 ∧ y ∉ (p.2 \ test.1).image test.2)
let all : Finset (Finset (T × T)) := Finset.univ
let split := all.filter (fun G => ∃ side : T, ∀ p ∈ G,
  p.1 ⊆ side ∧ Disjoint p.2 side ∧ p.1.card = q-1 ∧ p.2.card = q-1)
let small := (split.image profile).card
let total := (all.image profile).card
let a := 2*q-2
let n := k/a
let choices := ∑ j ∈ Finset.range (min s n + 1), Nat.choose n j
let B := Nat.choose k q + (Nat.choose k (q-1))^2
let R := min B ((s+1) * (q*k^(q-1) + a*k^(a-1)))
max ((Nat.factorial n)^(n^(a-2))) (choices^(n^(a-1))) ≤ small ∧
  small ≤ total ∧ total ≤ ∑ j ∈ Finset.range (R+1), Nat.choose B j := by
  classical
  intro k q s hq
  refine ⟨?_, ?_, ?_⟩
  · have h := PEqualNP.Outside.L_lib_25604.lower k q s hq
    unfold PEqualNP.Outside.L_lib_25604.profiles PEqualNP.Outside.L_lib_25604.prof
      PEqualNP.Outside.L_lib_25604.good PEqualNP.Outside.L_lib_25604.isSplit at h
    convert! h using 0
    congr!
  · have h := PEqualNP.Outside.L_lib_25604.middle k q s
    unfold PEqualNP.Outside.L_lib_25604.profiles PEqualNP.Outside.L_lib_25604.prof
      PEqualNP.Outside.L_lib_25604.good PEqualNP.Outside.L_lib_25604.isSplit at h
    convert! h using 0
    congr!
  · have h := PEqualNP.Outside.L_lib_25604.upper k q s hq
    unfold PEqualNP.Outside.L_lib_25604.prof PEqualNP.Outside.L_lib_25604.good at h
    convert! h using 0
    congr!
