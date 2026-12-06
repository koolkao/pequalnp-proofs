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
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.GroupTheory.GroupAction.SubMulAction.Combination
import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
import Mathlib.Algebra.Group.Action.Pointwise.Finset
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Convex.Mul
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.GroupTheory.Perm.Cycle.Type
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25814

private theorem matchFresh (D S T : Finset ℕ) (W : ℕ → Finset ℕ) (k : ℕ)
    (hs : S ⊆ D) (ht : T ⊆ D) (tight : S.card = (S.biUnion W).card + k)
    (bound : ∀ X ⊆ D, X.card ≤ (X.biUnion W).card + k) :
    ∃ f : ↥(T \ S) → ℕ, Function.Injective f ∧
      ∀ i, f i ∈ W i.val \ S.biUnion W := by
  classical
  apply (Finset.all_card_le_biUnion_card_iff_exists_injective _).mp
  intro I
  let X := I.image Subtype.val
  have Xsub : X ⊆ T \ S := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact i.property
  have dis : Disjoint S X := Finset.disjoint_left.mpr fun _ hx hy =>
    (Finset.mem_sdiff.mp (Xsub hy)).2 hx
  have h := bound (S ∪ X) (Finset.union_subset hs (Xsub.trans (Finset.sdiff_subset.trans ht)))
  rw [Finset.card_union_of_disjoint dis, Finset.union_biUnion] at h
  have hX : X.card = I.card := Finset.card_image_of_injective _ Subtype.val_injective
  have un : S.biUnion W ∪ (X.biUnion W \ S.biUnion W) = S.biUnion W ∪ X.biUnion W :=
    Finset.union_sdiff_self_eq_union
  rw [← un, Finset.card_union_of_disjoint Finset.disjoint_sdiff] at h
  have reps : (I.biUnion fun i => W i.val \ S.biUnion W) = X.biUnion W \ S.biUnion W := by
    ext x
    simp only [X, Finset.image_biUnion, Finset.mem_biUnion, Finset.mem_sdiff]
    constructor
    · rintro ⟨i,hi,hw,hn⟩
      exact ⟨⟨i,hi,hw⟩,hn⟩
    · rintro ⟨⟨i,hi,hw⟩,hn⟩
      exact ⟨i,hi,hw,hn⟩
  rw [reps]
  omega

private theorem flips {I : Type} (v w : I → ℕ) (hinj : Function.Injective v)
    (V : Finset ℕ) (hf : ∀ i, v i ∉ V) (A B : ℕ → Bool) :
    ∃ F : ℕ → Bool, (∀ x ∈ V, (F x != A x) = B x) ∧ ∀ i, F (v i) = F (w i) := by
  classical
  let step (x : ℕ) := if h : ∃ i, v i = x then w h.choose else x
  have atV (i : I) : step (v i) = w i := by
    have h : ∃ j, v j = v i := ⟨i, rfl⟩
    simp only [step, dite_eq_left h, hinj h.choose_spec]
  have stop (x : ℕ) (hx : x ∈ V) : step x = x := by
    have h : ¬ ∃ i, v i = x := by
      rintro ⟨i,rfl⟩
      exact hf i hx
    simp [step,h]
  let P (x : ℕ) := ∃ n : ℕ, step^[n] x ∈ V ∧ A (step^[n] x) ≠ B (step^[n] x)
  refine ⟨fun x => decide (P x), ?_, ?_⟩
  · intro x hx
    have h : P x ↔ A x ≠ B x := by
      constructor
      · rintro ⟨n, _, hn⟩
        simpa only [Function.iterate_fixed (stop x hx) n] using hn
      · exact fun hn => ⟨0,hx,hn⟩
    simp only [h]
    cases A x <;> cases B x <;> decide
  · intro i
    have h : P (v i) ↔ P (w i) := by
      constructor
      · rintro ⟨n, hn, hh⟩
        cases n with
        | zero => exact (hf i hn).elim
        | succ n =>
          simp only [Function.iterate_succ_apply, atV] at hn hh
          exact ⟨n, hn, hh⟩
      · rintro ⟨n, hn, hh⟩
        refine ⟨n+1, ?_⟩
        simpa only [Function.iterate_succ_apply, atV] using And.intro hn hh
    simp only [h]

private theorem preserve (a b s t f : Bool) :
    (a != s) ≠ (b != t) → ((f != a) != s) ≠ ((f != b) != t) := by
  revert a b s t f
  decide

end PEqualNP.Outside.L_lib_25814

theorem PEqualNP.Outside.L_lib_25814 : ∀ (Cl : List (List ℕ)) (k : ℕ) (S T : Finset ℕ),
  let m : ℕ := Cl.length
  let len : ℕ → ℕ := fun c => (Cl.getD c []).length
  let lit : ℕ → ℕ → ℕ := fun c p => (Cl.getD c []).getD p 0
  let nae : (ℕ → Bool) → ℕ → Prop := fun A c =>
    ∃ p : ℕ, p < len c ∧ ∃ q : ℕ, q < len c ∧
      (A (lit c p / 2) != (lit c p % 2 == 1)) ≠ (A (lit c q / 2) != (lit c q % 2 == 1))
  let vars : Finset ℕ → Finset ℕ := fun S => S.biUnion (fun c => (Finset.range (len c)).image (fun p => lit c p / 2))
  let minimal : Finset ℕ → Prop := fun X =>
    (¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c ∈ X → nae A c) ∧
    (∀ c : ℕ, c ∈ X → ∃ A : ℕ → Bool, ∀ d : ℕ, d ∈ X → d ≠ c → nae A d)
  0 < k →
  (∀ X : Finset ℕ, X ⊆ Finset.range m → X.card ≤ (vars X).card + k) →
  S ⊆ Finset.range m →
  T ⊆ Finset.range m →
  minimal S →
  minimal T →
  S.card = (vars S).card + k →
  T.card = (vars T).card + k →
  S = T := by
  classical
  intro Cl k S T m len lit nae vars minimal hk bound hs ht hms hmt es et
  let W (c : ℕ) := (Finset.range (len c)).image (fun p => lit c p / 2)
  have common : ∃ c ∈ S, c ∈ T := by
    apply Finset.not_disjoint_iff.mp
    intro hd
    have h := bound (S ∪ T) (Finset.union_subset hs ht)
    change (S ∪ T).card ≤ ((S ∪ T).biUnion W).card + k at h
    rw [Finset.card_union_of_disjoint hd, Finset.union_biUnion] at h
    have hu := Finset.card_union_le (S.biUnion W) (T.biUnion W)
    change S.card = (S.biUnion W).card + k at es
    change T.card = (T.biUnion W).card + k at et
    omega
  obtain ⟨c₀, hcS, hcT⟩ := common
  have sub : T ⊆ S := by
    by_contra hsub
    obtain ⟨d, hd⟩ := Finset.sdiff_nonempty.mpr hsub
    obtain ⟨B,hB⟩ := hmt.2 d (Finset.mem_sdiff.mp hd).1
    obtain ⟨A,hA⟩ := hmt.2 c₀ hcT
    obtain ⟨v, vi, vm⟩ := PEqualNP.Outside.L_lib_25814.matchFresh
      (Finset.range m) S T W k hs ht es bound
    have pick (i : ↥(T \ S)) : ∃ p < len i.val, lit i.val p / 2 = v i := by
      obtain ⟨p,hp,he⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp (vm i)).1
      exact ⟨p, Finset.mem_range.mp hp, he⟩
    choose p hp hv using pick
    let valA (c r : ℕ) := A (lit c r / 2) != (lit c r % 2 == 1)
    have other (i : ↥(T \ S)) : ∃ q < len i.val, valA i.val (p i) ≠ valA i.val q := by
      obtain ⟨hi,hn⟩ := Finset.mem_sdiff.mp i.property
      obtain ⟨a, ha, b, hb, hab⟩ := hA i.val hi (fun h => hn (h ▸ hcS))
      by_cases H : valA i.val (p i) = valA i.val a
      · exact ⟨b,hb,H ▸ hab⟩
      · exact ⟨a,ha,H⟩
    choose q hq hne using other
    obtain ⟨F, agree, pair⟩ := PEqualNP.Outside.L_lib_25814.flips v
      (fun i => lit i.val (q i) / 2) vi (vars S) (fun i => (Finset.mem_sdiff.mp (vm i)).2) A B
    apply hmt.1
    refine ⟨fun x => F x != A x, fun c hc => ?_⟩
    by_cases hcs : c ∈ S
    · obtain ⟨a, ha, b, hb, hab⟩ := hB c hc (fun h => (Finset.mem_sdiff.mp hd).2 (h ▸ hcs))
      have mem (r : ℕ) (hr : r < len c) : lit c r / 2 ∈ vars S :=
        Finset.mem_biUnion.mpr ⟨c,hcs,Finset.mem_image.mpr ⟨r,Finset.mem_range.mpr hr,rfl⟩⟩
      refine ⟨a,ha,b,hb,?_⟩
      simpa only [agree _ (mem a ha), agree _ (mem b hb)] using hab
    · let i : ↥(T \ S) := ⟨c,Finset.mem_sdiff.mpr ⟨hc,hcs⟩⟩
      refine ⟨p i,hp i,q i,hq i,?_⟩
      have same : F (lit c (p i) / 2) = F (lit c (q i) / 2) :=
        (congrArg F (hv i)).trans (pair i)
      simp only [same]
      exact PEqualNP.Outside.L_lib_25814.preserve _ _ _ _ _ (hne i)
  apply Finset.Subset.antisymm _ sub
  intro c hc
  by_contra hn
  obtain ⟨A,hA⟩ := hms.2 c hc
  exact hmt.1 ⟨A,fun d hd => hA d (sub hd) (fun h => hn (h ▸ hd))⟩
