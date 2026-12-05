import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25482

abbrev Grid (α : Type) := ℕ → ℕ → α

abbrev Across (R C : ℕ) (P : ℕ → ℕ → Prop) : Prop :=
  ∀ i j : ℕ, i < R → j + 1 < C → P i j

abbrev Down (R C : ℕ) (P : ℕ → ℕ → Prop) : Prop :=
  ∀ i j : ℕ, i + 1 < R → j < C → P i j

abbrev Cells (R C : ℕ) (P : ℕ → ℕ → Prop) : Prop :=
  ∀ i j : ℕ, i + 1 < R → j + 1 < C → P i j

abbrev ColorDiag (k a b c e : Fin 3) : Prop :=
  (k = 1 → a ≠ e) ∧ (k = 2 → b ≠ c)

abbrev MarkCell (k : Fin 3) (x y z w : Bool) : Prop :=
  (k = 0 → ¬ (x = w ∧ y = z)) ∧
  (k = 1 → x = w ∧ y ≠ z) ∧
  (k = 2 → y = z ∧ x ≠ w)

abbrev ColorAt (d f : Grid (Fin 3)) (i j : ℕ) : Prop :=
  ColorDiag (d i j) (f i j) (f i (j + 1))
    (f (i + 1) j) (f (i + 1) (j + 1))

abbrev MarkAt (d : Grid (Fin 3)) (g : Grid Bool) (i j : ℕ) : Prop :=
  MarkCell (d i j) (g i j) (g i (j + 1))
    (g (i + 1) j) (g (i + 1) (j + 1))

abbrev Colored (R C : ℕ) (d f : Grid (Fin 3)) : Prop :=
  Across R C (fun i j => f i j ≠ f i (j + 1)) ∧
  Down R C (fun i j => f i j ≠ f (i + 1) j) ∧
  Cells R C (ColorAt d f)

def alternating : ℕ → Bool
  | 0 => true
  | n + 1 => !(alternating n)

def phase (i j : ℕ) : Bool := alternating (i + j)

theorem phaseDown (i j : ℕ) : phase (i + 1) j = !(phase i j) := by
  have h : (i + 1) + j = (i + j) + 1 := by omega
  exact congrArg alternating h

theorem inversePhaseRight (i j : ℕ) : (!(phase i (j + 1))) = phase i j := by
  change (!(!(phase i j))) = phase i j
  cases phase i j <;> rfl

def stepColor (p : Bool) (a : Fin 3) (x y : Bool) : Fin 3 :=
  if (x == y) == p then a + 1 else a + 2

def stepMark (p : Bool) (a b : Fin 3) (x : Bool) : Bool :=
  if (decide (b = a + 1)) == p then x else !x

theorem markStep :
    ∀ (p : Bool) (a b : Fin 3) (x : Bool), a ≠ b →
      stepColor p a x (stepMark p a b x) = b := by
  decide

theorem colorDiff :
    ∀ (p : Bool) (a : Fin 3) (x y : Bool), a ≠ stepColor p a x y := by
  decide

theorem diffOfStep {p : Bool} {a b : Fin 3} {x y : Bool}
    (h : stepColor p a x y = b) : a ≠ b := by
  subst b
  exact colorDiff p a x y

abbrev HRel (f : Grid (Fin 3)) (g : Grid Bool) (i j : ℕ) : Prop :=
  stepColor (phase i j) (f i j) (g i j) (g i (j + 1)) = f i (j + 1)

abbrev VRel (f : Grid (Fin 3)) (g : Grid Bool) (i j : ℕ) : Prop :=
  stepColor (!(phase i j)) (f i j) (g i j) (g (i + 1) j) = f (i + 1) j

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem square (p : Bool) (k a b c e : Fin 3) (x y z w : Bool)
    (ht : stepColor p a x y = b)
    (hl : stepColor (!p) a x z = c)
    (hr : stepColor p b y w = e) :
    ((c ≠ e ∧ ColorDiag k a b c e) ↔ MarkCell k x y z w) ∧
    (MarkCell k x y z w → stepColor (!p) c z w = e) := by
  subst b
  subst c
  subst e
  unfold ColorDiag MarkCell
  fin_cases k <;> fin_cases a <;> cases p <;> cases x <;>
    cases y <;> cases z <;> cases w <;> decide

theorem squareAt (d f : Grid (Fin 3)) (g : Grid Bool) (i j : ℕ)
    (ht : HRel f g i j) (hl : VRel f g i j) (hr : VRel f g i (j + 1)) :
    ((f (i + 1) j ≠ f (i + 1) (j + 1) ∧ ColorAt d f i j) ↔
      MarkAt d g i j) ∧
    (MarkAt d g i j → HRel f g (i + 1) j) := by
  have hr' :
      stepColor (phase i j) (f i (j + 1)) (g i (j + 1))
        (g (i + 1) (j + 1)) = f (i + 1) (j + 1) := by
    simpa only [VRel, inversePhaseRight] using hr
  have hs := square (phase i j) (d i j)
    (f i j) (f i (j + 1)) (f (i + 1) j) (f (i + 1) (j + 1))
    (g i j) (g i (j + 1)) (g (i + 1) j) (g (i + 1) (j + 1))
    ht hl hr'
  simpa only [HRel, phaseDown] using hs

theorem propagate (R C : ℕ) (d f : Grid (Fin 3)) (g : Grid Bool)
    (htop : ∀ j : ℕ, 0 < R → j + 1 < C → HRel f g 0 j)
    (hvert : Down R C (VRel f g))
    (hgiven : Cells R C (fun i j =>
      (f (i + 1) j ≠ f (i + 1) (j + 1) ∧ ColorAt d f i j) ∨
      MarkAt d g i j)) :
    Across R C (HRel f g) ∧
    Cells R C (fun i j => ColorAt d f i j ∧ MarkAt d g i j) := by
  have hstep (i j : ℕ) (hi : i + 1 < R) (hj : j + 1 < C)
      (ht : HRel f g i j) :
      HRel f g (i + 1) j ∧ ColorAt d f i j ∧ MarkAt d g i j := by
    have hj' : j < C := by omega
    have hs := squareAt d f g i j ht (hvert i j hi hj')
      (hvert i (j + 1) hi hj)
    have hm : MarkAt d g i j := by
      rcases hgiven i j hi hj with hc | hg
      · exact hs.1.mp hc
      · exact hg
    exact ⟨hs.2 hm, (hs.1.mpr hm).2, hm⟩
  have hall : Across R C (HRel f g) := by
    intro i
    induction i with
    | zero => exact htop
    | succ i ih =>
      intro j hi hj
      have hi' : i < R := by omega
      exact (hstep i j hi hj (ih j hi' hj)).1
  exact ⟨hall, fun i j hi hj => (hstep i j hi hj (hall i j (by omega) hj)).2⟩

def makeGrid {α : Type} (seed : α) (right : ℕ → α → α)
    (down : ℕ → ℕ → α → α) : Grid α :=
  Nat.rec (motive := fun _ => ℕ → α)
    (Nat.rec (motive := fun _ => α) seed right)
    (fun i row j => down i j (row j))

def marks (f : Grid (Fin 3)) : Grid Bool :=
  makeGrid false
    (fun j x => stepMark (phase 0 j) (f 0 j) (f 0 (j + 1)) x)
    (fun i j x => stepMark (!(phase i j)) (f i j) (f (i + 1) j) x)

def colors (g : Grid Bool) : Grid (Fin 3) :=
  makeGrid (0 : Fin 3)
    (fun j a => stepColor (phase 0 j) a (g 0 j) (g 0 (j + 1)))
    (fun i j a => stepColor (!(phase i j)) a (g i j) (g (i + 1) j))

theorem toMark (R C : ℕ) (d : Grid (Fin 3))
    (h : ∃ f : Grid (Fin 3), Colored R C d f) :
    ∃ g : Grid Bool, Cells R C (MarkAt d g) := by
  obtain ⟨f, hh, hv, hd⟩ := h
  let g := marks f
  have ht (j : ℕ) (hi : 0 < R) (hj : j + 1 < C) : HRel f g 0 j :=
    markStep (phase 0 j) (f 0 j) (f 0 (j + 1)) (g 0 j) (hh 0 j hi hj)
  have hvrel : Down R C (VRel f g) := by
    intro i j hi hj
    exact markStep (!(phase i j)) (f i j) (f (i + 1) j) (g i j)
      (hv i j hi hj)
  have hs := propagate R C d f g ht hvrel
    (fun i j hi hj => Or.inl ⟨hh (i + 1) j hi hj, hd i j hi hj⟩)
  exact ⟨g, fun i j hi hj => (hs.2 i j hi hj).2⟩

theorem toColor (R C : ℕ) (d : Grid (Fin 3))
    (h : ∃ g : Grid Bool, Cells R C (MarkAt d g)) :
    ∃ f : Grid (Fin 3), Colored R C d f := by
  obtain ⟨g, hg⟩ := h
  let f := colors g
  have ht (j : ℕ) (_hi : 0 < R) (_hj : j + 1 < C) : HRel f g 0 j := rfl
  have hvrel : Down R C (VRel f g) := by
    intro i j hi hj
    rfl
  have hs := propagate R C d f g ht hvrel
    (fun i j hi hj => Or.inr (hg i j hi hj))
  refine ⟨f, ?_, ?_, ?_⟩
  · intro i j hi hj
    exact diffOfStep (hs.1 i j hi hj)
  · intro i j hi hj
    exact diffOfStep (hvrel i j hi hj)
  · intro i j hi hj
    exact (hs.2 i j hi hj).1

end PEqualNP.Outside.L_lib_25482

theorem PEqualNP.Outside.L_lib_25482 :
∀ (R C : ℕ) (d : ℕ → ℕ → Fin 3),
  ((∃ col : ℕ → ℕ → Fin 3,
      (∀ i j : ℕ, i < R → j + 1 < C → col i j ≠ col i (j + 1)) ∧
      (∀ i j : ℕ, i + 1 < R → j < C → col i j ≠ col (i + 1) j) ∧
      (∀ i j : ℕ, i + 1 < R → j + 1 < C →
        (d i j = 1 → col i j ≠ col (i + 1) (j + 1)) ∧
        (d i j = 2 → col i (j + 1) ≠ col (i + 1) j))) ↔
   (∃ g : ℕ → ℕ → Bool, ∀ i j : ℕ, i + 1 < R → j + 1 < C →
      (d i j = 0 → ¬ (g i j = g (i + 1) (j + 1) ∧ g i (j + 1) = g (i + 1) j)) ∧
      (d i j = 1 → g i j = g (i + 1) (j + 1) ∧ g i (j + 1) ≠ g (i + 1) j) ∧
      (d i j = 2 → g i (j + 1) = g (i + 1) j ∧ g i j ≠ g (i + 1) (j + 1)))) := by
  intro R C d
  exact ⟨PEqualNP.Outside.L_lib_25482.toMark R C d,
    PEqualNP.Outside.L_lib_25482.toColor R C d⟩
