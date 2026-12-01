import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_4228

def bit (k : Nat) (v : Bool) : ZMod k := if v then 1 else 0

def InHull {n : Nat} (k : Nat) (R : Finset (Fin n → Bool)) (x : Fin n → Bool) : Prop :=
  ∃ c : (Fin n → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)

def HullEq {n : Nat} (k : Nat) (R : Finset (Fin n → Bool)) : Prop :=
  @Finset.filter (Fin n → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ = R

theorem hullEq_iff {n k : Nat} (R : Finset (Fin n → Bool)) : HullEq k R ↔ ∀ x, InHull k R x ↔ x ∈ R := by
  unfold HullEq
  rw [Finset.ext_iff]
  refine forall_congr' (fun x => ?_)
  rw [@Finset.mem_filter _ _ (fun x => Classical.propDecidable (InHull k R x))]
  simp only [Finset.mem_univ, true_and]

def rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 5, 14, 15, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 36, 37, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 60, 61, 66, 67, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 90, 91, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 112, 113, 122, 126} : Finset Nat) ↔ (0 : Nat) = 1))

def code {n : Nat} (p : Fin n → Bool) : Nat := ∑ i : Fin n, if p i = true then 2 ^ (i : Nat) else 0

theorem hull_ne {n k : Nat} (R : Finset (Fin n → Bool)) (x : Fin n → Bool) (c : (Fin n → Bool) → ZMod k)
    (hx : x ∉ R) (h1 : (∑ p ∈ R, c p) = 1) (h2 : ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)) :
    ¬ HullEq k R :=
  fun h => hx (((hullEq_iff R).1 h x).1 ⟨c, h1, h2⟩)

def pt : Fin 7 → Bool := ![true, false, false, false, false, false, false]

def coef (p : Fin 7 → Bool) : ZMod 3 := if code p = 0 then 1 else if code p = 2 then 2 else if code p = 3 then 1 else 0

set_option maxRecDepth 100000 in
theorem main : ¬ HullEq 3 rel :=
  hull_ne rel pt coef (by decide +kernel) (by decide +kernel) (by decide +kernel)

end PEqualNP.Outside.L_lib_4228

theorem PEqualNP.Outside.L_lib_4228 : 
¬ (let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 5, 14, 15, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 36, 37, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 60, 61, 66, 67, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 90, 91, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 112, 113, 122, 126} : Finset Nat) ↔ (0 : Nat) = 1))
let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
hull 3 rel = rel) :=
  PEqualNP.Outside.L_lib_4228.main
