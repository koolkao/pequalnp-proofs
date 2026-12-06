import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171433

open PEqualNP.CircuitLowerBounds

def cycle : Circuit :=
  ⟨[⟨.or, [0, 2]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [3, 8]⟩,
    ⟨.or, [4, 0]⟩, ⟨.and, [5, 10]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [12, 11]⟩], 13⟩

def point (c i : Fin 6) : Bool := decide (i = c)

def value (x : Fin 6 → Bool) := cycle.eval (List.ofFn x)

theorem distinguish : ∀ a b : Fin 6, a ≠ b → ∃ c : Fin 6,
    point c a = false ∧ point c b = false ∧
    value (Function.update (point c) a true) = true ∧
    value (Function.update (point c) b true) = false := by
  decide

theorem weight (c : Fin 6) :
    (Finset.univ.filter (fun i : Fin 6 => point c i = true)).card + 1 = 2 := by
  revert c
  decide

theorem monotone : PEqualNP.MetaComplexity.Monotone2 cycle := by
  intro g hg
  simp [cycle] at hg
  rcases hg with h | h | h | h | h | h | h | h <;> subst g <;> simp

end PEqualNP.Outside.L_meta_171433

theorem PEqualNP.Outside.L_meta_171433 : ¬ (∀ (n e : ℕ) (f : (Fin n → Bool) → Bool) (C : PEqualNP.CircuitLowerBounds.Circuit),
    (∀ a b : Fin n, a ≠ b → ∃ H : Fin n → Bool, H a = false ∧ H b = false ∧
      (Finset.univ.filter (fun i : Fin n => H i = true)).card + 1 = e ∧
      f (Function.update H a true) = true ∧ f (Function.update H b true) = false) →
    PEqualNP.MetaComplexity.Monotone2 C →
    (∀ x : Fin n → Bool, (Finset.univ.filter (fun i : Fin n => x i = true)).card = e →
      C.eval (List.ofFn x) = f x) →
    2 * n - 3 ≤ C.size) := by
  intro h
  have bound := h 6 2 L_meta_171433.value L_meta_171433.cycle (by
    intro a b hab
    obtain ⟨c, ha, hb, va, vb⟩ := L_meta_171433.distinguish a b hab
    exact ⟨L_meta_171433.point c, ha, hb, L_meta_171433.weight c, va, vb⟩)
    L_meta_171433.monotone (fun _ _ => rfl)
  exact (by decide : ¬ (2 * 6 - 3 ≤ L_meta_171433.cycle.size)) bound
