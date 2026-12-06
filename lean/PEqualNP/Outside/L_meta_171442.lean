import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171442

open PEqualNP.CircuitLowerBounds

def cycle : Circuit :=
  ⟨[⟨.or, [0, 2]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [3, 8]⟩,
    ⟨.or, [4, 0]⟩, ⟨.and, [5, 10]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [12, 11]⟩], 13⟩

def value (x : Fin 6 → Bool) := cycle.eval (List.ofFn x)

def single (c i : Fin 6) : Bool := decide (i = c)

theorem distinguish : ∀ a b : Fin 6, a ≠ b → ∃ c : Fin 6,
    single c a = false ∧ single c b = false ∧
    (Finset.univ.filter (fun i : Fin 6 => single c i = true)).card + 1 = 2 ∧
    value (Function.update (single c) a true) = true ∧
    value (Function.update (single c) b true) = false := by
  decide

theorem mono : PEqualNP.MetaComplexity.Monotone2 cycle := by
  intro g hg
  simp only [cycle, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171442

theorem PEqualNP.Outside.L_meta_171442 : ∃ (f : (Fin 6 → Bool) → Bool) (C : PEqualNP.CircuitLowerBounds.Circuit),
  (∀ a b : Fin 6, a ≠ b → ∃ H : Fin 6 → Bool, H a = false ∧ H b = false ∧
    (Finset.univ.filter (fun i : Fin 6 => H i = true)).card + 1 = 2 ∧
    f (Function.update H a true) = true ∧ f (Function.update H b true) = false) ∧
  PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 8 ∧
  ∀ x : Fin 6 → Bool, (Finset.univ.filter (fun i : Fin 6 => x i = true)).card = 2 →
    C.eval (List.ofFn x) = f x := by
  refine ⟨L_meta_171442.value, L_meta_171442.cycle, ?_, L_meta_171442.mono, by decide, ?_⟩
  · intro a b hab
    obtain ⟨c, hc⟩ := L_meta_171442.distinguish a b hab
    exact ⟨L_meta_171442.single c, hc⟩
  · intro x _
    rfl
