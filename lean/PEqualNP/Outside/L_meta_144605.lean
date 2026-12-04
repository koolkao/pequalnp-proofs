import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144605

-- A circuit of 4 gates of AND, OR and NOT for the edge function, checked on all 64 inputs.

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 3]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 4]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 7]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 8]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C := by
    intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 100000 in
theorem eval : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (18082226217778477296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by decide +kernel

end PEqualNP.Outside.L_meta_144605

theorem PEqualNP.Outside.L_meta_144605 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18082226217778477296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 :=
  ⟨PEqualNP.Outside.L_meta_144605.C, PEqualNP.Outside.L_meta_144605.fan, by decide, PEqualNP.Outside.L_meta_144605.eval⟩
