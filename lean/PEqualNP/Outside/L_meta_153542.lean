import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153542

-- A circuit of 8 gates of AND, OR and NOT for the edge function, checked on all 64 inputs.

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 2]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 5]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [6]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 8]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 9]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 8]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 1]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C := by
    intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 100000 in
theorem eval : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (18432670110122364108 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by decide +kernel

end PEqualNP.Outside.L_meta_153542

theorem PEqualNP.Outside.L_meta_153542 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432670110122364108 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨PEqualNP.Outside.L_meta_153542.C, PEqualNP.Outside.L_meta_153542.fan, by decide, PEqualNP.Outside.L_meta_153542.eval⟩
