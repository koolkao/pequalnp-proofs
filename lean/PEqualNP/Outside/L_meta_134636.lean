import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134636

-- A circuit of 13 gates of AND, OR and NOT for the edge function, checked on all 64 inputs.

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 2]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 5]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [6]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 8]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 9]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 9]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 8]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [7]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 12]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 15]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 16]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 17]⟩], 18⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C := by
    intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 100000 in
theorem eval : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (14973566924438096811 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by decide +kernel

end PEqualNP.Outside.L_meta_134636

theorem PEqualNP.Outside.L_meta_134636 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14973566924438096811 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_134636.C, PEqualNP.Outside.L_meta_134636.fan, by decide, PEqualNP.Outside.L_meta_134636.eval⟩
