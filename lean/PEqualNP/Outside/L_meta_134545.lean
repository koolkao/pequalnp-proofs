import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134545

-- A circuit of 13 gates of AND, OR and NOT for the edge function, checked on all 64 inputs.

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 3]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 5]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 6]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 4]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 3]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [10]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 12]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [9]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 14]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 15]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 16]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 17]⟩], 18⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C := by
    intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 100000 in
theorem eval : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (15986371072644262538 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by decide +kernel

end PEqualNP.Outside.L_meta_134545

theorem PEqualNP.Outside.L_meta_134545 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15986371072644262538 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_134545.C, PEqualNP.Outside.L_meta_134545.fan, by decide, PEqualNP.Outside.L_meta_134545.eval⟩
