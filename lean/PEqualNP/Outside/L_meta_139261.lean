import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139261

-- A circuit of 12 gates of AND, OR and NOT for the edge function, checked on all 64 inputs.

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 4]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 6]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 6]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 5]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 9]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 10]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 12]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 13]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [14]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 15]⟩], 17⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C := by
    intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 100000 in
theorem eval : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (18374386239725568187 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by decide +kernel

end PEqualNP.Outside.L_meta_139261

theorem PEqualNP.Outside.L_meta_139261 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374386239725568187 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_139261.C, PEqualNP.Outside.L_meta_139261.fan, by decide, PEqualNP.Outside.L_meta_139261.eval⟩
