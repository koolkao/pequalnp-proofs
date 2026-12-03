import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7824

end PEqualNP.Outside.L_lib_7824

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_7824 : let ways := fun (keep : Bool) (a b : Fin 3) => ((List.range 27).filter (fun code => (6 : Nat).testBit a.val && (5 : Nat).testBit b.val && (a.val != ((code / 1) % 3)) && (!keep || (b.val != ((code / 1) % 3))) && (b.val != ((code / 3) % 3)) && (b.val != ((code / 9) % 3)) && (((code / 1) % 3) != ((code / 3) % 3)) && (((code / 1) % 3) != ((code / 9) % 3)))).length; ∀ a b : Fin 3, ways true a b = (([0, 0, 0, 1, 0, 1, 1, 0, 2] : List Nat).getD (3 * a.val + b.val) 0) ∧ ways false a b = (([0, 0, 0, 5, 0, 5, 5, 0, 2] : List Nat).getD (3 * a.val + b.val) 0) := by
  intro ways
  simp only [ways]
  decide +kernel
