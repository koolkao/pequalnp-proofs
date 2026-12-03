import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7805

end PEqualNP.Outside.L_lib_7805

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_7805 : let ways := fun (keep : Bool) (a b : Fin 3) => ((List.range 81).filter (fun code => (5 : Nat).testBit a.val && (5 : Nat).testBit b.val && (3 : Nat).testBit ((code / 1) % 3) && (6 : Nat).testBit ((code / 9) % 3) && (6 : Nat).testBit ((code / 27) % 3) && (!keep || (a.val != b.val)) && (a.val != ((code / 3) % 3)) && (b.val != ((code / 27) % 3)) && (((code / 1) % 3) != ((code / 3) % 3)) && (((code / 1) % 3) != ((code / 9) % 3)) && (((code / 9) % 3) != ((code / 27) % 3)))).length; ∀ a b : Fin 3, ways true a b = (([0, 0, 3, 0, 0, 0, 3, 0, 0] : List Nat).getD (3 * a.val + b.val) 0) ∧ ways false a b = (([5, 0, 3, 0, 0, 0, 3, 0, 2] : List Nat).getD (3 * a.val + b.val) 0) := by
  intro ways
  simp only [ways]
  decide +kernel
