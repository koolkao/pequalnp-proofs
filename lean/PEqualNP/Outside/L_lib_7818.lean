import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7818

end PEqualNP.Outside.L_lib_7818

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_7818 : let ways := fun (keep : Bool) (a b : Fin 3) => ((List.range 81).filter (fun code => (6 : Nat).testBit a.val && (6 : Nat).testBit ((code / 1) % 3) && (a.val != ((code / 3) % 3)) && (b.val != ((code / 1) % 3)) && (!keep || (((code / 1) % 3) != ((code / 3) % 3))) && (((code / 1) % 3) != ((code / 9) % 3)) && (((code / 1) % 3) != ((code / 27) % 3)) && (((code / 3) % 3) != ((code / 9) % 3)) && (((code / 3) % 3) != ((code / 27) % 3)))).length; ∀ a b : Fin 3, ways true a b = (([0, 0, 0, 3, 1, 2, 3, 2, 1] : List Nat).getD (3 * a.val + b.val) 0) ∧ ways false a b = (([0, 0, 0, 7, 5, 2, 7, 2, 5] : List Nat).getD (3 * a.val + b.val) 0) := by
  intro ways
  simp only [ways]
  decide +kernel
