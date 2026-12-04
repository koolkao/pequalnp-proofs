import PEqualNP.Defs


set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_clb_349 :
    ((Finset.univ : Finset (Finset (Fin 4))).filter
        (fun s => s.card = 2 ∧ ¬ s ⊆ ({0, 1} : Finset (Fin 4)) ∧ ¬ s ⊆ ({2, 3} : Finset (Fin 4)))).card = 4 := by
  decide +kernel
