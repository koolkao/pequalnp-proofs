import PEqualNP.Defs


set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_clb_365 :
    ((Finset.univ : Finset (Finset (Fin 4))).filter (fun S => S.card = 2)).sum (fun S => ((if ({0, 1} : Finset (Fin 4)) ⊆ S then 1 else 0) + (if ({2, 3} : Finset (Fin 4)) ⊆ S then 1 else 0) : ℤ)) = 2
    ∧ ((Finset.univ : Finset (Finset (Fin 4))).filter (fun S => S.card = 2)).sum
        (fun S => (3 * ((if ({0, 1} : Finset (Fin 4)) ⊆ S then 1 else 0) + (if ({2, 3} : Finset (Fin 4)) ⊆ S then 1 else 0) : ℤ) - 1) ^ 2) = 12 := by
  decide +kernel
