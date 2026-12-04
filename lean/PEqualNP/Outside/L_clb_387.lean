import PEqualNP.Defs


set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_clb_387 :
    ((Finset.univ : Finset (Finset (Fin 6))).filter (fun S =>
        ∀ i ∈ ({0, 1, 2} : Finset ℕ), ∃ x ∈ S, (![0, 0, 0, 1, 1, 1] : Fin 6 → ℕ) x = i)).sum (fun S => (-1 : ℤ) ^ S.card) = 0
    ∧ ((Finset.univ : Finset (Finset (Fin 6))).filter (fun S =>
        ∀ i ∈ ({0, 1, 2} : Finset ℕ), ∃ x ∈ S, (![0, 0, 0, 0, 1, 2] : Fin 6 → ℕ) x = i)).sum (fun S => (-1 : ℤ) ^ S.card) = -1 := by
  decide +kernel
