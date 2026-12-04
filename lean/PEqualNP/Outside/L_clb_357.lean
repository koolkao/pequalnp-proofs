import PEqualNP.Defs


set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_clb_357 :
    ((Finset.univ : Finset (Finset (Fin 4))).filter (fun s =>
        s.card = 2 ∧ ∃ a ∈ s, ∃ b ∈ s, (![0, 0, 0, 1] : Fin 4 → ℕ) a ≠ (![0, 0, 0, 1] : Fin 4 → ℕ) b)).card = 3
    ∧
    ((Finset.univ : Finset (Finset (Fin 4))).filter (fun s =>
        s.card = 2 ∧ ∃ a ∈ s, ∃ b ∈ s, (![2, 2, 0, 1] : Fin 4 → ℕ) a ≠ (![2, 2, 0, 1] : Fin 4 → ℕ) b)).card = 5 := by
  decide +kernel
