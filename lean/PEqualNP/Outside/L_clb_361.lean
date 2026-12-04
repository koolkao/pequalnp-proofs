import PEqualNP.Defs


set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_clb_361 :
    ((Finset.univ : Finset (Fin 6 × Fin 6 × Fin 6)).filter (fun t =>
        t.2.1 < t.2.2 ∧ (![0, 0, 0, 1, 1, 1] : Fin 6 → ℕ) t.2.1 ≠ (![0, 0, 0, 1, 1, 1] : Fin 6 → ℕ) t.2.2 ∧ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧
        ((![0, 0, 0, 1, 1, 1] : Fin 6 → ℕ) t.1 = (![0, 0, 0, 1, 1, 1] : Fin 6 → ℕ) t.2.1 ∨ (![0, 0, 0, 1, 1, 1] : Fin 6 → ℕ) t.1 = (![0, 0, 0, 1, 1, 1] : Fin 6 → ℕ) t.2.2))).card = 36
    ∧
    ((Finset.univ : Finset (Fin 6 × Fin 6 × Fin 6)).filter (fun t =>
        t.2.1 < t.2.2 ∧ (![0, 0, 0, 0, 1, 2] : Fin 6 → ℕ) t.2.1 ≠ (![0, 0, 0, 0, 1, 2] : Fin 6 → ℕ) t.2.2 ∧ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧
        ((![0, 0, 0, 0, 1, 2] : Fin 6 → ℕ) t.1 = (![0, 0, 0, 0, 1, 2] : Fin 6 → ℕ) t.2.1 ∨ (![0, 0, 0, 0, 1, 2] : Fin 6 → ℕ) t.1 = (![0, 0, 0, 0, 1, 2] : Fin 6 → ℕ) t.2.2))).card = 24 := by
  decide +kernel
