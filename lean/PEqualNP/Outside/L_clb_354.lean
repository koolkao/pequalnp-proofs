import PEqualNP.Defs


set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_clb_354 :
    ∀ i j l : Fin 3, i ≠ j → i ≠ l → j ≠ l →
      ∀ w : Fin 8, (![0, 0, 0, 0, 1, 1, 0, 3] : Fin 8 → ℕ) w ≠ (![0, 0, 1] : Fin 3 → ℕ) i →
        ¬ ((∃ w' : Fin 8, (![0, 0, 0, 0, 1, 1, 0, 3] : Fin 8 → ℕ) w' ≠ (![0, 0, 1] : Fin 3 → ℕ) j ∧
              ¬ Disjoint ({{(![0, 2, 4] : Fin 3 → Fin 8) i, w}, {(![1, 3, 5] : Fin 3 → Fin 8) i, w}} : Finset (Finset (Fin 8))) ({{(![0, 2, 4] : Fin 3 → Fin 8) j, w'}, {(![1, 3, 5] : Fin 3 → Fin 8) j, w'}} : Finset (Finset (Fin 8)))) ∧
           (∃ w'' : Fin 8, (![0, 0, 0, 0, 1, 1, 0, 3] : Fin 8 → ℕ) w'' ≠ (![0, 0, 1] : Fin 3 → ℕ) l ∧
              ¬ Disjoint ({{(![0, 2, 4] : Fin 3 → Fin 8) i, w}, {(![1, 3, 5] : Fin 3 → Fin 8) i, w}} : Finset (Finset (Fin 8))) ({{(![0, 2, 4] : Fin 3 → Fin 8) l, w''}, {(![1, 3, 5] : Fin 3 → Fin 8) l, w''}} : Finset (Finset (Fin 8))))) := by
  decide +kernel
