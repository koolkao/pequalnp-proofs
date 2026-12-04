import PEqualNP.Defs


set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_clb_352 :
    ((Finset.univ : Finset (Fin 8)).filter (fun w' =>
        (![0, 0, 1, 1, 2, 2, 0, 3] : Fin 8 → ℕ) w' ≠ 1 ∧
        ¬ Disjoint ({{0, 2}, {1, 2}} : Finset (Finset (Fin 8))) {{2, w'}, {3, w'}})).card = 2 := by
  decide +kernel
