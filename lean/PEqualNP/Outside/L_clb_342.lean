import PEqualNP.Defs


set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_clb_342 :
    ∀ e ∈ (Finset.univ : Finset (Finset (Fin 4))).filter (fun s => s.card = 2),
      ∀ f ∈ (Finset.univ : Finset (Finset (Fin 4))).filter (fun s => s.card = 2),
        ∀ g ∈ (Finset.univ : Finset (Finset (Fin 4))).filter (fun s => s.card = 2),
          ¬ (Disjoint e f ∧ Disjoint e g ∧ Disjoint f g) := by
  decide +kernel
