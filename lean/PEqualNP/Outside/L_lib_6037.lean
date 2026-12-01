import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6037 : let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2539321624 : Nat) + (3197461362 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)) := by
  dsimp only
  refine ⟨{![0, 0, 0, 1, 0, 2], ![0, 0, 1, 0, 2, 2], ![0, 0, 1, 2, 1, 2], ![0, 1, 0, 1, 1, 2], ![0, 1, 1, 2, 0, 1], ![0, 2, 0, 0, 1, 1], ![0, 2, 1, 0, 1, 0], ![1, 0, 2, 2, 0, 1], ![1, 1, 0, 2, 0, 0], ![1, 1, 1, 1, 1, 2], ![1, 1, 1, 2, 1, 1], ![1, 2, 0, 0, 1, 0], ![1, 2, 2, 1, 1, 1], ![2, 0, 0, 1, 1, 0], ![2, 2, 1, 1, 0, 0]}, by decide, ?_⟩
  decide
