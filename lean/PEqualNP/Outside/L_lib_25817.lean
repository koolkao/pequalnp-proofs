import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25817 : ∀ (Cl : List (List ℕ)),
  let m : ℕ := Cl.length
  let len : ℕ → ℕ := fun c => (Cl.getD c []).length
  let lit : ℕ → ℕ → ℕ := fun c p => (Cl.getD c []).getD p 0
  let nae : (ℕ → Bool) → ℕ → Prop := fun A c =>
    ∃ p : ℕ, p < len c ∧ ∃ q : ℕ, q < len c ∧
      (A (lit c p / 2) != (lit c p % 2 == 1)) ≠ (A (lit c q / 2) != (lit c q % 2 == 1))
  ((∃ A : ℕ → Bool, ∀ c : ℕ, c < m → nae A c) ↔
   (∀ S : Finset ℕ, S ⊆ Finset.range m → S.Nonempty →
      (∃ (U : ℕ → Bool) (A : ℕ → Bool),
         (∃ c : ℕ, c ∈ S ∧ ∃ p : ℕ, p < len c ∧ U (lit c p / 2) = true) ∧
         (∀ c : ℕ, c ∈ S → (∃ p : ℕ, p < len c ∧ U (lit c p / 2) = true) →
            ∃ p : ℕ, p < len c ∧ ∃ q : ℕ, q < len c ∧ U (lit c p / 2) = true ∧ U (lit c q / 2) = true ∧
              (A (lit c p / 2) != (lit c p % 2 == 1)) ≠ (A (lit c q / 2) != (lit c q % 2 == 1)))))) := by
  classical
  intro Cl m len lit nae
  constructor
  · rintro ⟨A, hA⟩ S hS ⟨c, hc⟩
    obtain ⟨p, hp, _, _, _⟩ := hA c (Finset.mem_range.mp (hS hc))
    refine ⟨fun _ => true, A, ⟨c, hc, p, hp, rfl⟩, ?_⟩
    intro d hd _
    obtain ⟨p, hp, q, hq, h⟩ := hA d (Finset.mem_range.mp (hS hd))
    exact ⟨p, hp, q, hq, rfl, rfl, h⟩
  · intro h
    have solve (S : Finset ℕ) : S ⊆ Finset.range m →
        ∃ A : ℕ → Bool, ∀ c ∈ S, nae A c := by
      induction S using Finset.strongInductionOn with
      | _ S ih =>
        intro hS
        by_cases hn : S.Nonempty
        · obtain ⟨U, A, ⟨d, hd, hit⟩, good⟩ := h S hS hn
          let touched (c : ℕ) := ∃ p, p < len c ∧ U (lit c p / 2) = true
          let T := S.filter (fun c => ¬ touched c)
          have ltS : T ⊂ S := Finset.filter_ssubset.mpr ⟨d, hd, fun hn => hn hit⟩
          obtain ⟨B, hB⟩ := ih T ltS ((Finset.filter_subset _ _).trans hS)
          refine ⟨fun v => if U v = true then A v else B v, ?_⟩
          intro c hc
          by_cases ht : touched c
          · obtain ⟨p, hp, q, hq, up, uq, diff⟩ := good c hc ht
            exact ⟨p, hp, q, hq, by simpa only [up, uq, ite_true] using diff⟩
          · obtain ⟨p, hp, q, hq, diff⟩ := hB c (Finset.mem_filter.mpr ⟨hc, ht⟩)
            have off (i : ℕ) (hi : i < len c) : U (lit c i / 2) ≠ true :=
              fun hu => ht ⟨i, hi, hu⟩
            exact ⟨p, hp, q, hq, by simpa only [ite_eq_right (off p hp), ite_eq_right (off q hq)] using diff⟩
        · exact ⟨fun _ => false, fun c hc => (hn ⟨c, hc⟩).elim⟩
    obtain ⟨A, hA⟩ := solve (Finset.range m) (fun _ hi => hi)
    exact ⟨A, fun c hc => hA c (Finset.mem_range.mpr hc)⟩
