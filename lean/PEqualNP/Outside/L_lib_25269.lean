import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25269 :
    ∀ (n k : ℕ) (adj : Fin n → Fin n → Bool) (a x : Fin n),
  (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
  (∀ w, adj a w = true ↔ w = x) →
  k * (Finset.univ.filter fun c : Fin n → Fin k => ∀ u v, adj u v = true → c u ≠ c v).card =
  (k - 1) *
    (Finset.univ.filter fun c : Fin n → Fin k => ∀ u v, u ≠ a → v ≠ a → adj u v = true → c u ≠ c v).card := by
  intro n k adj a x hsym hirr hax
  have hxa : x ≠ a := by
    intro h
    have h1 := (hax x).2 rfl
    rw [h, hirr] at h1
    exact Bool.false_ne_true h1
  have hQ : ∀ c : Fin n → Fin k, (∀ u v, adj u v = true → c u ≠ c v) ↔
      ((∀ u v, u ≠ a → v ≠ a → adj u v = true → c u ≠ c v) ∧ c a ≠ c x) := by
    intro c
    constructor
    · intro h
      exact ⟨fun u v _ _ huv => h u v huv, h a x ((hax x).2 rfl)⟩
    · rintro ⟨hP, hne⟩ u v huv
      by_cases hu : u = a
      · subst hu
        rw [(hax v).1 huv]
        exact hne
      · by_cases hv : v = a
        · subst hv
          rw [hsym] at huv
          rw [(hax u).1 huv]
          exact fun h => hne h.symm
        · exact hP u v hu hv huv
  have key : ∀ (L R : Finset (Fin n → Fin k)),
      (∀ c, c ∈ L ↔ ((∀ u v, u ≠ a → v ≠ a → adj u v = true → c u ≠ c v) ∧ c a ≠ c x)) →
      (∀ c, c ∈ R ↔ (∀ u v, u ≠ a → v ≠ a → adj u v = true → c u ≠ c v)) →
      k * L.card = (k - 1) * R.card := by
    intro L R hL hR
    classical
    have hPupd : ∀ (t : Fin n → Fin k) (j : Fin k),
        (∀ u v, u ≠ a → v ≠ a → adj u v = true → t u ≠ t v) →
        (∀ u v, u ≠ a → v ≠ a → adj u v = true →
          Function.update t a j u ≠ Function.update t a j v) := by
      intro t j h u v hu hv huv
      rw [Function.update_of_ne hu, Function.update_of_ne hv]
      exact h u v hu hv huv
    have hback : ∀ (c t : Fin n → Fin k), Function.update c a (c x) = t →
        c = Function.update t a (c a) := by
      intro c t h
      funext v
      by_cases hv : v = a
      · subst hv
        rw [Function.update_self]
      · rw [Function.update_of_ne hv, ← h, Function.update_of_ne hv]
    have hfwd : ∀ (t : Fin n → Fin k) (j : Fin k), t a = t x →
        Function.update (Function.update t a j) a (Function.update t a j x) = t := by
      intro t j h
      funext v
      by_cases hv : v = a
      · subst hv
        rw [Function.update_self, Function.update_of_ne hxa, h]
      · rw [Function.update_of_ne hv, Function.update_of_ne hv]
    have hinj : ∀ t : Fin n → Fin k, Function.Injective (fun j : Fin k => Function.update t a j) := by
      intro t i j h
      have h1 := congrFun h a
      simpa using h1
    have hR' : R.card = (R.filter (fun c => c a = c x)).card * k := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun c => Function.update c a (c x))
        (t := R.filter (fun c => c a = c x))]
      · apply Finset.sum_const_nat
        intro t ht
        rw [Finset.mem_filter, hR] at ht
        have : R.filter (fun c => Function.update c a (c x) = t) =
            Finset.univ.image (fun j : Fin k => Function.update t a j) := by
          ext c
          simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨_, h⟩
            exact ⟨c a, (hback c t h).symm⟩
          · rintro ⟨j, rfl⟩
            exact ⟨(hR _).2 (hPupd t j ht.1), hfwd t j ht.2⟩
        rw [this, Finset.card_image_of_injective _ (hinj t), Finset.card_univ, Fintype.card_fin]
      · intro c hc
        simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hc ⊢
        rw [Finset.mem_coe] at hc
        rw [hR] at hc ⊢
        refine ⟨?_, ?_⟩
        · intro u v hu hv huv
          rw [Function.update_of_ne hu, Function.update_of_ne hv]
          exact hc u v hu hv huv
        · rw [Function.update_self, Function.update_of_ne hxa]
    have hL' : L.card = (R.filter (fun c => c a = c x)).card * (k - 1) := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun c => Function.update c a (c x))
        (t := R.filter (fun c => c a = c x))]
      · apply Finset.sum_const_nat
        intro t ht
        rw [Finset.mem_filter, hR] at ht
        have : L.filter (fun c => Function.update c a (c x) = t) =
            (Finset.univ.erase (t x)).image (fun j : Fin k => Function.update t a j) := by
          ext c
          simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_erase, Finset.mem_univ,
            and_true]
          constructor
          · rintro ⟨hc, h⟩
            refine ⟨c a, ?_, (hback c t h).symm⟩
            have h2 := ((hL c).1 hc).2
            have h3 := congrFun h x
            rw [Function.update_of_ne hxa] at h3
            rwa [h3] at h2
          · rintro ⟨j, hj, rfl⟩
            refine ⟨(hL _).2 ⟨hPupd t j ht.1, ?_⟩, hfwd t j ht.2⟩
            rw [Function.update_self, Function.update_of_ne hxa]
            exact hj
        rw [this, Finset.card_image_of_injective _ (hinj t),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      · intro c hc
        simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hc ⊢
        rw [Finset.mem_coe] at hc
        rw [hL] at hc
        rw [hR]
        refine ⟨?_, ?_⟩
        · intro u v hu hv huv
          rw [Function.update_of_ne hu, Function.update_of_ne hv]
          exact hc.1 u v hu hv huv
        · rw [Function.update_self, Function.update_of_ne hxa]
    rw [hR', hL']
    ring
  apply key
  · intro c
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    exact hQ c
  · intro c
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
