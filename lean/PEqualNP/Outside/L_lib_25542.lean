import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25542

theorem align (p q i j : Fin 3) (h : p = q ↔ i = j) :
    ∃ e : Equiv.Perm (Fin 3), e p = i ∧ e q = j := by
  let t := Equiv.swap p i
  refine ⟨t.trans (Equiv.swap (t q) j), ?_, ?_⟩
  · change Equiv.swap (t q) j (t p) = i
    have ht : t p = i := Equiv.swap_apply_left p i
    rw [ht]
    by_cases hp : p = q
    · subst q
      simp [ht, h.mp rfl]
    · have hq : i ≠ t q := fun he => hp (t.injective (ht.trans he))
      exact Equiv.swap_apply_of_ne_of_ne hq (fun he => hp (h.mpr he))
  · exact Equiv.swap_apply_left _ _

def Coherent {n : ℕ} (P : (Fin n → Fin 3) → Prop) (S : Finset (Fin n)) :=
  ∀ c d, P c → P d → ∃ e : Equiv.Perm (Fin 3), ∀ w ∈ S, d w = e (c w)

theorem maximal {n : ℕ} {C : Finset (Fin n) → Prop} {S : Finset (Fin n)} (hS : C S) :
    ∃ B, (C B ∧ ∀ T, C T → B ⊆ T → T = B) ∧ S ⊆ B := by
  classical
  let F := Finset.univ.filter (fun T => C T ∧ S ⊆ T)
  have mem (T) : T ∈ F ↔ C T ∧ S ⊆ T := by simp [F]
  obtain ⟨B, hB, hm⟩ := F.exists_max_image Finset.card ⟨S, (mem S).2 ⟨hS, le_rfl⟩⟩
  obtain ⟨hb, hs⟩ := (mem B).1 hB
  refine ⟨B, ⟨hb, ?_⟩, hs⟩
  intro T ht hbt
  exact (Finset.eq_of_subset_of_card_le hbt (hm T ((mem T).2 ⟨ht, hs.trans hbt⟩))).symm

theorem edge_pair {n : ℕ} {adj : Fin n → Fin n → Bool} {u v} (huv : adj u v = true) :
    Coherent (fun c => ∀ x y, adj x y = true → c x ≠ c y) {u, v} := by
  intro c d hc hd
  obtain ⟨e, he, hf⟩ := align (c u) (c v) (d u) (d v)
    (iff_of_false (hc u v huv) (hd u v huv))
  refine ⟨e, ?_⟩
  intro w hw
  rcases Finset.mem_insert.mp hw with h | h
  · exact h ▸ he.symm
  · exact (Finset.mem_singleton.mp h) ▸ hf.symm

end PEqualNP.Outside.L_lib_25542

theorem PEqualNP.Outside.L_lib_25542 : ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (c₀ : Fin n → Fin 3),
  (∀ x y, adj x y = adj y x) → (∀ x, adj x x = false) →
  let P := fun c : Fin n → Fin 3 => ∀ x y, adj x y = true → c x ≠ c y
  let Coh := fun S : Finset (Fin n) =>
    ∀ c c' : Fin n → Fin 3, P c → P c' → ∃ π : Equiv.Perm (Fin 3), ∀ w ∈ S, c' w = π (c w)
  let Blk := fun B : Finset (Fin n) => Coh B ∧ ∀ S : Finset (Fin n), Coh S → B ⊆ S → S = B;
  P c₀ →
  ∀ d : Fin n → Fin 3,
    P d ↔ ∀ B : Finset (Fin n), Blk B → ∃ π : Equiv.Perm (Fin 3), ∀ w ∈ B, d w = π (c₀ w) := by
  intro n adj c₀ _ _ P Coh Blk hc₀ d
  constructor
  · intro hd B hB
    exact hB.1 c₀ d hc₀ hd
  · intro h x y hxy
    have hpair : Coh {x, y} := L_lib_25542.edge_pair hxy
    obtain ⟨B, hB, hsub⟩ := L_lib_25542.maximal (C := Coh) hpair
    obtain ⟨e, he⟩ := h B hB
    rw [he x (hsub (by simp)), he y (hsub (by simp))]
    exact e.injective.ne (hc₀ x y hxy)
