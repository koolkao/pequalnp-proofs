import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_633

private theorem decode (a b : ℕ) (P Q : Prop) [Decidable P] [Decidable Q]
    (h : 2 * a + (if P then 1 else 0) = 2 * b + (if Q then 1 else 0)) :
    a = b ∧ (P ↔ Q) := by
  split_ifs at h <;> first | exact ⟨by omega, by tauto⟩ | omega

end PEqualNP.Outside.L_clb_633

theorem PEqualNP.Outside.L_clb_633 : ∀ (n l g L : ℕ) (A B : Fin L → Finset (Finset (Fin n))) (i : Fin L → Fin n),
  (∀ x y : Finset (Fin n), x.card = l → y.card = l + g → x ⊆ y → ∃ k : Fin L, x ∈ A k ∧ y ∈ B k) →
  (∀ k : Fin L, ∀ x ∈ A k, ∀ y ∈ B k, x.card = l → y.card = l + g → (x \ y).card = 1 →
    i k ∈ x ∧ i k ∉ y) →
  ∃ c : Finset (Fin n) × Finset (Fin n) → ℕ,
    (∀ p : Finset (Fin n) × Finset (Fin n), p.1.card = l → p.2.card = l + g → p.1 ⊆ p.2 → c p < 2 * L) ∧
    ∀ p q : Finset (Fin n) × Finset (Fin n),
      p.1.card = l → p.2.card = l + g → p.1 ⊆ p.2 →
      q.1.card = l → q.2.card = l + g → q.1 ⊆ q.2 →
      ((p.1 \ q.2).card = 1 ∨ (q.1 \ p.2).card = 1) → c p ≠ c q := by
  classical
  intro n l g L A B i cover cross
  let covered (p : Finset (Fin n) × Finset (Fin n)) :=
    ∃ k, p.1 ∈ A k ∧ p.2 ∈ B k
  let c (p : Finset (Fin n) × Finset (Fin n)) : ℕ :=
    if h : covered p then 2 * h.choose.val + (if i h.choose ∈ p.1 then 1 else 0)
    else 0
  refine ⟨c, ?_, ?_⟩
  · intro p hx hy hs
    have hp : covered p := cover _ _ hx hy hs
    simp only [c, dite_eq_left hp]
    have hk := hp.choose.isLt
    split <;> omega
  · intro p q hpx hpy hps hqx hqy hqs hc he
    have hp : covered p := cover _ _ hpx hpy hps
    have hq : covered q := cover _ _ hqx hqy hqs
    simp only [c, dite_eq_left hp, dite_eq_left hq] at he
    obtain ⟨hv, hb⟩ := L_clb_633.decode _ _ _ _ he
    have hk : hp.choose = hq.choose := Fin.ext hv
    obtain ⟨hpa, hpb⟩ := hp.choose_spec
    obtain ⟨hqa, hqb⟩ := hq.choose_spec
    rw [hk] at hpa hpb hb
    rcases hc with hc | hc
    · obtain ⟨hi, ho⟩ := cross _ _ hpa _ hqb hpx hqy hc
      exact ho (hqs (hb.mp hi))
    · obtain ⟨hi, ho⟩ := cross _ _ hqa _ hpb hqx hpy hc
      exact ho (hps (hb.mpr hi))
