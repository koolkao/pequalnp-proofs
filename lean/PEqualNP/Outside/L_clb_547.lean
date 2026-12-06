import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_547

private theorem moments {α K : Type} [DecidableEq α] [Field K]
    (a : α → K) (ha : Function.Injective a) (s : Finset α) (w : α → K)
    (h : ∀ j < s.card, ∑ i ∈ s, w i * a i ^ j = 0) :
    ∀ i ∈ s, w i = 0 := by
  induction s using Finset.induction_on generalizing w with
  | empty => simp
  | @insert b s hb ih =>
    simp only [Finset.card_insert_of_notMem hb, Finset.sum_insert hb] at h
    have small : ∀ i ∈ s, w i * (a i - a b) = 0 := by
      apply ih (fun i => w i * (a i - a b))
      intro j hj
      have h₀ := h j (by omega)
      have h₁ := h (j+1) (by omega)
      calc
        ∑ i ∈ s, w i * (a i - a b) * a i ^ j =
            ∑ i ∈ s, (w i * a i ^ (j+1) - w i * a i ^ j * a b) := by
              apply Finset.sum_congr rfl
              intro i _
              ring
        _ = 0 := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
          rw [pow_succ] at h₁
          linear_combination h₁ - a b * h₀
    have hw : ∀ i ∈ s, w i = 0 := by
      intro i hi
      exact (mul_eq_zero.mp (small i hi)).resolve_right
        (sub_ne_zero.mpr (fun he => hb (ha he ▸ hi)))
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · have hz := h 0 (by omega)
      simpa [Finset.sum_eq_zero hw] using hz
    · exact hw i hi

private theorem cardDiff {α : Type} [DecidableEq α] (x y z : Finset α) :
    (x \ z).card ≤ (x \ y).card + (y \ z).card := by
  apply le_trans (Finset.card_le_card (t := (x \ y) ∪ (y \ z)) ?_) (Finset.card_union_le _ _)
  intro k
  simp only [Finset.mem_sdiff, Finset.mem_union]
  tauto

private def msg {n : ℕ} (D P : ℕ) (x : Finset (Fin n)) (s : Fin (2 * D)) : ℕ :=
  (∑ k ∈ x, ((k : ℕ) + 1) ^ ((s : ℕ) + 1)) % P

private theorem uniqueSet {n D P : ℕ} (hp : Nat.Prime P) (hn : n < P)
    (x y z : Finset (Fin n))
    (hx : (x \ y).card + (y \ x).card ≤ D)
    (hz : (z \ y).card + (y \ z).card ≤ D)
    (hm : msg D P x = msg D P z) : x = z := by
  classical
  let : Fact P.Prime := ⟨hp⟩
  let a (k : Fin n) : ZMod P := ((k.val + 1 : ℕ) : ZMod P)
  have hval (k : Fin n) : (a k).val = k.val + 1 := by
    dsimp only [a]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have ha : Function.Injective a := by
    intro i j hij
    apply Fin.ext
    have he := congrArg ZMod.val hij
    simp only [hval] at he
    omega
  have hne (i : Fin n) : a i ≠ 0 := by
    intro he
    have hv := hval i
    rw [he, ZMod.val_zero] at hv
    omega
  let A := x \ z
  let B := z \ x
  have hd : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro k hk hb
    exact (Finset.mem_sdiff.mp hk).2 (Finset.mem_sdiff.mp hb).1
  have hc : (A ∪ B).card ≤ 2 * D := by
    have h₁ := cardDiff x y z
    have h₂ := cardDiff z y x
    have h₃ := Finset.card_union_le A B
    dsimp [A, B] at *
    omega
  have sums (j : ℕ) (hj : j < 2 * D) :
      ∑ k ∈ A, a k ^ (j+1) = ∑ k ∈ B, a k ^ (j+1) := by
    have hm' := congrFun hm (⟨j, hj⟩ : Fin (2 * D))
    have he := (ZMod.natCast_eq_natCast_iff _ _ P).mpr hm'
    change ((∑ k ∈ x, (k.val+1)^(j+1) : ℕ) : ZMod P) =
      ((∑ k ∈ z, (k.val+1)^(j+1) : ℕ) : ZMod P) at he
    push_cast at he
    let f (k : Fin n) := a k ^ (j+1)
    have he' : ∑ k ∈ x, f k = ∑ k ∈ z, f k := by simpa [f, a] using he
    have splitSum (u v : Finset (Fin n)) :
        ∑ k ∈ u \ v, f k + ∑ k ∈ u ∩ v, f k = ∑ k ∈ u, f k := by
      rw [← Finset.sum_union, Finset.sdiff_union_inter]
      apply Finset.disjoint_left.mpr
      intro i hi hi'
      exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_inter.mp hi').2
    have h₁ := splitSum x z
    have h₂ := splitSum z x
    rw [Finset.inter_comm z x] at h₂
    change ∑ k ∈ x \ z, f k = ∑ k ∈ z \ x, f k
    linear_combination h₁ - h₂ + he'
  let w (k : Fin n) := if k ∈ A then a k else -a k
  have hw := moments a ha (A ∪ B) w (by
    intro j hj
    rw [Finset.sum_union hd]
    have hA : ∑ k ∈ A, w k * a k ^ j = ∑ k ∈ A, a k ^ (j+1) := by
      apply Finset.sum_congr rfl
      intro k hk
      simp [w, hk, pow_succ']
    have hB : ∑ k ∈ B, w k * a k ^ j = -(∑ k ∈ B, a k ^ (j+1)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      have hk' : k ∉ A := fun h => Finset.disjoint_left.mp hd h hk
      simp [w, hk', pow_succ', mul_comm]
    rw [hA, hB, sums j (lt_of_lt_of_le hj hc), add_neg_cancel])
  ext k
  by_contra h
  have hk : k ∈ A ∪ B := by
    simp only [A, B, Finset.mem_union, Finset.mem_sdiff]
    tauto
  have he := hw k hk
  by_cases hA : k ∈ A <;> simp [w, hA, hne] at he

end PEqualNP.Outside.L_clb_547

theorem PEqualNP.Outside.L_clb_547 : ∀ (n D P : ℕ), Nat.Prime P → n < P →
  ∃ dec : Finset (Fin n) → (Fin (2 * D) → ℕ) → Finset (Fin n),
    ∀ x y : Finset (Fin n), (x \ y).card + (y \ x).card ≤ D →
      dec y (fun s : Fin (2 * D) => (∑ k ∈ x, ((k : ℕ) + 1) ^ ((s : ℕ) + 1)) % P) = x := by
  classical
  intro n D P hp hn
  let good (y : Finset (Fin n)) (m : Fin (2 * D) → ℕ) (z : Finset (Fin n)) :=
    (z \ y).card + (y \ z).card ≤ D ∧ L_clb_547.msg D P z = m
  refine ⟨fun y m => if h : ∃ z, good y m z then h.choose else ∅, ?_⟩
  intro x y hx
  change (if h : ∃ z, good y (L_clb_547.msg D P x) z then h.choose else ∅) = x
  have h : ∃ z, good y (L_clb_547.msg D P x) z := ⟨x, hx, rfl⟩
  rw [dite_eq_left h]
  exact L_clb_547.uniqueSet hp hn _ y x h.choose_spec.1 hx h.choose_spec.2
