import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3070_aux

theorem charges (H w : Nat → Nat) (k : Nat) (hz : H 0 = 0)
    (steps : ∀ t < k, H (t+1) = H t + 1 ∨ H t = H (t+1) + 1) :
    (∑ q ∈ Finset.range (H k+1), w q) +
      (∑ t ∈ Finset.range k, if H (t+1) < H t then w (H t) + w (H (t+1)) else 0) =
    ∑ t ∈ Finset.range (k+1), w (H t) := by
  induction k with
  | zero => simp [hz]
  | succ k ih =>
    specialize ih (fun t h => steps t (by omega))
    rw [Finset.sum_range_succ (n := k), Finset.sum_range_succ (n := k+1) (f := fun t => w (H t))]
    rcases steps k (by omega) with up | down
    · have hh : ¬ H (k+1) < H k := by omega
      rw [ite_eq_right_iff.mpr (fun h => (hh h).elim), Nat.add_zero, up, Finset.sum_range_succ]
      omega
    · rw [ite_eq_left_iff.mpr (fun h => by omega)]
      rw [down, Finset.sum_range_succ (n := H (k+1)+1)] at ih
      rw [down]
      omega

theorem stepped {α : Type} [DecidableEq α] (A B C D : Finset α)
    (hs : (A \ C).card + (C \ A).card + ((B \ D).card + (D \ B).card) = 1) :
    C.card + D.card = A.card+B.card+1 ∨ A.card+B.card = C.card+D.card+1 := by
  have a := Finset.card_sdiff_add_card_inter A C
  have b := Finset.card_sdiff_add_card_inter C A
  have c := Finset.card_sdiff_add_card_inter B D
  have d := Finset.card_sdiff_add_card_inter D B
  rw [Finset.inter_comm C A] at b
  rw [Finset.inter_comm D B] at d
  omega

end PEqualNP.Outside.L_lib_3070_aux

theorem PEqualNP.Outside.L_lib_3070 :
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ n r : Nat,
  let V := Fin n
  let U := (Finset.univ : Finset V)
  ∀ E : Finset (V × V),
    let adj := fun (v w : V) => (v,w) ∈ E ∨ (w,v) ∈ E
    let clear := fun (I F : Finset V) => ∀ v ∈ F, ∀ w : V, adj v w → w ∈ I
    let cut := ∀ I F : Finset V, F ⊆ I → F.Nonempty → I ≠ U → clear I F →
      r ≤ (I \ F).card
    let dist := fun (S T : Finset V) => (S \ T).card + (T \ S).card
    let valid := fun (I F : Finset V) => F ⊆ I ∧ clear I F
    let walk := fun (k : Nat) (P : Nat → Finset V × Finset V) =>
      P 0 = (∅, ∅) ∧ P k = (U, U) ∧
      (∀ t : Nat, t ≤ k → valid (P t).1 (P t).2) ∧
      ∀ t : Nat, t < k →
        dist (P t).1 (P (t+1)).1 + dist (P t).2 (P (t+1)).2 = 1
    let bag := fun (S : Finset V × Finset V) => (S.1 \ S.2).card
    let g := fun (q : Nat) => if q ≤ r then q else if 2*n-q ≤ r then 2*n-q
      else r + (q+r) % 2
    let cost := fun (p : Nat → Nat) (k : Nat) (P : Nat → Finset V × Finset V) =>
      (Finset.range (k+1)).sum (fun t => p (bag (P t)))
    let base := fun (p : Nat → Nat) => (Finset.range (2*n+1)).sum (fun q => p (g q))
    let h := fun (S : Finset V × Finset V) => S.1.card + S.2.card
    (∀ e ∈ E, e.1 < e.2) → r ≤ n → cut →
    ∀ p : Nat → Nat, Monotone p → ∀ k : Nat, ∀ P : Nat → Finset V × Finset V,
      walk k P →
        base p + (Finset.range k).sum (fun t =>
          if h (P (t+1)) < h (P t) then p (g (h (P t))) + p (g (h (P (t+1))))
          else 0) ≤ cost p k P := by
  classical
  intro n r V U E adj clear cut dist valid walk bag g cost base h _ hr hcut p hp k P hw
  let _ : DecidableEq V := fun _ _ => Classical.propDecidable _
  obtain ⟨hz, hk, hv, hs⟩ := hw
  have hol (t) (ht : t ≤ k) : g (h (P t)) ≤ bag (P t) := by
    obtain ⟨hsub,hclear⟩ := hv t ht
    have hi : (P t).1.card ≤ n := by simpa [V] using Finset.card_le_univ (P t).1
    have hf := Finset.card_le_card hsub
    dsimp only [g,bag,h]
    rw [Finset.card_sdiff_of_subset hsub]
    rcases (P t).2.eq_empty_or_nonempty with he | he
    · rw [he, Finset.card_empty]; split_ifs <;> omega
    by_cases hfull : (P t).1 = U
    · have hh : (P t).1.card = n := by simp [hfull,U,V]
      split_ifs <;> omega
    have hh := hcut _ _ hsub he hfull hclear
    rw [Finset.card_sdiff_of_subset hsub] at hh
    split_ifs <;> omega
  have steps (t) (ht : t < k) : h (P (t+1)) = h (P t)+1 ∨ h (P t) = h (P (t+1))+1 :=
    PEqualNP.Outside.L_lib_3070_aux.stepped _ _ _ _ (hs t ht)
  have H0 : h (P 0) = 0 := by simp [hz,h]
  have Hk : h (P k) = 2*n := by simp [hk,h,U,V]; omega
  have eqn := PEqualNP.Outside.L_lib_3070_aux.charges (fun t => h (P t)) (fun q => p (g q))
    k H0 steps
  rw [Hk] at eqn
  dsimp only [base,cost]
  convert eqn.le.trans (Finset.sum_le_sum (fun t ht => hp (hol t (by
    have := Finset.mem_range.mp ht; omega)))) using 1
  congr! 8
