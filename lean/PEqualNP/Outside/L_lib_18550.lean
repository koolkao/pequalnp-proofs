import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_18550_aux

private theorem split_sum {n : ℕ} (adj : Fin n → Fin n → Bool)
    (c : Fin n → ZMod 3) (proper : ∀ u v, adj u v = true → c v ≠ c u)
    (u : Fin n) (F : ZMod 3 → ℤ) :
    (Finset.univ.filter (fun v => adj u v = true)).sum (fun v => F (c v)) =
      ((Finset.univ.filter (fun v => adj u v = true ∧ c v = c u + 1)).card : ℤ) * F (c u + 1) +
      ((Finset.univ.filter (fun v => adj u v = true ∧ c v = c u + 2)).card : ℤ) * F (c u + 2) := by
  let neighbors := Finset.univ.filter (fun v => adj u v = true)
  have colors : ∀ x y : ZMod 3, y ≠ x → y = x + 1 ∨ y = x + 2 := by decide
  have distinct : ∀ x : ZMod 3, x + 1 ≠ x + 2 := by decide
  calc
    _ = neighbors.sum (fun v =>
        (if c v = c u + 1 then F (c u + 1) else 0) +
        (if c v = c u + 2 then F (c u + 2) else 0)) := by
      apply Finset.sum_congr rfl
      intro v hv
      obtain hp | hm := colors _ _ (proper u v (Finset.mem_filter.mp hv).2)
      · simp [hp, distinct]
      · simp [hm, (distinct (c u)).symm]
    _ = _ := by
      simp [Finset.sum_add_distrib, ← Finset.sum_filter, neighbors, Finset.filter_filter]

private def a (x : ZMod 3) : ℤ := if x = 0 then 2 else -1

private def b (x : ZMod 3) : ℤ := if x = 0 then 0 else if x = 1 then 1 else -1

private theorem norm_formula (x : ZMod 3) (p m t : ℤ) :
    let A := p * a (x + 1) + m * a (x + 2)
    let B := p * b (x + 1) + m * b (x + 2)
    (2 * A + t * a x) * (2 * A + t * a x) +
      3 * (2 * B + t * b x) * (2 * B + t * b x) =
      12 * (p - m) * (p - m) + 4 * (t - (p + m)) * (t - (p + m)) := by
  have cases3 : ∀ y : ZMod 3, y = 0 ∨ y = 1 ∨ y = 2 := by decide
  rcases cases3 x with rfl | rfl | rfl <;>
    simp (config := { decide := true }) [a, b] <;> ring

end PEqualNP.Outside.L_lib_18550_aux

theorem PEqualNP.Outside.L_lib_18550 :
let u1 : ZMod 3 → ℤ := fun x => if x = 0 then 2 else -1;
let u2 : ZMod 3 → ℤ := fun x => if x = 0 then 0 else if x = 1 then 1 else -1;
∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (c : Fin n → ZMod 3) (s : ℤ),
  (∀ u v : Fin n, adj u v = true → c v ≠ c u) →
  let deg : Fin n → ℤ := fun u => ((Finset.univ.filter (fun v : Fin n => adj u v = true)).card : ℤ);
  let dP : Fin n → ℤ := fun u => ((Finset.univ.filter (fun v : Fin n => adj u v = true ∧ c v = c u + 1)).card : ℤ);
  let dM : Fin n → ℤ := fun u => ((Finset.univ.filter (fun v : Fin n => adj u v = true ∧ c v = c u + 2)).card : ℤ);
  let S1 : Fin n → ℤ := fun u => (Finset.univ.filter (fun v : Fin n => adj u v = true)).sum (fun v => u1 (c v));
  let S2 : Fin n → ℤ := fun u => (Finset.univ.filter (fun v : Fin n => adj u v = true)).sum (fun v => u2 (c v));
  let nrm : Fin n → ℤ → ℤ := fun u t => (2 * S1 u + t * u1 (c u)) * (2 * S1 u + t * u1 (c u)) + 3 * (2 * S2 u + t * u2 (c u)) * (2 * S2 u + t * u2 (c u));
  (∀ u : Fin n, nrm u (deg u) = 12 * (dP u - dM u) * (dP u - dM u) ∧ nrm u s = nrm u (deg u) + 4 * (s - deg u) * (s - deg u)) ∧
  ((Finset.univ : Finset (Fin n)).sum (fun u => nrm u s) =
    (Finset.univ : Finset (Fin n)).sum (fun u => nrm u (deg u)) + 4 * (Finset.univ : Finset (Fin n)).sum (fun u => (s - deg u) * (s - deg u))) ∧
  ((Finset.univ : Finset (Fin n)).sum (fun u => nrm u (deg u)) ≤ (Finset.univ : Finset (Fin n)).sum (fun u => nrm u s)) ∧
  ((∃ u : Fin n, deg u ≠ s) → (Finset.univ : Finset (Fin n)).sum (fun u => nrm u (deg u)) < (Finset.univ : Finset (Fin n)).sum (fun u => nrm u s)) := by
  intro u1 u2 n adj c s proper deg dP dM S1 S2 nrm
  have hd (u : Fin n) : deg u = dP u + dM u := by
    simpa [deg, dP, dM] using L_lib_18550_aux.split_sum adj c proper u (fun _ => 1)
  have formula (u : Fin n) (t : ℤ) :
      nrm u t = 12 * (dP u - dM u) * (dP u - dM u) +
        4 * (t - deg u) * (t - deg u) := by
    have h1 := L_lib_18550_aux.split_sum adj c proper u u1
    have h2 := L_lib_18550_aux.split_sum adj c proper u u2
    change S1 u = dP u * u1 (c u + 1) + dM u * u1 (c u + 2) at h1
    change S2 u = dP u * u2 (c u + 1) + dM u * u2 (c u + 2) at h2
    dsimp only [nrm]
    rw [h1, h2, hd]
    exact L_lib_18550_aux.norm_formula (c u) (dP u) (dM u) t
  have atDeg (u : Fin n) : nrm u (deg u) = 12 * (dP u - dM u) * (dP u - dM u) := by
    simpa using formula u (deg u)
  have shift (u : Fin n) : nrm u s = nrm u (deg u) + 4 * ((s - deg u) * (s - deg u)) := by
    rw [atDeg, ← mul_assoc, formula]
  have leVertex (u : Fin n) : nrm u (deg u) ≤ nrm u s := by
    rw [shift]
    have := mul_self_nonneg (s - deg u)
    omega
  refine ⟨fun u => ⟨atDeg u, by simpa only [mul_assoc] using shift u⟩, ?_,
    Finset.sum_le_sum (fun u _ => leVertex u), ?_⟩
  · simp only [shift, Finset.sum_add_distrib, Finset.mul_sum]
  · rintro ⟨u, hu⟩
    apply Finset.sum_lt_sum (fun v _ => leVertex v)
    refine ⟨u, Finset.mem_univ _, ?_⟩
    rw [shift]
    have hpos := mul_self_pos.mpr (sub_ne_zero.mpr (Ne.symm hu))
    omega
