import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25540

private theorem third : ∀ a b : Fin 3, ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by decide

private theorem forced : ∀ a b x y : Fin 3, a ≠ b → x ≠ a → x ≠ b →
    y ≠ a → y ≠ b → x = y := by decide

end PEqualNP.Outside.L_lib_25540

theorem PEqualNP.Outside.L_lib_25540 : ∀ (m : ℕ) (d : Fin 3 × Fin 3 × Fin (m + 1) → Fin 3),
  let A : Fin 3 × Fin 3 × Fin (m + 1) → Fin 3 × Fin 3 × Fin (m + 1) → Bool := fun x y =>
    decide ((x.1 ≠ y.1 ∧ x.2.1 ≠ y.2.1) ∨
      (x = (0, 0, 0) ∧ y = (0, 1, 0)) ∨ (x = (0, 1, 0) ∧ y = (0, 0, 0)))
  let c : Fin 3 × Fin 3 × Fin (m + 1) → Fin 3 := fun x => x.1;
  (∀ x y, A x y = true → d x = d y → c x = c y) →
  (∃ σ : Equiv.Perm (Fin 3), d = fun x => σ (c x)) ∨ (∀ x y, A x y = true → d x ≠ d y) := by
  intro m d A c h
  have cross (i j p q : Fin 3) (s t : Fin (m + 1)) (hi : i ≠ j) (hp : p ≠ q) :
      d (i, p, s) ≠ d (j, q, t) := by
    intro he
    exact hi (h _ _ (by simp [A, hi, hp]) he)
  by_cases same : d (0, 0, 0) = d (0, 1, 0)
  · left
    let f (i : Fin 3) := d (i, 0, 0)
    have avoid (i p : Fin 3) (s : Fin (m + 1)) (hi : i ≠ 0) :
        d (i, p, s) ≠ f 0 := by
      by_cases hp : p = 0
      · subst p
        change d (i, 0, s) ≠ d (0, 0, 0)
        rw [same]
        exact cross _ _ _ _ _ _ hi (by decide)
      · exact cross _ _ _ _ _ _ hi hp
    have row (i j p : Fin 3) (s : Fin (m + 1)) (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) :
        d (i, p, s) = f i := by
      obtain ⟨q, hqp, hq0⟩ := L_lib_25540.third p 0
      exact L_lib_25540.forced (f 0) (d (j, q, 0)) _ _ (avoid j q 0 hj).symm
        (avoid i p s hi) (cross _ _ _ _ _ _ hij hqp.symm)
        (avoid i 0 0 hi) (cross _ _ _ _ _ _ hij hq0.symm)
    have one := fun p s => row 1 2 p s (by decide) (by decide) (by decide)
    have two := fun p s => row 2 1 p s (by decide) (by decide) (by decide)
    have distinct : f 1 ≠ f 2 := by
      rw [← two 1 0]
      exact cross _ _ _ _ _ _ (by decide) (by decide)
    have inj : Function.Injective f := by
      have h1 := avoid 1 0 0 (by decide)
      have h2 := avoid 2 0 0 (by decide)
      change f 1 ≠ f 0 at h1
      change f 2 ≠ f 0 at h2
      intro i j
      fin_cases i <;> fin_cases j <;> first | exact fun _ => rfl | exact fun he => False.elim (h1 he) | exact fun he => False.elim (h1 he.symm) | exact fun he => False.elim (h2 he) | exact fun he => False.elim (h2 he.symm) | exact fun he => False.elim (distinct he) | exact fun he => False.elim (distinct he.symm)
    refine ⟨Equiv.ofBijective f ((Finite.injective_iff_bijective).mp inj), ?_⟩
    funext ⟨i, p, s⟩
    change d (i, p, s) = f i
    fin_cases i
    · obtain ⟨q, hp, _⟩ := L_lib_25540.third p p
      apply L_lib_25540.forced (f 1) (f 2) _ _ distinct
      · rw [← one q 0]
        exact cross _ _ _ _ _ _ (by decide) hp.symm
      · rw [← two q 0]
        exact cross _ _ _ _ _ _ (by decide) hp.symm
      · exact inj.ne (by decide)
      · exact inj.ne (by decide)
    · exact one p s
    · exact two p s
  · right
    intro x y hA he
    have hc := h x y hA he
    change x.1 = y.1 at hc
    change decide _ = true at hA
    rcases of_decide_eq_true hA with hxy | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hxy.1 hc
    · exact same he
    · exact same he.symm
