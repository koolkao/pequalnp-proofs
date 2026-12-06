import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28877

private theorem walk (N : List (List ℕ)) (A : ℕ → Prop)
    (step : ∀ x, A x → ∃ y, y ∈ N.getD x [] ∧ A y)
    (a : ℕ) (ha : A a) :
    ∃ r : ℕ → ℕ, r 0 = a ∧ (∀ i, r (i + 1) ∈ N.getD (r i) []) ∧ ∀ i, A (r i) := by
  choose f hf using step
  let r : ℕ → {x // A x} := Nat.rec ⟨a, ha⟩
    (fun _ x => ⟨f x.val x.property, (hf x.val x.property).2⟩)
  exact ⟨fun i => (r i).val, rfl, fun i => (hf (r i).val (r i).property).1,
    fun i => (r i).property⟩

end PEqualNP.Outside.L_lib_28877

theorem PEqualNP.Outside.L_lib_28877 : ∀ (N : List (List ℕ)) (K : List ℕ) (s t : ℕ),
  let n : ℕ := N.length
  let M : List (List ℕ) :=
    (List.range n).map (fun v =>
      if v ∈ K then ([] : List ℕ) else (N.getD v []).map (fun u => if u ∈ K then n else u)) ++ [[s, t]]
  (∀ w : ℕ, w < n → ∀ u : ℕ, u ∈ N.getD w [] → u < n) →
  s < n → t < n → s ∉ K → t ∉ K →
  (∀ v : ℕ, v ∈ K → ∃ u : ℕ, u ∈ N.getD v [] ∧ u ∈ K) →
  (∃ p q : ℕ → ℕ, p 0 = s ∧ q 0 = t ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) →
  (∃ p q : ℕ → ℕ, p 0 = s ∧ q 0 = t ∧
    (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  classical
  intro N K s t n M bound hs ht hsk htk inside
  rintro ⟨p, q, hp, hq, edges, disj⟩
  let f (x : ℕ) := if x ∈ K then n else x
  have row (x : ℕ) (hx : x < n) (hk : x ∉ K) :
      M.getD x [] = (N.getD x []).map f := by
    dsimp only [M]
    rw [List.getD_eq_getElem _ _ (by simp; omega),
      List.getElem_append_left (by simpa using hx), List.getElem_map, List.getElem_range]
    simp [hk, f]
  have liftWalk (w : ℕ → ℕ) (a : ℕ) (ha : a < n) (hak : a ∉ K) (hw : w 0 = a)
      (edge : ∀ i, w (i + 1) ∈ M.getD (w i) []) :
      ∃ r : ℕ → ℕ, r 0 = a ∧ (∀ i, r (i + 1) ∈ N.getD (r i) []) ∧
        ∀ i, ∃ j, w j = f (r i) := by
    let A (x : ℕ) := x < n ∧ ∃ j, w j = f x
    have step (x : ℕ) (hx : A x) : ∃ y, y ∈ N.getD x [] ∧ A y := by
      obtain ⟨hlt, j, hj⟩ := hx
      by_cases hk : x ∈ K
      · obtain ⟨y, hy, hyk⟩ := inside x hk
        exact ⟨y, hy, bound x hlt y hy, j, by simpa [f, hk, hyk] using hj⟩
      · have he := edge j
        have hjx : w j = x := by simpa [f, hk] using hj
        rw [hjx, row x hlt hk] at he
        obtain ⟨y, hy, heq⟩ := List.mem_map.mp he
        exact ⟨y, hy, bound x hlt y hy, j + 1, heq.symm⟩
    obtain ⟨r, hr, he, hrA⟩ := L_lib_28877.walk N A step a
      ⟨ha, 0, by simpa [f, hak] using hw⟩
    exact ⟨r, hr, he, fun i => (hrA i).2⟩
  obtain ⟨r, hr, er, ar⟩ := liftWalk p s hs hsk hp (fun i => (edges i).1)
  obtain ⟨v, hv, ev, av⟩ := liftWalk q t ht htk hq (fun i => (edges i).2)
  refine ⟨r, v, hr, hv, fun i => ⟨er i, ev i⟩, ?_⟩
  intro i j hij
  obtain ⟨k, hk⟩ := ar i
  obtain ⟨l, hl⟩ := av j
  exact disj k l (hk.trans ((congrArg f hij).trans hl.symm))
