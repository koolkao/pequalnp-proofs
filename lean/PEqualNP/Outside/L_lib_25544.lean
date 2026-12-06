import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25544

private def paint (b : Bool) (a i : Fin 3) : Fin 3 := if b then a + i else a - i

private def turn (a x : Fin 3) : Bool := decide (x = a + 1)

private theorem recover : ∀ a x y : Fin 3, a ≠ x → a ≠ y → x ≠ y →
    paint (turn a x) a 1 = x ∧ paint (turn a x) a 2 = y := by decide

private theorem agree : ∀ (b e : Bool) (a x : Fin 3),
    (∀ i, paint b a i ≠ paint e x i) → b = e := by decide

private theorem properRow : ∀ (b : Bool) (a i j : Fin 3),
    i ≠ j → paint b a i ≠ paint b a j := by decide

private theorem properCol : ∀ (b : Bool) (a x i : Fin 3),
    a ≠ x → paint b a i ≠ paint b x i := by decide

private theorem origin : ∀ (b : Bool) (a : Fin 3), paint b a 0 = a := by decide

private theorem direction : ∀ (b : Bool) (a : Fin 3), turn (paint b a 0) (paint b a 1) = b := by
  decide

private theorem countColorings (n : ℕ) (adj : Fin n → Fin n → Bool) (hn : 0 < n)
    (conn : ∀ u v : Fin n, Relation.ReflTransGen (fun x y => adj x y = true) u v) :
    (Finset.univ.filter (fun c : Fin n × Fin 3 → Fin 3 => ∀ p q : Fin n × Fin 3,
      ((p.1 = q.1 ∧ p.2 ≠ q.2) ∨ (adj p.1 q.1 = true ∧ p.2 = q.2)) → c p ≠ c q)).card =
    2 * (Finset.univ.filter (fun c : Fin n → Fin 3 => ∀ u v, adj u v = true → c u ≠ c v)).card := by
  let root : Fin n := ⟨0, hn⟩
  let project (c : Fin n × Fin 3 → Fin 3) (u : Fin n) := c (u, 0)
  let sign (c : Fin n × Fin 3 → Fin 3) (u : Fin n) := turn (c (u, 0)) (c (u, 1))
  let liftColor (z : Bool × (Fin n → Fin 3)) (p : Fin n × Fin 3) := paint z.1 (z.2 p.1) p.2
  rw [show 2 = (Finset.univ : Finset Bool).card by decide, ← Finset.card_product]
  apply Finset.card_bij' (fun c _ => (sign c root, project c)) (fun z _ => liftColor z)
  · intro c hc
    have h := (Finset.mem_filter.mp hc).2
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    intro u v huv
    exact h (u, 0) (v, 0) (Or.inr ⟨huv, rfl⟩)
  · intro z hz
    have h := (Finset.mem_filter.mp (Finset.mem_product.mp hz).2).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rintro ⟨u, i⟩ ⟨v, j⟩ (⟨rfl, hij⟩ | ⟨huv, rfl⟩)
    · exact properRow _ _ _ _ hij
    · exact properCol _ _ _ _ (h _ _ huv)
  · intro c hc
    have h := (Finset.mem_filter.mp hc).2
    have row (u : Fin n) (i j : Fin 3) (hij : i ≠ j) :
        c (u, i) ≠ c (u, j) := h _ _ (Or.inl ⟨rfl, hij⟩)
    have atRow (u : Fin n) (i : Fin 3) : paint (sign c u) (project c u) i = c (u, i) := by
      have hh := recover _ _ _ (row u 0 1 (by decide)) (row u 0 2 (by decide)) (row u 1 2 (by decide))
      fin_cases i
      · exact origin _ _
      · exact hh.1
      · exact hh.2
    have along (u v : Fin n) (huv : adj u v = true) : sign c u = sign c v := by
      apply agree _ _ (project c u) (project c v)
      intro i
      rw [atRow, atRow]
      exact h _ _ (Or.inr ⟨huv, rfl⟩)
    have constant (v : Fin n) : sign c root = sign c v := by
      induction conn root v with
      | refl => rfl
      | tail _ edge ih => exact ih.trans (along _ _ edge)
    funext ⟨v, i⟩
    change paint (sign c root) (project c v) i = c (v, i)
    rw [constant v, atRow]
  · intro z _
    apply Prod.ext
    · exact direction z.1 (z.2 root)
    · funext u
      exact origin z.1 (z.2 u)

end PEqualNP.Outside.L_lib_25544

theorem PEqualNP.Outside.L_lib_25544 : ∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
  (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) → 0 < n →
  (∀ u v : Fin n, Relation.ReflTransGen (fun x y => adj x y = true) u v) →
  (Finset.univ.filter (fun c : Fin n × Fin 3 → Fin 3 => ∀ p q : Fin n × Fin 3,
      ((p.1 = q.1 ∧ p.2 ≠ q.2) ∨ (adj p.1 q.1 = true ∧ p.2 = q.2)) → c p ≠ c q)).card =
    2 * (Finset.univ.filter (fun c : Fin n → Fin 3 => ∀ u v, adj u v = true → c u ≠ c v)).card := by
  intro n adj _ _ hn conn
  exact L_lib_25544.countColorings n adj hn conn
