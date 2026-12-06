import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25545

private theorem colour : ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (L : Fin n → Finset (Fin 3)),
  (∀ v, (L v).card ≤ 2) →
  let cnf : (Fin n → Finset (Fin 3)) → List (List ((Fin n × Fin 3) × Bool)) := fun A =>
    (List.finRange n).flatMap (fun v =>
      ((List.finRange 3).filter (fun a => a ∉ A v)).map (fun a => [((v, a), false)]) ++
      (List.finRange 3).flatMap (fun a =>
        ((List.finRange 3).filter (fun b => a < b ∧ a ∈ A v ∧ b ∈ A v)).map
          (fun b => [((v, a), false), ((v, b), false)])) ++
      [((List.finRange 3).filter (fun a => a ∈ A v)).map (fun a => ((v, a), true))]) ++
    (List.finRange n).flatMap (fun u => (List.finRange n).flatMap (fun v =>
      if adj u v = true then (List.finRange 3).map (fun a => [((u, a), false), ((v, a), false)])
      else []));
  let sat : List (List ((Fin n × Fin 3) × Bool)) → Prop := fun F =>
    ∃ σ : Fin n × Fin 3 → Bool, ∀ C ∈ F, ∃ l ∈ C, σ l.1 = l.2;
  (∀ C ∈ cnf L, C.length ≤ 2) ∧
  ((∃ c : Fin n → Fin 3, (∀ v, c v ∈ L v) ∧ ∀ u v, adj u v = true → c u ≠ c v) ↔ sat (cnf L)) := by
  intro n adj L hcard cnf sat
  classical
  have memC (C : List ((Fin n × Fin 3) × Bool)) := Iff.rfl (a := C ∈ cnf L)
  conv at memC =>
    intro C
    rhs
    simp [cnf, List.mem_finRange, List.mem_flatMap, List.mem_map, apply_ite]
  constructor
  · intro C hC
    rcases (memC C).mp hC with ⟨v, h | h | rfl⟩ | ⟨u, v, _, a, rfl⟩
    · obtain ⟨a, _, rfl⟩ := h
      simp
    · obtain ⟨a, b, _, rfl⟩ := h
      simp
    · let xs := (List.finRange 3).filter (fun a => decide (a ∈ L v))
      have hx : xs.toFinset = L v := by ext; simp [xs]
      simpa only [List.length_map] using
        (List.toFinset_card_of_nodup ((List.nodup_finRange 3).filter _)).symm.le.trans
          (show xs.toFinset.card ≤ 2 by rw [hx]; exact hcard v)
    · simp
  constructor
  · rintro ⟨c, hc, he⟩
    refine ⟨fun p => decide (c p.1 = p.2), ?_⟩
    intro C hC
    rcases (memC C).mp hC with ⟨v, h | h | rfl⟩ | ⟨u, v, huv, a, rfl⟩
    · obtain ⟨a, ha, rfl⟩ := h
      have hh : c v ≠ a := fun e => ha (e ▸ hc v)
      exact ⟨_, List.mem_singleton_self _, by simpa using hh⟩
    · obtain ⟨a, b, ⟨hab, _, _⟩, rfl⟩ := h
      by_cases e : c v = a
      · exact ⟨((v,b),false), by simp, by simp [e, hab.ne]⟩
      · exact ⟨((v,a),false), by simp, by simp [e]⟩
    · exact ⟨((v,c v),true), by simp [List.mem_map, List.mem_finRange, hc], by simp⟩
    · by_cases e : c u = a
      · have hv : c v ≠ a := fun h => he u v huv (e.trans h.symm)
        exact ⟨((v,a),false), by simp, by simp [hv]⟩
      · exact ⟨((u,a),false), by simp, by simp [e]⟩
  · rintro ⟨σ, hs⟩
    have pick (v : Fin n) : ∃ a ∈ L v, σ (v,a) = true := by
      obtain ⟨l, hl, ht⟩ := hs _ ((memC _).mpr (.inl ⟨v, .inr (.inr rfl)⟩))
      simp [List.mem_map, List.mem_finRange] at hl
      obtain ⟨a, ha, rfl⟩ := hl
      exact ⟨a, ha, ht⟩
    choose c hc ht using pick
    refine ⟨c, hc, ?_⟩
    intro u v huv eqc
    obtain ⟨l, hl, hs'⟩ := hs _ ((memC _).mpr (.inr ⟨u,v,huv,c u,rfl⟩))
    simp at hl
    rcases hl with rfl | rfl
    · simp [ht] at hs'
    · simp [eqc, ht] at hs'


private theorem lenBlocks {α : Type} {k : ℕ} (f : Fin k → List α) :
    ((List.finRange k).flatMap f).length = ∑ v, (f v).length := by
  rw [List.length_flatMap, ← List.ofFn_eq_map, List.sum_ofFn]

private theorem vertexBound : ∀ A : Finset (Fin 3),
    ((List.finRange 3).filter (fun a => decide (a ∉ A))).length +
      (∑ a : Fin 3, ((List.finRange 3).filter (fun b => decide (a < b ∧ a ∈ A ∧ b ∈ A))).length) +
      1 ≤ 6 := by decide

end PEqualNP.Outside.L_lib_25545

theorem PEqualNP.Outside.L_lib_25545 : ∀ (n m : ℕ) (adj : Fin n → Fin n → Bool) (F : Fin m → Fin n → Finset (Fin 3)),
  (∀ i v, (F i v).card ≤ 2) →
  ((∃ c : Fin n → Fin 3, ∀ u v, adj u v = true → c u ≠ c v) →
    ∃ i, ∃ c : Fin n → Fin 3, (∀ v, c v ∈ F i v) ∧ ∀ u v, adj u v = true → c u ≠ c v) →
  let cnf : (Fin n → Finset (Fin 3)) → List (List ((Fin n × Fin 3) × Bool)) := fun A =>
    (List.finRange n).flatMap (fun v =>
      ((List.finRange 3).filter (fun a => a ∉ A v)).map (fun a => [((v, a), false)]) ++
      (List.finRange 3).flatMap (fun a =>
        ((List.finRange 3).filter (fun b => a < b ∧ a ∈ A v ∧ b ∈ A v)).map
          (fun b => [((v, a), false), ((v, b), false)])) ++
      [((List.finRange 3).filter (fun a => a ∈ A v)).map (fun a => ((v, a), true))]) ++
    (List.finRange n).flatMap (fun u => (List.finRange n).flatMap (fun v =>
      if adj u v = true then (List.finRange 3).map (fun a => [((u, a), false), ((v, a), false)])
      else []));
  let sat : List (List ((Fin n × Fin 3) × Bool)) → Prop := fun F =>
    ∃ σ : Fin n × Fin 3 → Bool, ∀ C ∈ F, ∃ l ∈ C, σ l.1 = l.2;
  ((∃ c : Fin n → Fin 3, ∀ u v, adj u v = true → c u ≠ c v) ↔ ∃ i, sat (cnf (F i))) ∧
  ∀ i, (cnf (F i)).length ≤
    6 * n + 3 * (Finset.univ.filter (fun p : Fin n × Fin n => adj p.1 p.2 = true)).card := by
  intro n m adj F hc hcover cnf sat
  have hi (i : Fin m) := (PEqualNP.Outside.L_lib_25545.colour n adj (F i) (hc i)).2
  constructor
  · constructor
    · intro h
      obtain ⟨i, h⟩ := hcover h
      exact ⟨i, (hi i).mp h⟩
    · rintro ⟨i, h⟩
      obtain ⟨c, _, he⟩ := (hi i).mpr h
      exact ⟨c, he⟩
  intro i
  simp only [cnf, List.length_append, PEqualNP.Outside.L_lib_25545.lenBlocks, List.length_map,
    List.length_cons, List.length_nil]
  apply Nat.add_le_add
  · calc
      _ ≤ ∑ _v : Fin n, 6 :=
        Finset.sum_le_sum fun v _ => PEqualNP.Outside.L_lib_25545.vertexBound (F i v)
      _ = _ := by simp [Nat.mul_comm]
  · rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro u _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro v _
    by_cases h : adj u v = true <;> simp [h]

