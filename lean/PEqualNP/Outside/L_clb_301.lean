import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_301

private def edges : Nat → List (Nat × Nat)
  | 0 => []
  | n + 1 => edges n ++ (List.range (2 * (n / 2))).map (fun a => (a, n))

private theorem memEdges (n a b : Nat) :
    (a, b) ∈ edges n ↔ a / 2 < b / 2 ∧ b < n := by
  induction n with
  | zero => simp [edges]
  | succ n ih =>
    simp only [edges, List.mem_append, ih, List.mem_map, List.mem_range,
      Prod.mk.injEq]
    constructor
    · rintro (h | ⟨x, hx, rfl, rfl⟩) <;> omega
    · rintro ⟨h, hb⟩
      by_cases e : b = n
      · exact Or.inr ⟨a, by omega, rfl, e.symm⟩
      · exact Or.inl ⟨h, by omega⟩

private theorem distinctEdges (n : Nat) : (edges n).Nodup := by
  induction n with
  | zero => simp [edges]
  | succ n ih =>
    apply List.nodup_append.mpr
    refine ⟨ih, List.Nodup.map (fun _ _ h => congrArg Prod.fst h) List.nodup_range, ?_⟩
    rintro ⟨a, b⟩ hab _ h rfl
    obtain ⟨x, _, e⟩ := List.mem_map.mp h
    have := (memEdges n a b).mp hab
    have he : n = b := congrArg Prod.snd e
    omega

private theorem countEdges (k : Nat) :
    (edges (k + 1)).length = k * (k - 1) / 2 + k / 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [edges, List.length_append, List.length_map, List.length_range, ih]
    cases k with
    | zero => decide
    | succ t =>
      simp only [Nat.succ_sub_one, Nat.succ_mul, Nat.mul_succ]
      omega

private theorem orderedMem (u v n : Nat) (hu : u < n) (hv : v < n) :
    (min u v, max u v) ∈ edges n ↔ u / 2 ≠ v / 2 := by
  rw [memEdges]
  rcases le_total u v with h | h
  · rw [min_eq_left h, max_eq_right h]
    omega
  · rw [min_eq_right h, max_eq_left h]
    omega

private theorem filterTotal (p : Nat → Bool) (l : List Nat) :
    (l.filter p).length + (l.filter (fun u => !(p u))).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : p a <;> simp [h] <;> omega

end PEqualNP.Outside.L_clb_301

theorem PEqualNP.Outside.L_clb_301 : ∀ k : Nat, 3 ≤ k →
      ∃ es : List (Nat × Nat),
        es.Nodup ∧
        (∀ e ∈ es, e.1 < e.2 ∧ e.2 < k + 1) ∧
        es.length = k * (k - 1) / 2 + k / 2 ∧
        (∀ v < k + 1, k - 1 ≤ ((List.range (k + 1)).filter
          (fun u => decide ((min u v, max u v) ∈ es))).length) ∧
        (∀ vs : List Nat, (∀ v ∈ vs, v < k + 1) →
          vs.Pairwise (fun u v => (min u v, max u v) ∈ es) → vs.length < k) := by
  intro k hk
  refine ⟨PEqualNP.Outside.L_clb_301.edges (k + 1), PEqualNP.Outside.L_clb_301.distinctEdges _, ?_, PEqualNP.Outside.L_clb_301.countEdges _, ?_, ?_⟩
  · rintro ⟨a, b⟩ h
    obtain ⟨hab, hb⟩ := (PEqualNP.Outside.L_clb_301.memEdges _ a b).mp h
    exact ⟨by dsimp; omega, hb⟩
  · intro v hv
    let p := fun u => decide ((min u v, max u v) ∈ PEqualNP.Outside.L_clb_301.edges (k + 1))
    let bad := (List.range (k + 1)).filter (fun u => !(p u))
    have hsub : bad ⊆ [2 * (v / 2), 2 * (v / 2) + 1] := by
      intro u hu
      obtain ⟨hur, h⟩ := List.mem_filter.mp hu
      have hu' := List.mem_range.mp hur
      have he : u / 2 = v / 2 := by
        by_contra hn
        have hm := (PEqualNP.Outside.L_clb_301.orderedMem u v _ hu' hv).mpr hn
        simp [p, hm] at h
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    have hle := (List.nodup_range.filter _).length_le_of_subset hsub
    change bad.length ≤ 2 at hle
    have ht := PEqualNP.Outside.L_clb_301.filterTotal p (List.range (k + 1))
    rw [List.length_range] at ht
    change _ + bad.length = _ at ht
    change k - 1 ≤ ((List.range (k + 1)).filter p).length
    omega
  · intro vs hvs hp
    have hn : (vs.map (fun v => v / 2)).Nodup := by
      apply List.pairwise_map.mpr
      apply hp.imp
      intro a b hab
      have h := ((PEqualNP.Outside.L_clb_301.memEdges _ _ _).mp hab).1
      rcases le_total a b with hle | hle
      · rw [min_eq_left hle, max_eq_right hle] at h
        exact Nat.ne_of_lt h
      · rw [min_eq_right hle, max_eq_left hle] at h
        exact Nat.ne_of_gt h
    have hsub : vs.map (fun v => v / 2) ⊆ List.range (k / 2 + 1) := by
      intro v hv
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
      have := hvs u hu
      apply List.mem_range.mpr
      omega
    have h := hn.length_le_of_subset hsub
    rw [List.length_map, List.length_range] at h
    omega
