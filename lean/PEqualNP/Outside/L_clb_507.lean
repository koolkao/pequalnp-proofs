import PEqualNP.Defs


namespace PEqualNP.Outside.L_clb_507

private def bits {n : ℕ} (S : Finset (Fin n)) (i : Fin n) := decide (i ∈ S)

private def mins {n : ℕ} (f : (Fin n → Bool) → Bool) :=
  Finset.univ.filter (fun S : Finset (Fin n) =>
    f (bits S) = true ∧ ∀ i ∈ S, f (bits (S.erase i)) = false)

private theorem below {n : ℕ} (f : (Fin n → Bool) → Bool) (A : Finset (Fin n))
    (h : f (bits A) = true) : ∃ S ∈ mins f, S ⊆ A := by
  classical
  induction A using Finset.strongInductionOn
  rename_i A ih
  by_cases ha : ∀ i ∈ A, f (bits (A.erase i)) = false
  · exact ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, ha⟩, subset_rfl⟩
  · push Not at ha
    obtain ⟨i, hi, he⟩ := ha
    obtain ⟨S, hs, hsub⟩ := ih _ (Finset.erase_ssubset hi) (by simpa using he)
    exact ⟨S, hs, hsub.trans (Finset.erase_subset _ _)⟩

end PEqualNP.Outside.L_clb_507

theorem PEqualNP.Outside.L_clb_507 : ∀ (n : ℕ) (f : (Fin n → Bool) → Bool),
  (∀ x y : Fin n → Bool, (∀ i : Fin n, x i ≤ y i) → f x ≤ f y) →
  ∃ (a d : ℕ) (w : Fin a → (Fin d → ZMod 2)) (t : Fin d → ZMod 2) (lab : Fin a → Fin n),
    a = ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) =>
          f (fun i : Fin n => decide (i ∈ S)) = true ∧
            ∀ i ∈ S, f (fun j : Fin n => decide (j ∈ S.erase i)) = false), S.card ∧
    ∀ x : Fin n → Bool,
      (f x = true ↔ t ∈ Submodule.span (ZMod 2) (Set.image w {j : Fin a | x (lab j) = true})) := by
  classical
  intro n f mono
  let M := PEqualNP.Outside.L_clb_507.mins f
  let R := (S : ↥M) × ↥S.val
  let C := (S : ↥M) → ↥S.val
  let r := Fintype.equivFin R
  let c := Fintype.equivFin C
  let lab := fun j => ((r.symm j).2 : Fin n)
  let w := fun j k => if (c.symm k) (r.symm j).1 = (r.symm j).2 then (1 : ZMod 2) else 0
  let t := fun _ : Fin (Fintype.card C) => (1 : ZMod 2)
  refine ⟨_, _, w, t, lab, ?_, ?_⟩
  · change Fintype.card ((S : ↥M) × ↥S.val) = ∑ S ∈ M, S.card
    simp [Fintype.card_sigma]
    exact Finset.sum_attach _ _
  intro x
  let V := Submodule.span (ZMod 2) (Set.image w {j | x (lab j) = true})
  constructor
  · intro hx
    let A := Finset.univ.filter (fun i => x i = true)
    have hA : PEqualNP.Outside.L_clb_507.bits A = x := by
      funext i
      simp [PEqualNP.Outside.L_clb_507.bits, A]
    obtain ⟨S, hS, hsub⟩ := PEqualNP.Outside.L_clb_507.below f A (hA ▸ hx)
    let m : ↥M := ⟨S, hS⟩
    have heq : (∑ i : ↥m.val, w (r ⟨m, i⟩)) = t := by
      funext k
      rw [Finset.sum_apply]
      change (∑ i : ↥m.val, if c.symm k (r.symm (r ⟨m, i⟩)).1 = (r.symm (r ⟨m, i⟩)).2 then (1 : ZMod 2) else 0) = 1
      calc
        _ = ∑ i : ↥m.val, if c.symm k m = i then (1 : ZMod 2) else 0 := by
          apply Finset.sum_congr rfl
          intro i _
          rw [r.symm_apply_apply]
        _ = 1 := by simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← heq]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.subset_span
    refine ⟨r ⟨m, i⟩, ?_, rfl⟩
    change x (lab (r ⟨m, i⟩)) = true
    unfold lab
    rw [r.symm_apply_apply]
    exact (Finset.mem_filter.mp (hsub i.property)).2
  · intro ht
    by_contra hx
    have miss (m : ↥M) : ∃ i : ↥m.val, x i.val ≠ true := by
      by_contra! hall
      have hm := (Finset.mem_filter.mp m.property).2.1
      have hle := mono (PEqualNP.Outside.L_clb_507.bits m.val) x (by
        intro i
        by_cases hi : i ∈ m.val
        · simp [PEqualNP.Outside.L_clb_507.bits, hi, hall ⟨i, hi⟩]
        · simp [PEqualNP.Outside.L_clb_507.bits, hi])
      rw [hm] at hle
      exact hx (le_antisymm (Bool.le_true _) hle)
    choose sel hsel using miss
    let k := c sel
    have hkill : V ≤ LinearMap.ker (LinearMap.proj (R := ZMod 2) k) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j, hj, rfl⟩
      have hne : sel (r.symm j).1 ≠ (r.symm j).2 := by
        intro h
        apply hsel (r.symm j).1
        rw [h]
        exact hj
      change w j k = 0
      unfold w k
      rw [c.symm_apply_apply]
      simp [hne]
    have hz := hkill ht
    change (1 : ZMod 2) = 0 at hz
    exact one_ne_zero hz
