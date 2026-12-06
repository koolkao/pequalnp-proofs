import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_541

open CircuitLowerBounds MetaComplexity

private abbrev Related := List.Forall₂ (fun a b : Bool => a ≤ b)

private theorem join {a b c d : List Bool} (h : Related a b) (k : Related c d) :
    Related (a ++ c) (b ++ d) := by
  induction h with
  | nil => exact k
  | cons hab _ ih => exact .cons hab ih

private theorem readWire {a b : List Bool} (h : Related a b) (i : ℕ) :
    a.getD i false ≤ b.getD i false := by
  induction h generalizing i with
  | nil => exact le_rfl
  | cons hab _ ih =>
    cases i with
    | zero => exact hab
    | succ j => exact ih j

private theorem relatedFn {n : ℕ} {a b : Fin n → Bool} (h : ∀ i, a i ≤ b i) :
    Related (List.ofFn a) (List.ofFn b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ (f := b)]
    exact .cons (h 0) (ih (fun i => h i.succ))

private def step (w : List Bool) (g : Gate) :=
  w ++ [g.op.eval (g.inputs.map (fun i => w.getD i false))]

private theorem foldRelated (gs : List Gate)
    (hg : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    {a b : List Bool} (h : Related a b) :
    Related (gs.foldl step a) (gs.foldl step b) := by
  induction gs generalizing a b with
  | nil => exact h
  | cons g gs ih =>
    apply ih (fun q hq => hg q (List.mem_cons_of_mem _ hq))
    apply join h
    apply List.Forall₂.cons _ List.Forall₂.nil
    apply Bool.le_iff_imp.mpr
    rcases hg g List.mem_cons_self with hop | hop
    · simp [hop, GateOp.eval, List.all_eq_true]
      intro hall j hj
      exact Bool.le_iff_imp.mp (readWire h j) (hall j hj)
    · simp [hop, GateOp.eval, List.any_eq_true]
      intro j hj hv
      exact ⟨j, hj, Bool.le_iff_imp.mp (readWire h j) hv⟩

private theorem evalMono {n : ℕ} {D : Circuit} (hm : Monotone2 D)
    (x : Fin n → Bool) {a b : Fin n → Bool} (h : ∀ i, a i ≤ b i) :
    D.eval (List.ofFn x ++ List.ofFn a) ≤ D.eval (List.ofFn x ++ List.ofFn b) := by
  apply readWire (i := D.output)
  apply foldRelated D.gates
  · intro g hg
    simpa using (hm g hg).1
  · exact join (relatedFn (fun _ => le_rfl)) (relatedFn h)

end PEqualNP.Outside.L_clb_541

theorem PEqualNP.Outside.L_clb_541 : ∀ (n e top : ℕ) (f : (Fin n → Bool) → Bool),
  e ≤ top → top ≤ n →
  (∀ x y : Fin n → Bool,
    e ≤ (Finset.univ.filter (fun i : Fin n => x i = true)).card →
    (Finset.univ.filter (fun i : Fin n => y i = true)).card ≤ top →
    (∀ i : Fin n, x i = true → y i = true) → f x = true → f y = true) →
  ∀ (l : ℕ) (D : PEqualNP.CircuitLowerBounds.Circuit) (M : (Fin n → Bool) → Bool)
    (σ : Fin n → (Fin n → Bool) → Bool),
  e ≤ l → l ≤ top → PEqualNP.MetaComplexity.Monotone2 D →
  (∀ x : Fin n → Bool,
    e ≤ (Finset.univ.filter (fun i : Fin n => x i = true)).card →
    (Finset.univ.filter (fun i : Fin n => x i = true)).card ≤ top →
    D.eval (List.ofFn x ++ List.ofFn (fun i : Fin n => !x i)) = f x) →
  (∀ x : Fin n → Bool,
    l + 1 ≤ (Finset.univ.filter (fun i : Fin n => x i = true)).card →
    (Finset.univ.filter (fun i : Fin n => x i = true)).card ≤ top → M x = f x) →
  (∀ (i : Fin n) (x : Fin n → Bool),
    (Finset.univ.filter (fun p : Fin n => x p = true)).card = l → f x = true → x i = false →
    σ i x = true) →
  (∀ (i : Fin n) (y : Fin n → Bool),
    l + 1 ≤ (Finset.univ.filter (fun p : Fin n => y p = true)).card →
    (Finset.univ.filter (fun p : Fin n => y p = true)).card ≤ top → f y = false → y i = true →
    σ i y = false) →
  ∀ x : Fin n → Bool,
    l ≤ (Finset.univ.filter (fun i : Fin n => x i = true)).card →
    (Finset.univ.filter (fun i : Fin n => x i = true)).card ≤ top →
    ((decide (l ≤ (Finset.univ.filter (fun i : Fin n => x i = true)).card) &&
        D.eval (List.ofFn x ++ List.ofFn (fun i : Fin n =>
          decide (l ≤ (Finset.univ.filter (fun p : Fin n => p ≠ i ∧ x p = true)).card) && σ i x))) ||
      (decide (l + 1 ≤ (Finset.univ.filter (fun i : Fin n => x i = true)).card) && M x)) = f x := by
  open PEqualNP.Outside.L_clb_541 in
  intro n e top f _ _ _ l D M σ hel _ hm hD hM hpos hneg x hl ht
  let S := Finset.univ.filter (fun p : Fin n => x p = true)
  let off := fun i : Fin n => Finset.univ.filter (fun p : Fin n => p ≠ i ∧ x p = true)
  let r := fun i => decide (l ≤ (off i).card) && σ i x
  have eraseEq (i : Fin n) : off i = S.erase i := by
    ext p
    simp [off, S]
  have base := hD x (hel.trans hl) ht
  change (decide (l ≤ S.card) && D.eval (List.ofFn x ++ List.ofFn r) ||
    decide (l + 1 ≤ S.card) && M x) = f x
  change l ≤ S.card at hl
  simp only [decide_eq_true hl, Bool.true_and]
  cases hf : f x with
  | false =>
    have upper (i : Fin n) : r i ≤ !x i := by
      cases hi : x i with
      | false => simp
      | true =>
        by_cases h : l + 1 ≤ S.card
        · simp [r, hneg i x h ht hf hi]
        · have hiS : i ∈ S := by simp [S, hi]
          have hlt := Finset.card_erase_lt_of_mem hiS
          have hn : ¬ l ≤ (off i).card := by rw [eraseEq]; omega
          simp [r, hn]
    have hle := evalMono hm x upper
    rw [base, hf] at hle
    have hz : D.eval (List.ofFn x ++ List.ofFn r) = false := le_antisymm hle (by simp)
    by_cases h : l + 1 ≤ S.card
    · simp [hz, h, hM x h ht, hf]
    · simp [hz, h]
  | true =>
    by_cases h : l + 1 ≤ S.card
    · simp [h, hM x h ht, hf]
    · have heq : S.card = l := by omega
      have lower (i : Fin n) : (!x i) ≤ r i := by
        cases hi : x i with
        | true => simp
        | false =>
          have hiS : i ∉ S := by simp [S, hi]
          have hoff : (off i).card = l := by
            rw [eraseEq, Finset.erase_eq_of_notMem hiS, heq]
          simp [r, hoff, hpos i x heq hf hi]
      have hle := evalMono hm x lower
      rw [base, hf] at hle
      have ho := Bool.le_iff_imp.mp hle rfl
      simp [ho, h]
