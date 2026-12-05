import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_478

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

private def gateVal (g : Gate) (w : List Bool) : Bool :=
  g.op.eval (g.inputs.map fun i => w.getD i false)

private def stepW (w : List Bool) (g : Gate) : List Bool :=
  w ++ [gateVal g w]

private def runG (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl stepW w

private theorem run_cons (g : Gate) (gs : List Gate) (w : List Bool) :
    runG (g :: gs) w = runG gs (stepW w g) := by
  rfl

private theorem run_append (gs hs : List Gate) (w : List Bool) :
    runG (gs ++ hs) w = runG hs (runG gs w) := by
  simp only [runG, List.foldl_append]

private theorem step_length (w : List Bool) (g : Gate) :
    (stepW w g).length = w.length + 1 := by
  simp [stepW]

private theorem run_length (gs : List Gate) :
    ∀ w : List Bool, (runG gs w).length = w.length + gs.length := by
  induction gs with
  | nil =>
      intro w
      rfl
  | cons g gs ih =>
      intro w
      rw [run_cons, ih, step_length, List.length_cons]
      omega

private theorem run_prefix (gs : List Gate) :
    ∀ w : List Bool, ∃ z : List Bool, runG gs w = w ++ z := by
  induction gs with
  | nil =>
      intro w
      exact ⟨[], by simp [runG]⟩
  | cons g gs ih =>
      intro w
      obtain ⟨z, hz⟩ := ih (stepW w g)
      refine ⟨[gateVal g w] ++ z, ?_⟩
      rw [run_cons, hz]
      simp only [stepW, List.append_assoc]

private theorem read_past (w : List Bool) :
    ∀ i : Nat, w.length ≤ i → w.getD i false = false := by
  induction w with
  | nil =>
      intro i hi
      simp [List.getD]
  | cons a w ih =>
      intro i hi
      cases i with
      | zero =>
          simp at hi
      | succ i =>
          have ht : w.length ≤ i := by simpa using hi
          simpa [List.getD] using ih i ht

private theorem read_left (w z : List Bool) :
    ∀ i : Nat, i < w.length → (w ++ z).getD i false = w.getD i false := by
  induction w with
  | nil =>
      intro i hi
      simp at hi
  | cons a w ih =>
      intro i hi
      cases i with
      | zero =>
          rfl
      | succ i =>
          have ht : i < w.length := by simpa using hi
          simpa [List.getD] using ih i ht

private theorem read_last (w : List Bool) (a : Bool) :
    (w ++ [a]).getD w.length false = a := by
  induction w with
  | nil => rfl
  | cons b w ih =>
      simpa [List.getD] using ih

private def arg (g : Gate) (w : List Bool) : Bool :=
  (g.inputs.map fun i => w.getD i false).headD false

-- q is the first absent wire at the time of the comparison.
private def addr (g : Gate) (p q : Nat) : Nat :=
  match g.inputs with
  | [] => q
  | a :: _ => if a < p then a else q

private theorem read_arg (g : Gate) (w z : List Bool) :
    (w ++ z).getD (addr g w.length (w ++ z).length) false = arg g w := by
  have hend := read_past (w ++ z) (w ++ z).length (Nat.le_refl _)
  cases hs : g.inputs with
  | nil =>
      simpa [addr, arg, hs, List.headD] using hend
  | cons a as =>
      by_cases ha : a < w.length
      · simpa [addr, arg, hs, ha, List.headD] using read_left w z a ha
      · have hbad : w.getD a false = false :=
          read_past w a (by omega)
        simpa [addr, arg, hs, ha, List.headD, hbad] using hend

private def flagged (g : Gate) : Bool :=
  decide (g.op.eval [true] = false)

private def tally (gs : List Gate) : Nat :=
  (gs.filter flagged).length

private def cap (gs : List Gate) : Nat :=
  2 ^ (tally gs + 1)

private theorem cap_yes (g : Gate) (gs : List Gate)
    (hn : flagged g = true) :
    cap (g :: gs) = cap gs + cap gs := by
  have hc : tally (g :: gs) = tally gs + 1 := by
    simp [tally, List.filter_cons, hn]
  unfold cap
  rw [hc, pow_succ (2 : Nat) (tally gs + 1), mul_two]

private theorem cap_no (g : Gate) (gs : List Gate)
    (hn : ¬ flagged g = true) : cap (g :: gs) = cap gs := by
  have hf : flagged g = false := by
    cases hb : flagged g <;> simp_all
  simp [cap, tally, List.filter_cons, hf]

private def allowed (g : Gate) : Prop :=
  (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧
    g.inputs.length ≤ 2

private def good (g : Gate) : Prop :=
  (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2

private def legal (gs : List Gate) : Prop :=
  ∀ g ∈ gs, allowed g

private def clean (c : Circuit) : Prop :=
  ∀ g ∈ c.gates, good g

private theorem legal_tail (g : Gate) (gs : List Gate)
    (ha : legal (g :: gs)) : legal gs := by
  intro z hz
  exact ha z (List.mem_cons_of_mem g hz)

private theorem flagged_not (g : Gate) (ha : allowed g)
    (hn : flagged g = true) : g.op = GateOp.not := by
  rcases ha.1 with h | h | h
  · simp [flagged, h, GateOp.eval] at hn
  · simp [flagged, h, GateOp.eval] at hn
  · exact h

private theorem unflagged_good (g : Gate) (ha : allowed g)
    (hn : ¬ flagged g = true) : good g := by
  refine ⟨?_, ha.2⟩
  rcases ha.1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · have ht : flagged g = true := by simp [flagged, h, GateOp.eval]
    exact (hn ht).elim

private def chainRank (o : Nat) : List Gate → List Bool → Nat
  | [], w => if w.getD o false = true then 1 else 0
  | g :: gs, w =>
      if flagged g = true then
        if arg g w = true then cap gs + chainRank o gs (stepW w g)
        else chainRank o gs (stepW w g)
      else chainRank o gs (stepW w g)

private theorem rank_lt (o : Nat) (gs : List Gate) :
    ∀ w, chainRank o gs w < cap gs := by
  induction gs with
  | nil =>
      intro w
      change (if w.getD o false = true then 1 else 0) < (2 : Nat)
      split <;> decide
  | cons g gs ih =>
      intro w
      have ht := ih (stepW w g)
      by_cases hn : flagged g = true
      · rw [chainRank, if_pos hn, cap_yes g gs hn]
        split <;> omega
      · simpa only [chainRank, if_neg hn, cap_no g gs hn] using ht

private theorem rank_mod (o : Nat) (gs : List Gate) :
    ∀ w, chainRank o gs w % 2 =
      (if (runG gs w).getD o false = true then 1 else 0) := by
  induction gs with
  | nil =>
      intro w
      change (if w.getD o false = true then 1 else 0) % 2 =
        (if w.getD o false = true then 1 else 0)
      split <;> decide
  | cons g gs ih =>
      intro w
      have ht := ih (stepW w g)
      have he : cap gs = 2 ^ tally gs * 2 := by
        exact pow_succ (2 : Nat) (tally gs)
      rw [run_cons]
      by_cases hn : flagged g = true
      · rw [chainRank, if_pos hn]
        by_cases hb : arg g w = true
        · rw [if_pos hb]
          omega
        · simpa only [if_neg hb] using ht
      · simpa only [chainRank, if_neg hn] using ht

private def constGate (b : Bool) : Gate :=
  ⟨if b then GateOp.and else GateOp.or, []⟩

private theorem const_good (b : Bool) : good (constGate b) := by
  cases b <;> simp [constGate, good]

private theorem step_const (w : List Bool) (b : Bool) :
    stepW w (constGate b) = w ++ [b] := by
  cases b <;> rfl

private theorem aligned (g : Gate) (w : List Bool) (hn : g.op = GateOp.not) :
    stepW w (constGate (!(arg g w))) = stepW w g := by
  rw [step_const]
  simp only [stepW, gateVal, hn, GateOp.eval, arg]

private def prependGate (g : Gate) (c : Circuit) : Circuit :=
  ⟨g :: c.gates, c.output⟩

private theorem prepend_eval (g : Gate) (c : Circuit) (w : List Bool) :
    (prependGate g c).eval w = c.eval (stepW w g) := by
  rfl

private theorem prepend_clean (g : Gate) (c : Circuit)
    (hg : good g) (hc : clean c) : clean (prependGate g c) := by
  intro z hz
  change z ∈ g :: c.gates at hz
  rcases List.mem_cons.mp hz with he | hm
  · exact he ▸ hg
  · exact hc z hm

private theorem prepend_size (g : Gate) (c : Circuit) :
    (prependGate g c).size = c.size + 1 := by
  rfl

private def mix (b a t : Bool) : Bool :=
  if b then a || t else a && t

private def joinGate (b : Bool) (a t : Nat) : Gate :=
  ⟨if b then GateOp.or else GateOp.and, [a, t]⟩

private theorem join_good (b : Bool) (a t : Nat) : good (joinGate b a t) := by
  cases b <;> simp [good, joinGate]

private theorem join_val (b : Bool) (a t : Nat) (w : List Bool) :
    gateVal (joinGate b a t) w = mix b (w.getD a false) (w.getD t false) := by
  cases b <;> simp [gateVal, joinGate, GateOp.eval, mix]

private def withTest (p : Nat) (g : Gate) (b : Bool) (d : Circuit) : Circuit :=
  let q := p + d.gates.length
  ⟨d.gates ++ [joinGate b (addr g p q) d.output], q⟩

private theorem test_clean (p : Nat) (g : Gate) (b : Bool) (d : Circuit)
    (hd : clean d) : clean (withTest p g b d) := by
  intro z hz
  let j := joinGate b (addr g p (p + d.gates.length)) d.output
  change z ∈ d.gates ++ [j] at hz
  rcases List.mem_append.mp hz with hm | hj
  · exact hd z hm
  · have he : z = j := by simpa using hj
    rw [he]
    exact join_good _ _ _

private theorem test_size (p : Nat) (g : Gate) (b : Bool) (d : Circuit) :
    (withTest p g b d).size = d.size + 1 := by
  simp [withTest, Circuit.size]

private theorem test_eval (g : Gate) (b : Bool) (d : Circuit) (w : List Bool) :
    (withTest w.length g b d).eval w = mix b (arg g w) (d.eval w) := by
  let v := runG d.gates w
  let k := addr g w.length (w.length + d.gates.length)
  let j := joinGate b k d.output
  have hl : w.length + d.gates.length = v.length := (run_length d.gates w).symm
  have hk : v.getD k false = arg g w := by
    change v.getD (addr g w.length (w.length + d.gates.length)) false = _
    rw [hl]
    obtain ⟨z, hz⟩ := run_prefix d.gates w
    change v = w ++ z at hz
    rw [hz]
    exact read_arg g w z
  change (runG (d.gates ++ [j]) w).getD (w.length + d.gates.length) false =
    mix b (arg g w) (v.getD d.output false)
  rw [run_append]
  change (v ++ [gateVal j v]).getD (w.length + d.gates.length) false = _
  rw [hl, read_last]
  change gateVal (joinGate b k d.output) v = _
  rw [join_val, hk]

-- p counts the wires already available on entry.
private def buildAt (o : Nat) : List Gate → Nat → Nat → Circuit
  | [], p, i => ⟨[], if i = 0 then o else p⟩
  | g :: gs, p, i =>
      if flagged g = true then
        if i < cap gs then
          withTest p g true
            (prependGate (constGate true) (buildAt o gs (p + 1) i))
        else
          withTest p g false
            (prependGate (constGate false) (buildAt o gs (p + 1) (i - cap gs)))
      else
        prependGate g (buildAt o gs (p + 1) i)

private theorem build_spec (o : Nat) (gs : List Gate) :
    ∀ p i, legal gs →
      clean (buildAt o gs p i) ∧ (buildAt o gs p i).size ≤ 2 * gs.length := by
  induction gs with
  | nil =>
      intro p i ha
      constructor
      · intro z hz
        change z ∈ ([] : List Gate) at hz
        cases hz
      · exact Nat.le_refl 0
  | cons g gs ih =>
      intro p i ha
      have ht := legal_tail g gs ha
      have hg := ha g (List.mem_cons_self)
      have liftTest (b : Bool) (j : Nat) :
          let d := buildAt o gs (p + 1) j
          clean (withTest p g b (prependGate (constGate b) d)) ∧
            (withTest p g b (prependGate (constGate b) d)).size ≤
              2 * (g :: gs).length := by
        obtain ⟨hc, hs⟩ := ih (p + 1) j ht
        constructor
        · exact test_clean _ _ _ _ (prepend_clean _ _ (const_good b) hc)
        · rw [test_size, prepend_size, List.length_cons]
          omega
      by_cases hn : flagged g = true
      · by_cases hi : i < cap gs
        · simpa only [buildAt, if_pos hn, if_pos hi] using liftTest true i
        · simpa only [buildAt, if_pos hn, if_neg hi] using
            liftTest false (i - cap gs)
      · obtain ⟨hc, hs⟩ := ih (p + 1) i ht
        simp only [buildAt, if_neg hn]
        constructor
        · exact prepend_clean _ _ (unflagged_good g hg hn) hc
        · rw [prepend_size, List.length_cons]
          omega

private theorem build_eval (o : Nat) (gs : List Gate) :
    ∀ (w : List Bool) (i : Nat), legal gs →
      (buildAt o gs w.length i).eval w = decide (i < chainRank o gs w) := by
  induction gs with
  | nil =>
      intro w i ha
      change w.getD (if i = 0 then o else w.length) false =
        decide (i < (if w.getD o false = true then 1 else 0))
      by_cases hi : i = 0
      · subst i
        change w.getD o false =
          decide (0 < (if w.getD o false = true then 1 else 0 : Nat))
        cases hb : w.getD o false <;> rfl
      · have hle : (if w.getD o false = true then 1 else 0 : Nat) ≤ 1 := by
          split <;> decide
        have hno : ¬ i < (if w.getD o false = true then 1 else 0 : Nat) := by
          omega
        rw [if_neg hi, read_past w w.length (Nat.le_refl _)]
        exact (decide_eq_false_iff_not.mpr hno).symm
  | cons g gs ih =>
      intro w i ha
      have ht := legal_tail g gs ha
      have hg := ha g (List.mem_cons_self)
      have recEval (h : Gate) (j : Nat) :
          (buildAt o gs (w.length + 1) j).eval (stepW w h) =
            decide (j < chainRank o gs (stepW w h)) := by
        simpa only [step_length] using ih (stepW w h) j ht
      by_cases hn : flagged g = true
      · have hnot := flagged_not g hg hn
        by_cases hi : i < cap gs
        · simp only [buildAt, if_pos hn, if_pos hi, test_eval, prepend_eval,
            recEval, chainRank]
          cases hb : arg g w with
          | false =>
              have he : stepW w (constGate true) = stepW w g := by
                simpa [hb] using aligned g w hnot
              simp [mix, he]
          | true =>
              have hy : i < cap gs + chainRank o gs (stepW w g) := by omega
              simp [mix, hy]
        · simp only [buildAt, if_pos hn, if_neg hi, test_eval, prepend_eval,
            recEval, chainRank]
          cases hb : arg g w with
          | false =>
              have hlt := rank_lt o gs (stepW w g)
              have hno : ¬ i < chainRank o gs (stepW w g) := by omega
              simp [mix, hno]
          | true =>
              have he : stepW w (constGate false) = stepW w g := by
                simpa [hb] using aligned g w hnot
              have hc : (i - cap gs < chainRank o gs (stepW w g)) ↔
                  i < cap gs + chainRank o gs (stepW w g) := by omega
              simp [mix, he, hc]
      · simp only [buildAt, if_neg hn, prepend_eval, recEval, chainRank]

theorem certificate (n T : Nat) (C : Circuit) (hfan : FanInTwo C)
    (hT : (C.gates.filter (fun g => g.op.eval [true] = false)).length ≤ T) :
    ∃ P : Nat → Circuit,
      (∀ i : Nat, i < 2 ^ (T + 1) - 1 →
        Monotone2 (P i) ∧ (P i).size ≤ 2 * C.size + 2 * T + 2) ∧
      (∀ i : Nat, i + 1 < 2 ^ (T + 1) - 1 → ∀ x : Fin n → Bool,
        (P (i + 1)).eval (List.ofFn x) = true → (P i).eval (List.ofFn x) = true) ∧
      ∀ x : Fin n → Bool,
        C.eval (List.ofFn x) =
          decide (((Finset.range (2 ^ (T + 1) - 1)).filter
            (fun i => (P i).eval (List.ofFn x) = true)).card % 2 = 1) := by
  have ha : legal C.gates := by
    intro g hg
    exact hfan g hg
  have hc : tally C.gates ≤ T := hT
  have hcap : cap C.gates ≤ 2 ^ (T + 1) := by
    unfold cap
    gcongr <;> omega
  let P : Nat → Circuit := fun i => buildAt C.output C.gates n i
  have ev (i : Nat) (x : Fin n → Bool) :
      (P i).eval (List.ofFn x) = true ↔
        i < chainRank C.output C.gates (List.ofFn x) := by
    have he := build_eval C.output C.gates (List.ofFn x) i ha
    simp only [List.length_ofFn] at he
    change (buildAt C.output C.gates n i).eval (List.ofFn x) = true ↔ _
    rw [he]
    simp
  refine ⟨P, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨hg, hs⟩ := build_spec C.output C.gates n i ha
    constructor
    · exact hg
    · change (buildAt C.output C.gates n i).size ≤ 2 * C.gates.length + 2 * T + 2
      omega
  · intro i hi x hx
    have hnext := (ev (i + 1) x).mp hx
    apply (ev i x).mpr
    omega
  · intro x
    let w := List.ofFn x
    let r := chainRank C.output C.gates w
    have hr : r < cap C.gates := rank_lt C.output C.gates w
    have hf : ((Finset.range (2 ^ (T + 1) - 1)).filter
        (fun i => (P i).eval (List.ofFn x) = true)) = Finset.range r := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, ev]
      change (i < 2 ^ (T + 1) - 1 ∧ i < r) ↔ i < r
      omega
    rw [hf, Finset.card_range]
    have hp := rank_mod C.output C.gates w
    change r % 2 = (if (runG C.gates w).getD C.output false = true then 1 else 0) at hp
    change (runG C.gates w).getD C.output false = decide (r % 2 = 1)
    generalize he : (runG C.gates w).getD C.output false = b at hp ⊢
    cases b with
    | false =>
        change r % 2 = 0 at hp
        simp [hp]
    | true =>
        change r % 2 = 1 at hp
        simp [hp]

end PEqualNP.Outside.L_clb_478

theorem PEqualNP.Outside.L_clb_478 :
∀ (n T : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit),
  PEqualNP.MetaComplexity.FanInTwo C →
  (C.gates.filter (fun g => g.op.eval [true] = false)).length ≤ T →
  ∃ P : ℕ → PEqualNP.CircuitLowerBounds.Circuit,
    (∀ i : ℕ, i < 2 ^ (T + 1) - 1 →
      PEqualNP.MetaComplexity.Monotone2 (P i) ∧ (P i).size ≤ 2 * C.size + 2 * T + 2) ∧
    (∀ i : ℕ, i + 1 < 2 ^ (T + 1) - 1 → ∀ x : Fin n → Bool,
      (P (i + 1)).eval (List.ofFn x) = true → (P i).eval (List.ofFn x) = true) ∧
    ∀ x : Fin n → Bool,
      C.eval (List.ofFn x) =
        decide (((Finset.range (2 ^ (T + 1) - 1)).filter
          (fun i => (P i).eval (List.ofFn x) = true)).card % 2 = 1) := by
  intro n T C hfan hT
  exact PEqualNP.Outside.L_clb_478.certificate n T C hfan hT
