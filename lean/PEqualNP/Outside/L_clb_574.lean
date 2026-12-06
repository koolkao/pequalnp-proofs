import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_574

open CircuitLowerBounds

abbrev T := BitVec 8
abbrev P := T × T
def full : T := BitVec.allOnes 8
def seeds : List T := [0, full, 170, 204, 240]
def target : T := 232

def moves (s : List T) : List T := s.flatMap fun x => s.flatMap fun y => [x &&& y, x ||| y]

def safe : ℕ → List T → Bool
  | 0, s => !s.contains target
  | n+1, s => !s.contains target && (moves s).all fun z => s.contains z || safe n (z :: s)

def Protected (k : ℕ) (s : List T) : Prop :=
  0 ∈ s ∧ full ∈ s ∧ ∀ n, n + k ≤ 3 → safe n s = true

theorem protectedSeeds : Protected 0 seeds := by
  refine ⟨by decide, by decide, ?_⟩
  intro n hn
  have : n ≤ 3 := by omega
  interval_cases n <;> decide +kernel

def cost (s : List T) (z : T) : ℕ := if z ∈ s then 0 else 1
def grow (s : List T) (z : T) := if z ∈ s then s else z :: s

theorem keep {s : List T} {x : T} (h : x ∈ s) (z : T) : x ∈ grow s z := by
  unfold grow
  split <;> simp_all

theorem newly (s : List T) (z : T) : z ∈ grow s z := by
  unfold grow
  split <;> simp_all

theorem protectGrow {s : List T} {k : ℕ} (h : Protected k s) {z : T}
    (hz : z ∈ s ∨ z ∈ moves s) : Protected (k + cost s z) (grow s z) := by
  by_cases hm : z ∈ s
  · simpa [grow, cost, hm] using h
  obtain ⟨h0, h1, hs⟩ := h
  refine ⟨keep h0 _, keep h1 _, ?_⟩
  intro n hn
  simp [cost, hm] at hn
  have hh := hs (n+1) (by omega)
  simp only [safe, Bool.and_eq_true, List.all_eq_true] at hh
  have hv := hh.2 z (hz.resolve_left hm)
  simpa [grow, hm] using hv

theorem targetCost {s : List T} {k : ℕ} (h : Protected k s) (hm : target ∈ s) : 4 ≤ k := by
  by_contra! hc
  have := h.2.2 0 (by omega)
  simp [safe, hm] at this

def Sep (p : P) : Prop := p.1 = 0 ∨ p.2 = full

def both (c : Bool) (x y : T) : T := if c then x &&& y else x ||| y

def joinPair (c : Bool) (p q : P) : P := (both c p.1 q.1, both c p.2 q.2)

theorem sepJoin {p q : P} (hp : Sep p) (hq : Sep q) (c : Bool) : Sep (joinPair c p q) := by
  rcases hp with hp | hp <;> rcases hq with hq | hq <;> cases c <;>
    simp [Sep, joinPair, both, hp, hq, full] <;>
    first | exact Or.inr BitVec.or_allOnes | exact Or.inr BitVec.allOnes_or

theorem memMoves {s : List T} {x y : T} (hx : x ∈ s) (hy : y ∈ s) (c : Bool) :
    both c x y ∈ moves s := by
  refine List.mem_flatMap.mpr ⟨x, hx, List.mem_flatMap.mpr ⟨y, hy, ?_⟩⟩
  cases c <;> simp [both]

theorem costPair {a b : List T} {p : P} (ha : 0 ∈ a) (hb : full ∈ b) (hp : Sep p) :
    cost a p.1 + cost b p.2 ≤ 1 := by
  rcases hp with hp | hp
  · have hm : p.1 ∈ a := hp ▸ ha
    unfold cost
    simp only [ite_eq_left_of_eq_true _ _ (eq_true hm)]
    split <;> decide
  · have hm : p.2 ∈ b := hp ▸ hb
    unfold cost
    simp only [ite_eq_left_of_eq_true _ _ (eq_true hm)]
    split <;> decide

def zeroP : P := (0, 0)
def oneP : P := (full, full)

def flag : GateOp → Bool
  | .and => true
  | _ => false

def result (w : List P) (g : Gate) : P :=
  match g.inputs with
  | [] => if flag g.op then oneP else zeroP
  | [i] => w.getD i zeroP
  | i :: j :: _ => joinPair (flag g.op) (w.getD i zeroP) (w.getD j zeroP)

def step (w : List P) (g : Gate) := w ++ [result w g]

def Good (a b : List T) (p : P) : Prop := p.1 ∈ a ∧ p.2 ∈ b ∧ Sep p

theorem readGood {a b : List T} {w : List P} (hz : Good a b zeroP)
    (hw : ∀ p ∈ w, Good a b p) (i : ℕ) : Good a b (w.getD i zeroP) := by
  by_cases hi : i < w.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact hw _ (List.getElem_mem _)
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi)]
    exact hz

theorem resultGood {a b : List T} {w : List P} {k l : ℕ}
    (ha : Protected k a) (hb : Protected l b) (hw : ∀ p ∈ w, Good a b p) (g : Gate) :
    Sep (result w g) ∧ ((result w g).1 ∈ a ∨ (result w g).1 ∈ moves a) ∧
      ((result w g).2 ∈ b ∨ (result w g).2 ∈ moves b) := by
  have hz : Good a b zeroP := ⟨ha.1, hb.1, Or.inl rfl⟩
  have ho : Good a b oneP := ⟨ha.2.1, hb.2.1, Or.inr rfl⟩
  have base (p : P) (h : Good a b p) : Sep p ∧ (p.1 ∈ a ∨ p.1 ∈ moves a) ∧
      (p.2 ∈ b ∨ p.2 ∈ moves b) := ⟨h.2.2, Or.inl h.1, Or.inl h.2.1⟩
  cases h : g.inputs with
  | nil =>
    simp only [result, h]
    split
    · exact base _ ho
    · exact base _ hz
  | cons i t =>
    have hi := readGood hz hw i
    cases t with
    | nil => simpa only [result, h] using base _ hi
    | cons j t =>
      have hj := readGood hz hw j
      simp only [result, h]
      exact ⟨sepJoin hi.2.2 hj.2.2 _, Or.inr (memMoves hi.1 hj.1 _),
        Or.inr (memMoves hi.2.1 hj.2.1 _)⟩

def Bounded (n : ℕ) (w : List P) : Prop :=
  ∃ k l a b, k + l ≤ n ∧ Protected k a ∧ Protected l b ∧ ∀ p ∈ w, Good a b p

theorem nextBound {w : List P} {n : ℕ} (h : Bounded n w) (g : Gate) :
    Bounded (n+1) (step w g) := by
  obtain ⟨k, l, a, b, hkl, ha, hb, hw⟩ := h
  let p := result w g
  obtain ⟨hs, hpa, hpb⟩ := resultGood ha hb hw g
  have hc := costPair ha.1 hb.2.1 hs
  refine ⟨k + cost a p.1, l + cost b p.2, grow a p.1, grow b p.2, ?_,
    protectGrow ha hpa, protectGrow hb hpb, ?_⟩
  · dsimp [p]
    omega
  · intro q hq
    simp only [step, List.mem_append, List.mem_singleton] at hq
    rcases hq with hq | rfl
    · have hq' := hw q hq
      exact ⟨keep hq'.1 _, keep hq'.2.1 _, hq'.2.2⟩
    · exact ⟨newly _ _, newly _ _, hs⟩

theorem foldBound (gs : List Gate) {w : List P} {n : ℕ} (h : Bounded n w) :
    Bounded (n + gs.length) (gs.foldl step w) := by
  induction gs generalizing n w with
  | nil => simpa using h
  | cons g gs ih =>
    simpa only [List.foldl_cons, List.length_cons, Nat.add_right_comm, Nat.add_assoc,
      Nat.add_comm 1] using ih (nextBound h g)

def bit (side : Bool) (j : Fin 8) (p : P) := (if side then p.2 else p.1).getLsbD j.val

theorem bitJoin (side : Bool) (j : Fin 8) (c : Bool) (p q : P) :
    bit side j (joinPair c p q) =
      (if c then bit side j p && bit side j q else bit side j p || bit side j q) := by
  cases side <;> cases c <;> simp [bit, joinPair, both]

theorem bitZero (side : Bool) (j : Fin 8) : bit side j zeroP = false := by
  cases side <;> exact BitVec.getLsbD_zero

theorem bitOne (side : Bool) (j : Fin 8) : bit side j oneP = true := by
  cases side <;> exact of_decide_eq_true (by decide +revert)

theorem readBit (w : List P) (side : Bool) (j : Fin 8) (i : ℕ) :
    (w.map (bit side j)).getD i false = bit side j (w.getD i zeroP) := by
  simpa only [bitZero] using List.getD_map w zeroP (n := i) (bit side j)

def Valid (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem evalBit (w : List P) (side : Bool) (j : Fin 8) (g : Gate) (hg : Valid g) :
    bit side j (result w g) =
      g.op.eval (g.inputs.map fun i => (w.map (bit side j)).getD i false) := by
  simp only [readBit]
  obtain ⟨o, t⟩ := g
  obtain ⟨ho, ht⟩ := hg
  change o = GateOp.and ∨ o = GateOp.or at ho
  change t.length ≤ 2 at ht
  rcases ho with rfl | rfl <;>
    rcases t with _ | ⟨i, _ | ⟨k, _ | ⟨l, t⟩⟩⟩ <;>
    simp_all [result, flag, GateOp.eval, bitZero, bitOne, bitJoin]

theorem foldBit (gs : List Gate) (hv : ∀ g ∈ gs, Valid g) (side : Bool) (j : Fin 8) (w : List P) :
    (gs.foldl step w).map (bit side j) =
      gs.foldl (fun v g => v ++ [g.op.eval (g.inputs.map fun i => v.getD i false)])
        (w.map (bit side j)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    rw [ih (fun z hz => hv z (List.mem_cons_of_mem _ hz))]
    simp [step, evalBit w side j g (hv _ List.mem_cons_self)]

def init : Fin 6 → P := ![(170, full), (204, full), (240, full), (0, 170), (0, 204), (0, 240)]

theorem initBound : Bounded 0 (List.ofFn init) := by
  exact ⟨0, 0, seeds, seeds, by decide, protectedSeeds, protectedSeeds, by
    intro p hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    clear hp
    unfold Good Sep
    decide +revert⟩

def sample (side : Bool) (j : Fin 8) (i : Fin 6) := bit side j (init i)

def tables (C : Circuit) := C.gates.foldl step (List.ofFn init)

theorem transfer (C : Circuit) (hm : MetaComplexity.Monotone2 C) (side : Bool) (j : Fin 8) (i : ℕ) :
    bit side j ((tables C).getD i zeroP) = (C.wires (List.ofFn (sample side j))).getD i false := by
  rw [← readBit]
  unfold tables
  rw [foldBit C.gates hm, List.map_ofFn]
  rfl

theorem firstMaj (j : Fin 8) :
    (sample false j 0 && sample false j 1 || sample false j 0 && sample false j 2 ||
      sample false j 1 && sample false j 2) = target.getLsbD j.val := by decide +revert

theorem secondMaj (j : Fin 8) :
    (sample true j 3 && sample true j 4 || sample true j 3 && sample true j 5 ||
      sample true j 4 && sample true j 5) = target.getLsbD j.val := by decide +revert

theorem impossible (C : Circuit) (hm : MetaComplexity.Monotone2 C) (hc : C.size ≤ 7)
    (u v : ℕ) (h : ∀ x : Fin 6 → Bool,
      (C.wires (List.ofFn x)).getD u false = (x 0 && x 1 || x 0 && x 2 || x 1 && x 2) ∧
      (C.wires (List.ofFn x)).getD v false = (x 3 && x 4 || x 3 && x 5 || x 4 && x 5)) : False := by
  have hu : ((tables C).getD u zeroP).1 = target := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    let j : Fin 8 := ⟨i, hi⟩
    exact (transfer C hm false j u).trans (((h (sample false j)).1).trans (firstMaj j))
  have hv : ((tables C).getD v zeroP).2 = target := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    let j : Fin 8 := ⟨i, hi⟩
    exact (transfer C hm true j v).trans (((h (sample true j)).2).trans (secondMaj j))
  obtain ⟨k, l, a, b, hkl, ha, hb, hw⟩ := foldBound C.gates initBound
  change ∀ p ∈ tables C, Good a b p at hw
  have hz : Good a b zeroP := ⟨ha.1, hb.1, Or.inl rfl⟩
  have h₁ := (readGood hz hw u).1
  have h₂ := (readGood hz hw v).2.1
  rw [hu] at h₁
  rw [hv] at h₂
  have := targetCost ha h₁
  have := targetCost hb h₂
  change C.gates.length ≤ 7 at hc
  omega

end PEqualNP.Outside.L_clb_574

theorem PEqualNP.Outside.L_clb_574 : ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C → C.size ≤ 7 →
  ¬ ∃ w₁ w₂ : ℕ, ∀ x : Fin 6 → Bool,
    (C.wires (List.ofFn x)).getD w₁ false = (x 0 && x 1 || x 0 && x 2 || x 1 && x 2) ∧
    (C.wires (List.ofFn x)).getD w₂ false = (x 3 && x 4 || x 3 && x 5 || x 4 && x 5) := by
  intro C hm hc
  rintro ⟨u, v, h⟩
  exact PEqualNP.Outside.L_clb_574.impossible C hm hc u v h
