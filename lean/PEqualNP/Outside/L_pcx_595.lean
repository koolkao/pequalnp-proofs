import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_595_aux

open PEqualNP.CircuitLowerBounds

def nl (g : Gate) : Bool :=
  (g.inputs.length == 2) && xor (xor (g.op.eval [false,false]) (g.op.eval [false,true]))
    (xor (g.op.eval [true,false]) (g.op.eval [true,true]))

def stp (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def run (x : List Bool) (gs : List Gate) : List Bool := gs.foldl stp x

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = run x C.gates := rfl

theorem run_length (x : List Bool) (gs : List Gate) :
    (run x gs).length = x.length + gs.length := by
  unfold run
  induction gs generalizing x with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih]
    simp only [stp, List.length_append, List.length_cons, List.length_nil]
    omega

theorem run_append (x : List Bool) (gs1 gs2 : List Gate) :
    run x (gs1 ++ gs2) = run (run x gs1) gs2 := by
  unfold run
  rw [List.foldl_append]

theorem run_cons (x : List Bool) (g : Gate) (gs : List Gate) :
    run x (g :: gs) = run (stp x g) gs := rfl

theorem run_nil (x : List Bool) : run x [] = x := rfl

theorem run_prefix (x : List Bool) (gs : List Gate) : ∃ e, run x gs = x ++ e := by
  unfold run
  induction gs generalizing x with
  | nil => exact ⟨[], by simp⟩
  | cons g gs ih =>
    rw [List.foldl_cons]
    obtain ⟨e, he⟩ := ih (stp x g)
    exact ⟨g.op.eval (g.inputs.map fun i => x.getD i false) :: e, by rw [he]; simp [stp]⟩

theorem getD_prefix {L M : List Bool} (h : ∃ e, M = L ++ e) {i : ℕ} (hi : i < L.length) :
    M.getD i false = L.getD i false := by
  obtain ⟨e, rfl⟩ := h
  exact List.getD_append _ _ _ _ hi

theorem run_getD_lt (x : List Bool) (gs : List Gate) {i : ℕ} (hi : i < x.length) :
    (run x gs).getD i false = x.getD i false := getD_prefix (run_prefix x gs) hi

theorem run_take_getD (x : List Bool) (gs : List Gate) (j : ℕ) {i : ℕ}
    (hi : i < x.length + min j gs.length) :
    (run x gs).getD i false = (run x (gs.take j)).getD i false := by
  conv_lhs => rw [← List.take_append_drop j gs]
  rw [run_append]
  apply run_getD_lt
  rw [run_length, List.length_take]
  omega

theorem run_getD_gate (x : List Bool) (gs : List Gate) {j : ℕ} (hj : j < gs.length) :
    (run x gs).getD (x.length + j) false =
      gs[j].op.eval (gs[j].inputs.map fun i => (run x (gs.take j)).getD i false) := by
  have hsplit : gs = (gs.take j ++ [gs[j]]) ++ gs.drop (j + 1) := by
    rw [List.take_append_getElem, List.take_append_drop]
  have hlen1 : (gs.take j).length = j := List.length_take_of_le (Nat.le_of_lt hj)
  conv_lhs => rw [hsplit]
  rw [run_append, run_getD_lt _ _ (by rw [run_length]; simp; omega), run_append]
  simp only [run_cons, run_nil, stp]
  rw [List.getD_append_right _ _ _ _ (by rw [run_length, hlen1])]
  rw [run_length, hlen1]
  simp

-- gate formula for a circuit reading back
theorem run_gate (x : List Bool) (gs : List Gate) {j : ℕ} (hj : j < gs.length)
    (hrb : ∀ i ∈ gs[j].inputs, i < x.length + j) :
    (run x gs).getD (x.length + j) false =
      gs[j].op.eval (gs[j].inputs.map fun i => (run x gs).getD i false) := by
  rw [run_getD_gate x gs hj]
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [run_take_getD x gs j (i := i) (by have := hrb i hi; omega)]

def RB (N : ℕ) (gs : List Gate) : Prop :=
  ∀ j (hj : j < gs.length), ∀ i ∈ gs[j].inputs, i < N + j

theorem RB_iff (N : ℕ) (C : Circuit) :
    PEqualNP.MetaComplexity.NestedCover.ReadsBack N C ↔ RB N C.gates := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack RB
    PEqualNP.MetaComplexity.NestedCover.gateAt
  constructor
  · intro h j hj i hi
    exact h j hj i (by rw [List.getD_eq_getElem _ _ hj]; exact hi)
  · intro h j hj i hi
    rw [List.getD_eq_getElem _ _ hj] at hi
    exact h j hj i hi

theorem RB_append (N : ℕ) (a b : List Gate) (ha : RB N a) (hb : RB (N + a.length) b) :
    RB N (a ++ b) := by
  intro j hj i hi
  by_cases hja : j < a.length
  · rw [List.getElem_append_left hja] at hi
    exact ha j hja i hi
  · rw [List.getElem_append_right (by omega)] at hi
    have := hb (j - a.length) (by simp at hj; omega) i hi
    omega

theorem RB_cons (N : ℕ) (g : Gate) (b : List Gate) (ha : ∀ i ∈ g.inputs, i < N)
    (hb : RB (N + 1) b) : RB N (g :: b) := by
  have := RB_append N [g] b (by
    intro j hj i hi
    simp at hj
    subst hj
    have := ha i hi
    omega) hb
  simpa using this

theorem RB_nil (N : ℕ) : RB N [] := by
  intro j hj
  simp at hj

def remapG (φ : ℕ → ℕ) (g : Gate) : Gate := ⟨g.op, g.inputs.map φ⟩

theorem nl_remap (φ : ℕ → ℕ) (g : Gate) : nl (remapG φ g) = nl g := by
  simp [nl, remapG]

theorem RB_map (N B : ℕ) (φ : ℕ → ℕ) (gs : List Gate) (h : RB N gs)
    (hφ : ∀ j i, i < N + j → φ i < B + j) : RB B (gs.map (remapG φ)) := by
  intro j hj i hi
  simp only [List.getElem_map, remapG, List.mem_map] at hi
  obtain ⟨a, ha, rfl⟩ := hi
  exact hφ j a (h j (by simpa using hj) a ha)

-- the simulation lemma
theorem sim (x : List Bool) (gs : List Gate) (L : List Bool) (gs' : List Gate)
    (φ : ℕ → ℕ) (hlen : gs'.length = gs.length)
    (hbase : ∀ i < x.length, φ i < L.length ∧ L.getD (φ i) false = (run x gs).getD i false)
    (hgate : ∀ j < gs.length, φ (x.length + j) = L.length + j)
    (hobl : ∀ j (hj : j < gs'.length) (M : List Bool), (∃ e, M = L ++ e) →
      M.length = L.length + j →
      (∀ w < x.length + j, M.getD (φ w) false = (run x gs).getD w false) →
      gs'[j].op.eval (gs'[j].inputs.map fun i => M.getD i false) =
        (run x gs).getD (x.length + j) false) :
    ∀ w < x.length + gs.length, (run L gs').getD (φ w) false = (run x gs).getD w false := by
  have key : ∀ k ≤ gs.length, ∀ w < x.length + k,
      φ w < L.length + k ∧
      (run L (gs'.take k)).getD (φ w) false = (run x gs).getD w false := by
    intro k
    induction k with
    | zero =>
      intro _ w hw
      simp only [Nat.add_zero] at hw
      simp only [List.take_zero, run_nil, Nat.add_zero]
      exact hbase w hw
    | succ k ih =>
      intro hk w hw
      have hk' : k < gs'.length := by omega
      have htake : gs'.take (k + 1) = gs'.take k ++ [gs'[k]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hk']
        rfl
      have hMlen : (run L (gs'.take k)).length = L.length + k := by
        rw [run_length, List.length_take]; omega
      rw [htake, run_append]
      by_cases hwk : w < x.length + k
      · obtain ⟨h1, h2⟩ := ih (by omega) w hwk
        refine ⟨by omega, ?_⟩
        rw [run_getD_lt _ _ (by omega)]
        exact h2
      · have hw' : w = x.length + k := by omega
        subst hw'
        rw [hgate k (by omega)]
        refine ⟨by omega, ?_⟩
        simp only [run_cons, run_nil, stp]
        rw [List.getD_append_right _ _ _ _ (by omega), hMlen]
        simp only [Nat.sub_self, List.getD_cons_zero]
        apply hobl k hk' _ (run_prefix L _) hMlen
        intro w hw
        exact (ih (by omega) w hw).2
  intro w hw
  have := (key gs.length le_rfl w hw).2
  rwa [List.take_of_length_le (by omega)] at this

-- remapped gates satisfy the obligation
theorem remap_obl (x : List Bool) (gs : List Gate) (φ : ℕ → ℕ) (j : ℕ) (hj : j < gs.length)
    (hrb : ∀ i ∈ gs[j].inputs, i < x.length + j) (M : List Bool)
    (hM : ∀ w < x.length + j, M.getD (φ w) false = (run x gs).getD w false) :
    (remapG φ gs[j]).op.eval ((remapG φ gs[j]).inputs.map fun i => M.getD i false) =
      (run x gs).getD (x.length + j) false := by
  rw [run_gate x gs hj hrb]
  simp only [remapG, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i hi
  exact hM i (hrb i hi)

def constG (b : Bool) : Gate := if b then ⟨GateOp.and, []⟩ else ⟨GateOp.or, []⟩

theorem constG_eval (b : Bool) (M : List Bool) :
    (constG b).op.eval ((constG b).inputs.map fun i => M.getD i false) = b := by
  cases b <;> rfl

theorem constG_inputs (b : Bool) : (constG b).inputs = [] := by
  cases b <;> rfl

def unG (F : Bool → Bool) (w : ℕ) : Gate :=
  if F false then (if F true then ⟨GateOp.and, []⟩ else ⟨GateOp.not, [w]⟩)
  else (if F true then ⟨GateOp.and, [w]⟩ else ⟨GateOp.or, []⟩)

theorem unG_eval (F : Bool → Bool) (w : ℕ) (M : List Bool) :
    (unG F w).op.eval ((unG F w).inputs.map fun i => M.getD i false) = F (M.getD w false) := by
  generalize hb : M.getD w false = b
  unfold unG
  cases h0 : F false <;> cases h1 : F true <;> cases b <;>
    simp only [h0, h1, hb, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_nil,
      GateOp.eval, List.all_nil, List.any_nil, List.headD_cons] <;> simp [hb]

theorem unG_inputs (F : Bool → Bool) (w : ℕ) : ∀ i ∈ (unG F w).inputs, i = w := by
  unfold unG
  cases F false <;> cases F true <;> simp

theorem unG_len (F : Bool → Bool) (w : ℕ) : (unG F w).inputs.length ≤ 1 := by
  unfold unG
  cases F false <;> cases F true <;> simp

theorem nl_of_len {g : Gate} (h : g.inputs.length ≤ 1) : nl g = false := by
  unfold nl
  have : (g.inputs.length == 2) = false := by
    rw [beq_eq_false_iff_ne]; omega
  rw [this, Bool.false_and]

theorem nl_unG (F : Bool → Bool) (w : ℕ) : nl (unG F w) = false := nl_of_len (unG_len F w)

theorem nl_constG (b : Bool) : nl (constG b) = false :=
  nl_of_len (by rw [constG_inputs]; simp)

theorem run_consts (L : List Bool) (bs : List Bool) : run L (bs.map constG) = L ++ bs := by
  induction bs generalizing L with
  | nil => simp [run_nil]
  | cons b bs ih =>
    rw [List.map_cons, run_cons, ih]
    simp only [stp, constG_eval, List.append_assoc, List.singleton_append]

theorem mod2_eval (a b : Bool) : (GateOp.mod 2).eval [a, b] = !(xor a b) := by
  cases a <;> cases b <;> rfl

theorem not_eval (a : Bool) : GateOp.not.eval [a] = !a := rfl

def Legal (n : ℕ) (C : Circuit) : Prop :=
  PEqualNP.MetaComplexity.NestedCover.ReadsBack n C ∧ C.output < n + C.size ∧
    ∀ g ∈ C.gates, g.inputs.length ≤ 2

def cost (C : Circuit) : ℕ := C.gates.countP nl

def Fits (n : ℕ) (D : (Fin n → Bool) → Prop) (f : (Fin n → Bool) → Bool) (s : ℕ) : Prop :=
  ∃ C : Circuit, Legal n C ∧ cost C ≤ s ∧ ∀ x, D x → C.eval (List.ofFn x) = f x

section sem
variable {n : ℕ} {ζ : Type} (D : (Fin n → Bool) → Prop) (Q : ζ → Prop)

def Indep (V : (Fin n → Bool) → ζ → Bool) : Prop :=
  ∀ x x' z, D x → D x' → Q z → V x z = V x' z

def Sep (V : (Fin n → Bool) → ζ → Bool) : Prop :=
  ∀ x x' z z', D x → D x' → Q z → Q z' → xor (V x z) (V x' z) = xor (V x z') (V x' z')

variable {D Q}

theorem sep_of_indep {V : (Fin n → Bool) → ζ → Bool} (h : Indep D Q V) : Sep D Q V := by
  intro x x' z z' hx hx' hz hz'
  rw [h x x' z hx hx' hz, h x x' z' hx hx' hz']
  simp

theorem xor4 (a b c d : Bool) : xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem sep_xor {V1 V2 : (Fin n → Bool) → ζ → Bool} (h1 : Sep D Q V1) (h2 : Sep D Q V2) :
    Sep D Q (fun x z => xor (V1 x z) (V2 x z)) := by
  intro x x' z z' hx hx' hz hz'
  simp only
  rw [xor4, h1 x x' z z' hx hx' hz hz', h2 x x' z z' hx hx' hz hz', xor4]

theorem sep_and {V : (Fin n → Bool) → ζ → Bool} (c : Bool) (h : Sep D Q V) :
    Sep D Q (fun x z => c && V x z) := by
  cases c
  · intro x x' z z' _ _ _ _; rfl
  · simpa using h

theorem sep_const (c : Bool) : Sep D Q (fun _ _ => c) := by
  intro x x' z z' _ _ _ _; rfl

theorem sep_congr {V V' : (Fin n → Bool) → ζ → Bool} (h : Sep D Q V)
    (he : ∀ x z, D x → Q z → V x z = V' x z) : Sep D Q V' := by
  intro x x' z z' hx hx' hz hz'
  rw [← he x z hx hz, ← he x' z hx' hz, ← he x z' hx hz', ← he x' z' hx' hz']
  exact h x x' z z' hx hx' hz hz'

theorem lin1 (F : Bool → Bool) (b : Bool) : F b = xor (F false) (xor (F false) (F true) && b) := by
  cases b <;> cases F false <;> cases F true <;> rfl

theorem lin2 (F : Bool → Bool → Bool)
    (h : xor (xor (F false false) (F false true)) (xor (F true false) (F true true)) = false)
    (a b : Bool) :
    F a b = xor (xor (F false false) (xor (F false false) (F true false) && a))
      (xor (F false false) (F false true) && b) := by
  revert h
  cases a <;> cases b <;> cases F false false <;> cases F false true <;> cases F true false <;>
    cases F true true <;> decide

end sem

def W {n : ℕ} {ζ : Type} (enc : ζ → List Bool) (gs : List Gate) (x : Fin n → Bool) (z : ζ)
    (i : ℕ) : Bool := (run (List.ofFn x ++ enc z) gs).getD i false

section pre
variable {n m : ℕ} {ζ : Type} {D : (Fin n → Bool) → Prop} {Q : ζ → Prop}
  {enc : ζ → List Bool} (henc : ∀ z, (enc z).length = m) {gs : List Gate}

include henc in
theorem W_gate (hRB : RB (n + m) gs) {j : ℕ} (hj : j < gs.length) (x : Fin n → Bool) (z : ζ) :
    W enc gs x z (n + m + j) = gs[j].op.eval (gs[j].inputs.map (W enc gs x z)) := by
  have hl : (List.ofFn x ++ enc z).length = n + m := by simp [henc]
  unfold W
  rw [← hl, run_gate _ _ hj (by rw [hl]; exact hRB j hj)]

include henc in
theorem W_input (x : Fin n → Bool) (z : ζ) {w : ℕ} (hw : w < n) :
    W enc gs x z w = x ⟨w, hw⟩ := by
  unfold W
  rw [run_getD_lt _ _ (by simp [henc]; omega), List.getD_append _ _ _ _ (by simp; exact hw)]
  simp [hw]

include henc in
theorem W_zin (x : Fin n → Bool) (z : ζ) {w : ℕ} (hw1 : n ≤ w) (hw : w < n + m) :
    W enc gs x z w = (enc z).getD (w - n) false := by
  unfold W
  rw [run_getD_lt _ _ (by simp [henc]; omega), List.getD_append_right _ _ _ _ (by simp; exact hw1)]
  simp

include henc in
theorem indep_gate (hRB : RB (n + m) gs) {j : ℕ} (hj : j < gs.length)
    (h : ∀ i ∈ gs[j].inputs, Indep D Q (fun x z => W enc gs x z i)) :
    Indep D Q (fun x z => W enc gs x z (n + m + j)) := by
  intro x x' z hx hx' hz
  simp only
  rw [W_gate henc hRB hj, W_gate henc hRB hj]
  congr 1
  apply List.map_congr_left
  intro i hi
  exact h i hi x x' z hx hx' hz

include henc in
theorem sep_prefix (hRB : RB (n + m) gs) (hfan : ∀ g ∈ gs, g.inputs.length ≤ 2) (g : ℕ)
    (hg : g ≤ gs.length)
    (hmin : ∀ j (hj : j < gs.length), j < g → nl gs[j] = true →
      ∀ i ∈ gs[j].inputs, Indep D Q (fun x z => W enc gs x z i)) :
    ∀ w < n + m + g, Sep D Q (fun x z => W enc gs x z w) := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
  intro hw
  by_cases h1 : w < n
  · apply sep_congr (V := fun x _ => x ⟨w, h1⟩)
    · intro x x' z z' _ _ _ _; rfl
    · intro x z _ _; exact (W_input henc x z h1).symm
  by_cases h2 : w < n + m
  · apply sep_of_indep
    intro x x' z _ _ _
    simp only
    rw [W_zin henc x z (by omega) h2, W_zin henc x' z (by omega) h2]
  obtain ⟨j, rfl⟩ : ∃ j, w = n + m + j := ⟨w - (n + m), by omega⟩
  have hj : j < gs.length := by omega
  by_cases hnl : nl gs[j] = true
  · exact sep_of_indep (indep_gate henc hRB hj (hmin j hj (by omega) hnl))
  have hrb := hRB j hj
  have hf := hfan gs[j] (List.getElem_mem hj)
  have hval := fun x z => W_gate henc hRB hj x z
  generalize gs[j] = G at hrb hf hval hnl
  rcases hG : G.inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · apply sep_congr (sep_const (G.op.eval []))
    intro x z _ _
    rw [hval, hG]; rfl
  · have ha : a < n + m + j := hrb a (by simp [hG])
    have := sep_and (D := D) (Q := Q) (xor (G.op.eval [false]) (G.op.eval [true])) (ih a ha (by omega))
    have := sep_xor (sep_const (D := D) (Q := Q) (G.op.eval [false])) this
    apply sep_congr this
    intro x z _ _
    rw [hval, hG]
    simp only [List.map_cons, List.map_nil]
    exact (lin1 (fun b => G.op.eval [b]) _).symm
  · have ha : a < n + m + j := hrb a (by simp [hG])
    have hb : b < n + m + j := hrb b (by simp [hG])
    have hlin : xor (xor (G.op.eval [false,false]) (G.op.eval [false,true]))
        (xor (G.op.eval [true,false]) (G.op.eval [true,true])) = false := by
      simpa [nl, hG] using hnl
    have sa := sep_and (D := D) (Q := Q)
      (xor (G.op.eval [false,false]) (G.op.eval [true,false])) (ih a ha (by omega))
    have sb := sep_and (D := D) (Q := Q)
      (xor (G.op.eval [false,false]) (G.op.eval [false,true])) (ih b hb (by omega))
    have := sep_xor (sep_xor (sep_const (D := D) (Q := Q) (G.op.eval [false,false])) sa) sb
    apply sep_congr this
    intro x z _ _
    rw [hval, hG]
    simp only [List.map_cons, List.map_nil]
    exact (lin2 (fun a b => G.op.eval [a, b]) hlin _ _).symm
  · simp [hG] at hf

end pre

theorem RB_consts (N : ℕ) (bs : List Bool) : RB N (bs.map constG) := by
  intro j hj i hi
  simp [constG_inputs] at hi

theorem remapG_id (g : Gate) : remapG id g = g := by
  simp [remapG]

theorem eval_last (L : List Bool) (gs : List Gate) (g : Gate) :
    (run L (gs ++ [g])).getD (L.length + gs.length) false =
      g.op.eval (g.inputs.map fun i => (run L gs).getD i false) := by
  rw [run_append]
  simp only [run_cons, run_nil, stp]
  rw [List.getD_append_right _ _ _ _ (by rw [run_length]), run_length]
  simp

theorem fits0 {n m : ℕ} {ζ : Type} {D : (Fin n → Bool) → Prop} {Q : ζ → Prop}
    {enc : ζ → List Bool} (henc : ∀ z, (enc z).length = m)
    (f : (Fin n → Bool) → Bool) (H : ζ → Bool) (C : Circuit) (hC : Legal (n + m) C)
    (hall : ∀ j (hj : j < C.gates.length), nl C.gates[j] = true →
      ∀ i ∈ C.gates[j].inputs, Indep D Q (fun x z => W enc C.gates x z i))
    (z0 : ζ) (hz0 : Q z0) (x0 : Fin n → Bool) (hx0 : D x0)
    (hcomp : ∀ x z, D x → Q z → C.eval (List.ofFn x ++ enc z) = xor (f x) (H z)) :
    Fits n D f 0 := by
  obtain ⟨hRB0, hout, hfan⟩ := hC
  have hRB : RB (n + m) C.gates := (RB_iff _ _).1 hRB0
  set gs := C.gates with hgs
  have hout' : C.output < n + m + gs.length := hout
  let gs' : List Gate := List.ofFn (fun j : Fin gs.length =>
    if nl gs[j] then constG (W enc gs x0 z0 (n + m + j)) else gs[j])
  let fin : Gate := unG (fun b => xor b (H z0)) C.output
  have hgs'len : gs'.length = gs.length := by simp [gs']
  have hgs'get : ∀ j (hj : j < gs'.length), gs'[j] =
      if nl (gs[j]'(by omega)) then constG (W enc gs x0 z0 (n + m + j)) else gs[j]'(by omega) := by
    intro j hj
    simp [gs']
  refine ⟨⟨(enc z0).map constG ++ gs' ++ [fin], n + m + gs.length⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [RB_iff]
    simp only
    apply RB_append
    · apply RB_append _ _ _ (RB_consts _ _)
      intro j hj i hi
      rw [hgs'get j hj] at hi
      split_ifs at hi with h
      · simp [constG_inputs] at hi
      · have := hRB j (by omega) i hi
        simp [henc]
        omega
    · apply RB_cons _ _ _ _ (RB_nil _)
      intro i hi
      have := unG_inputs _ _ i hi
      simp [henc, hgs'len]
      omega
  · simp [Circuit.size, henc, hgs'len]
    omega
  · intro g hg
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hg
    rcases hg with (⟨b, _, rfl⟩ | hg) | rfl
    · simp [constG_inputs]
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
      rw [hgs'get]
      split_ifs
      · simp [constG_inputs]
      · exact hfan _ (List.getElem_mem _)
    · have := unG_len (fun b => xor b (H z0)) C.output
      show (unG _ _).inputs.length ≤ 2
      omega
  · unfold cost
    simp only
    rw [List.countP_eq_zero.2]
    intro g hg
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hg
    rcases hg with (⟨b, _, rfl⟩ | hg) | rfl
    · simp [nl_constG]
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
      rw [hgs'get]
      split_ifs with h
      · simp [nl_constG]
      · simpa using h
    · simp [fin, nl_unG]
  · intro x hx
    let L := List.ofFn x ++ enc z0
    have hL : L.length = n + m := by simp [L, henc]
    have hsim := sim L gs L gs' id hgs'len
      (fun i hi => ⟨hi, (run_getD_lt L gs hi).symm⟩) (fun j _ => rfl) (by
        intro j hj M _ _ hM
        rw [hgs'get j hj]
        split_ifs with h
        · rw [constG_eval]
          have := indep_gate henc hRB (by omega) (hall j (by omega) h) x0 x z0 hx0 hx hz0
          simp only at this
          rw [this, hL]
          rfl
        · rw [← remapG_id gs[j]]
          exact remap_obl L gs id j (by omega) (by rw [hL]; exact hRB j (by omega)) M hM)
    unfold Circuit.eval
    rw [wires_eq]
    simp only
    rw [run_append, run_append, run_consts]
    have := eval_last L gs' fin
    rw [hL, hgs'len] at this
    rw [← run_append, this]
    simp only [fin]
    rw [unG_eval, show C.output = id C.output from rfl, hsim C.output (by rw [hL]; exact hout)]
    have hc := hcomp x z0 hx hz0
    unfold Circuit.eval at hc
    rw [wires_eq] at hc
    simp only [L]
    rw [hc]
    cases f x <;> cases H z0 <;> rfl

theorem cnt_mono (l l' : List Gate) (hlen : l'.length = l.length)
    (h : ∀ j (hj : j < l'.length), nl l'[j] = true → nl (l[j]'(by omega)) = true) :
    l'.countP nl ≤ l.countP nl := by
  induction l generalizing l' with
  | nil =>
    cases l' with
    | nil => simp
    | cons a t => simp at hlen
  | cons b t ih =>
    cases l' with
    | nil => simp at hlen
    | cons a t' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have h0 := h 0 (by simp)
      have ht := ih t' hlen (fun j hj hn => h (j + 1) (by simp; omega) hn)
      simp only [List.countP_cons]
      simp only [List.getElem_cons_zero] at h0
      cases hb : nl b <;> cases ha : nl a
      · simpa using ht
      · rw [ha, hb] at h0; simp at h0
      · simp; omega
      · simp; omega

theorem cnt_split (l l' : List Gate) (g : ℕ) (hg : g < l.length) (hlen : l'.length = l.length)
    (hnl : nl l[g] = true)
    (h : ∀ j (hj : j < l'.length), nl l'[j] = true → g < j ∧ nl (l[j]'(by omega)) = true) :
    l'.countP nl + (l.take g).countP nl + 1 ≤ l.countP nl := by
  induction l generalizing l' g with
  | nil => simp at hg
  | cons b t ih =>
    cases l' with
    | nil => simp at hlen
    | cons a t' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have h0 := h 0 (by simp)
      simp only [List.getElem_cons_zero] at h0
      have ha : nl a = false := by
        cases hh : nl a
        · rfl
        · exact absurd (h0 hh).1 (by omega)
      cases g with
      | zero =>
        simp only [List.getElem_cons_zero] at hnl
        have := cnt_mono t t' hlen (fun j hj hn => (h (j + 1) (by simp; omega) hn).2)
        simp [List.countP_cons, ha, hnl]
        omega
      | succ g =>
        have := ih t' g (by simp at hg; omega) hlen (by simpa using hnl)
          (fun j hj hn => by
            have := h (j + 1) (by simp; omega) hn
            exact ⟨by omega, this.2⟩)
        simp only [List.countP_cons, List.take_succ_cons, ha]
        cases nl b <;> simp <;> omega

theorem RB_take (N g : ℕ) (gs : List Gate) (h : RB N gs) : RB N (gs.take g) := by
  intro j hj i hi
  simp only [List.getElem_take] at hi
  exact h j (by simp at hj; omega) i hi

def phi1 (n m : ℕ) (i : ℕ) : ℕ := if i < n then m + i else if i < n + m then i - n else i

def phi2 (n m g : ℕ) (i : ℕ) : ℕ :=
  if i < n then n + m + g + i else if i < n + m then i - n else i + g + n

theorem phi1_gate (n m j : ℕ) : phi1 n m (n + m + j) = n + m + j := by
  unfold phi1; split_ifs <;> omega

theorem phi2_gate (n m g j : ℕ) : phi2 n m g (n + m + j) = n + m + j + g + n := by
  unfold phi2; split_ifs <;> omega

theorem phi1_lt (n m j i : ℕ) (h : i < n + m + j) : phi1 n m i < m + n + j := by
  unfold phi1; split_ifs <;> omega

theorem phi2_lt (n m g j i : ℕ) (h : i < n + m + j) : phi2 n m g i < m + n + g + n + j := by
  unfold phi2; split_ifs <;> omega

def newGate (n m g : ℕ) (gs : List Gate) (aff : Gate) (j : ℕ) (hj : j < gs.length) : Gate :=
  if j < g then
    (if nl gs[j] then ⟨GateOp.and, [phi1 n m (n + m + j)]⟩ else remapG (phi2 n m g) gs[j])
  else if j = g then aff else remapG (phi2 n m g) gs[j]

theorem and1_eval (b : Bool) : GateOp.and.eval [b] = b := by cases b <;> rfl

theorem exists_point {n : ℕ} {D : (Fin n → Bool) → Prop} {f : (Fin n → Bool) → Bool}
    (h : ¬ Fits n D f 0) : ∃ x, D x := by
  by_contra hne
  apply h
  refine ⟨⟨[⟨GateOp.or, []⟩], n⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [RB_iff]
    apply RB_cons _ _ _ (by simp) (RB_nil _)
  · simp [Circuit.size]
  · simp
  · simp [cost, nl, GateOp.eval]
  · intro x hx
    exact absurd ⟨x, hx⟩ hne

theorem step {n m : ℕ} {ζ : Type} {D : (Fin n → Bool) → Prop} {Q : ζ → Prop}
    {enc : ζ → List Bool} (henc : ∀ z, (enc z).length = m)
    (f : (Fin n → Bool) → Bool) (H : ζ → Bool) (hQ : ∃ z, Q z) (hD0 : ¬ Fits n D f 0)
    (C : Circuit) (hC : Legal (n + m) C)
    (hcomp : ∀ x z, D x → Q z → C.eval (List.ofFn x ++ enc z) = xor (f x) (H z)) :
    ∃ C' : Circuit, Legal m C' ∧ cost C' + 1 ≤ cost C ∧ ∀ z, Q z → C'.eval (enc z) = H z := by
  classical
  obtain ⟨z0, hz0⟩ := hQ
  obtain ⟨x0, hx0⟩ := exists_point hD0
  obtain ⟨hRB0, hout, hfan⟩ := hC
  have hRB : RB (n + m) C.gates := (RB_iff _ _).1 hRB0
  set gs := C.gates with hgs
  have hout' : C.output < n + m + gs.length := hout
  let Bad : ℕ → Prop := fun j => ∃ hj : j < gs.length, nl gs[j] = true ∧
    ∃ i ∈ gs[j].inputs, ¬ Indep D Q (fun x z => W enc gs x z i)
  by_cases hex : ∃ j, Bad j
  swap
  · exfalso
    apply hD0
    refine fits0 henc f H C ⟨hRB0, hout, hfan⟩ ?_ z0 hz0 x0 hx0 hcomp
    intro j hj hn i hi
    by_contra hni
    exact hex ⟨j, hj, hn, i, hi, hni⟩
  obtain ⟨g, hgdef⟩ : ∃ g, g = Nat.find hex := ⟨_, rfl⟩
  obtain ⟨hg, hnlg, i0, hi0, hni0⟩ : Bad g := hgdef ▸ Nat.find_spec hex
  have hmin : ∀ j (hj : j < gs.length), j < g → nl gs[j] = true →
      ∀ i ∈ gs[j].inputs, Indep D Q (fun x z => W enc gs x z i) := by
    intro j hj hjg hn i hi
    by_contra hni
    exact Nat.find_min hex (hgdef ▸ hjg) ⟨hj, hn, i, hi, hni⟩
  have hsep := sep_prefix henc hRB hfan g hg.le hmin
  set G := gs[g] with hGdef
  have hlen2 : G.inputs.length = 2 := by
    simp only [nl, Bool.and_eq_true, beq_iff_eq] at hnlg
    exact hnlg.1
  have hrbG : ∀ i ∈ G.inputs, i < n + m + g := hRB g hg
  -- choose the operand and the affine replacement gate
  obtain ⟨A, aff, hAin, hAlt, hnA, haff_eval, haff_in, haff_nl, haff_len⟩ :
      ∃ (A : ℕ) (aff : Gate), A ∈ G.inputs ∧ A < n + m + g ∧
        ¬ Indep D Q (fun x z => W enc gs x z A) ∧
        (∀ (M : List Bool) (V : ℕ → Bool), V A = false →
          (∀ a ∈ G.inputs, M.getD (phi2 n m g a) false = V a) →
          aff.op.eval (aff.inputs.map fun i => M.getD i false) = G.op.eval (G.inputs.map V)) ∧
        (∀ i ∈ aff.inputs, ∃ a ∈ G.inputs, i = phi2 n m g a) ∧ nl aff = false ∧
        aff.inputs.length ≤ 2 := by
    obtain ⟨a0, a1, hG⟩ := List.length_eq_two.1 hlen2
    by_cases hf : Indep D Q (fun x z => W enc gs x z a0)
    · have hi0' : i0 = a1 := by
        rw [hG] at hi0
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi0
        rcases hi0 with rfl | rfl
        · exact absurd hf hni0
        · rfl
      subst hi0'
      refine ⟨i0, unG (fun b => G.op.eval [b, false]) (phi2 n m g a0), by simp [hG],
        hrbG _ (by simp [hG]), hni0, ?_, ?_, nl_unG _ _, by have := unG_len (fun b => G.op.eval [b, false]) (phi2 n m g a0); omega⟩
      · intro M V hV hM
        rw [unG_eval, hM a0 (by simp [hG]), hG]
        simp [hV]
      · intro i hi
        exact ⟨a0, by simp [hG], unG_inputs _ _ i hi⟩
    · refine ⟨a0, unG (fun b => G.op.eval [false, b]) (phi2 n m g a1), by simp [hG],
        hrbG _ (by simp [hG]), hf, ?_, ?_, nl_unG _ _, by have := unG_len (fun b => G.op.eval [false, b]) (phi2 n m g a1); omega⟩
      · intro M V hV hM
        rw [unG_eval, hM a1 (by simp [hG]), hG]
        simp [hV]
      · intro i hi
        exact ⟨a1, by simp [hG], unG_inputs _ _ i hi⟩
  -- the two points
  obtain ⟨u, v, z1, hu, hv, hz1, huv⟩ : ∃ u v z1, D u ∧ D v ∧ Q z1 ∧
      W enc gs u z1 A ≠ W enc gs v z1 A := by
    by_contra hcon
    apply hnA
    intro x x' z hx hx' hz
    by_contra hne
    exact hcon ⟨x, x', z, hx, hx', hz, hne⟩
  have hflip : ∀ z, Q z → W enc gs v z A = !(W enc gs u z A) := by
    intro z hz
    have := hsep A hAlt u v z1 z hu hv hz1 hz
    simp only at this
    revert this huv
    cases W enc gs u z1 A <;> cases W enc gs v z1 A <;> cases W enc gs u z A <;>
      cases W enc gs v z A <;> simp
  -- the new circuit
  let sW := phi1 n m A
  let P1 : List Gate := (List.ofFn u).map constG
  let P2 : List Gate := (gs.take g).map (remapG (phi1 n m))
  let P3 : List Gate := List.ofFn (fun i : Fin n => unG (fun s => (if s then v else u) i) sW)
  let P4 : List Gate := List.ofFn (fun j : Fin gs.length => newGate n m g gs aff j.val j.isLt)
  let E := m + n + g + n + gs.length
  let e1 : Gate := unG (fun s => if s then f v else f u) sW
  let e2 : Gate := ⟨GateOp.mod 2, [phi2 n m g C.output, E]⟩
  let e3 : Gate := ⟨GateOp.not, [E + 1]⟩
  have hP1len : P1.length = n := by simp [P1]
  have hP2len : P2.length = g := by simp [P2]; omega
  have hP3len : P3.length = n := by simp [P3]
  have hP4len : P4.length = gs.length := by simp [P4]
  have hP4get : ∀ j (hj : j < P4.length), P4[j] = newGate n m g gs aff j (by omega) := by
    intro j hj; simp [P4]
  have hsWlt : sW < m + n + g := phi1_lt n m g A hAlt
  refine ⟨⟨P1 ++ P2 ++ P3 ++ P4 ++ [e1, e2, e3], E + 2⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  -- reads back
  · rw [RB_iff]
    simp only
    apply RB_append
    · apply RB_append
      · apply RB_append
        · apply RB_append _ _ _ (RB_consts _ _)
          rw [hP1len]
          apply RB_map _ _ _ _ (RB_take _ _ _ hRB)
          intro j i hi
          have := phi1_lt n m j i hi
          omega
        · intro j hj i hi
          simp only [P3, List.getElem_ofFn] at hi
          have := unG_inputs _ _ i hi
          simp only [List.length_append, hP1len, hP2len]
          omega
      · intro j hj i hi
        rw [hP4get j hj] at hi
        simp only [List.length_append, hP1len, hP2len, hP3len]
        unfold newGate at hi
        split_ifs at hi with h1 h2 h3
        · simp only [List.mem_singleton] at hi
          subst hi
          have := phi1_lt n m g (n + m + j) (by omega)
          omega
        · simp only [remapG, List.mem_map] at hi
          obtain ⟨a, ha, rfl⟩ := hi
          have := phi2_lt n m g j a (hRB j (by omega) a ha)
          omega
        · obtain ⟨a, ha, rfl⟩ := haff_in i hi
          have := phi2_lt n m g g a (hrbG a ha)
          omega
        · simp only [remapG, List.mem_map] at hi
          obtain ⟨a, ha, rfl⟩ := hi
          have := phi2_lt n m g j a (hRB j (by omega) a ha)
          omega
    · simp only [List.length_append, hP1len, hP2len, hP3len, hP4len]
      apply RB_cons
      · intro i hi
        have := unG_inputs _ _ i hi
        omega
      apply RB_cons
      · intro i hi
        simp only [e2, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl
        · have := phi2_lt n m g gs.length C.output hout'
          omega
        · omega
      apply RB_cons _ _ _ _ (RB_nil _)
      intro i hi
      simp only [e3, List.mem_cons, List.not_mem_nil, or_false] at hi
      omega
  -- output
  · simp only [Circuit.size, List.length_append, hP1len, hP2len, hP3len, hP4len, E]
    simp
    omega
  -- fan-in
  · intro q hq
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with (((hq | hq) | hq) | hq) | hq | hq | hq
    · simp only [P1, List.mem_map] at hq
      obtain ⟨b, _, rfl⟩ := hq
      simp [constG_inputs]
    · simp only [P2, List.mem_map] at hq
      obtain ⟨b, hb, rfl⟩ := hq
      simpa [remapG] using hfan b (List.mem_of_mem_take hb)
    · simp only [P3, List.mem_ofFn] at hq
      obtain ⟨i, rfl⟩ := hq
      have := unG_len (fun s => (if s then v else u) i) sW
      omega
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
      rw [hP4get]
      unfold newGate
      split_ifs
      · simp
      · simpa [remapG] using hfan _ (List.getElem_mem _)
      · exact haff_len
      · simpa [remapG] using hfan _ (List.getElem_mem _)
    · subst hq
      have := unG_len (fun s => if s then f v else f u) sW
      show (unG _ _).inputs.length ≤ 2
      omega
    · subst hq; simp [e2]
    · subst hq; simp [e3]
  -- cost
  · have hsplit := cnt_split gs P4 g hg hP4len hnlg (by
      intro j hj hn
      rw [hP4get j hj] at hn
      unfold newGate at hn
      split_ifs at hn with h1 h2 h3
      · simp [nl] at hn
      · rw [nl_remap] at hn
        exact absurd hn h2
      · rw [haff_nl] at hn
        exact absurd hn (by simp)
      · rw [nl_remap] at hn
        exact ⟨by omega, hn⟩)
    have c1 : P1.countP nl = 0 := by
      rw [List.countP_eq_zero]
      intro q hq
      simp only [P1, List.mem_map] at hq
      obtain ⟨b, _, rfl⟩ := hq
      simp [nl_constG]
    have c2 : P2.countP nl = (gs.take g).countP nl := by
      simp only [P2, List.countP_map]
      congr 1
      funext q
      simp [nl_remap]
    have c3 : P3.countP nl = 0 := by
      rw [List.countP_eq_zero]
      intro q hq
      simp only [P3, List.mem_ofFn] at hq
      obtain ⟨i, rfl⟩ := hq
      simp [nl_unG]
    have c5 : [e1, e2, e3].countP nl = 0 := by
      have h1 : nl e1 = false := nl_unG _ _
      have h2 : nl e2 = false := rfl
      have h3 : nl e3 = false := nl_of_len (by simp [e3])
      simp [List.countP_cons, h1, h2, h3]
    have hc : cost ⟨P1 ++ P2 ++ P3 ++ P4 ++ [e1, e2, e3], E + 2⟩ =
        P1.countP nl + P2.countP nl + P3.countP nl + P4.countP nl + [e1, e2, e3].countP nl := by
      simp only [cost, List.countP_append]
    have hcC : cost C = gs.countP nl := rfl
    rw [hc, hcC]
    omega
  -- correctness
  · intro z hz
    have hzl := henc z
    -- stage 1
    let L1 := enc z ++ List.ofFn u
    have hL1 : run (enc z) P1 = L1 := run_consts _ _
    have hL1len : L1.length = m + n := by simp [L1, hzl]
    -- stage 2: copy of the prefix on u
    let L2 := run L1 P2
    have hL2len : L2.length = m + n + g := by simp [L2, run_length, hL1len, hP2len]
    have hWu : ∀ w < n + m + g, L2.getD (phi1 n m w) false = W enc gs u z w := by
      have hx1 : (List.ofFn u ++ enc z).length = n + m := by simp [hzl]
      have key := sim (List.ofFn u ++ enc z) (gs.take g) L1 P2 (phi1 n m) (by simp [P2])
        (by
          intro i hi
          rw [hx1] at hi
          rw [← run_take_getD _ _ g (by simp [hzl]; omega)]
          refine ⟨by have := phi1_lt n m 0 i (by omega); omega, ?_⟩
          by_cases h1 : i < n
          · have e : phi1 n m i = m + i := by simp [phi1, h1]
            rw [e]
            change _ = W enc gs u z i
            rw [W_input henc u z h1]
            simp only [L1]
            rw [List.getD_append_right _ _ _ _ (by omega)]
            simp [hzl, h1]
          · have e : phi1 n m i = i - n := by simp [phi1, h1]; omega
            rw [e]
            change _ = W enc gs u z i
            rw [W_zin henc u z (by omega) (by omega)]
            simp only [L1]
            rw [List.getD_append _ _ _ _ (by omega)])
        (by
          intro j hj
          rw [hx1, hL1len, phi1_gate]
          omega)
        (by
          intro j hj M _ _ hM
          have hj2 : j < (gs.take g).length := by simpa [P2] using hj
          have hj3 : j < gs.length := by simp at hj2; omega
          simp only [P2, List.getElem_map]
          exact remap_obl _ _ _ j hj2 (by
            rw [hx1]
            intro i hi
            exact hRB j hj3 i (by simpa [List.getElem_take] using hi)) M hM)
      intro w hw
      have := key w (by simp [hzl]; omega)
      rw [this, ← run_take_getD _ _ g (by simp [hzl]; omega)]
      rfl
    let s := W enc gs u z A
    have hs : L2.getD sW false = s := hWu A hAlt
    let xs : Fin n → Bool := if s then v else u
    have hxs : D xs := by
      simp only [xs]
      split_ifs
      · exact hv
      · exact hu
    have hxsA : W enc gs xs z A = false := by
      simp only [xs]
      split_ifs with hs'
      · rw [hflip z hz]; simp only [s] at hs'; simp [hs']
      · simpa using hs'
    -- stage 3: switched block
    let L3 := run L2 P3
    have hL3len : L3.length = m + n + g + n := by simp [L3, run_length, hL2len, hP3len]
    have hL3x : ∀ i (hi : i < n), L3.getD (m + n + g + i) false = xs ⟨i, hi⟩ := by
      intro i hi
      have := run_getD_gate L2 P3 (j := i) (by rw [hP3len]; exact hi)
      rw [hL2len] at this
      rw [this]
      simp only [P3, List.getElem_ofFn]
      rw [unG_eval, run_getD_lt _ _ (by omega), hs]
    have hL3z : ∀ i < m, L3.getD i false = (enc z).getD i false := by
      intro i hi
      rw [show L3 = run (run L1 P2) P3 from rfl,
        run_getD_lt _ _ (show i < (run L1 P2).length by rw [run_length, hL1len]; omega),
        run_getD_lt _ _ (show i < L1.length by rw [hL1len]; omega)]
      simp only [L1]
      rw [List.getD_append _ _ _ _ (by rw [hzl]; omega)]
    -- stage 4: the second copy
    let L4 := run L3 P4
    have hL4len : L4.length = E := by simp [L4, run_length, hL3len, hP4len, E]
    have hx2 : (List.ofFn xs ++ enc z).length = n + m := by simp [hzl]
    have hW2 : ∀ w < n + m + gs.length, L4.getD (phi2 n m g w) false = W enc gs xs z w := by
      have key := sim (List.ofFn xs ++ enc z) gs L3 P4 (phi2 n m g) hP4len
        (by
          intro i hi
          rw [hx2] at hi
          refine ⟨by have := phi2_lt n m g 0 i (by omega); omega, ?_⟩
          change _ = W enc gs xs z i
          by_cases h1 : i < n
          · have e : phi2 n m g i = m + n + g + i := by simp [phi2, h1]; omega
            rw [e, hL3x i h1, W_input henc xs z h1]
          · have e : phi2 n m g i = i - n := by simp [phi2, h1]; omega
            rw [e, hL3z _ (by omega), W_zin henc xs z (by omega) (by omega)])
        (by
          intro j hj
          rw [hx2, hL3len, phi2_gate]
          omega)
        (by
          intro j hj M hpre hMlen hM
          rw [hP4get j hj]
          unfold newGate
          split_ifs with h1 h2 h3
          · -- copied nonlinear prefix gate
            rw [hx2]
            simp only [List.map_cons, List.map_nil]
            rw [and1_eval, getD_prefix hpre (by
              have := phi1_lt n m g (n + m + j) (by omega); omega)]
            have e1' : L3.getD (phi1 n m (n + m + j)) false = L2.getD (phi1 n m (n + m + j)) false :=
              run_getD_lt _ _ (by have := phi1_lt n m g (n + m + j) (by omega); omega)
            rw [e1', hWu _ (by omega)]
            have := indep_gate henc hRB (by omega) (hmin j (by omega) h1 h2) u xs z hu hxs hz
            simp only at this
            rw [this]
            rfl
          · exact remap_obl _ _ _ j (by omega) (by rw [hx2]; exact hRB j (by omega)) M hM
          · -- the eliminated gate
            have hjg : j = g := h3
            subst hjg
            rw [haff_eval M (W enc gs xs z) hxsA (fun a ha => hM a (by rw [hx2]; exact hrbG a ha)), hx2]
            exact (W_gate henc hRB hg xs z).symm
          · exact remap_obl _ _ _ j (by omega) (by rw [hx2]; exact hRB j (by omega)) M hM)
      intro w hw
      rw [key w (by rw [hx2]; exact hw)]
      rfl
    -- final gates
    have ho : L4.getD (phi2 n m g C.output) false = xor (f xs) (H z) := by
      rw [hW2 _ hout']
      have := hcomp xs z hxs hz
      unfold Circuit.eval at this
      rw [wires_eq] at this
      exact this
    have hsW4 : L4.getD sW false = s := by
      rw [show L4 = run (run L2 P3) P4 from rfl,
        run_getD_lt _ _ (show sW < (run L2 P3).length by rw [run_length, hL2len]; omega),
        run_getD_lt _ _ (show sW < L2.length by rw [hL2len]; omega), hs]
    have hfx : (if s then f v else f u) = f xs := by
      simp only [xs]; split_ifs <;> rfl
    unfold Circuit.eval
    rw [wires_eq]
    simp only
    simp only [run_append]
    rw [hL1]
    change (run L4 [e1, e2, e3]).getD (E + 2) false = H z
    simp only [run_cons, run_nil, stp]
    have hp1 : phi2 n m g C.output < E := by
      have := phi2_lt n m g gs.length C.output hout'
      simp only [E]; omega
    simp only [e1, e2, e3, unG_eval, hsW4, hfx, List.map_cons, List.map_nil]
    rw [List.getD_append_right _ _ _ _ (by simp [hL4len])]
    simp only [List.length_append, hL4len, List.length_cons, List.length_nil]
    rw [show E + 2 - (E + 1 + 1) = 0 by omega]
    simp only [List.getD_cons_zero, not_eval, mod2_eval]
    rw [List.getD_append_right _ _ _ _ (by simp [hL4len]),
      List.getD_append _ _ _ _ (by simp [hL4len]; omega)]
    simp only [List.length_append, hL4len, List.length_cons, List.length_nil]
    rw [show E + 1 - (E + (0 + 1)) = 0 by omega, List.getD_cons_zero,
      List.getD_append_right _ _ _ _ (by rw [hL4len]), hL4len, Nat.sub_self, List.getD_cons_zero, ho]
    cases f xs <;> cases H z <;> rfl

def psi1 (n m : ℕ) (i : ℕ) : ℕ := if i < n then i else i + m

def psi2 (n m k : ℕ) (i : ℕ) : ℕ := if i < m then n + i else i + n + k

theorem combine {n m : ℕ} (F : Circuit) (hF : Legal n F) (Cr : Circuit) (hCr : Legal m Cr) :
    ∃ Cb : Circuit, Legal (n + m) Cb ∧ cost Cb = cost F + cost Cr ∧
      ∀ xl zl : List Bool, xl.length = n → zl.length = m →
        Cb.eval (xl ++ zl) = xor (F.eval xl) (Cr.eval zl) := by
  obtain ⟨hFRB0, hFout, hFfan⟩ := hF
  obtain ⟨hCRB0, hCout, hCfan⟩ := hCr
  have hFRB : RB n F.gates := (RB_iff _ _).1 hFRB0
  have hCRB : RB m Cr.gates := (RB_iff _ _).1 hCRB0
  have hFout' : F.output < n + F.gates.length := hFout
  have hCout' : Cr.output < m + Cr.gates.length := hCout
  let k := F.gates.length
  let Fg := F.gates.map (remapG (psi1 n m))
  let Cg := Cr.gates.map (remapG (psi2 n m k))
  let K := n + m + k + Cr.gates.length
  let e1 : Gate := ⟨GateOp.mod 2, [psi1 n m F.output, psi2 n m k Cr.output]⟩
  let e2 : Gate := ⟨GateOp.not, [K]⟩
  have hp1 : psi1 n m F.output < n + m + k := by
    simp only [psi1, k]; split_ifs <;> omega
  have hp2 : psi2 n m k Cr.output < K := by
    simp only [psi2, K, k]; split_ifs <;> omega
  refine ⟨⟨Fg ++ Cg ++ [e1, e2], K + 1⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [RB_iff]
    apply RB_append
    · apply RB_append
      · apply RB_map _ _ _ _ hFRB
        intro j i hi
        simp only [psi1]; split_ifs <;> omega
      · simp only [Fg, List.length_map]
        apply RB_map _ _ _ _ hCRB
        intro j i hi
        simp only [psi2, k]; split_ifs <;> omega
    · simp only [Fg, Cg, List.length_append, List.length_map]
      apply RB_cons
      · intro i hi
        simp only [e1, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl <;> omega
      apply RB_cons _ _ _ _ (RB_nil _)
      intro i hi
      simp only [e2, List.mem_cons, List.not_mem_nil, or_false] at hi
      omega
  · simp [Circuit.size, Fg, Cg, K, k]
    omega
  · intro q hq
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with (hq | hq) | hq | hq
    · simp only [Fg, List.mem_map] at hq
      obtain ⟨b, hb, rfl⟩ := hq
      simpa [remapG] using hFfan b hb
    · simp only [Cg, List.mem_map] at hq
      obtain ⟨b, hb, rfl⟩ := hq
      simpa [remapG] using hCfan b hb
    · subst hq; simp [e1]
    · subst hq; simp [e2]
  · have h1 : nl e1 = false := rfl
    have h2 : nl e2 = false := nl_of_len (by simp [e2])
    simp [cost, List.countP_append, Fg, Cg, List.countP_map, h1, h2, Function.comp_def, nl_remap]
  · intro xl zl hxl hzl
    let L := xl ++ zl
    have hLlen : L.length = n + m := by simp [L, hxl, hzl]
    let L1 := run L Fg
    have hL1len : L1.length = n + m + k := by simp [L1, run_length, hLlen, Fg, k]
    have hs1 := sim xl F.gates L Fg (psi1 n m) (by simp [Fg])
      (by
        intro i hi
        rw [hxl] at hi
        have e : psi1 n m i = i := by simp [psi1, hi]
        rw [e, run_getD_lt _ _ (by omega)]
        refine ⟨by omega, ?_⟩
        simp only [L]
        rw [List.getD_append _ _ _ _ (by omega)])
      (by
        intro j hj
        rw [hxl, hLlen]
        simp only [psi1]; split_ifs <;> omega)
      (by
        intro j hj M _ _ hM
        simp only [Fg, List.getElem_map]
        have hj' : j < F.gates.length := by simpa [Fg] using hj
        exact remap_obl _ _ _ j hj' (by rw [hxl]; exact hFRB j hj') M hM)
    let L2 := run L1 Cg
    have hL2len : L2.length = K := by simp [L2, run_length, hL1len, Cg, K]
    have hs2 := sim zl Cr.gates L1 Cg (psi2 n m k) (by simp [Cg])
      (by
        intro i hi
        rw [hzl] at hi
        have e : psi2 n m k i = n + i := by simp [psi2, hi]
        rw [e]
        refine ⟨by omega, ?_⟩
        rw [run_getD_lt zl _ (by omega), show L1 = run L Fg from rfl,
          run_getD_lt L _ (by rw [hLlen]; omega)]
        simp only [L]
        rw [List.getD_append_right _ _ _ _ (by omega), hxl, Nat.add_sub_cancel_left])
      (by
        intro j hj
        rw [hzl, hL1len]
        simp only [psi2]; split_ifs <;> omega)
      (by
        intro j hj M _ _ hM
        simp only [Cg, List.getElem_map]
        have hj' : j < Cr.gates.length := by simpa [Cg] using hj
        exact remap_obl _ _ _ j hj' (by rw [hzl]; exact hCRB j hj') M hM)
    have hFo : L2.getD (psi1 n m F.output) false = F.eval xl := by
      simp only [L2]
      rw [run_getD_lt _ _ (by omega), hs1 _ (by omega)]
      rfl
    have hCo : L2.getD (psi2 n m k Cr.output) false = Cr.eval zl := by
      simp only [L2]
      rw [hs2 _ (by omega)]
      rfl
    unfold Circuit.eval
    rw [wires_eq]
    simp only
    rw [run_append, run_append]
    change (run L2 [e1, e2]).getD (K + 1) false = _
    simp only [run_cons, run_nil, stp]
    simp only [e1, e2, List.map_cons, List.map_nil]
    rw [List.getD_append_right _ _ _ _ (by simp [hL2len])]
    simp only [List.length_append, hL2len, List.length_cons, List.length_nil, Nat.zero_add,
      Nat.sub_self, List.getD_cons_zero]
    rw [List.getD_append_right _ _ _ _ (by simp [hL2len])]
    simp only [hL2len, Nat.sub_self, List.getD_cons_zero, not_eval, mod2_eval, hFo, hCo]
    simp only [Bool.not_not]
    rfl

theorem foldl_xor_shift (l : List Bool) (b c : Bool) :
    l.foldl xor (xor b c) = xor (l.foldl xor b) c := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldl_cons]
    rw [show xor (xor b c) a = xor (xor b a) c by cases a <;> cases b <;> cases c <;> rfl, ih]

theorem flat_len {n : ℕ} : ∀ (t : ℕ) (x : Fin t → Fin n → Bool),
    (List.ofFn (fun i => List.ofFn (x i))).flatten.length = t * n := by
  intro t
  induction t with
  | zero => intro x; simp
  | succ t ih =>
    intro x
    rw [List.ofFn_succ, List.flatten_cons, List.length_append, ih]
    simp
    ring

theorem flat_succ {n t : ℕ} (x : Fin (t + 1) → Fin n → Bool) :
    (List.ofFn (fun i => List.ofFn (x i))).flatten =
      List.ofFn (x 0) ++ (List.ofFn (fun i : Fin t => List.ofFn (x i.succ))).flatten := by
  rw [List.ofFn_succ, List.flatten_cons]

theorem fold_succ {t : ℕ} (F : Fin (t + 1) → Bool) (b : Bool) :
    (List.ofFn F).foldl xor b = xor (F 0) ((List.ofFn (fun i : Fin t => F i.succ)).foldl xor b) := by
  rw [List.ofFn_succ, List.foldl_cons, foldl_xor_shift]
  cases F 0 <;> cases (List.ofFn (fun i : Fin t => F i.succ)).foldl xor b <;> rfl

theorem lower : ∀ (t n d s : ℕ) (D : Fin t → (Fin n → Bool) → Prop)
    (f : Fin t → (Fin n → Bool) → Bool) (R : (Fin d → Bool) → Prop)
    (h : (Fin d → Bool) → Bool), (∃ y, R y) → (∀ i, ¬ Fits n (D i) (f i) 0) →
    ∀ C : Circuit, Legal (t * n + d) C → cost C ≤ s →
      (∀ (x : Fin t → Fin n → Bool) (y : Fin d → Bool), (∀ i, D i (x i)) → R y →
        C.eval ((List.ofFn (fun i => List.ofFn (x i))).flatten ++ List.ofFn y) =
          (List.ofFn (fun i => f i (x i))).foldl Bool.xor (h y)) →
      ∃ b : ℕ, t + b ≤ s ∧ Fits d R h b := by
  intro t
  induction t with
  | zero =>
    intro n d s D f R h _ _ C hC hc hcomp
    refine ⟨s, by omega, C, by simpa using hC, hc, ?_⟩
    intro y hy
    have := hcomp (fun i => Fin.elim0 i) y (fun i => Fin.elim0 i) hy
    simpa using this
  | succ t ih =>
    intro n d s D f R h hR hD C hC hc hcomp
    have heq : (t + 1) * n + d = n + (t * n + d) := by ring
    rw [heq] at hC
    have hpts : ∀ i, ∃ x, D i x := fun i => exists_point (hD i)
    choose xp hxp using hpts
    obtain ⟨y0, hy0⟩ := hR
    obtain ⟨C', hC', hcost, hcomp'⟩ := step
      (ζ := (Fin t → Fin n → Bool) × (Fin d → Bool))
      (enc := fun p => (List.ofFn (fun i => List.ofFn (p.1 i))).flatten ++ List.ofFn p.2)
      (Q := fun p => (∀ i, D i.succ (p.1 i)) ∧ R p.2) (m := t * n + d)
      (by intro p; rw [List.length_append, flat_len, List.length_ofFn])
      (f 0) (fun p => (List.ofFn (fun i => f i.succ (p.1 i))).foldl Bool.xor (h p.2))
      ⟨(fun i => xp i.succ, y0), fun i => hxp i.succ, hy0⟩ (hD 0) C hC
      (by
        intro x p hx hp
        have := hcomp (Fin.cons x p.1) p.2 (by
          intro i
          refine Fin.cases ?_ ?_ i
          · simpa using hx
          · intro i; simpa using hp.1 i) hp.2
        rw [flat_succ, List.append_assoc, fold_succ] at this
        simpa using this)
    obtain ⟨b, hb, hfit⟩ := ih n d (s - 1) (fun i => D i.succ) (fun i => f i.succ) R h
      ⟨y0, hy0⟩ (fun i => hD i.succ) C' hC' (by omega)
      (fun x y hx hy => hcomp' (x, y) ⟨hx, hy⟩)
    exact ⟨b, by omega, hfit⟩

theorem upper : ∀ (t n d s : ℕ) (D : Fin t → (Fin n → Bool) → Prop)
    (f : Fin t → (Fin n → Bool) → Bool) (R : (Fin d → Bool) → Prop)
    (h : (Fin d → Bool) → Bool), (∀ i, Fits n (D i) (f i) 1) →
    (∃ b : ℕ, t + b ≤ s ∧ Fits d R h b) →
    ∃ C : Circuit, Legal (t * n + d) C ∧ cost C ≤ s ∧
      (∀ (x : Fin t → Fin n → Bool) (y : Fin d → Bool), (∀ i, D i (x i)) → R y →
        C.eval ((List.ofFn (fun i => List.ofFn (x i))).flatten ++ List.ofFn y) =
          (List.ofFn (fun i => f i (x i))).foldl Bool.xor (h y)) := by
  intro t
  induction t with
  | zero =>
    intro n d s D f R h _ hb
    obtain ⟨b, hb, C, hC, hc, hcomp⟩ := hb
    refine ⟨C, by simpa using hC, by omega, ?_⟩
    intro x y _ hy
    simpa using hcomp y hy
  | succ t ih =>
    intro n d s D f R h hF hb
    obtain ⟨b, hb, hfit⟩ := hb
    obtain ⟨Cr, hCr, hcr, hcompr⟩ := ih n d (s - 1) (fun i => D i.succ) (fun i => f i.succ) R h
      (fun i => hF i.succ) ⟨b, by omega, hfit⟩
    obtain ⟨F, hFl, hFc, hFcomp⟩ := hF 0
    obtain ⟨Cb, hCb, hcb, hcompb⟩ := combine F hFl Cr hCr
    have heq : (t + 1) * n + d = n + (t * n + d) := by ring
    refine ⟨Cb, by rw [heq]; exact hCb, by omega, ?_⟩
    intro x y hx hy
    rw [flat_succ, List.append_assoc, fold_succ, hcompb _ _ (by simp) (by rw [List.length_append, flat_len, List.length_ofFn]),
      hFcomp _ (hx 0), hcompr (fun i => x i.succ) y (fun i => hx i.succ) hy]

end PEqualNP.Outside.L_pcx_595_aux

theorem PEqualNP.Outside.L_pcx_595 : letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
let Circ := PEqualNP.CircuitLowerBounds.Circuit
let legal := fun (n : ℕ) (C : Circ) =>
  PEqualNP.MetaComplexity.NestedCover.ReadsBack n C ∧ C.output < n + C.size ∧
    ∀ g ∈ C.gates, g.inputs.length ≤ 2
let cost := fun (C : Circ) => C.gates.countP (fun g =>
  (g.inputs.length == 2) && xor (xor (g.op.eval [false,false]) (g.op.eval [false,true]))
    (xor (g.op.eval [true,false]) (g.op.eval [true,true])))
let fits := fun (n : ℕ) (D : (Fin n → Bool) → Prop) (f : (Fin n → Bool) → Bool) (s : ℕ) =>
  ∃ C : Circ, legal n C ∧ cost C ≤ s ∧ ∀ x, D x → C.eval (List.ofFn x) = f x
∀ (t n d s : ℕ) (D : Fin t → (Fin n → Bool) → Prop) (f : Fin t → (Fin n → Bool) → Bool)
  (R : (Fin d → Bool) → Prop) (h : (Fin d → Bool) → Bool),
  (∃ y, R y) → (∀ i, fits n (D i) (f i) 1 ∧ ¬ fits n (D i) (f i) 0) →
  ((∃ C : Circ, legal (t*n+d) C ∧ cost C ≤ s ∧
    ∀ (x : Fin t → Fin n → Bool) (y : Fin d → Bool), (∀ i, D i (x i)) → R y →
      C.eval ((List.ofFn (fun i => List.ofFn (x i))).flatten ++ List.ofFn y) =
        (List.ofFn (fun i => f i (x i))).foldl Bool.xor (h y)) ↔
  ∃ b : ℕ, t+b ≤ s ∧ fits d R h b) := by
  intro Circ legal cost fits t n d s D f R h hR hfi
  have hcost : ∀ C, cost C = PEqualNP.Outside.L_pcx_595_aux.cost C := by
    intro C
    unfold PEqualNP.Outside.L_pcx_595_aux.cost PEqualNP.Outside.L_pcx_595_aux.nl
    simp only [cost]
    congr 1
    funext g
    congr 1
    rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq]
  have hfits : ∀ n D f s, fits n D f s ↔ PEqualNP.Outside.L_pcx_595_aux.Fits n D f s := by
    intro n D f s
    simp only [fits, PEqualNP.Outside.L_pcx_595_aux.Fits, hcost]
    rfl
  constructor
  · rintro ⟨C, hC, hc, hcomp⟩
    obtain ⟨b, hb, hfit⟩ := PEqualNP.Outside.L_pcx_595_aux.lower t n d s D f R h hR
      (fun i => fun hh => (hfi i).2 ((hfits _ _ _ _).2 hh)) C hC (by rw [← hcost]; exact hc) hcomp
    exact ⟨b, hb, (hfits _ _ _ _).2 hfit⟩
  · rintro ⟨b, hb, hfit⟩
    obtain ⟨C, hC, hc, hcomp⟩ := PEqualNP.Outside.L_pcx_595_aux.upper t n d s D f R h
      (fun i => (hfits _ _ _ _).1 (hfi i).1) ⟨b, hb, (hfits _ _ _ _).1 hfit⟩
    exact ⟨C, hC, by rw [hcost]; exact hc, hcomp⟩
