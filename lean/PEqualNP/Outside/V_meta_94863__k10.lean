import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Tauto

-- Pairs-BFS lower-bound engine (backward runs over row pairs, hashed state tables): adapted from sonuishaq67
-- (open-goat/pequalnp-proofs PR 78944), Apache License 2.0.
namespace PEqualNP.Outside.V_meta_94863__k10
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (0x1515153f153f153f) 64) 0x1515153f153f557f
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

def gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union {n : ℕ} (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def suppsFrom {n : ℕ} (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree {n : ℕ} (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom {n : ℕ} (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), Agree x y L w w' →
      Agree x y (suppsFrom gs L) (wiresFrom gs w) (wiresFrom gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [gateSupp L g])
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq] at hj
      rw [h1, getD_snoc_eq, h2, getD_snoc_eq]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi => hj i ((mem_gateSupp L g i).2 ⟨a, ha, hi⟩))
    · rw [getD_snoc_ne _ _ _ _ hjl] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact h3 j hj

theorem agree_inputs {n : ℕ} (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

def Cnt {n : ℕ} (t : ℕ) (L : List (Finset (Fin n))) : Prop :=
  ∀ W : Finset ℕ, (W.biUnion fun j => L.getD j ∅).card ≤ t + W.card

theorem cnt_inputs {n : ℕ} : Cnt 0 (inputSupps n) := by
  intro W
  refine le_trans Finset.card_biUnion_le ?_
  rw [zero_add, Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro j _
  by_cases hjn : j < n
  · simp [inputSupps, hjn]
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem cnt_step {n : ℕ} (t : ℕ) (L : List (Finset (Fin n))) (g : Gate) (hg : g.inputs.length ≤ 2)
    (h : Cnt t L) : Cnt (t + 1) (L ++ [gateSupp L g]) := by
  intro W
  by_cases hW : L.length ∈ W
  · have hsub : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        ⊆ ((W.erase L.length ∪ g.inputs.toFinset).biUnion fun j => L.getD j ∅) := by
      intro i hi
      rw [Finset.mem_biUnion] at hi ⊢
      obtain ⟨j, hjW, hij⟩ := hi
      by_cases hjl : j = L.length
      · subst hjl
        rw [getD_snoc_eq] at hij
        obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g i).1 hij
        exact ⟨a, Finset.mem_union_right _ (List.mem_toFinset.2 ha), hia⟩
      · rw [getD_snoc_ne _ _ _ _ hjl] at hij
        exact ⟨j, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hjl, hjW⟩), hij⟩
    have hc1 : (W.erase L.length ∪ g.inputs.toFinset).card ≤ (W.card - 1) + 2 := by
      refine le_trans (Finset.card_union_le _ _) ?_
      rw [Finset.card_erase_of_mem hW]
      exact Nat.add_le_add_left (le_trans (List.toFinset_card_le _) hg) _
    have hWpos : 1 ≤ W.card := Finset.card_pos.2 ⟨_, hW⟩
    have := h (W.erase L.length ∪ g.inputs.toFinset)
    have := Finset.card_le_card hsub
    omega
  · have heq : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        = (W.biUnion fun j => L.getD j ∅) := by
      apply Finset.biUnion_congr rfl
      intro j hj
      exact getD_snoc_ne _ _ _ _ (fun e => hW (e ▸ hj))
    rw [heq]
    have := h W
    omega

theorem cnt_suppsFrom {n : ℕ} (gs : List Gate) : ∀ (t : ℕ) (L : List (Finset (Fin n))),
    (∀ g ∈ gs, Ok g) → Cnt t L → Cnt (t + gs.length) (suppsFrom gs L) := by
  induction gs with
  | nil => intro t L _ h; exact h
  | cons g gs ih =>
    intro t L hok h
    have := ih (t + 1) (L ++ [gateSupp L g]) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
      (cnt_step t L g (hok g List.mem_cons_self).2 h)
    rw [List.length_cons, show t + (gs.length + 1) = t + 1 + gs.length by omega]
    exact this

theorem dep_lower_set (n : ℕ) (f : (Fin n → Bool) → Bool) (T : Finset (Fin n))
    (hdep : ∀ i ∈ T, ∃ x : Fin n → Bool, f (Function.update x i (!x i)) ≠ f x)
    (s : ℕ) (h : HasCircuitSize n f s) : T.card ≤ s + 1 := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set S := (suppsFrom C.gates (inputSupps n)).getD C.output ∅ with hS
  have hall : T ⊆ S := by
    intro i hiT
    by_contra hi
    obtain ⟨x, hx⟩ := hdep i hiT
    apply hx
    have hag := (agree_wiresFrom (Function.update x i (!x i)) x C.gates _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ i := fun e => hi (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hev, ← hev]
    exact hag
  have hc := cnt_suppsFrom C.gates 0 (inputSupps n) ok cnt_inputs {C.output}
  simp only [Finset.singleton_biUnion, Finset.card_singleton, zero_add] at hc
  rw [← hS] at hc
  have := Finset.card_le_card hall
  omega

def normGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

theorem normGate_eval (g : Gate) (F : ℕ → Bool) :
    (normGate g).op.eval ((normGate g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [normGate]
  cases inputs <;> simp [GateOp.eval]

def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

theorem normGate_nok (g : Gate) (h : Ok g) : NOk (normGate g) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  rcases hop with h | h | h
  · have : op = GateOp.and := h
    subst this; exact ⟨⟨Or.inl rfl, hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.or := h
    subst this; exact ⟨⟨Or.inr (Or.inl rfl), hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.not := h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩ <;> simp [normGate] <;> omega

theorem wiresFrom_norm (gs : List Gate) : ∀ w : List Bool,
    wiresFrom (gs.map normGate) w = wiresFrom gs w := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have s1 : wiresFrom ((g :: gs).map normGate) w = wiresFrom (gs.map normGate)
        (w ++ [(normGate g).op.eval ((normGate g).inputs.map fun i => w.getD i false)]) := rfl
    have s2 : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [s1, s2, normGate_eval, ih]

abbrev Stat := Sum Bool ℕ

def statVal (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def statValid (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | Sum.inl c :: _ => (none, Sum.inl (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Sum.inr m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Sum.inl false)

def CleanG (m : ℕ) (g : Gate) : Prop :=
  (g.op = GateOp.not ∧ ∃ j, j < m ∧ g.inputs = [j]) ∨
  ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ ∃ j k, j < m ∧ k < m ∧ g.inputs = [j, k])

theorem cleanG_lt {m : ℕ} {g : Gate} (h : CleanG m g) : ∀ a ∈ g.inputs, a < m := by
  rcases h with ⟨_, j, hj, hin⟩ | ⟨_, j, k, hj, hk, hin⟩
  · intro a ha; simp [hin] at ha; omega
  · intro a ha; simp [hin] at ha; rcases ha with rfl | rfl <;> omega

def CleanL (n : ℕ) (gs : List Gate) : Prop :=
  ∀ p g, gs[p]? = some g → CleanG (n + p) g

theorem simplify_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; simp [Ok])
  · simp at hg
  · simp at hg

theorem simplify_clean (op : GateOp) (m : ℕ) (ins : List Stat)
    (hv : ∀ s ∈ ins, statValid m s) :
    ∀ g ∈ (simplify op m ins).1, CleanG m g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg
    subst hg
    exact Or.inr ⟨Or.inl rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg
    subst hg
    exact Or.inr ⟨Or.inr rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;> simp [simpNot] at hg
    subst hg
    exact Or.inl ⟨rfl, _, hv (Sum.inr _) (by simp), rfl⟩
  · simp at hg
  · simp at hg

theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Sum.inl c ∈ ins) :
    (simplify op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, statValid w.length s) :
    statValid (w.length + (simplify op w.length ins).1.toList.length) (simplify op w.length ins).2 ∧
    statVal (wiresFrom (simplify op w.length ins).1.toList w) (simplify op w.length ins).2
      = op.eval (ins.map (statVal w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, statValid, statVal, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem elim_cons (n : ℕ) (g : Gate) (gs : List Gate) (acc : List Stat × List Gate) :
    elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl

theorem elim_append (n : ℕ) (pre post : List Gate) (acc : List Stat × List Gate) :
    elim n (pre ++ post) acc = elim n post (elim n pre acc) := by
  simp [elim, List.foldl_append]

theorem elim_fst_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).1.length = acc.1.length + gs.length := by
  induction gs with
  | nil => intro acc; rfl
  | cons g gs ih =>
    intro acc
    rw [elim_cons, ih]
    simp only [elimStep, List.length_append, List.length_cons, List.length_nil]
    omega

theorem elim_getD (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    rw [elim_cons, ih (elimStep n acc g) (by simp [elimStep]; omega)]
    exact getD_snoc_ne _ _ _ _ (by omega)

theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem elim_ok (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, Ok g) → ∀ g ∈ (elim n gs acc).2, Ok g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (elimStep n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simplify_ok _ _ _ g' (by simpa using h1)

theorem elim_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (elimStep n acc g)
    have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := toList_length_le (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
      omega
    rw [elim_cons, List.length_cons]; omega

theorem elim_len_lt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Sum.inl false) = Sum.inl c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    rw [elim_cons, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
        apply simplify_count
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
        rw [hnone]; simp
      have := elim_len n gs (elimStep n acc g)
      omega
    · have hex' : ∃ g' ∈ gs, k ∈ g'.inputs := by
        obtain ⟨g', hg', hk'⟩ := hex
        rcases List.mem_cons.1 hg' with rfl | h
        · exact absurd hk' hkg
        · exact ⟨g', h, hk'⟩
      have h1 := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
        (by simp [elimStep]; omega)
        (by
          obtain ⟨c, hc⟩ := hc
          refine ⟨c, ?_⟩
          simp only [elimStep]
          rw [getD_snoc_ne _ _ _ _ (by omega)]; exact hc)
        hex'
      have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
        omega
      omega

theorem statValid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, statValid m s → statValid m' s
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem statVal_append (w t : List Bool) : ∀ s : Stat, statValid w.length s →
    statVal (w ++ t) s = statVal w s
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false)) ∧
    statVal (wiresFrom acc.2 y) (acc.1.getD i (Sum.inl false)) = w.getD i false

theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (statVal w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, _⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show statValid (n + (acc.2 ++ r.1.toList).length) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) ∧
      statVal (wiresFrom (acc.2 ++ r.1.toList) y) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨statValid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, statVal_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

theorem elim_clean (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, Ok g) → (∀ i, statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false))) →
    CleanL n acc.2 → CleanL n (elim n gs acc).2 := by
  induction gs with
  | nil => intro acc _ _ hc; exact hc
  | cons g gs ih =>
    intro acc hok hv hc
    have hstep := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    apply hstep
    · intro i
      set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
      have hgok := hok g List.mem_cons_self
      have hs := simplify_sound g.op hgok.1 (List.replicate (n + acc.2.length) false) ins
        (by simpa [hins] using hgok.2)
        (by
          intro s hs
          obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
          simpa using hv a)
      simp only [List.length_replicate] at hs
      show statValid (n + (acc.2 ++ _).length) ((acc.1 ++ [_]).getD i (Sum.inl false))
      rw [List.length_append, ← Nat.add_assoc]
      by_cases hil : i = acc.1.length
      · subst hil; rw [getD_snoc_eq]; exact hs.1
      · rw [getD_snoc_ne _ _ _ _ hil]; exact statValid_mono (by omega) _ (hv i)
    · intro p g' hp
      simp only [elimStep] at hp
      by_cases hlt : p < acc.2.length
      · rw [List.getElem?_append_left hlt] at hp
        exact hc p g' hp
      · rw [List.getElem?_append_right (by omega)] at hp
        set r := simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false)) with hr
        cases ho : r.1 with
        | none => simp [ho] at hp
        | some g0 =>
          rw [ho] at hp
          have hp0 : p - acc.2.length = 0 := by
            have := (List.getElem?_eq_some_iff.1 hp).1
            simp at this; omega
          have hpeq : p = acc.2.length := by omega
          rw [hp0] at hp
          simp at hp
          subst hp
          rw [hpeq]
          exact simplify_clean g.op (n + acc.2.length) _ (by
            intro s hs
            obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
            exact hv a) g0 (by rw [← hr, ho]; rfl)

def initStats (n : ℕ) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => Sum.inr (i : ℕ)) ++ [Sum.inl b]

theorem initStats_last (n : ℕ) (b : Bool) :
    (initStats n b).getD n (Sum.inl false) = Sum.inl b :=
  getD_snoc_len _ _ _ _ (by simp)

theorem inv_init (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (initStats n b, []) := by
  refine ⟨by simp [initStats], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => (Sum.inr (i : ℕ) : Stat))).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [initStats]
    rw [getD_snoc_len _ _ _ _ l1, getD_snoc_len _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [initStats]
    rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, statValid, statVal, wiresFrom]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      exact ⟨trivial, rfl⟩

theorem ofFn_snoc (n : ℕ) (y : Fin n → Bool) (b : Bool) :
    List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool) = List.ofFn y ++ [b] := by
  rw [List.ofFn_succ']
  simp

theorem supp_noread (n : ℕ) (gs : List Gate) : ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, n ∉ g.inputs) → (∀ j : ℕ, j ≠ n → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, j ≠ n → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem inputSupps_getD (m j : ℕ) (h : j < m) :
    (inputSupps m).getD j ∅ = {⟨j, h⟩} := by
  simp [inputSupps, h]

theorem inputSupps_noread (n : ℕ) : ∀ j : ℕ, j ≠ n →
    Fin.last n ∉ (inputSupps (n + 1)).getD j ∅ := by
  intro j hj
  by_cases hlt : j < n + 1
  · have e : (inputSupps (n + 1)).getD j ∅ = {⟨j, hlt⟩} := inputSupps_getD (n + 1) j hlt
    rw [e, Finset.mem_singleton]
    intro e'
    exact hj (by have := congrArg Fin.val e'; simpa using this.symm)
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

def val (gs : List Gate) (n : ℕ) (a : ℕ) : BFn n :=
  fun x => (wiresFrom gs (List.ofFn x)).getD a false

theorem val_input (gs : List Gate) (n : ℕ) (i : Fin n) : val gs n i = fun x => x i := by
  funext x
  unfold val
  rw [getD_wiresFrom _ _ _ (by simp)]
  simp

theorem split_at {α : Type} (gs : List α) (p : ℕ) (g : α) (hp : gs[p]? = some g) :
    ∃ pre post, gs = pre ++ g :: post ∧ pre.length = p := by
  have hlt : p < gs.length := (List.getElem?_eq_some_iff.1 hp).1
  have hget : gs[p] = g := (List.getElem?_eq_some_iff.1 hp).2
  refine ⟨gs.take p, gs.drop (p + 1), ?_, by simp; omega⟩
  have h1 : gs = gs.take p ++ gs.drop p := (List.take_append_drop p gs).symm
  have h2 : gs.drop p = gs[p] :: gs.drop (p + 1) := List.drop_eq_getElem_cons hlt
  exact h1.trans (by rw [h2, hget])

theorem val_gate (n : ℕ) (gs : List Gate) (p : ℕ) (g : Gate) (hp : gs[p]? = some g)
    (hlt : ∀ a ∈ g.inputs, a < n + p) (x : Fin n → Bool) :
    val gs n (n + p) x = g.op.eval (g.inputs.map fun a => val gs n a x) := by
  obtain ⟨pre, post, rfl, hlen⟩ := split_at gs p g hp
  unfold val
  have h1 : wiresFrom (pre ++ g :: post) (List.ofFn x) = wiresFrom post
      (wiresFrom pre (List.ofFn x) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn x)).getD i false)]) := by
    rw [wiresFrom_append]; rfl
  have hl : (wiresFrom pre (List.ofFn x)).length = n + p := by
    rw [length_wiresFrom]; simp [hlen]
  rw [h1, getD_wiresFrom _ _ _ (by simp [hl]), getD_snoc_len _ _ _ _ hl]
  congr 1
  apply List.map_congr_left
  intro a ha
  have hal := hlt a ha
  have e1 := getD_wiresFrom post (wiresFrom pre (List.ofFn x) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn x)).getD i false)]) a
        (by simp [hl]; omega)
  rw [e1, List.getD_append _ _ _ _ (by omega)]

def initId (n : ℕ) : List Stat := List.ofFn fun i : Fin n => Sum.inr (i : ℕ)

theorem inv_initId (n : ℕ) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y) (initId n, []) := by
  refine ⟨by simp [initId], ?_⟩
  intro i
  by_cases hlt : i < n
  · simp [initId, hlt, statValid, statVal, wiresFrom]
  · rw [List.getD_eq_default _ _ (by simp [initId]; omega),
        List.getD_eq_default _ _ (by simp; omega)]
    exact ⟨trivial, rfl⟩

theorem exists_clean (n : ℕ) (f : BFn n) (s : ℕ)
    (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (h : HasCircuitSize n f s) :
    ∃ gs o, CleanL n gs ∧ gs.length ≤ s ∧ o < n + gs.length ∧ ∀ x, val gs n o x = f x := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set acc := elim n C.gates (initId n, []) with hacc
  have hinv : ∀ y : Fin n → Bool, Inv n (List.ofFn y) (wiresFrom C.gates (List.ofFn y)) acc :=
    fun y => inv_elim n _ (by simp) C.gates _ _ ok (inv_initId n y)
  have hcl : CleanL n acc.2 := by
    apply elim_clean n C.gates (initId n, []) ok
    · intro i
      by_cases hlt : i < n
      · simp [initId, hlt, statValid]
      · rw [List.getD_eq_default _ _ (by simp [initId]; omega)]; trivial
    · intro p g hp; simp at hp
  have hlen : acc.2.length ≤ s := by
    have := elim_len n C.gates (initId n, [])
    rw [← hacc] at this
    simp only [List.length_nil, zero_add] at this
    omega
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    have e1 := ((hinv y).2 C.output).2
    have e2 := ((hinv y').2 C.output).2
    rw [hst] at e1 e2
    have h1 : (wiresFrom C.gates (List.ofFn y)).getD C.output false = f y := hev y
    have h2 : (wiresFrom C.gates (List.ofFn y')).getD C.output false = f y' := hev y'
    rw [← h1, ← h2, ← e1, ← e2]; rfl
  | inr j =>
    have hj : j < n + acc.2.length := by
      obtain ⟨y, _, _⟩ := hnc
      have := ((hinv y).2 C.output).1
      rw [hst] at this
      exact this
    refine ⟨acc.2, j, hcl, hlen, hj, ?_⟩
    intro x
    have e1 := ((hinv x).2 C.output).2
    rw [hst] at e1
    exact e1.trans (hev x)

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def Run {α : Type} (inv : α → α) (meet join : α → α → α) (y : α) (t : ℕ) (ws : List α) : Prop :=
  ∀ P : ℕ → List α → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (neg save : Bool), P s ((if neg then inv a else a) :: kept save a r) →
      P (s+1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      P s ((if c then meet a b else join a b) :: kept ka a (kept kb b r)) →
      P (s+1) (a :: b :: r)) → P t ws

theorem Run.done {α inv meet join y} : @Run α inv meet join y 0 [y] := fun _ d _ _ _ => d

theorem Run.perm {α inv meet join y s xs zs} (p : List.Perm xs zs)
    (h : @Run α inv meet join y s xs) : Run inv meet join y s zs :=
  fun P d q u b => q p (h P d q u b)

theorem Run.one {α inv meet join y s a r} (neg save : Bool)
    (h : @Run α inv meet join y s ((if neg then inv a else a) :: kept save a r)) :
    Run inv meet join y (s+1) (a :: r) := fun P d q u b => u neg save (h P d q u b)

theorem Run.two {α inv meet join y s a b r} (c ka kb : Bool)
    (h : @Run α inv meet join y s ((if c then meet a b else join a b) :: kept ka a (kept kb b r))) :
    Run inv meet join y (s+1) (a :: b :: r) := fun P d q u v => v c ka kb (h P d q u v)

theorem Run.fold {α inv meet join y} {P : ∀ t ws, @Run α inv meet join y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : Run inv meet join y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (neg save : Bool)
      (h : Run inv meet join y s ((if neg then inv a else a) :: kept save a r)),
      P _ _ h → P _ _ (Run.one neg save h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h : Run inv meet join y s ((if c then meet a b else join a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h))
    {t ws} (h : Run inv meet join y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : Run inv meet join y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun n k ⟨h', ih⟩ => ⟨Run.one n k h', one n k h' ih⟩)
    (fun c a b ⟨h', ih⟩ => ⟨Run.two c a b h', two c a b h' ih⟩)
  exact hex.elim fun _ hp => hp

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem Run.map {α β : Type} (e : α → β) {inv : α → α} {meet join : α → α → α}
    {inv' : β → β} {meet' join' : β → β → β}
    (hi : ∀ a, e (inv a) = inv' (e a)) (hm : ∀ a b, e (meet a b) = meet' (e a) (e b))
    (hj : ∀ a b, e (join a b) = join' (e a) (e b))
    {y : α} {s : ℕ} {ws : List α} (h : Run inv meet join y s ws) :
    Run inv' meet' join' (e y) s (ws.map e) := by
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map e) ih
  | @one s a rest neg save _ ih =>
    have e1 : ((if neg then inv a else a) :: kept save a rest).map e
        = (if neg then inv' (e a) else e a) :: kept save (e a) (rest.map e) := by
      cases neg <;> simp [kept_map, hi]
    rw [e1] at ih
    exact Run.one neg save ih
  | @two s a b rest conj ka kb _ ih =>
    have e1 : ((if conj then meet a b else join a b) :: kept ka a (kept kb b rest)).map e
        = (if conj then meet' (e a) (e b) else join' (e a) (e b))
            :: kept ka (e a) (kept kb (e b) (rest.map e)) := by
      cases conj <;> simp [kept_map, hm, hj]
    rw [e1] at ih
    exact Run.two conj ka kb ih

def Reach (n : ℕ) (gs : List Gate) (o a : ℕ) : Prop :=
  ∀ P : ℕ → Prop, P o →
    (∀ q g, gs[q]? = some g → P (n + q) → ∀ u ∈ g.inputs, P u) → P a

theorem reach_self (n : ℕ) (gs : List Gate) (o : ℕ) : Reach n gs o o :=
  fun _ ho _ => ho

theorem reach_step {n : ℕ} {gs : List Gate} {o q u : ℕ} {g : Gate}
    (hq : gs[q]? = some g) (hr : Reach n gs o (n + q)) (hu : u ∈ g.inputs) :
    Reach n gs o u :=
  fun P ho hs => hs q g hq (hr P ho hs) u hu

theorem reach_cases {n : ℕ} {gs : List Gate} {o a : ℕ} (h : Reach n gs o a) :
    a = o ∨ ∃ q g, gs[q]? = some g ∧ a ∈ g.inputs ∧ Reach n gs o (n + q) := by
  apply h (fun x => x = o ∨ ∃ q g, gs[q]? = some g ∧ x ∈ g.inputs ∧ Reach n gs o (n + q))
  · exact Or.inl rfl
  · intro q g hq hP u hu
    refine Or.inr ⟨q, g, hq, hu, ?_⟩
    rcases hP with rfl | ⟨q', g', hq', hin', hr'⟩
    · exact reach_self n gs (n + q)
    · exact reach_step hq' hr' hin'

def Live (n : ℕ) (gs : List Gate) (o p a : ℕ) : Prop :=
  a = o ∨ ∃ q, p ≤ q ∧ ∃ g, gs[q]? = some g ∧ a ∈ g.inputs ∧ Reach n gs o (n + q)

open Classical in
noncomputable def liveList (gs : List Gate) (n o p : ℕ) : List ℕ :=
  (List.range (n + p)).filter (fun a => decide (Live n gs o p a))

theorem mem_liveList (gs : List Gate) (n o p a : ℕ) :
    a ∈ liveList gs n o p ↔ a < n + p ∧ Live n gs o p a := by
  simp [liveList]

theorem nodup_liveList (gs : List Gate) (n o p : ℕ) : (liveList gs n o p).Nodup :=
  List.Nodup.filter _ List.nodup_range

abbrev invF {n : ℕ} : BFn n → BFn n := fun a x => !a x
abbrev meetF {n : ℕ} : BFn n → BFn n → BFn n := fun a b x => a x && b x
abbrev joinF {n : ℕ} : BFn n → BFn n → BFn n := fun a b x => a x || b x

theorem live_succ_reach (n : ℕ) (gs : List Gate) (o : ℕ) (hcl : CleanL n gs)
    (p : ℕ) (g : Gate) (hg : gs[p]? = some g) (hr : Reach n gs o (n + p)) (a : ℕ) :
    a ∈ liveList gs n o (p + 1) ↔
      a = n + p ∨ (a ∈ liveList gs n o p ∧ (a ∈ g.inputs → Live n gs o (p + 1) a)) := by
  rw [mem_liveList, mem_liveList]
  constructor
  · rintro ⟨hlt, hl⟩
    by_cases ha : a = n + p
    · exact Or.inl ha
    · refine Or.inr ⟨⟨by omega, ?_⟩, fun _ => hl⟩
      rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
      · exact Or.inl h
      · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩
  · rintro (rfl | ⟨⟨hlt, hl⟩, himp⟩)
    · refine ⟨by omega, ?_⟩
      rcases reach_cases hr with h | ⟨q, g', hg', hin, hrq⟩
      · exact Or.inl h
      · refine Or.inr ⟨q, ?_, g', hg', hin, hrq⟩
        have := cleanG_lt (hcl q g' hg') _ hin
        omega
    · refine ⟨by omega, ?_⟩
      rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
      · exact Or.inl h
      · by_cases hqp : q = p
        · subst hqp
          rw [hg] at hg'
          cases hg'
          exact himp hin
        · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩

theorem live_succ_dead (n : ℕ) (gs : List Gate) (o : ℕ)
    (p : ℕ) (hnr : ¬ Reach n gs o (n + p)) (a : ℕ) :
    a ∈ liveList gs n o (p + 1) ↔ a ∈ liveList gs n o p := by
  rw [mem_liveList, mem_liveList]
  constructor
  · rintro ⟨hlt, hl⟩
    have hne : a ≠ n + p := by
      rintro rfl
      rcases hl with rfl | ⟨q, _, g', hg', hin, hrq⟩
      · exact hnr (reach_self n gs _)
      · exact hnr (reach_step hg' hrq hin)
    refine ⟨by omega, ?_⟩
    rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
    · exact Or.inl h
    · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩
  · rintro ⟨hlt, hl⟩
    refine ⟨by omega, ?_⟩
    rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
    · exact Or.inl h
    · by_cases hqp : q = p
      · subst hqp; exact absurd hrq hnr
      · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩

open Classical in
theorem run_live (n : ℕ) (gs : List Gate) (o : ℕ) (hcl : CleanL n gs) (ho : o < n + gs.length) :
    ∀ d p, p + d = gs.length →
      ∃ d', d' ≤ d ∧
        Run (invF (n := n)) meetF joinF (val gs n o) d' ((liveList gs n o p).map (val gs n)) := by
  intro d
  induction d with
  | zero =>
    intro p hp
    have hperm : [o].Perm (liveList gs n o p) := by
      refine (List.perm_ext_iff_of_nodup (List.nodup_singleton o) (nodup_liveList _ _ _ _)).2 ?_
      intro a
      rw [mem_liveList, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨by omega, Or.inl rfl⟩
      · rintro ⟨_, h | ⟨q, hq, g', hg', _, _⟩⟩
        · exact h
        · have := (List.getElem?_eq_some_iff.1 hg').1; omega
    exact ⟨0, le_rfl, Run.perm (hperm.map (val gs n)) Run.done⟩
  | succ d ih =>
    intro p hp
    have hplt : p < gs.length := by omega
    obtain ⟨g, hg⟩ : ∃ g, gs[p]? = some g := ⟨gs[p], List.getElem?_eq_getElem hplt⟩
    obtain ⟨d', hd', IH⟩ := ih (p + 1) (by omega)
    by_cases hr : Reach n gs o (n + p)
    · have hstep := live_succ_reach n gs o hcl p g hg hr
      have hin : ∀ a ∈ g.inputs, a ∈ liveList gs n o p := fun a ha =>
        (mem_liveList _ _ _ _ _).2 ⟨cleanG_lt (hcl p g hg) a ha, Or.inr ⟨p, le_rfl, g, hg, ha, hr⟩⟩
      have hnew : ∀ a ∈ liveList gs n o p, a ≠ n + p := fun a ha =>
        Nat.ne_of_lt ((mem_liveList _ _ _ _ _).1 ha).1
      have hvg := val_gate n gs p g hg (cleanG_lt (hcl p g hg))
      have hnd0 := nodup_liveList gs n o p
      have single : ∀ (j : ℕ) (neg : Bool), (∀ a, a ∈ g.inputs ↔ a = j) →
          val gs n (n + p) = (if neg then invF (val gs n j) else val gs n j) →
          Run (invF (n := n)) meetF joinF (val gs n o) (d' + 1)
            ((liveList gs n o p).map (val gs n)) := by
        intro j neg hmem hval
        have hj := hin j ((hmem j).2 rfl)
        have hp1 : (liveList gs n o p).Perm (j :: (liveList gs n o p).erase j) :=
          List.perm_cons_erase hj
        have hnr : ((liveList gs n o p).erase j).Nodup := hnd0.erase j
        have hp2 : (liveList gs n o (p + 1)).Perm
            ((n + p) :: kept (decide (Live n gs o (p + 1) j)) j ((liveList gs n o p).erase j)) := by
          refine (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) ?_).2 ?_
          · refine List.nodup_cons.2 ⟨?_, nodup_kept _ _ _ hnr (by simp [hnd0.mem_erase_iff])⟩
            rw [mem_kept]
            rintro (⟨_, h⟩ | h)
            · exact hnew j hj h.symm
            · exact hnew _ (List.mem_of_mem_erase h) rfl
          · intro a
            rw [hstep a, List.mem_cons, mem_kept, hnd0.mem_erase_iff, hmem a]
            simp only [decide_eq_true_eq]
            constructor
            · rintro (h | ⟨h1, h2⟩)
              · exact Or.inl h
              · by_cases haj : a = j
                · exact Or.inr (Or.inl ⟨haj ▸ h2 haj, haj⟩)
                · exact Or.inr (Or.inr ⟨haj, h1⟩)
            · rintro (h | ⟨h1, rfl⟩ | ⟨h1, h2⟩)
              · exact Or.inl h
              · exact Or.inr ⟨hj, fun _ => h1⟩
              · exact Or.inr ⟨h2, fun h => absurd h h1⟩
        have IH' := Run.perm (hp2.map (val gs n)) IH
        rw [List.map_cons, kept_map, hval] at IH'
        exact Run.perm (hp1.map (val gs n)).symm (Run.one neg _ IH')
      refine ⟨d' + 1, by omega, ?_⟩
      rcases hcl p g hg with ⟨hop, j, hj, hinp⟩ | ⟨hop, j, k, hj, hk, hinp⟩
      · apply single j true
        · intro a; simp [hinp]
        · funext x; rw [hvg x, hop, hinp]; simp [GateOp.eval]
      · by_cases hjk : j = k
        · subst hjk
          apply single j false
          · intro a; simp [hinp]
          · funext x; rw [hvg x, hinp]; rcases hop with hop | hop <;> rw [hop] <;> simp [GateOp.eval]
        · have hjm := hin j (by simp [hinp])
          have hkm := hin k (by simp [hinp])
          have hke : k ∈ (liveList gs n o p).erase j :=
            (hnd0.mem_erase_iff).2 ⟨fun e => hjk e.symm, hkm⟩
          have hnr : ((liveList gs n o p).erase j).Nodup := hnd0.erase j
          have hnr2 : (((liveList gs n o p).erase j).erase k).Nodup := hnr.erase k
          have hp1 : (liveList gs n o p).Perm
              (j :: k :: ((liveList gs n o p).erase j).erase k) :=
            (List.perm_cons_erase hjm).trans ((List.perm_cons_erase hke).cons j)
          have hmr : ∀ a, a ∈ ((liveList gs n o p).erase j).erase k ↔
              a ≠ k ∧ a ≠ j ∧ a ∈ liveList gs n o p := by
            intro a; rw [hnr.mem_erase_iff, hnd0.mem_erase_iff]
          have hp2 : (liveList gs n o (p + 1)).Perm
              ((n + p) :: kept (decide (Live n gs o (p + 1) j)) j
                (kept (decide (Live n gs o (p + 1) k)) k
                  (((liveList gs n o p).erase j).erase k))) := by
            refine (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) ?_).2 ?_
            · refine List.nodup_cons.2 ⟨?_, nodup_kept _ _ _ (nodup_kept _ _ _ hnr2 ?_) ?_⟩
              · rw [mem_kept, mem_kept]
                rintro (⟨_, h⟩ | ⟨_, h⟩ | h)
                · exact hnew j hjm h.symm
                · exact hnew k hkm h.symm
                · exact hnew _ ((hmr _).1 h).2.2 rfl
              · rw [hmr]; simp
              · rw [mem_kept, hmr]
                rintro (⟨_, h⟩ | h)
                · exact hjk h
                · exact h.2.1 rfl
            · intro a
              rw [hstep a, List.mem_cons, mem_kept, mem_kept, hmr a]
              simp only [decide_eq_true_eq, hinp, List.mem_cons, List.not_mem_nil, or_false]
              constructor
              · rintro (h | ⟨h1, h2⟩)
                · exact Or.inl h
                · by_cases haj : a = j
                  · exact Or.inr (Or.inl ⟨haj ▸ h2 (Or.inl haj), haj⟩)
                  · by_cases hak : a = k
                    · exact Or.inr (Or.inr (Or.inl ⟨hak ▸ h2 (Or.inr hak), hak⟩))
                    · exact Or.inr (Or.inr (Or.inr ⟨hak, haj, h1⟩))
              · rintro (h | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, h2, h3⟩)
                · exact Or.inl h
                · exact Or.inr ⟨hjm, fun _ => h1⟩
                · exact Or.inr ⟨hkm, fun _ => h1⟩
                · exact Or.inr ⟨h3, fun h => by rcases h with h | h <;> contradiction⟩
          have IH' := Run.perm (hp2.map (val gs n)) IH
          have hval : val gs n (n + p) = (if decide (g.op = GateOp.and)
              then meetF (val gs n j) (val gs n k) else joinF (val gs n j) (val gs n k)) := by
            funext x; rw [hvg x, hinp]
            rcases hop with hop | hop <;> rw [hop] <;> simp [GateOp.eval]
          rw [List.map_cons, kept_map, kept_map, hval] at IH'
          exact Run.perm (hp1.map (val gs n)).symm (Run.two _ _ _ IH')
    · have hp : (liveList gs n o (p + 1)).Perm (liveList gs n o p) :=
        (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) (nodup_liveList _ _ _ _)).2
          (live_succ_dead n gs o p hr)
      exact ⟨d', by omega, Run.perm (hp.map (val gs n)) IH⟩

theorem exists_run {n : ℕ} (f : BFn n) (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (s : ℕ)
    (h : HasCircuitSize n f s) :
    ∃ s', s' ≤ s ∧ ∃ ws : List (BFn n),
      ws.Sublist (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)) ∧
      Run (invF (n := n)) meetF joinF f s' ws := by
  obtain ⟨gs, o, hcl, hlen, ho, hev⟩ := exists_clean n f s hnc h
  obtain ⟨d', hd', hrun⟩ := run_live n gs o hcl ho gs.length 0 (by omega)
  refine ⟨d', by omega, (liveList gs n o 0).map (val gs n), ?_, ?_⟩
  · have e : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i))
        = (List.range n).map (val gs n) := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
        exact (val_input gs n ⟨i, by simpa using h1⟩).symm
    rw [e]
    exact (List.filter_sublist).map _
  · have hf : val gs n o = f := funext hev
    rw [← hf]
    exact hrun

theorem run_len {α inv meet join y s xs} (h : @Run α inv meet join y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one neg save h ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb h ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

abbrev NatRun (m : Nat) := Run (· ^^^ m) (· &&& ·) (· ||| ·)

theorem run_bits {m y s xs} (h : NatRun m y s xs) (i j : Nat)
    (hm : m.testBit i = m.testBit j)
    (hw : ∀ w ∈ xs, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one neg save h ih =>
    apply ih
    have ha := hw _ List.mem_cons_self
    intro w hmem
    cases neg <;> cases save <;> simp only [Bool.false_eq_true, ite_false, ite_true,
      kept, List.mem_cons] at hmem <;>
      first | (rcases hmem with rfl | hr; exact ha; exact hw _ (by simp [hr]))
            | (rcases hmem with rfl | hr; simp [ha, hm]; exact hw _ (by simp [hr]))
  | two conj ka kb h ih =>
    apply ih
    have ha := hw _ List.mem_cons_self
    have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hmem
    cases conj <;> cases ka <;> cases kb <;> simp only [Bool.false_eq_true,
      ite_false, ite_true, kept, List.mem_cons] at hmem <;>
      rcases hmem with rfl | hr <;> first | simp [ha, hb] | exact hw _ (by simp only [List.mem_cons]; tauto)

def diff (k w : Nat) : Nat := w ^^^ (w >>> k)

def cov (k : Nat) : List Nat → Nat
  | [] => 0
  | a :: t => diff k a ||| cov k t

theorem cov_bit (k i : Nat) (ws : List Nat) : (cov k ws).testBit i = true ↔
    ∃ a ∈ ws, a.testBit i ≠ a.testBit (k+i) := by
  induction ws with
  | nil => simp [cov]
  | cons a t ih =>
    simp only [cov, Nat.testBit_or, Bool.or_eq_true, ih, diff, Nat.testBit_xor,
      Nat.testBit_shiftRight, List.mem_cons]
    cases hx : a.testBit i <;> cases hy : a.testBit (k+i) <;> simp_all

def lo (k : Nat) := 2^k - 1
def mask (k : Nat) := lo (k+k)
def goal (k : Nat) := lo k <<< k

theorem required {k s ws} (h : NatRun (mask k) (goal k) s ws) :
    (cov k ws &&& lo k) = lo k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < k
  · have hm : (mask k).testBit i = (mask k).testBit (k+i) := by
      simp [mask, lo, Nat.testBit_two_pow_sub_one, show i < k+k by omega, show k+i < k+k by omega]
    have hy : (goal k).testBit i ≠ (goal k).testBit (k+i) := by
      simp [goal, lo, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, hi, show ¬ k ≤ i by omega]
    have hc : (cov k ws).testBit i = true := by
      apply (cov_bit k i ws).2
      by_contra! hh
      exact hy (run_bits h i (k+i) hm hh)
    simp [hc]
  · simp [lo, Nat.testBit_two_pow_sub_one, hi]

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

def tagU (ws : List Nat) (a : Nat) (neg ka : Bool) :=
  4 * ws.idxOf a + 2 * neg.toNat + ka.toNat

def tagB (ws : List Nat) (a b : Nat) (conj ka kb : Bool) :=
  let j := ws.idxOf b
  48 + 8 * (j*(j+1)/2 + ws.idxOf a) + 4 * conj.toNat + 2 * ka.toNat + kb.toNat

def next (m : Nat) (slack : Nat) (ws : List Nat) (f : Nat → List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 && ([false,true].any fun neg =>
      let w := if neg then a ^^^ m else a
      f (tagU ws a neg false) (w :: ra) || (slack ≥ 2 && f (tagU ws a neg true) (w :: a :: ra)))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false,true].any fun conj =>
          let w := if conj then a &&& b else a ||| b
          f (tagB ws a b conj false false) (w :: r) || (slack ≥ 1 && (f (tagB ws a b conj true false) (w :: a :: r) || f (tagB ws a b conj false true) (w :: b :: r))) ||
            (slack ≥ 2 && f (tagB ws a b conj true true) (w :: a :: b :: r)))

theorem next_one {k a rest} {neg save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h : NatRun (mask k) (goal k) s ((if neg then a ^^^ mask k else a) :: kept save a rest))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) :
    next (mask k) (s+2-ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h
  have hl := p.length_eq
  simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s+2-ws.length := by cases save <;> simp [kept] at hh <;> omega
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  apply List.any_eq_true.2 ⟨neg, by cases neg <;> simp, ?_⟩
  have ht (t : Nat) := hf t _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true =>
    simp [kept] at ht hh
    have hsl2 : 2 ≤ s+2-ws.length := by omega
    simp [ht, hsl2]

theorem next_two_sorted {k a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h : NatRun (mask k) (goal k) s
      ((if conj then a &&& b else a ||| b) :: kept ka a (kept kb b rest)))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) :
    next (mask k) (s+2-ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h
  have hl := p.length_eq
  simp only [List.length_cons] at hl hh
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right
  apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  have ht (t : Nat) := hf t _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true, Bool.true_and] <;>
    first | (simp [show 2 ≤ s+2-ws.length by omega]) | (simp [show 1 ≤ s+2-ws.length by omega])

theorem next_two {k a b rest} {conj ka kb : Bool} {s ws}
    (p : (a :: b :: rest).Perm ws)
    (h : NatRun (mask k) (goal k) s
      ((if conj then a &&& b else a ||| b) :: kept ka a (kept kb b rest)))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) :
    next (mask k) (s+2-ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact next_two_sorted hab p h f hf
  · apply next_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p) _ f hf
    have he : (if conj then a &&& b else a ||| b) = (if conj then b &&& a else b ||| a) := by
      cases conj <;> simp [Nat.and_comm, Nat.or_comm]
    rw [he] at h
    apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]
    exact List.Perm.swap _ _ _

theorem zero_done {α inv meet join y t ws} (h : @Run α inv meet join y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

theorem next_complete {k t ws} (h : NatRun (mask k) (goal k) t ws) :
    ∀ s, t = s+1 → ∀ zs, ws.Perm zs → ∀ f : Nat → List Nat → Bool,
      (∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) →
      next (mask k) (s+2-zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one neg save h ih => intro s he zs p f hf; cases he; exact next_one p h f hf
  | two conj ka kb h ih => intro s he zs p f hf; cases he; exact next_two p h f hf

def pt (n : ℕ) (v : ℕ) : Fin n → Bool := fun i => v.testBit i

def encL {n : ℕ} (a : BFn n) : List ℕ → ℕ
  | [] => 0
  | v :: t => Nat.bit (a (pt n v)) (encL a t)

theorem encL_testBit {n : ℕ} (a : BFn n) : ∀ (l : List ℕ) (j : ℕ),
    (encL a l).testBit j = (l.map fun v => a (pt n v)).getD j false
  | [], j => by simp [encL]
  | v :: t, 0 => by simp [encL, Nat.testBit_bit_zero]
  | v :: t, j + 1 => by simp [encL, Nat.testBit_bit_succ, encL_testBit a t j]

theorem encL_inv {n : ℕ} (a : BFn n) (l : List ℕ) :
    encL (invF a) l = encL a l ^^^ (2 ^ l.length - 1) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
    simp [h]

theorem encL_and {n : ℕ} (a b : BFn n) (l : List ℕ) :
    encL (meetF a b) l = encL a l &&& encL b l := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, encL_testBit, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    rfl

theorem encL_or {n : ℕ} (a b : BFn n) (l : List ℕ) :
    encL (joinF a b) l = encL a l ||| encL b l := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, encL_testBit, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    rfl

theorem bits_le {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s+1) (i j : Nat)
    (hw : ∀ a ∈ ws, a.testBit i ≤ a.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih =>
    exact ih (hp.length_eq.trans hl) (fun a ha => hw a (hp.mem_iff.1 ha))
  | one neg save h ih =>
    have hh := run_len h
    cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self
    have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro a had
    simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at had
    rcases had with rfl | ht
    · cases conj <;> simp only [ite_true, Bool.false_eq_true, ite_false, Nat.testBit_or, Nat.testBit_and] <;>
        first | exact Bool.or_le_or ha hb | exact Bool.and_le_and ha hb | grind
    · exact hw _ (by simp [ht])

def diffUp (k w : Nat) : Nat := (w >>> k) &&& (w ^^^ lo k)

def covUp (k : Nat) : List Nat → Nat
  | [] => 0
  | a :: t => diffUp k a ||| covUp k t

theorem covUp_bit (k i : Nat) (hi : i < k) (ws : List Nat) : (covUp k ws).testBit i = true ↔
    ∃ a ∈ ws, a.testBit i = false ∧ a.testBit (k+i) = true := by
  induction ws with
  | nil => simp [covUp]
  | cons a t ih => simp [covUp, diffUp, lo, hi, ih, and_comm]

theorem required_up {k s ws} (h : NatRun (mask k) (goal k) s ws) (hl : ws.length = s+1) :
    (covUp k ws &&& lo k) = lo k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < k
  · have hy : ¬ (goal k).testBit (k+i) ≤ (goal k).testBit i := by
      simp [goal, lo, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, hi, show ¬ k ≤ i by omega]
    have hc : (covUp k ws).testBit i = true := by
      apply (covUp_bit k i hi ws).2
      by_contra! hh
      apply hy
      apply bits_le h hl
      intro a ha
      specialize hh a ha
      cases hx : a.testBit i <;> cases hy : a.testBit (k+i) <;> simp_all
    simp [hc]
  · simp [lo, Nat.testBit_two_pow_sub_one, hi]

def covers (k s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s+1 then covUp k ws &&& lo k == lo k else cov k ws &&& lo k == lo k

theorem covers_ok {k s ws} (h : NatRun (mask k) (goal k) s ws) : covers k s ws = true := by
  by_cases he : ws.length = s+1
  · simp [covers, he, required_up h he]
  · simp [covers, he, required h]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat+c.toNat
  let y := (!e).toNat+(!f).toNat
  if a then (if d then y else max x (max y (x+y-1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s+1)
    (v : Nat → Nat) (hand : ∀ a b, v (a &&& b) ≤ v a + v b)
    (hor : ∀ a b, v (a ||| b) ≤ v a + v b) :
    v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih =>
    rw [← (p.map v).sum_eq]
    exact ih (p.length_eq.trans hl)
  | one neg save h ih =>
    have hh := run_len h
    cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | (grw [← Nat.add_assoc, ← hand]; exact ih')
            | (grw [← Nat.add_assoc, ← hor]; exact ih')

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s+1)
    (a b c d e f : Nat) : eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, Nat.testBit_and] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, Nat.testBit_or] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def scoreCheck (k s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  if code = 0 then false else
    let a := code &&& 1023
    let b := (code >>> 10) &&& 1023
    let c := (code >>> 20) &&& 1023
    let d := (code >>> 30) &&& 1023
    let e := (code >>> 40) &&& 1023
    let f := (code >>> 50) &&& 1023
    ws.length == s+1 && (ws.map (eval6 a b c d e f)).sum < eval6 a b c d e f (goal k)

theorem scoreCheck_no {k s ws} (h : NatRun (mask k) (goal k) s ws) (code : Nat) :
    scoreCheck k s ws code = false := by
  unfold scoreCheck
  split
  · rfl
  · dsimp only
    by_cases hl : ws.length = s+1
    · simp [hl, Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _)]
    · simp [hl]

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n+1, i => f i && span f n (i+1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o+n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h
    intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem span_join {f a o b} (ha : span f a o = true) (hb : span f b (o+a) = true) :
    span f (a+b) o = true := by
  induction a generalizing o with
  | zero => simpa using hb
  | succ a ih =>
    simp only [span, Bool.and_eq_true] at ha
    rw [Nat.succ_add, span, Bool.and_eq_true]
    exact ⟨ha.1, ih ha.2 (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hb)⟩

theorem extend_run {α inv meet join y s t a r} (h : @Run α inv meet join y s (a::r))
    (hle : s ≤ t) : Run inv meet join y t (a::r) := by
  induction t, hle using Nat.le_induction with
  | base => exact h
  | succ t hle ih => exact Run.one false false ih

def fld (T w i : Nat) : Nat := (T >>> (w * i)) &&& (2 ^ w - 1)

def bsr (T w h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if fld T w ((lo + hi) / 2) ≤ h then bsr T w h f ((lo + hi) / 2) hi
       else bsr T w h f lo ((lo + hi) / 2))
    else lo

def hw (w : Nat) : Nat := (w % 11400714819323198549 + 317) ^ 3 % 11400714819323198549 + 1

def hz : List Nat → Nat
  | [] => 0
  | w :: t => hw w + hz t

def hk (zs : List Nat) : Nat := hz zs % 4294967291

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def scr (k s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck k s zs)

theorem scr_no {k s : Nat} (pool : List Nat) {zs : List Nat}
    (h : NatRun (mask k) (goal k) s zs) : scr k s pool zs = false := by
  unfold scr
  rw [Bool.and_eq_false_iff]
  right
  rw [List.any_eq_false]
  intro x _
  rw [scoreCheck_no h x]
  simp

def bar (k : Nat) (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (ori : List Nat → List Nat) (pool : List Nat) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [goal k])
  | s + 1, i =>
    let ws := S (s + 1) i
    !(next (mask k) (s + 2 - ws.length) ws fun _ zs =>
        covers k s zs && !(scr k s pool zs) && !(found S N idx s (ori zs)))

theorem bar_sound {k S N idx ori pool} {s i : Nat} (hb : bar k S N idx ori pool s i = true)
    (hr : ∀ {u ys}, NatRun (mask k) (goal k) u ys → NatRun (mask k) (goal k) u (ori ys))
    (h : NatRun (mask k) (goal k) s (S s i)) :
    ∃ q < s, ∃ j < N q, NatRun (mask k) (goal k) q (S q j) := by
  cases s with
  | zero => simp [bar, zero_done h rfl] at hb
  | succ s =>
    by_contra! hn
    let F (_ : Nat) (zs : List Nat) :=
      covers k s zs && !(scr k s pool zs) && !(found S N idx s (ori zs))
    have hF (tag : Nat) (zs) (hz : NatRun (mask k) (goal k) s zs) : F tag zs = true := by
      simp only [F, covers_ok hz, scr_no pool hz, Bool.not_false, Bool.true_and, found]
      simp only [Bool.not_eq_true', Bool.and_eq_false_imp, decide_eq_true_eq]
      intro hj
      by_contra! hp
      have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
      exact hn s (by omega) _ hj (Run.perm p (hr hz))
    have hN := next_complete h s rfl _ (List.Perm.refl _) F hF
    change !(next _ _ _ F) = true at hb
    rw [hN] at hb
    contradiction

theorem bar_all {k S N idx ori pool} {cap : Nat}
    (hr : ∀ {u ys}, NatRun (mask k) (goal k) u ys → NatRun (mask k) (goal k) u (ori ys))
    (hc : ∀ s ≤ cap, ∀ i < N s, bar k S N idx ori pool s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ NatRun (mask k) (goal k) s (S s i) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    obtain ⟨q, hq, j, hj, h⟩ := bar_sound (hc s hs i hi) hr hh
    exact ih q hq (by omega) j hj h

def mv (m c : Nat) (ws : List Nat) : List Nat :=
  let a := ws.getD (c % 16) 0
  let b := ws.getD (c / 16 % 16) 0
  let op := c / 256 % 4
  let r := if op < 2 then ws.erase a else (ws.erase a).erase b
  (if op = 0 then a else if op = 1 then a ^^^ m else if op = 2 then a &&& b else a ||| b) ::
    kept (decide (c / 1024 % 2 = 1)) a (kept (decide (2 ≤ op ∧ c / 2048 % 2 = 1)) b r)

-- 29 Nov (koolkao): parent/move and hash tables split into blocks of 64 entries (PT s b, HT s b) with a block index
-- HB s (first hash of each block), so each lookup shifts a ~2 kbit number instead of a whole level's table.
def StGen (k : Nat) (xs : List Nat) (PT : Nat → Nat → Nat) : Nat → Nat → Nat → List Nat
  | 0, _, _ => xs
  | d + 1, s, j =>
    let e := fld (PT s (j / 64)) 28 (j % 64)
    mv (mask k) (e % 4096) (StGen k xs PT d (s + 1) (e / 4096))

def Sgen (k cap : Nat) (xs : List Nat) (PT : Nat → Nat → Nat) (s j : Nat) : List Nat :=
  StGen k xs PT (cap - s) s j

def idxGen (NB HB : Nat → Nat) (HT : Nat → Nat → Nat) (s : Nat) (zs : List Nat) : Nat :=
  let h := hk zs
  let b := bsr (HB s) 32 h 16 0 (NB s)
  b * 64 + bsr (HT s b) 32 h 8 0 64

theorem prove_base (n k cap : ℕ) (f : BFn n) (rows xs pool : List ℕ)
    (NN NB HB : ℕ → ℕ) (HT PT : ℕ → ℕ → ℕ)
    (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y')
    (hlen : rows.length = k + k)
    (hxs : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)).map (fun a => encL a rows) = xs)
    (hgoal : encL f rows = goal k)
    (hprop : ∀ zs ∈ xs.sublists, zs ≠ xs → (cov k zs &&& lo k) ≠ lo k)
    (hNcap : 0 < NN cap)
    (hchk : ∀ s ≤ cap, ∀ i < NN s,
      bar k (Sgen k cap xs PT) NN (idxGen NB HB HT) id pool s i = true) :
    ∀ s : ℕ, HasCircuitSize n f s → cap + 1 ≤ s := by
  intro s h
  by_contra hlt
  obtain ⟨s', hs', ws, hsub, hrun⟩ := exists_run f hnc s h
  have hmask : mask k = 2 ^ rows.length - 1 := by rw [hlen]; rfl
  have hr : NatRun (mask k) (encL f rows) s' (ws.map fun a => encL a rows) :=
    Run.map (fun a : BFn n => encL a rows)
      (fun a => by rw [hmask]; exact encL_inv a rows)
      (fun a b => encL_and a b rows) (fun a b => encL_or a b rows) hrun
  rw [hgoal] at hr
  have hsub' : (ws.map fun a => encL a rows).Sublist xs := by
    rw [← hxs]; exact hsub.map _
  by_cases he : (ws.map fun a => encL a rows) = xs
  · rw [he] at hr
    cases hxs_nil : xs with
    | nil =>
      rw [hxs_nil] at hr
      have hc := required hr
      have hne : cov k [] = 0 := rfl
      rw [hne] at hc
      have hlo : lo k ≠ 0 := by
        cases k with
        | zero =>
          simp [goal, lo] at hgoal
          obtain ⟨y, y', hne'⟩ := hnc
          have h0 : rows.length = 0 := hlen
          have hnil : rows = [] := List.eq_nil_of_length_eq_zero h0
          rw [hnil] at hxs
          have hxs0 : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)).map (fun _ => 0) = [] := by
            simpa [encL, hxs_nil] using hxs
          have hn0 : n = 0 := by simpa using congrArg List.length hxs0
          subst hn0
          exact absurd (Subsingleton.elim y y') (fun e => hne' (e ▸ rfl))
        | succ k' =>
          simp only [lo]
          have : 1 ≤ 2 ^ k' := Nat.one_le_two_pow
          rw [pow_succ]; omega
      simp at hc
      exact hlo hc.symm
    | cons a r =>
      rw [hxs_nil] at hr
      have hcap : NatRun (mask k) (goal k) cap (a :: r) := extend_run hr (by omega)
      rw [← hxs_nil] at hcap
      have hS0 : Sgen k cap xs PT cap 0 = xs := by simp [Sgen, StGen]
      rw [← hS0] at hcap
      exact bar_all (fun h => h) hchk cap le_rfl 0 hNcap hcap
  · exact hprop _ (List.mem_sublists.2 hsub') he (required hr)

def fw (c : List Nat) : Nat := List.foldl (fun a x => Nat.lor (Nat.shiftLeft a 64) x) 0 c
def fT : BFn 7 := fun x => (bigNat_0 : ℕ).testBit (tableIndex x)
set_option maxRecDepth 1000000 in
def rowsT : List ℕ := [7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 16, 17, 18, 19, 20, 21, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 81, 82, 83, 84, 85, 88, 90, 92, 96, 97, 98, 99, 100, 101, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 16, 17, 18, 19, 20, 21, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 81, 82, 83, 84, 85, 88, 90, 92, 96, 97, 98, 99, 100, 101, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 16, 17, 18, 19, 20, 21, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 81, 82, 83, 84, 85, 88, 90, 92, 96, 97, 98, 99, 100, 101, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 16, 17, 18, 19, 20, 21, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 81, 82, 83, 84, 85, 88, 90, 92, 96, 97, 98, 99, 100, 101, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 16, 17, 18, 19, 20, 21, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 81, 82, 83, 84, 85, 88, 90, 92, 96, 97, 98, 99, 100, 101, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 16, 17, 18, 19, 20, 21, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 81, 82, 83, 84, 85, 88, 90, 92, 96, 97, 98, 99, 100, 101, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 16, 17, 18, 19, 20, 21, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 81, 82, 83, 84, 85, 88, 90, 92, 96, 97, 98, 99, 100, 101, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 16, 17, 18, 19, 20, 21, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 81, 82, 83, 84, 85, 88, 90, 92, 96, 97, 98, 99, 100, 101, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 16, 17, 18, 19, 20, 21, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 81, 82, 83, 84, 85, 88, 90, 92, 96, 97, 98, 99, 100, 101, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 16, 17, 18, 19, 20, 21, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 81, 82, 83, 84, 85, 88, 90, 92, 96, 97, 98, 99, 100, 101, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 16, 17, 18, 19, 20, 21, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 81, 82, 83, 84, 85, 88, 90, 92, 96, 97, 98, 99, 100, 101, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 16, 17, 18, 19, 20, 21, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 81, 82, 83, 84, 85, 88, 90, 92, 96, 97, 98, 99, 100, 101, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 16, 17, 18, 19, 20, 21, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 81, 82, 83, 84, 85, 88, 90, 92, 96, 97, 98, 99, 100, 101, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 16, 17, 18, 19, 20, 21, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 81, 82, 83, 84, 85, 88, 90, 92, 96, 97, 98, 99, 100, 101, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 16, 17, 18, 19, 20, 21, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 81, 82, 83, 84, 85, 88, 90, 92, 96, 97, 98, 99, 100, 101, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 16, 17, 18, 19, 20, 21, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 81, 82, 83, 84, 85, 88, 90, 92, 96, 97, 98, 99, 100, 101, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 16, 17, 18, 19, 20, 21, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 81, 82, 83, 84, 85, 88, 90, 92, 96, 97, 98, 99, 100, 101, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 16, 17, 18, 19, 20, 21, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 81, 82, 83, 84, 85, 88, 90, 92, 96, 97, 98, 99, 100, 101, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 16, 17, 18, 19, 20, 21, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 81, 82, 83, 84, 85, 88, 90, 92, 96, 97, 98, 99, 100, 101, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 16, 17, 18, 19, 20, 21, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 81, 82, 83, 84, 85, 88, 90, 92, 96, 97, 98, 99, 100, 101, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 16, 17, 18, 19, 20, 21, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 81, 82, 83, 84, 85, 88, 90, 92, 96, 97, 98, 99, 100, 101, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 16, 17, 18, 19, 20, 21, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 81, 82, 83, 84, 85, 88, 90, 92, 96, 97, 98, 99, 100, 101, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 16, 17, 18, 19, 20, 21, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 81, 82, 83, 84, 85, 88, 90, 92, 96, 97, 98, 99, 100, 101, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 16, 17, 18, 19, 20, 21, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 81, 82, 83, 84, 85, 88, 90, 92, 96, 97, 98, 99, 100, 101, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 16, 17, 18, 19, 20, 21, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 81, 82, 83, 84, 85, 88, 90, 92, 96, 97, 98, 99, 100, 101, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 16, 17, 18, 19, 20, 21, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 81, 82, 83, 84, 85, 88, 90, 92, 96, 97, 98, 99, 100, 101, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 16, 17, 18, 19, 20, 21, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 81, 82, 83, 84, 85, 88, 90, 92, 96, 97, 98, 99, 100, 101, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 16, 17, 18, 19, 20, 21, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 81, 82, 83, 84, 85, 88, 90, 92, 96, 97, 98, 99, 100, 101, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 16, 17, 18, 19, 20, 21, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 81, 82, 83, 84, 85, 88, 90, 92, 96, 97, 98, 99, 100, 101, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 16, 17, 18, 19, 20, 21, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 81, 82, 83, 84, 85, 88, 90, 92, 96, 97, 98, 99, 100, 101, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 16, 17, 18, 19, 20, 21, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 81, 82, 83, 84, 85, 88, 90, 92, 96, 97, 98, 99, 100, 101, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 16, 17, 18, 19, 20, 21, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 81, 82, 83, 84, 85, 88, 90, 92, 96, 97, 98, 99, 100, 101, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 16, 17, 18, 19, 20, 21, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 81, 82, 83, 84, 85, 88, 90, 92, 96, 97, 98, 99, 100, 101, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 16, 17, 18, 19, 20, 21, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 81, 82, 83, 84, 85, 88, 90, 92, 96, 97, 98, 99, 100, 101, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 16, 17, 18, 19, 20, 21, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 81, 82, 83, 84, 85, 88, 90, 92, 96, 97, 98, 99, 100, 101, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 16, 17, 18, 19, 20, 21, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 81, 82, 83, 84, 85, 88, 90, 92, 96, 97, 98, 99, 100, 101, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 16, 17, 18, 19, 20, 21, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 81, 82, 83, 84, 85, 88, 90, 92, 96, 97, 98, 99, 100, 101, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 16, 17, 18, 19, 20, 21, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 81, 82, 83, 84, 85, 88, 90, 92, 96, 97, 98, 99, 100, 101, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 16, 17, 18, 19, 20, 21, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 81, 82, 83, 84, 85, 88, 90, 92, 96, 97, 98, 99, 100, 101, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 16, 17, 18, 19, 20, 21, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 81, 82, 83, 84, 85, 88, 90, 92, 96, 97, 98, 99, 100, 101, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 16, 17, 18, 19, 20, 21, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 81, 82, 83, 84, 85, 88, 90, 92, 96, 97, 98, 99, 100, 101, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 16, 17, 18, 19, 20, 21, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 81, 82, 83, 84, 85, 88, 90, 92, 96, 97, 98, 99, 100, 101, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 16, 17, 18, 19, 20, 21, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 81, 82, 83, 84, 85, 88, 90, 92, 96, 97, 98, 99, 100, 101, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 16, 17, 18, 19, 20, 21, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 81, 82, 83, 84, 85, 88, 90, 92, 96, 97, 98, 99, 100, 101, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 16, 17, 18, 19, 20, 21, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 81, 82, 83, 84, 85, 88, 90, 92, 96, 97, 98, 99, 100, 101, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 16, 17, 18, 19, 20, 21, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 81, 82, 83, 84, 85, 88, 90, 92, 96, 97, 98, 99, 100, 101, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 16, 17, 18, 19, 20, 21, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 81, 82, 83, 84, 85, 88, 90, 92, 96, 97, 98, 99, 100, 101, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 16, 17, 18, 19, 20, 21, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 81, 82, 83, 84, 85, 88, 90, 92, 96, 97, 98, 99, 100, 101, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 16, 17, 18, 19, 20, 21, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 81, 82, 83, 84, 85, 88, 90, 92, 96, 97, 98, 99, 100, 101, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 16, 17, 18, 19, 20, 21, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 81, 82, 83, 84, 85, 88, 90, 92, 96, 97, 98, 99, 100, 101, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 16, 17, 18, 19, 20, 21, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 81, 82, 83, 84, 85, 88, 90, 92, 96, 97, 98, 99, 100, 101, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 16, 17, 18, 19, 20, 21, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 81, 82, 83, 84, 85, 88, 90, 92, 96, 97, 98, 99, 100, 101, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 16, 17, 18, 19, 20, 21, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 81, 82, 83, 84, 85, 88, 90, 92, 96, 97, 98, 99, 100, 101, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 16, 17, 18, 19, 20, 21, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 81, 82, 83, 84, 85, 88, 90, 92, 96, 97, 98, 99, 100, 101, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 16, 17, 18, 19, 20, 21, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 81, 82, 83, 84, 85, 88, 90, 92, 96, 97, 98, 99, 100, 101, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 16, 17, 18, 19, 20, 21, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 81, 82, 83, 84, 85, 88, 90, 92, 96, 97, 98, 99, 100, 101, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 16, 17, 18, 19, 20, 21, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 81, 82, 83, 84, 85, 88, 90, 92, 96, 97, 98, 99, 100, 101, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 16, 17, 18, 19, 20, 21, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 81, 82, 83, 84, 85, 88, 90, 92, 96, 97, 98, 99, 100, 101, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 16, 17, 18, 19, 20, 21, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 81, 82, 83, 84, 85, 88, 90, 92, 96, 97, 98, 99, 100, 101, 104, 106, 108, 112, 114, 116, 120, 122, 124, 0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 16, 17, 18, 19, 20, 21, 24, 26, 28, 32, 33, 34, 35, 36, 37, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 65, 66, 67, 68, 69, 72, 74, 76, 80, 81, 82, 83, 84, 85, 88, 90, 92, 96, 97, 98, 99, 100, 101, 104, 106, 108, 112, 114, 116, 120, 122, 124]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0x542a15, 0x2a1502a00542a1, 0x5002a1502a00542a, 0x15002a1502a00542, 0xa15002a1502a0054, 0x2a15002a1502a005, 0x42a15002a1502a00, 0x542a15002a1502a0, 0x542a15002a1502a, 0x542a15002a1502, 0xa00542a15002a150, 0x2a00542a15002a15, 0x2a00542a15002a1, 0x502a00542a15002a, 0x1502a00542a15002, 0xa1502a00542a1500, 0x2a1502a00542a150, 0x2a1502a00542a15, 0x2a1502a00542a1, 0x5002a1502a00542a, 0x15002a1502a00542, 0xa15002a1502a0054, 0x2a15002a1502a005, 0x42a15002a1502a00, 0x542a15002a1502a0, 0x542a15002a1502a, 0x542a15002a1502, 0xa00542a15002a150, 0x2a00542a15002a15, 0x2a00542a15002a1, 0x502a00542a15002a, 0x1502a00542a15002, 0xa1502a00542a1500, 0x2a1502a00542a150, 0x2a1502a00542a15, 0x2a1502a00542a1, 0x5002a1502a00542a, 0x15002a1502a00542, 0xa15002a1502a0054, 0x2a15002a1502a005, 0x42a15002a1502a00, 0x542a15002a1502a0, 0x542a15002a1502a, 0x542a15002a1502, 0xa00542a15002a150, 0x2a00542a15002a15, 0x2a00542a15002a1, 0x502a00542a15002a, 0x1502a00542a15002, 0xa1502a00542a1500, 0x2a1502a00542a150, 0x2a1502a00542a15, 0x2a1502a00542a1, 0x5002a1502a00542a, 0x15002a1502a00542, 0xa15002a1502a0054, 0x2a15002a1502a005, 0x42a15002a1502a00, 0x542a15002a1502a0, 0x542a15002a1502a, 0x542a15002a1502, 0xa00542a15002a150, 0x2a00542a15002a15, 0x2a00542a15002a1, 0x502affffffffffff, 0xfffff00000000000, 0xffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffff000000, 0xfffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffffff0, 0x0, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffff000000000000, 0xfffffffffff, 0xffffff0000000000, 0xfffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffff00000, 0xffff, 0xfffffffffffff000, 0xff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xff00000000000000, 0xfffffffffffff, 0xffff000000000000, 0xfffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffff0000000, 0xffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffff00, 0xf, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfff0000000000000, 0xffffffffffff, 0xfffff00000000000, 0xffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffff000000, 0xfffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff], fw [0x49188c46, 0x248c4654c49188c4, 0x6248c4654c49188c, 0x46248c4654c49188, 0xc46248c4654c4918, 0x8c46248c4654c491, 0x88c46248c4654c49, 0x188c46248c4654c4, 0x9188c46248c4654c, 0x49188c46248c4654, 0xc49188c46248c465, 0x4c49188c46248c46, 0x54c49188c46248c4, 0x654c49188c46248c, 0x4654c49188c46248, 0xc4654c49188c4624, 0x8c4654c49188c462, 0x48c4654c49188c46, 0x248c4654c49188c4, 0x6248c4654c49188c, 0x46248c4654c49188, 0xc46248c4654c4918, 0x8c46248c4654c491, 0x88c46248c4654c49, 0x188c46248c4654c4, 0x9188c46248c4654c, 0x49188c46248c4654, 0xc49188c46248c465, 0x4c49188c46248c46, 0x54c49188c46248c4, 0x654c49188c46248c, 0x4654c49188c46248, 0xc4654c49188c4624, 0x8c4654c49188c462, 0x48c4654c49188c46, 0x248c4654c49188c4, 0x6248c4654c49188c, 0x46248c4654c49188, 0xc46248c4654c4918, 0x8c46248c4654c491, 0x88c46248c4654c49, 0x188c46248c4654c4, 0x9188c46248c4654c, 0x49188c46248c4654, 0xc49188c46248c465, 0x4c49188c46248c46, 0x54c49188c46248c4, 0x654c49188c46248c, 0x4654c49188c46248, 0xc4654c49188c4624, 0x8c4654c49188c462, 0x48c4654c49188c46, 0x248c4654c49188c4, 0x6248c4654c49188c, 0x46248c4654c49188, 0xc46248c4654c4918, 0x8c46248c4654c491, 0x88c46248c4654c49, 0x188c46248c4654c4, 0x9188c46248c4654c, 0x49188c46248c4654, 0xc49188c46248c465, 0x4c49188c46248c46, 0x54c49188c46248c4, 0x654cffffffffffff, 0xffffffffffffffff, 0xffffff0000000000, 0xfffffffff, 0xffffffff00000000, 0xfffffff, 0xffffffffffffffff, 0xfffffffffff00000, 0xffff, 0xfffffffffffff000, 0xff, 0xffffffffffffffff, 0xffffffffffffffff, 0x0, 0xfffffffffffffff, 0xff00000000000000, 0xfffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffff000000000, 0xffffffff, 0xfffffffff0000000, 0xffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffff00, 0xf, 0xffffffffffffffff, 0x0, 0xfffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffff00000000000, 0xffffffffff, 0xfffffff000000000, 0xffffffff, 0xffffffffffffffff, 0xffffffffff000000, 0xfffff, 0xffffffffffff0000, 0xfff, 0xffffffffffffffff, 0xfffffffffffffff0, 0x0, 0xffffffffffffffff, 0xf000000000000000, 0xffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffff0000000000, 0xfffffffff, 0xffffffff00000000, 0xfffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffff0000, 0xfff, 0xffffffffffffff00, 0xf, 0xffffffffffffffff], fw [0x92613098, 0x4930986709261309, 0x8493098670926130, 0x9849309867092613, 0x984930986709261, 0x3098493098670926, 0x1309849309867092, 0x6130984930986709, 0x2613098493098670, 0x9261309849309867, 0x926130984930986, 0x7092613098493098, 0x6709261309849309, 0x8670926130984930, 0x9867092613098493, 0x986709261309849, 0x3098670926130984, 0x9309867092613098, 0x4930986709261309, 0x8493098670926130, 0x9849309867092613, 0x984930986709261, 0x3098493098670926, 0x1309849309867092, 0x6130984930986709, 0x2613098493098670, 0x9261309849309867, 0x926130984930986, 0x7092613098493098, 0x6709261309849309, 0x8670926130984930, 0x9867092613098493, 0x986709261309849, 0x3098670926130984, 0x9309867092613098, 0x4930986709261309, 0x8493098670926130, 0x9849309867092613, 0x984930986709261, 0x3098493098670926, 0x1309849309867092, 0x6130984930986709, 0x2613098493098670, 0x9261309849309867, 0x926130984930986, 0x7092613098493098, 0x6709261309849309, 0x8670926130984930, 0x9867092613098493, 0x986709261309849, 0x3098670926130984, 0x9309867092613098, 0x4930986709261309, 0x8493098670926130, 0x9849309867092613, 0x984930986709261, 0x3098493098670926, 0x1309849309867092, 0x6130984930986709, 0x2613098493098670, 0x9261309849309867, 0x926130984930986, 0x7092613098493098, 0x6709261309849309, 0x8670ffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffff000000000, 0x0, 0xfffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffff0000, 0x0, 0xff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xf000000000000000, 0x0, 0xfffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffff00000000, 0x0, 0xffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffffff0, 0x0, 0x0, 0xfffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffff0000000000, 0x0, 0xffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffff00000, 0x0, 0xfff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0x0, 0x0, 0xffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffff000000000, 0x0, 0xfffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffff000, 0x0, 0xf, 0xffffffffffffffff], fw [0xe381c0e0, 0x71c0e0780e381c0e, 0x71c0e0780e381c0, 0xe071c0e0780e381c, 0xe071c0e0780e381, 0xc0e071c0e0780e38, 0x1c0e071c0e0780e3, 0x81c0e071c0e0780e, 0x381c0e071c0e0780, 0xe381c0e071c0e078, 0xe381c0e071c0e07, 0x80e381c0e071c0e0, 0x780e381c0e071c0e, 0x780e381c0e071c0, 0xe0780e381c0e071c, 0xe0780e381c0e071, 0xc0e0780e381c0e07, 0x1c0e0780e381c0e0, 0x71c0e0780e381c0e, 0x71c0e0780e381c0, 0xe071c0e0780e381c, 0xe071c0e0780e381, 0xc0e071c0e0780e38, 0x1c0e071c0e0780e3, 0x81c0e071c0e0780e, 0x381c0e071c0e0780, 0xe381c0e071c0e078, 0xe381c0e071c0e07, 0x80e381c0e071c0e0, 0x780e381c0e071c0e, 0x780e381c0e071c0, 0xe0780e381c0e071c, 0xe0780e381c0e071, 0xc0e0780e381c0e07, 0x1c0e0780e381c0e0, 0x71c0e0780e381c0e, 0x71c0e0780e381c0, 0xe071c0e0780e381c, 0xe071c0e0780e381, 0xc0e071c0e0780e38, 0x1c0e071c0e0780e3, 0x81c0e071c0e0780e, 0x381c0e071c0e0780, 0xe381c0e071c0e078, 0xe381c0e071c0e07, 0x80e381c0e071c0e0, 0x780e381c0e071c0e, 0x780e381c0e071c0, 0xe0780e381c0e071c, 0xe0780e381c0e071, 0xc0e0780e381c0e07, 0x1c0e0780e381c0e0, 0x71c0e0780e381c0e, 0x71c0e0780e381c0, 0xe071c0e0780e381c, 0xe071c0e0780e381, 0xc0e071c0e0780e38, 0x1c0e071c0e0780e3, 0x81c0e071c0e0780e, 0x381c0e071c0e0780, 0xe381c0e071c0e078, 0xe381c0e071c0e07, 0x80e381c0e071c0e0, 0x780e381c0e071c0e, 0x780ffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffff0000000, 0x0, 0x0, 0x0, 0x0, 0xff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfff0000000000000, 0x0, 0xfffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffff000000, 0x0, 0xffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xf000000000000000, 0x0, 0xfffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffff00000000, 0x0, 0x0, 0x0, 0x0, 0xfff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xff00000000000000, 0x0, 0xffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffff0000000, 0x0, 0xfffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffffff0, 0x0], fw [0xfc01ff00, 0x7e00ff800fc01ff0, 0x7e00ff800fc01ff, 0x7e00ff800fc01f, 0xf007e00ff800fc01, 0xff007e00ff800fc0, 0x1ff007e00ff800fc, 0x1ff007e00ff800f, 0xc01ff007e00ff800, 0xfc01ff007e00ff80, 0xfc01ff007e00ff8, 0xfc01ff007e00ff, 0x800fc01ff007e00f, 0xf800fc01ff007e00, 0xff800fc01ff007e0, 0xff800fc01ff007e, 0xff800fc01ff007, 0xe00ff800fc01ff00, 0x7e00ff800fc01ff0, 0x7e00ff800fc01ff, 0x7e00ff800fc01f, 0xf007e00ff800fc01, 0xff007e00ff800fc0, 0x1ff007e00ff800fc, 0x1ff007e00ff800f, 0xc01ff007e00ff800, 0xfc01ff007e00ff80, 0xfc01ff007e00ff8, 0xfc01ff007e00ff, 0x800fc01ff007e00f, 0xf800fc01ff007e00, 0xff800fc01ff007e0, 0xff800fc01ff007e, 0xff800fc01ff007, 0xe00ff800fc01ff00, 0x7e00ff800fc01ff0, 0x7e00ff800fc01ff, 0x7e00ff800fc01f, 0xf007e00ff800fc01, 0xff007e00ff800fc0, 0x1ff007e00ff800fc, 0x1ff007e00ff800f, 0xc01ff007e00ff800, 0xfc01ff007e00ff80, 0xfc01ff007e00ff8, 0xfc01ff007e00ff, 0x800fc01ff007e00f, 0xf800fc01ff007e00, 0xff800fc01ff007e0, 0xff800fc01ff007e, 0xff800fc01ff007, 0xe00ff800fc01ff00, 0x7e00ff800fc01ff0, 0x7e00ff800fc01ff, 0x7e00ff800fc01f, 0xf007e00ff800fc01, 0xff007e00ff800fc0, 0x1ff007e00ff800fc, 0x1ff007e00ff800f, 0xc01ff007e00ff800, 0xfc01ff007e00ff80, 0xfc01ff007e00ff8, 0xfc01ff007e00ff, 0x800fc01ff007e00f, 0xf800ffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffff00, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffff0000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffff000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffff00000, 0x0, 0x0, 0x0, 0x0, 0x0], fw [0xfffe0000, 0x7fff00000fffe000, 0x7fff00000fffe00, 0x7fff00000fffe0, 0x7fff00000fffe, 0x7fff00000fff, 0xe00007fff00000ff, 0xfe00007fff00000f, 0xffe00007fff00000, 0xfffe00007fff0000, 0xfffe00007fff000, 0xfffe00007fff00, 0xfffe00007fff0, 0xfffe00007fff, 0xfffe00007ff, 0xf00000fffe00007f, 0xff00000fffe00007, 0xfff00000fffe0000, 0x7fff00000fffe000, 0x7fff00000fffe00, 0x7fff00000fffe0, 0x7fff00000fffe, 0x7fff00000fff, 0xe00007fff00000ff, 0xfe00007fff00000f, 0xffe00007fff00000, 0xfffe00007fff0000, 0xfffe00007fff000, 0xfffe00007fff00, 0xfffe00007fff0, 0xfffe00007fff, 0xfffe00007ff, 0xf00000fffe00007f, 0xff00000fffe00007, 0xfff00000fffe0000, 0x7fff00000fffe000, 0x7fff00000fffe00, 0x7fff00000fffe0, 0x7fff00000fffe, 0x7fff00000fff, 0xe00007fff00000ff, 0xfe00007fff00000f, 0xffe00007fff00000, 0xfffe00007fff0000, 0xfffe00007fff000, 0xfffe00007fff00, 0xfffe00007fff0, 0xfffe00007fff, 0xfffe00007ff, 0xf00000fffe00007f, 0xff00000fffe00007, 0xfff00000fffe0000, 0x7fff00000fffe000, 0x7fff00000fffe00, 0x7fff00000fffe0, 0x7fff00000fffe, 0x7fff00000fff, 0xe00007fff00000ff, 0xfe00007fff00000f, 0xffe00007fff00000, 0xfffe00007fff0000, 0xfffe00007fff000, 0xfffe00007fff00, 0xfffe00007fff0, 0xffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffff00000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffff000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0], fw [0xffffffff, 0x800000000fffffff, 0xf800000000ffffff, 0xff800000000fffff, 0xfff800000000ffff, 0xffff800000000fff, 0xfffff800000000ff, 0xffffff800000000f, 0xfffffff800000000, 0xffffffff80000000, 0xffffffff8000000, 0xffffffff800000, 0xffffffff80000, 0xffffffff8000, 0xffffffff800, 0xffffffff80, 0xffffffff8, 0xffffffff, 0x800000000fffffff, 0xf800000000ffffff, 0xff800000000fffff, 0xfff800000000ffff, 0xffff800000000fff, 0xfffff800000000ff, 0xffffff800000000f, 0xfffffff800000000, 0xffffffff80000000, 0xffffffff8000000, 0xffffffff800000, 0xffffffff80000, 0xffffffff8000, 0xffffffff800, 0xffffffff80, 0xffffffff8, 0xffffffff, 0x800000000fffffff, 0xf800000000ffffff, 0xff800000000fffff, 0xfff800000000ffff, 0xffff800000000fff, 0xfffff800000000ff, 0xffffff800000000f, 0xfffffff800000000, 0xffffffff80000000, 0xffffffff8000000, 0xffffffff800000, 0xffffffff80000, 0xffffffff8000, 0xffffffff800, 0xffffffff80, 0xffffffff8, 0xffffffff, 0x800000000fffffff, 0xf800000000ffffff, 0xff800000000fffff, 0xfff800000000ffff, 0xffff800000000fff, 0xfffff800000000ff, 0xffffff800000000f, 0xfffffff800000000, 0xffffffff80000000, 0xffffffff8000000, 0xffffffff800000, 0xffffffff80000, 0xffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfff0000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]]
def NN : ℕ → ℕ
  | 4 => 6
  | 5 => 76
  | 6 => 256
  | 7 => 299
  | 8 => 73
  | 9 => 1
  | _ => 0
def HTl4 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xff35dc8b8dac7822, 0x8ccab1d4700a9fbb, 0x37f26f031f2542ca]]
def HTl5 : List ℕ := [fw [0xd1ce88ebd051a396, 0xcf6a09bbca2a72c5, 0xc64908abc28a6de2, 0xbf7187c7b427556d, 0xb391917db190d1b7, 0xa9ad6e69a97b8511, 0xa8de3931a40ce962, 0xa27530b3a1f437c6, 0x9eb31eb69defdcb6, 0x9b9f414e9751d903, 0x9093ae9f8e315fb8, 0x8cbb72f87e18ac81, 0x7b7960c5772474e3, 0x77050d6f73908ab4, 0x6fbe14956f092239, 0x6db22b116476f5d8, 0x638710965fe5367e, 0x5e308cd65ad48d29, 0x54df7c5f54a34240, 0x52fc2c115115c3ea, 0x47f31075476e8be0, 0x463901cd44845825, 0x4325246541707abd, 0x3e147b103b0fd93f, 0x3aefc4bb35b742cf, 0x353e010f31bef7ae, 0x276719e82616dc45, 0x1f4fc6461e4fc726, 0x1d9b1c9e1b214b81, 0xb24ff720b0cf3ad, 0x5fc4a5801bbe12a, 0x1001bbc0095141f], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfe80a196fe1e79dd, 0xf7de8deef37c8797, 0xec2a1bd4e7717a87, 0xe6379669e33a651a, 0xe3091ac4e032c9ff, 0xdd66ab72d9c9ac47]]
def HTl6 : List ℕ := [fw [0x3ff29bd33d914f46, 0x3d12fd8e3cc61577, 0x3cbfe8183c0b6e4b, 0x3c01c7a73bcdd5c8, 0x3a3a89c63991724c, 0x38daa2c137f333bb, 0x35039c283398761e, 0x3366be863211c413, 0x31efbec02efde6ab, 0x2e5ff4322b22f799, 0x2833ad0b2616b0bb, 0x2462071324304894, 0x22e1a64221060766, 0x20ed9d3920e5bb4b, 0x2075b7651ed0f1cc, 0x1e0c043d1d4e49a4, 0x1c0d347f1acd9f39, 0x1953867717f877a9, 0x179edccf1759f7bb, 0x173e58211643ce01, 0x15c017ca1442dd22, 0x13266785128e337a, 0xe61cafa0d9f3324, 0xb0cf3ad090cd86e, 0x8fb4d0a08e7ccbe, 0x85885b9083da336, 0x7fd8d00070eb5ae, 0x4d97c5803fd3e62, 0x3d7236903b5a510, 0x324d2b002f8798e, 0x153a1cb0141537c, 0x106a635000b837d], fw [0x7cc7f3137ca0f144, 0x7c9160437bf8bddb, 0x7b13496b7a441433, 0x77b749be76e81486, 0x7545e970750ebc70, 0x74da5dd2735a12c8, 0x72f54b0d71cda360, 0x7018f9b86ffe131b, 0x6fcd26466facff4e, 0x6facb8036df42c34, 0x6db6af326cebd8be, 0x6cbcfa0b6b6d4c22, 0x6a12ad27677eb3bc, 0x63fdd08562e9d50a, 0x62bbbaf962367937, 0x5fe5367e5d539941, 0x5cdb22fa5cd2e136, 0x5ada69355a993f5e, 0x588de7e157f295d4, 0x575e34bf5723609c, 0x5206731a5133312b, 0x50395f315030ae2c, 0x4fdb156d4fc04a3c, 0x4eafd0d94e12e5ed, 0x4d4ce6114cf84621, 0x4bbdf8c44b2dfb83, 0x4b1c81e54ae6c51f, 0x48abd8b647a4aca2, 0x473dd580463901cd, 0x451bbb6643252465, 0x4223a6e3409bc1d8, 0x406efd3b40173d43], fw [0xbed3223abdd8c526, 0xb9a04c5ab92c4d6f, 0xb885486cb6aa80d9, 0xb6831299b65c5e41, 0xb50d2c82b29013fb, 0xb25b9611b081301c, 0xb0752deab00ac40d, 0xaecc8674ab7086c7, 0xa93a9501a7b80b80, 0xa5986bcda4fbecc5, 0xa4cc4e7da4c8de47, 0xa3e3c225a0c1ef8d, 0xa087c2789fb0a36a, 0x9cb290199c776abd, 0x9b8d988d9b7374ae, 0x9afde6719a9dc3cc, 0x983db43797ee2518, 0x96988e1996831dd3, 0x95eaf7c1949d6b0f, 0x94858b34934e135a, 0x92e4ac93928c0c71, 0x91e07e27911e61ae, 0x90d762c98eefc8a7, 0x8e44456d8e3e68f7, 0x8dd4033e8d7b631c, 0x8bdc51058babd2dd, 0x89bff38f88bbe81f, 0x880b49e786da111b, 0x84af4a3a83d0f0a6, 0x82f32bbf8171a41a, 0x801977bf7f9fbfd0, 0x7e90cda47d4fdb3d], fw [0xffc8d2fefeeec2e9, 0xfe32cff1fe13e176, 0xfe12d7d2fe1288b6, 0xfd9eefc7fd803c54, 0xfb6c85b6fad219ad, 0xfa649288f9d78e03, 0xf93dc57df8236319, 0xf72952f9f6e5b5ee, 0xf53143d5f47e2933, 0xf2c97f8bf260d70a, 0xf14fad8eef6d7fde, 0xef613bb1ed34602b, 0xec652af3eb06295a, 0xeadb01f7e72e5f71, 0xe71f4e8be6b065b2, 0xe57b2988e527333d, 0xe23a1078e1da07ed, 0xe152c5b9e13b600a, 0xe0041f14df6d2a77, 0xdd781681db4f338d, 0xda1f68aed989e9c7, 0xd8de149bd88f279d, 0xd889b6abd7b45263, 0xd7b3f3d4d6829dd9, 0xd556c3f7d5420ffc, 0xd4f5f7d3d4e81fd7, 0xd48f9b75d472dac4, 0xd3c83aa2d2725daa, 0xd0088770ce688c39, 0xcd88d959c8d25b07, 0xc6231e21c5e28414, 0xc3d17525c3963012]]
def HTl7 : List ℕ := [fw [0x3128ddf330ee413e, 0x309be51e2f4ea053, 0x2ef3523e2dfc6929, 0x2df4eddf2c0f6fe9, 0x294ac92c264019a4, 0x2616b0bb24cfc121, 0x23f683861f1b3bed, 0x1eef4fe91ee4a876, 0x1ebf621e1cd8f9f7, 0x198e6cae19538677, 0x191e68c818684d18, 0x179edccf1779a32f, 0x16b4b5a015f6fb07, 0x150923e114e14b16, 0x1442dd221376509c, 0x1333ba48121608d7, 0x1203231911fc37da, 0x11ef730111028f91, 0x10478e321002a91e, 0xfe709840e68c92d, 0xe326a280dea8abb, 0xc5764080bcf18e8, 0xb63aa810a10b44b, 0x9af00d9091f90a0, 0x81e20d2076d4e1f, 0x70a7c5d06793385, 0x669772a0647e487, 0x52c48bd04d97c58, 0x3779f15030d777d, 0x1b589d101a3fe6d, 0x101371c00e65499, 0x1b9f680015d8da], fw [0x72ecc59671f39865, 0x71cda360707d010f, 0x6ed8171d6e08e1e5, 0x6db76dd36c02c42b, 0x6b928d6e6ac35836, 0x6a7654c368c1ab1b, 0x68a0b55967d18021, 0x671ee07a669cdd97, 0x66792cf4665f6095, 0x653dee566415fd85, 0x63ddc76a63d956cb, 0x62bb5e8a60e77eb6, 0x60983dbb6027651f, 0x5e1716985da665a6, 0x5b646c5c5b371df6, 0x5adf2a9a55fc4aa4, 0x5583d45d557b9299, 0x5346c638509b4737, 0x4fcc11ff4eeb4704, 0x4aaf247d49dbe28e, 0x48e2109448694f9f, 0x4868fb9f4786f2e4, 0x45a0f7844501ccce, 0x43d6ace643c53348, 0x4223a6e341eba731, 0x41548a193fe686e3, 0x3dc46cc93acc5846, 0x39e0b4793917ae9e, 0x3905f5ca356ec6da, 0x34b41fae34aa790a, 0x3433caed32e33b29, 0x323a23af31835424], fw [0x9c59f2629bb3a487, 0x99fb3449996aa0f0, 0x98468aa197a88fd7, 0x9643f368955b417c, 0x94630628943649f0, 0x941c261193a697d4, 0x9362a6f09346752f, 0x928c0c7191712e13, 0x90e6659a9096d67b, 0x907f77eb901d1d41, 0x8d461c728d2e3c97, 0x8b34bdd489c71311, 0x89bff38f8980142c, 0x88a80f5486ecf6d0, 0x86e71a5a86b63dbb, 0x85812a2a849c307b, 0x8485026884548440, 0x8268a4f28158d3ba, 0x8156a6cc7e64ceb7, 0x7e2fc42d7cc7f313, 0x7c79a2097bf8bddb, 0x7b9bdd227b6fb564, 0x7b43f6987ac04661, 0x7a1a557d78e45afa, 0x78c22922788a8dea, 0x7848713377fb2c84, 0x760fc1be75df057c, 0x7598b5d57570a476, 0x7549a2a7753add72, 0x753a11a67525d70a, 0x750ebc7074a16f3e, 0x73d0f37f73bbface], fw [0xddcfe4a0da82b950, 0xd9e4116dd8acd077, 0xd8843ce0d815dbda, 0xd620c7e4d4f1cb48, 0xd4e86979d3f7e4f0, 0xd3f79c62d38e1df3, 0xd137d900d132680e, 0xd05d03c6d05ca537, 0xcf2b4f3cce50db10, 0xcdff755acdeac15f, 0xcd90d13acd1b8c27, 0xcc70ec05ca8fa379, 0xca6db54ec8b138d3, 0xc7113d9cc6318abc, 0xc2cb54b5c17b0c6a, 0xc13995aac104f239, 0xbfcb9825becbcf84, 0xbe4f2ccabad32ca4, 0xba39d335b78127cb, 0xb6817689b457f18d, 0xb2e2bb12b081301c, 0xaf53323caf2bc3fc, 0xaf050fa4ae660fa5, 0xadb5dde5aabdfd87, 0xa98f7fd8a929e17f, 0xa91ddf4da8b37570, 0xa77537d7a72e5963, 0xa5986bcda2915426, 0xa060bce39f4bca77, 0x9e615af79e411d30, 0x9da49e289d74ffe0, 0x9d718faa9c8c7388], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffb7670c, 0xfe93bb5ffd822db6, 0xfd6fa0e5fca5efc0, 0xfca06badfc09e4b4, 0xfbcd840efb4e31b0, 0xfa715860f9fc5329, 0xf9af5793f8b434db, 0xf6e9a05df6db8154, 0xf6bc92d9f6bb3a19, 0xf647a12af63d885b, 0xf628edb7f5b66a42, 0xf59b2189f574f23b, 0xf47e2933f3c04893, 0xf3a416aef2755132, 0xf0cc147cf0b23e99, 0xee9bda06ee3ac815, 0xedd9f538ed26da96, 0xeb7230eeeb09886d, 0xe809ed14e68e4d3d, 0xe4c98277e3aedabd, 0xe383b35ae348c38e, 0xe33d5966e056eb79]]
def HTl8 : List ℕ := [fw [0xdd7233dadbe60ac9, 0xd12cee43cd911adc, 0xcca04dc5cc36cf56, 0xc6f98c73c33854dc, 0xc31666b1b8744988, 0xb6f7de2db2e28498, 0xad00a2f0ab8b6c75, 0xa929e17fa366aeea, 0xa238313b9fd70ac6, 0x9e411d3099fb3449, 0x945c55ea8eeca4cb, 0x8b34bdd488c5cea4, 0x8150c0b776d87590, 0x7570a47674a16f3e, 0x73eca7fb70a3dde7, 0x6eb873216e87b6df, 0x6de38ed56db76dd3, 0x6a9c49c86a7654c3, 0x56bfc7fb53dfcf59, 0x41120102402fa447, 0x3daa7e313acc5846, 0x3a94589427f751b6, 0x279c03a1269d9f42, 0x1d7872841c9f34e9, 0x195386771798014c, 0x178d59d911fc37da, 0x1110fe7b10478e32, 0xdb1d5440b63aa81, 0xabeba3a0aabd47c, 0x81e20d206db1b8b, 0x52c48bd0500156b, 0x1c8420300c6d235], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffff21e4e3, 0xfdd4fa1bfd822db6, 0xf73c6cc2f3f6e313, 0xee1da39eed26da96, 0xec68f9f6e6e37978]]
def NB : ℕ → ℕ
  | 4 => 1
  | 5 => 2
  | 6 => 4
  | 7 => 5
  | 8 => 2
  | _ => 0
def HB : ℕ → ℕ
  | 4 => 0x1f2542ca
  | 5 => 0xd9c9ac470095141f
  | 6 => fw [0xc39630127d4fdb3d, 0x40173d43000b837d]
  | 7 => fw [0xe056eb79, 0x9c8c738873bbface, 0x318354240015d8da]
  | 8 => 0xe6e3797800c6d235
  | _ => 0
def HT (s b : ℕ) : ℕ :=
  match s with
  | 4 => HTl4.getD b 0
  | 5 => HTl5.getD b 0
  | 6 => HTl6.getD b 0
  | 7 => HTl7.getD b 0
  | 8 => HTl8.getD b 0
  | _ => 0
def PTl4 : List ℕ := [fw [0x2321003, 0xf330001934000193, 0x200019330003f340]]
def PTl5 : List ℕ := [fw [0x46640006173100, 0xa623100d635000af, 0x3310061102002230, 0x1003f35000447210, 0xb53200010301006, 0xe351000c30200593, 0x5200753400003330, 0x46103009d23200, 0x4410400116320027, 0x3500088243006e33, 0x100d933100117310, 0x6f232002734000e, 0x1220004610000467, 0x4200111020044100, 0x11104002a35000, 0x29350002635100d6, 0x330006e341002b25, 0x100b333100422540, 0x40243002b301004, 0x6102002a32000293, 0x3000263210002351, 0x32243002d24300, 0x9a30200467430061, 0x1000011100001c24, 0x3000233100182430, 0xdd351003f330000, 0x6212001110100013, 0x500983500057351], fw [0x1, 0x321006d332003235, 0x1007535000616320, 0x983400002341004, 0x462000af351004f3, 0x5200332520057314]]
def PTl6 : List ℕ := [fw [0x4f602005d33000, 0x23753004621400ad, 0x3500045243004422, 0x3002f33000422430, 0x3e2030040232003, 0xd22400b732000423, 0x15003823200b0320, 0x24330001d33000, 0x45360003235000c9, 0xb20001d220002965, 0x2e24300c52600, 0x35101008e262000, 0xc204002b21400282, 0x4300272410026254, 0x32340002223200, 0x921000b83600007, 0x221001a241001925, 0x400b436000182310, 0x230000014213002, 0x3103000d243000a2, 0x4100353400005243, 0x4214011830600, 0x32430002232005d, 0x3500098b50000800, 0x1112030023b050, 0x2f3500008105008, 0x9262008363100351, 0x3004fa5100ca250], fw [0x2c1050083a0300, 0x85254002c1010029, 0x1050029102002310, 0x5002310100087420, 0xc3020083602002, 0x97520000203002c1, 0x400291040023751, 0x107305003573000, 0x7c3620070213006e, 0x242007c260002310, 0x4004f70300692320, 0x810300a710000d, 0xa340000810000253, 0x6000353500008101, 0x5f231005e23100, 0xdb3300016362002f, 0x360005c243001625, 0x5b23200592320, 0x582430057243011, 0x370100a223000552, 0x4200243600124260, 0x124205005324300, 0x1d36000512310050, 0x254005d340004d22, 0x4000033100086150, 0xc9320004b221003, 0x5320002c753004c3, 0x16004824300cd351], fw [0xad340005636000, 0x98601007c2400035, 0xb500031214001f20, 0x5003c36000d12540, 0x4f7420035632000, 0xf26100c974000cc2, 0x41000b2620006261, 0x3574000a536000, 0x2c6210008714002a, 0x260004f103002963, 0x200bc22300236210, 0x35b2000b824300d, 0xa35000b6232003a2, 0x30029651004f105, 0x8705005436001, 0x73600035731005d, 0x36000ab243007d65, 0xa765001182030, 0x926100ad330000, 0x8643000726200087, 0x1200a42540098b20, 0x23a02000126100, 0x2a250009e224002c, 0x7200035102002973, 0xaa36000a71010, 0x972430095242001, 0xf260008f23200543, 0x500035105007c230], fw [0x8102007c33100, 0x96b0200c91000035, 0x750007d632008b20, 0x4010c36000162600, 0xad36000d1361002, 0x4350005936000b17, 0x20042360001d350, 0x72262002c10200, 0x2910300d610000da, 0x360002310200fb26, 0x9873100967210, 0x64262006a203003, 0x5b4000c972000812, 0x300837320077220, 0x7d73100ee24000, 0x3572000dd2400008, 0x104009610500c973, 0x861300a76020, 0x8602003233000c, 0xf36000dd23000153, 0x6100831010099360, 0x4f613007d10500, 0x32360000870300da, 0x330007d10200e924, 0x1005930500ca2600, 0x4f643007d75200e, 0x223200dd26000351, 0x7c2500121230]]
def PTl7 : List ℕ := [fw [0x28271000576400, 0x31b500005a410005, 0xb310003764000f40, 0x20039270002e2040, 0x2c631000f650000, 0xff210003a61000fe, 0x10000e2430003b31, 0x29a30003436000, 0x4820500032100013, 0x2700005b41000a23, 0x2002964200172700, 0x161050005612000, 0x5660000f100003c3, 0x7000291030007254, 0x5b51000031000, 0x3660000d204000a, 0x17206001671, 0x5002910000042430, 0xff300002214002, 0x46620008000003e2, 0x400081040001243, 0x203001720400, 0x16100000ff510005, 0x104000d270000300, 0xf75400031040, 0x51000025641001, 0xc6630034370002d1, 0x10003100002d730], fw [0xa101000f40400, 0xf104000ff100008, 0x1060008101000c76, 0xa76100051060, 0x5102000c105000, 0xa105000310600031, 0x200087610028370, 0xfe20002910400, 0x2c60200167020008, 0x1050005762001e10, 0x376200051050, 0x24765000fe51000, 0x310500461000005a, 0x3100093700037371, 0x45370001e60200, 0xfe4000251040024, 0x1030008760002466, 0x34350001e1040, 0xfe410029b50000, 0xfe32001c1040003b, 0x510025a200040360, 0xf7530005a6100, 0x31b600033372001f, 0x270000c764000620, 0x4001610100283030, 0x2d6630037270003, 0x5260000876400333, 0x2100166040039240], fw [0x31613000ff5200, 0xc1020031702000a, 0x1030008631000ff5, 0x4004127000056320, 0x3d3040016603000, 0xa660000810200161, 0x600032610003632, 0x16706001837000, 0xfe300005101002d, 0x760001c660000c66, 0x1002d765000f7200, 0xa662000fe31003, 0x33700025b10002d7, 0x20002c7650029101, 0xb260003110400, 0x4434000453030029, 0xa3100036610003a5, 0x1000f1050025b500, 0xf1010029b60001, 0x32040003b610008b, 0x200062700008602, 0x42601000573000, 0x183600003a31000f, 0xf31000f401000373, 0xc106001ea040, 0x1f221002f360002, 0xc103000f751000c1, 0x34340000a106], fw [0x25a30003925000, 0x352500042765000f, 0x5010024106002d74, 0x3923000036120, 0x19372000ff43000, 0xff53002f37000352, 0x400002370001e101, 0x26370000371200, 0x16612001c106000e, 0x370001c101003f37, 0xff32000f5040, 0x2e2700016652001, 0xc761001610400392, 0x600035203002cb02, 0xfe54003527000, 0x57120023204000f, 0xe21000fe50001937, 0xfe43000fe530, 0x5261000e205000, 0x62060014370000b2, 0x40033306000f405, 0xfe52000027000, 0x2d7500046603000a, 0x6630003b41000f62, 0x1000866200273700, 0x5661000ff20000, 0xc6300007372000b2, 0x700016102000a641], fw [0x25b60000310, 0x1000c76500251030, 0x466040024102000, 0xff40000a76500036, 0x100034330001e641, 0x16a61002e26000, 0x87650024b03002d, 0x100001c641002120, 0x5000f50000403700, 0x1e103000ff50000, 0xf403000f102000f5, 0x30005765001c103, 0x29702000376500, 0x2c760000fe420024, 0x661000c103000a10, 0x40031100003d2700, 0x81030003a41001, 0xc662001e60300051, 0x30005b610003103]]
def PTl8 : List ℕ := [fw [0xe410000f6200, 0x5000000e100000, 0xf540000f640000f1, 0xf4300005050, 0xe650000f20000, 0xe300000e540000e, 0x6400006620000406, 0xe630000f4100, 0x63000001020000, 0xf630000f65000066, 0x100005020000e400, 0xe510000106000, 0x1000000f610000e, 0x310000f400000400, 0xf21000076000, 0x40500001050000, 0xe600000e320000e5, 0xe430000f510, 0x7640000e62000, 0xe420000f3200004, 0x30000f300000e61, 0x2210000f5000, 0xf3100000000000, 0xf4200001040000e2, 0x1010000f530, 0xf520000a21000, 0x50600006210000e, 0x5200005030000402], fw [0xf6000004010, 0x7650000501000, 0xe21000040400001, 0x300005040000e53]]
def PT (s b : ℕ) : ℕ :=
  match s with
  | 4 => PTl4.getD b 0
  | 5 => PTl5.getD b 0
  | 6 => PTl6.getD b 0
  | 7 => PTl7.getD b 0
  | 8 => PTl8.getD b 0
  | _ => 0
def Z (s : ℕ) := bar 4080 (Sgen 4080 9 xsT PT) NN (idxGen NB HB HT) id poolT s
theorem z_0 : span (Z 0) 0 0 = true := rfl
theorem z_1 : span (Z 1) 0 0 = true := rfl
theorem z_2 : span (Z 2) 0 0 = true := rfl
theorem z_3 : span (Z 3) 0 0 = true := rfl
set_option maxRecDepth 1000000 in
theorem h_4_0_6 : span (Z 4) 6 0 = true := by decide +kernel
theorem z_4 : span (Z 4) 6 0 = true := h_4_0_6
set_option maxRecDepth 1000000 in
theorem h_5_0_12 : span (Z 5) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_12_12 : span (Z 5) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_24_12 : span (Z 5) 12 24 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_36_12 : span (Z 5) 12 36 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_48_12 : span (Z 5) 12 48 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_60_12 : span (Z 5) 12 60 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_72_4 : span (Z 5) 4 72 = true := by decide +kernel
theorem j_5_0_24 : span (Z 5) 24 0 = true := @span_join (Z 5) 12 0 12 h_5_0_12 h_5_12_12
theorem j_5_24_24 : span (Z 5) 24 24 = true := @span_join (Z 5) 12 24 12 h_5_24_12 h_5_36_12
theorem j_5_48_24 : span (Z 5) 24 48 = true := @span_join (Z 5) 12 48 12 h_5_48_12 h_5_60_12
theorem j_5_0_48 : span (Z 5) 48 0 = true := @span_join (Z 5) 24 0 24 j_5_0_24 j_5_24_24
theorem j_5_48_28 : span (Z 5) 28 48 = true := @span_join (Z 5) 24 48 4 j_5_48_24 h_5_72_4
theorem j_5_0_76 : span (Z 5) 76 0 = true := @span_join (Z 5) 48 0 28 j_5_0_48 j_5_48_28
theorem z_5 : span (Z 5) 76 0 = true := j_5_0_76
set_option maxRecDepth 1000000 in
theorem h_6_0_12 : span (Z 6) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_12_12 : span (Z 6) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_24_12 : span (Z 6) 12 24 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_36_12 : span (Z 6) 12 36 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_48_12 : span (Z 6) 12 48 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_60_12 : span (Z 6) 12 60 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_72_12 : span (Z 6) 12 72 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_84_12 : span (Z 6) 12 84 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_96_12 : span (Z 6) 12 96 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_108_12 : span (Z 6) 12 108 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_120_12 : span (Z 6) 12 120 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_132_12 : span (Z 6) 12 132 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_144_12 : span (Z 6) 12 144 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_156_12 : span (Z 6) 12 156 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_168_12 : span (Z 6) 12 168 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_180_12 : span (Z 6) 12 180 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_192_12 : span (Z 6) 12 192 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_204_12 : span (Z 6) 12 204 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_216_12 : span (Z 6) 12 216 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_228_12 : span (Z 6) 12 228 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_240_12 : span (Z 6) 12 240 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_252_4 : span (Z 6) 4 252 = true := by decide +kernel
theorem j_6_0_24 : span (Z 6) 24 0 = true := @span_join (Z 6) 12 0 12 h_6_0_12 h_6_12_12
theorem j_6_24_24 : span (Z 6) 24 24 = true := @span_join (Z 6) 12 24 12 h_6_24_12 h_6_36_12
theorem j_6_48_24 : span (Z 6) 24 48 = true := @span_join (Z 6) 12 48 12 h_6_48_12 h_6_60_12
theorem j_6_72_24 : span (Z 6) 24 72 = true := @span_join (Z 6) 12 72 12 h_6_72_12 h_6_84_12
theorem j_6_96_24 : span (Z 6) 24 96 = true := @span_join (Z 6) 12 96 12 h_6_96_12 h_6_108_12
theorem j_6_120_24 : span (Z 6) 24 120 = true := @span_join (Z 6) 12 120 12 h_6_120_12 h_6_132_12
theorem j_6_144_24 : span (Z 6) 24 144 = true := @span_join (Z 6) 12 144 12 h_6_144_12 h_6_156_12
theorem j_6_168_24 : span (Z 6) 24 168 = true := @span_join (Z 6) 12 168 12 h_6_168_12 h_6_180_12
theorem j_6_192_24 : span (Z 6) 24 192 = true := @span_join (Z 6) 12 192 12 h_6_192_12 h_6_204_12
theorem j_6_216_24 : span (Z 6) 24 216 = true := @span_join (Z 6) 12 216 12 h_6_216_12 h_6_228_12
theorem j_6_240_16 : span (Z 6) 16 240 = true := @span_join (Z 6) 12 240 4 h_6_240_12 h_6_252_4
theorem j_6_0_48 : span (Z 6) 48 0 = true := @span_join (Z 6) 24 0 24 j_6_0_24 j_6_24_24
theorem j_6_48_48 : span (Z 6) 48 48 = true := @span_join (Z 6) 24 48 24 j_6_48_24 j_6_72_24
theorem j_6_96_48 : span (Z 6) 48 96 = true := @span_join (Z 6) 24 96 24 j_6_96_24 j_6_120_24
theorem j_6_144_48 : span (Z 6) 48 144 = true := @span_join (Z 6) 24 144 24 j_6_144_24 j_6_168_24
theorem j_6_192_48 : span (Z 6) 48 192 = true := @span_join (Z 6) 24 192 24 j_6_192_24 j_6_216_24
theorem j_6_0_96 : span (Z 6) 96 0 = true := @span_join (Z 6) 48 0 48 j_6_0_48 j_6_48_48
theorem j_6_96_96 : span (Z 6) 96 96 = true := @span_join (Z 6) 48 96 48 j_6_96_48 j_6_144_48
theorem j_6_192_64 : span (Z 6) 64 192 = true := @span_join (Z 6) 48 192 16 j_6_192_48 j_6_240_16
theorem j_6_0_192 : span (Z 6) 192 0 = true := @span_join (Z 6) 96 0 96 j_6_0_96 j_6_96_96
theorem j_6_0_256 : span (Z 6) 256 0 = true := @span_join (Z 6) 192 0 64 j_6_0_192 j_6_192_64
theorem z_6 : span (Z 6) 256 0 = true := j_6_0_256
set_option maxRecDepth 1000000 in
theorem h_7_0_12 : span (Z 7) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_12_12 : span (Z 7) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_24_12 : span (Z 7) 12 24 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_36_12 : span (Z 7) 12 36 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_48_12 : span (Z 7) 12 48 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_60_12 : span (Z 7) 12 60 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_72_12 : span (Z 7) 12 72 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_84_12 : span (Z 7) 12 84 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_96_12 : span (Z 7) 12 96 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_108_12 : span (Z 7) 12 108 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_120_12 : span (Z 7) 12 120 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_132_12 : span (Z 7) 12 132 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_144_12 : span (Z 7) 12 144 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_156_12 : span (Z 7) 12 156 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_168_12 : span (Z 7) 12 168 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_180_12 : span (Z 7) 12 180 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_192_12 : span (Z 7) 12 192 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_204_12 : span (Z 7) 12 204 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_216_12 : span (Z 7) 12 216 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_228_12 : span (Z 7) 12 228 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_240_12 : span (Z 7) 12 240 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_252_12 : span (Z 7) 12 252 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_264_12 : span (Z 7) 12 264 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_276_12 : span (Z 7) 12 276 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_288_11 : span (Z 7) 11 288 = true := by decide +kernel
theorem j_7_0_24 : span (Z 7) 24 0 = true := @span_join (Z 7) 12 0 12 h_7_0_12 h_7_12_12
theorem j_7_24_24 : span (Z 7) 24 24 = true := @span_join (Z 7) 12 24 12 h_7_24_12 h_7_36_12
theorem j_7_48_24 : span (Z 7) 24 48 = true := @span_join (Z 7) 12 48 12 h_7_48_12 h_7_60_12
theorem j_7_72_24 : span (Z 7) 24 72 = true := @span_join (Z 7) 12 72 12 h_7_72_12 h_7_84_12
theorem j_7_96_24 : span (Z 7) 24 96 = true := @span_join (Z 7) 12 96 12 h_7_96_12 h_7_108_12
theorem j_7_120_24 : span (Z 7) 24 120 = true := @span_join (Z 7) 12 120 12 h_7_120_12 h_7_132_12
theorem j_7_144_24 : span (Z 7) 24 144 = true := @span_join (Z 7) 12 144 12 h_7_144_12 h_7_156_12
theorem j_7_168_24 : span (Z 7) 24 168 = true := @span_join (Z 7) 12 168 12 h_7_168_12 h_7_180_12
theorem j_7_192_24 : span (Z 7) 24 192 = true := @span_join (Z 7) 12 192 12 h_7_192_12 h_7_204_12
theorem j_7_216_24 : span (Z 7) 24 216 = true := @span_join (Z 7) 12 216 12 h_7_216_12 h_7_228_12
theorem j_7_240_24 : span (Z 7) 24 240 = true := @span_join (Z 7) 12 240 12 h_7_240_12 h_7_252_12
theorem j_7_264_24 : span (Z 7) 24 264 = true := @span_join (Z 7) 12 264 12 h_7_264_12 h_7_276_12
theorem j_7_0_48 : span (Z 7) 48 0 = true := @span_join (Z 7) 24 0 24 j_7_0_24 j_7_24_24
theorem j_7_48_48 : span (Z 7) 48 48 = true := @span_join (Z 7) 24 48 24 j_7_48_24 j_7_72_24
theorem j_7_96_48 : span (Z 7) 48 96 = true := @span_join (Z 7) 24 96 24 j_7_96_24 j_7_120_24
theorem j_7_144_48 : span (Z 7) 48 144 = true := @span_join (Z 7) 24 144 24 j_7_144_24 j_7_168_24
theorem j_7_192_48 : span (Z 7) 48 192 = true := @span_join (Z 7) 24 192 24 j_7_192_24 j_7_216_24
theorem j_7_240_48 : span (Z 7) 48 240 = true := @span_join (Z 7) 24 240 24 j_7_240_24 j_7_264_24
theorem j_7_0_96 : span (Z 7) 96 0 = true := @span_join (Z 7) 48 0 48 j_7_0_48 j_7_48_48
theorem j_7_96_96 : span (Z 7) 96 96 = true := @span_join (Z 7) 48 96 48 j_7_96_48 j_7_144_48
theorem j_7_192_96 : span (Z 7) 96 192 = true := @span_join (Z 7) 48 192 48 j_7_192_48 j_7_240_48
theorem j_7_0_192 : span (Z 7) 192 0 = true := @span_join (Z 7) 96 0 96 j_7_0_96 j_7_96_96
theorem j_7_192_107 : span (Z 7) 107 192 = true := @span_join (Z 7) 96 192 11 j_7_192_96 h_7_288_11
theorem j_7_0_299 : span (Z 7) 299 0 = true := @span_join (Z 7) 192 0 107 j_7_0_192 j_7_192_107
theorem z_7 : span (Z 7) 299 0 = true := j_7_0_299
set_option maxRecDepth 1000000 in
theorem h_8_0_12 : span (Z 8) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_8_12_12 : span (Z 8) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_8_24_12 : span (Z 8) 12 24 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_8_36_12 : span (Z 8) 12 36 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_8_48_12 : span (Z 8) 12 48 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_8_60_12 : span (Z 8) 12 60 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_8_72_1 : span (Z 8) 1 72 = true := by decide +kernel
theorem j_8_0_24 : span (Z 8) 24 0 = true := @span_join (Z 8) 12 0 12 h_8_0_12 h_8_12_12
theorem j_8_24_24 : span (Z 8) 24 24 = true := @span_join (Z 8) 12 24 12 h_8_24_12 h_8_36_12
theorem j_8_48_24 : span (Z 8) 24 48 = true := @span_join (Z 8) 12 48 12 h_8_48_12 h_8_60_12
theorem j_8_0_48 : span (Z 8) 48 0 = true := @span_join (Z 8) 24 0 24 j_8_0_24 j_8_24_24
theorem j_8_48_25 : span (Z 8) 25 48 = true := @span_join (Z 8) 24 48 1 j_8_48_24 h_8_72_1
theorem j_8_0_73 : span (Z 8) 73 0 = true := @span_join (Z 8) 48 0 25 j_8_0_48 j_8_48_25
theorem z_8 : span (Z 8) 73 0 = true := j_8_0_73
set_option maxRecDepth 1000000 in
theorem h_9_0_1 : span (Z 9) 1 0 = true := by decide +kernel
theorem z_9 : span (Z 9) 1 0 = true := h_9_0_1

set_option maxRecDepth 1000000 in
theorem lower : ∀ t : ℕ, HasCircuitSize 7 fT t → 10 ≤ t := by
  refine prove_base 7 4080 9 fT rowsT xsT poolT NN NB HB HT PT
    ⟨fun i => (7 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    (fun s hs => by
      interval_cases s
      · exact fun i hi => span_ok z_0 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_1 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_2 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_3 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_4 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_5 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_6 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_7 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_8 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_9 i (Nat.zero_le i) hi
    )

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [15]⟩], 16⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (bigNat_0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_94863__k10

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_94863__k10 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (28023257074063827661155388771815871871 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (28023257074063827661155388771815871871 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_94863__k10.upper, PEqualNP.Outside.V_meta_94863__k10.lower⟩
