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
namespace PEqualNP.Outside.V_meta_104639__k10
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (0xfffffffffcccf0c0) 64) 0xf8000000f8000000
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
def rowsT : List ℕ := [6, 7, 11, 12, 12, 13, 13, 14, 14, 15, 15, 18, 19, 19, 20, 21, 22, 22, 23, 23, 24, 25, 25, 26, 26, 26, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 49, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 57, 57, 57, 58, 58, 58, 64, 65, 66, 66, 66, 67, 67, 67, 68, 68, 68, 69, 69, 69, 72, 72, 73, 73, 74, 74, 74, 75, 75, 75, 80, 80, 81, 81, 84, 84, 84, 85, 85, 85, 88, 88, 88, 89, 89, 89, 70, 71, 27, 28, 76, 29, 77, 30, 78, 31, 79, 82, 27, 83, 28, 29, 30, 86, 31, 87, 28, 27, 29, 27, 30, 90, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 59, 107, 60, 108, 61, 109, 62, 110, 63, 111, 112, 113, 114, 59, 115, 60, 116, 61, 117, 62, 118, 63, 119, 60, 120, 59, 61, 121, 59, 62, 122, 96, 97, 70, 82, 98, 71, 83, 99, 70, 76, 100, 71, 77, 101, 76, 104, 77, 105, 78, 90, 106, 79, 91, 107, 82, 112, 83, 113, 86, 92, 116, 87, 93, 117, 90, 92, 120, 91, 93, 121]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0xe38ce3, 0x38e23cccd666aa8e, 0xcb666e38ce338e21, 0xcccd666aa86cb666], fw [0x2495fc, 0x9fce4f0e787333a, 0xf3f870000fc00fce, 0xf0e7873338f3f87], fw [0x4bf025, 0x7f2449ff07f83c15, 0xfc7fb03f0003f000, 0xff07f83c00fc7fb], fw [0xfd20ff, 0xd200ff5547ffc03f, 0x5d7fcfc00ffc000f, 0xf0007ffc03f007fc], fw [0xffff48, 0x48fffffaaa003f, 0xffaacffff000000f, 0xffff800003fff800], fw [0x924a92, 0xa493ffffffffffc0, 0xf, 0xfffffffffc000000], fw [0xffffff, 0xffff92aabd55ffe0, 0xa2d53ffffffffff0, 0x0]]
def NN : ℕ → ℕ
  | 3 => 2
  | 4 => 25
  | 5 => 384
  | 6 => 1677
  | 7 => 1187
  | 8 => 70
  | 9 => 1
  | _ => 0
def HTl3 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0x2c1e931a1fa39b45]]
def HTl4 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffd57509a0, 0xbec7b13eb6406012, 0xb325b059b24cb969, 0xaded712baa811701, 0xa9bc46f295f5e242, 0x8eba86758c8f1b79, 0x8725923362cdcebd, 0x5c5ca14a55e78563, 0x54e1a1af4ed97cfe, 0x4a500b6b4474964e, 0x3f3fee982f50f083, 0x2b4d7549223b0a3d, 0xaff574c00ee8981]]
def HTl5 : List ℕ := [fw [0x275a5f7c2709448a, 0x267e7a9825f1ff42, 0x25d968172583af82, 0x240ecb7f231472e1, 0x22d3105121d6f6bb, 0x210aa67d20a663d2, 0x1fd037af1fa5a729, 0x1eda15751de2f94c, 0x1d3801501cecfb84, 0x1c487fa01c229245, 0x1b91a9f11b4bc7ab, 0x1af4eaf01aa8d7d8, 0x1a394f0819ceb05c, 0x1891e78f1843081b, 0x183e45a01784e776, 0x16f53ae916e76ad2, 0x16694882143f1c9c, 0x1405ebbd13f19f8a, 0x136478c011e413ee, 0x11475f30109412c5, 0xfeaa5d70fcd9f71, 0xe469d420d0c21d9, 0xcd577ad0ca74ed9, 0xc698c6e0b4c151d, 0xafa4f3a0aa202d8, 0xa5009b50a3d82e3, 0xa1e24260988b1b4, 0x97ea23608030ca6, 0x7bad68a07265db9, 0x6032b9305bf4c16, 0x419ac0a040f6c43, 0x3c78c4a02487a26], fw [0x507da4194db21499, 0x4d826b4e4d1a928c, 0x4d150f784cbf7fd1, 0x4c968dd14c29f16e, 0x4becc2dc4af5127f, 0x4908c72647aa140e, 0x4756a1374638518c, 0x458cddc0452628d6, 0x44583cd543d7ec5b, 0x438363a54210bad1, 0x41c88fc24112263f, 0x406275163f742fbf, 0x3ea8aff23e96a3cc, 0x3e694b373e1b7c56, 0x3dd846123d256e66, 0x3d041cc13d0098f7, 0x3ba570ba3b19fb0b, 0x3adba9623ab2fb89, 0x3a4ccae23a1445a3, 0x3978877f366830b0, 0x36198c8a360df2ea, 0x35f5e8f435c53720, 0x34e0418334bc12c0, 0x33f3cbde32c7b20f, 0x31ad75e531093f12, 0x306aef302f04c5d5, 0x2e42f9f62d31cda6, 0x2cd3303f2c80adab, 0x2c59704d2c3c8893, 0x2ba551342acb8360, 0x2a8f32af281af484, 0x27c756e427905cbe], fw [0x7ffb15117f2c56f4, 0x7de48ec87d9da379, 0x7cd501ba7c859668, 0x7c7696cf7c42de66, 0x7a88a76e7a784b53, 0x78dc3af47736ccf3, 0x772b39dd76cbdd52, 0x76c3b419763ff170, 0x756e205f72d2a7d2, 0x72714bd272626068, 0x7186127370efc88f, 0x6f3a9e446f03f611, 0x6ee71acb6df8a7f9, 0x6cd32eaa6c8dbb4d, 0x6bd1716a6bbcbdb6, 0x6aed957c6aab2acc, 0x6a1d654669f4dc3d, 0x6948b42b68949b70, 0x688cb8ce68305bec, 0x6724aa8e66af249e, 0x66772a1a64dde98a, 0x63e02b4a6343824f, 0x62cce55660087964, 0x5fc3e9d45f17f2bc, 0x5ebcfbe95dee9a38, 0x5dd66ba45dafa867, 0x5d5672525c60472f, 0x5bc0945b5aca0215, 0x59481d0b582aff8e, 0x5745233b56a08df8, 0x563b35a9559b5ab5, 0x52943b2550a1b725], fw [0xa8b85701a73c003a, 0xa5b4817ea59d8cda, 0xa5910c0ca5570a84, 0xa4e60538a4d9f081, 0xa48a7036a4792ee2, 0xa43e9b15a42c3194, 0xa21574afa18d5e38, 0xa10ba6faa0529221, 0x9f20b0449f1b43c4, 0x9bba5bab99cef76a, 0x989bdee8980ef164, 0x9703560996dcbbb3, 0x96bbd807940488b7, 0x9324502d930c3448, 0x92cb358b923ee457, 0x9220fae991fe53a5, 0x91aa68e091842a5c, 0x9064c36c90544fbc, 0x8fef09608fc63ecf, 0x8ef376908e025706, 0x8daabf348b8f675a, 0x8b53c47b8b22662a, 0x8aed97ad8a5e800e, 0x89bae6c6899261c2, 0x8923fd51883d8d5c, 0x87a2a583879224cb, 0x878ce746877d6643, 0x874f4c6887315542, 0x86dde3db86641b54, 0x8629078983e34aa3, 0x8305beb082f96cba, 0x829e26c08247ba22], fw [0xd5e36dffd5ca341f, 0xd2b6b606d27b31e1, 0xd19e9294d0b7aa22, 0xce1c4e23cdb31864, 0xccd614b9cc858e00, 0xcc08f43ecbbe5442, 0xcba5dee3cb7fab62, 0xc98a1582c9647aa0, 0xc8c2bcedc8bae7c5, 0xc8487e1bc8420cf9, 0xc83833f0c72baf63, 0xc6e92701c6ca7cef, 0xc4ff5b4ac3289b09, 0xc2b742d0c1670f0c, 0xc155bd32c0a74f1d, 0xbf6f3df4bf3273c8, 0xbdd64e2cbdad51ea, 0xbca231ffbc59cee0, 0xbb3af836ba7dffb9, 0xb86b2391b83778af, 0xb81eb8aeb7688fae, 0xb6d29572b6beae94, 0xb69483a6b4c20a2b, 0xb4a5e8f3b3cc3172, 0xb239fe21b1cee05a, 0xb125edb8b028f6a2, 0xaeda57dfaecbfcdf, 0xada7fa89ad8bc67a, 0xad58f6f1ac3dcac1, 0xab160f7aaaf0c9dd, 0xa9e2fc02a99674a4, 0xa992006aa937224c], fw [0xff6ae5fafeed1a9d, 0xfedc32e5fd4366fe, 0xfcf96190fcda3e75, 0xfca69393fc942091, 0xfc82f631fc54ca96, 0xfa574e23fa4c6e1b, 0xf9e2c458f9bd7f65, 0xf90f1244f7a3b51d, 0xf74087bbf71b834b, 0xf6c721d2f576ece1, 0xf45e560bf2ce2478, 0xf1ee1f59f0cecb5f, 0xefb62554ef82d388, 0xef6c98e3ef4202b1, 0xee9ea19aee3b65af, 0xeda63d30ec9a2429, 0xeb3e46f2eaf83e21, 0xea1b4d94ea0ca7be, 0xe9d3df0de9c1858e, 0xe9bf2fe9e8adb5f9, 0xe87dd886e872a805, 0xe80045cae7b69b5e, 0xe4476c96e3b24417, 0xe377c416e2ba195d, 0xe1b199bae1149499, 0xe029768fdeb54d8e, 0xde71c6acdba138fb, 0xdb562658db2af2eb, 0xdb29236ada79fd27, 0xd873a39bd795e4f2, 0xd73a506fd7132b62, 0xd6adff3bd6088dd0]]
def HTl6 : List ℕ := [fw [0xa3d9c920a2f61c6, 0x9efb3d609b8bb95, 0x96fd0210963d30e, 0x930d28f092829a6, 0x913e6a40911f3a8, 0x8da5ac508cfb57f, 0x89c9a910891b3e2, 0x86294c408487a8e, 0x83cde21082880a5, 0x819737507c94a5b, 0x7bad68a07a5d9aa, 0x79db71a074c10ca, 0x74b48ee066303bc, 0x66158400603dfff, 0x5e0d75305824f56, 0x57e736b056e1750, 0x566aec0055f5933, 0x53be038052a1e01, 0x51f942304ee42cf, 0x4e6241604c0fecb, 0x4b57f8904af1b40, 0x48cc6200458a555, 0x417a71103bf561f, 0x3834cd90358b2bf, 0x334dda6029581bf, 0x235e6bb022c98f0, 0x1c6319e018d9d18, 0x1682bc8016820b8, 0x15175b90126215b, 0x10bc62a00bf6336, 0x8bfe08007d1a4a, 0x7400090052e01b], fw [0x1267e14b1203baf6, 0x11e5562c11c47280, 0x11c00bbc11b048a0, 0x11ac15b911a08f52, 0x118f4e57118c5e0b, 0x114b8c871107dee6, 0x10fc20f110af9852, 0x10ad42be10a8bcf0, 0x108d43ef1074d729, 0x10698f04104d1b62, 0x103c49d11021d546, 0x100ddbb60f9d2341, 0xf48ba670f380b7a, 0xf26e5810f0d2330, 0xf00f9aa0ee889af, 0xee75a370ed916a0, 0xe8908510e7c2606, 0xe741f870e6ce1bd, 0xe4199ca0e3f24bc, 0xdfb8aad0dd3d004, 0xda4248c0d7445ea, 0xd633fd80d477ed0, 0xd3c7f930d26caca, 0xd262a9a0d18516f, 0xd0c21d90cdf5d5d, 0xcd6c4820c76fd25, 0xc6e00870c6a8699, 0xbc028660bb913c9, 0xba4a3dc0ba3c4f1, 0xb7a93100b1e0286, 0xafdc1050ab1023c, 0xa9b02960a988f4b], fw [0x1ae3edf11abfe55d, 0x1ab74b951ab51e57, 0x1a798ef91a4bc3ac, 0x1a07d67419ac774f, 0x199dab0119957181, 0x19772753192af1e6, 0x192654eb1908a629, 0x18bc28ee187dcf6b, 0x187a6d161879fd09, 0x186a4c2a1866c26e, 0x183fe735183e45a0, 0x1831cafd18285dfb, 0x1813bc4217e43c18, 0x17e341b017dde74e, 0x17d3ede717ba6333, 0x17af0019178fcb67, 0x1740eda3172d0f00, 0x16f4b26616e378de, 0x16c453dc16c2f624, 0x16c170c216af2cd0, 0x1652745716386062, 0x16109dba160fe388, 0x15e363aa15b37e12, 0x159c44f8158ed304, 0x15886cc5157c0ffe, 0x152d4ab314e4bd30, 0x14e0981214c184d7, 0x147f5b3d1419c94e, 0x140fd3d213e3cd2d, 0x13bbf70a13ae8559, 0x136572eb12efdcf2, 0x12dcf76712731566], fw [0x2296a407228be99a, 0x2286f5cb22840323, 0x227f51f722621c1b, 0x22418062223f7249, 0x222c4f11222b7add, 0x222775a3221ddecd, 0x2217e4c021f92206, 0x21e521dd21cfe008, 0x21c3a31a21bcfd99, 0x219c3cc321531ff9, 0x214f16b5213a76f4, 0x2112352f20fb9748, 0x20e949f020cdad37, 0x20a62753205a3924, 0x204466de20138991, 0x200107dc1ff307c5, 0x1fee9fb11fdb8203, 0x1fa5a7291f62a9c5, 0x1f47358e1efec73a, 0x1eea13ca1e7cc0ca, 0x1e7422df1e571629, 0x1e26b9931df0d75d, 0x1dc5543b1da8fa5a, 0x1d50134c1d3c803a, 0x1d24f2391cfe51ca, 0x1cc8477c1cc7c53a, 0x1c79f6591c732425, 0x1c47a0641c37af92, 0x1c1da7651c0e30a5, 0x1c03eb721befd71a, 0x1be4a5fe1bc22f4b, 0x1ba78c831b330dfc], fw [0x2ca8234b2c99a92a, 0x2c5b6a8a2c289142, 0x2ba816912b99a7ad, 0x2b73419a2b2de6b0, 0x2ad5125c2aba2ac7, 0x2ab03b3c2aa63db5, 0x2aa176cb2a82d190, 0x2a7cb7d72a2ee8f6, 0x2a2c85e12a0aece3, 0x29d9238429ceeab8, 0x29a88d542986d5ec, 0x2967a40d29577c2b, 0x2934982d28b17a82, 0x287c6acd282d5577, 0x27dd34e927d2192c, 0x27d1aba127baef06, 0x27b38e1d279a5f6b, 0x275a2e6927314561, 0x26e6e76326d05b80, 0x26a979f826a70113, 0x26854e5d2658f4ff, 0x26323dbe2613655d, 0x2608278825ba8553, 0x25b5d82625a78a96, 0x25806369257b690c, 0x25644f142482a511, 0x246087bd243fbcc5, 0x23d817ac23c951a2, 0x23a2202f2384a2d9, 0x2362a35f2351721c, 0x232b1f7e22f82783, 0x22e17e192296c24d], fw [0x3653806435e47170, 0x35bd7a6135b88b06, 0x35869a32353e7f1d, 0x353dea3334ffbda9, 0x34fe4a0f34d850ae, 0x34c874eb34b4a813, 0x347204613466e0e9, 0x344edaa5343b74f7, 0x33f9d4b833d7ebb6, 0x33d38f3033b735b5, 0x33ae8e94339b44df, 0x3393c0433373be0a, 0x33401328331fb4cb, 0x331c6fa53231cc37, 0x322cf1d6320fb3f0, 0x31b705ac31b30e58, 0x3149c436310693f3, 0x30f60cfd30ea6b21, 0x30e5edb030d94720, 0x30d7472630c27be0, 0x3091c36b304f76e4, 0x3042f2fe3015414d, 0x3009e7432fcdda50, 0x2fbebe862f9c883f, 0x2f89d41a2f69b4f3, 0x2f62357f2f47bb00, 0x2f1876fb2f09e46e, 0x2e8901be2d810b22, 0x2d6342092d5d78e2, 0x2d49acba2d42c240, 0x2d42989a2d2e6e32, 0x2ceedca42ca896bb], fw [0x41e24b6041d31768, 0x41d01d0941c74749, 0x41bb0aae41aec755, 0x41906f984134d542, 0x40f60a4d409465ae, 0x404df514404a3cc6, 0x4047f91840209e71, 0x4013d0da3fcaafd6, 0x3fc042b23f77aa25, 0x3f6a7eb23f169290, 0x3ec2ddde3e68dcf2, 0x3e57dca73e1cc2aa, 0x3dbfdd493d9d7e85, 0x3d9afa603d9487a4, 0x3d93d9183d87b95c, 0x3d73b1233d692410, 0x3d0dc3773c7a5800, 0x3c3b8fce3be4d846, 0x3b9ccc0d3b865e61, 0x3b7d451d3b232a24, 0x3b15f01d3b0bf1c5, 0x3ae60ab13a5c5cc8, 0x3a5821d339a926c3, 0x397900653959c31e, 0x3915b7df38edf5b2, 0x38cadae4387bf8fa, 0x385b0075384639e1, 0x37fa01c837919c2f, 0x374f35e2374e97f3, 0x374a02873742f0f4, 0x373043763689916f, 0x367b9c25365d2576], fw [0x4b0b68c34afb5629, 0x4aec35504ad7db29, 0x4a8ed8064a777364, 0x4a6f292a4a5fb9fa, 0x4a5b9b2b4a49519b, 0x4a3f9e344a1b37b9, 0x49f37c1149d9c7a5, 0x49b1aa96499c4b88, 0x49712a8b492d37b7, 0x492cdbfa4926587b, 0x48fb731548da77ff, 0x48be77da487d937e, 0x487796624875f23d, 0x48416d284831e3b0, 0x482785204807619a, 0x47fab52f47fa4c51, 0x47d562f647cbcd67, 0x47aae9bb479f0e73, 0x4756a13747122b5a, 0x46a5a0e0468845db, 0x46671f01466442c4, 0x4630c43346241a84, 0x45e9655845cdb5e5, 0x45c9e24d44f39a6b, 0x44c75f9244a5cae3, 0x449b464f445d9d20, 0x43fd288d43ba473f, 0x4384a50a4340ce69, 0x43305bf0432df60b, 0x42fb190642f7ce04, 0x424ab9314247b582, 0x4246f31841efd113], fw [0x568c9e8e56782d96, 0x564c214e5612acf8, 0x55fb78ef55f8efea, 0x55d516ec55c76c9c, 0x55b402e355863553, 0x5571cc60552dacc9, 0x5520049554cbd442, 0x545a469d545397fb, 0x544741e5543fb178, 0x53dd77df5370148e, 0x536adaa152c944a5, 0x529acc38524d3132, 0x52128a7d51fc3a6b, 0x5143292f51134cb7, 0x50ee686350d9a17d, 0x50d2ce9850c446a8, 0x50bf395d50a1f6e7, 0x50323ae7500de8df, 0x4f9a63664f4c1826, 0x4f393e184f322e1d, 0x4eeb4d6f4eb7ade4, 0x4e8e4c854e5cae3a, 0x4e37e7a94e0e49cb, 0x4dfa05934d9b3307, 0x4d45e02b4d1d028b, 0x4d1b18c04ca96d5f, 0x4c9353ad4c4ce95f, 0x4c29f16e4c0382d2, 0x4bfa7f984bf2c810, 0x4bc81a344bb2ef01, 0x4ba6ba644b9bafb8, 0x4b33681e4b1437f3], fw [0x62301c6c62012e99, 0x61e6a0c461dc6524, 0x61c63ac761a3cb38, 0x61651ec361248559, 0x60f4cdca60df43cd, 0x60a5bc7b5fd30d97, 0x5f976ead5f4e1b48, 0x5f145ab25eedc482, 0x5e6efde45e55bfa5, 0x5e457bc75e12daa6, 0x5df487235dee9a38, 0x5de32e9c5d83c33a, 0x5d34ffb35cf3d780, 0x5ce481b85cd4ff94, 0x5cc702a45cb79ebe, 0x5c9305815c4308cb, 0x5c1d2f125bfe4d2d, 0x5b8623f15b3d0776, 0x5b308ba65ae6ff30, 0x5a8747425a793b39, 0x5a76eb275a4bfde3, 0x5a2634005a13fc30, 0x59fe40df59f787a9, 0x59eb2ae259bb57f5, 0x597a8a615863088f, 0x5836b4dd58162d43, 0x57e19bb957d02a56, 0x57cc9d6957a2e58c, 0x57934b81578f5ff9, 0x577411925739adf3, 0x57356cc756f1ce27, 0x56eebc6c5690a16e], fw [0x6aec37816ae09617, 0x6a74582e6a5d1fe2, 0x6a3ccd5c6a284a7c, 0x69de0fff69a4ce17, 0x697ea199695a3545, 0x69514d1d69268a63, 0x69229d2568d784e6, 0x68949b70688d34df, 0x6846f57568407552, 0x681c44e068192768, 0x68113b1367f989b7, 0x67f780a867f0dbc5, 0x67a2bea2679a3a62, 0x67914cd3673dbd64, 0x6724352e67046ec0, 0x66fb047e66cc64eb, 0x665f332f6641a294, 0x662f6a8a6620bee8, 0x661893dc661100ca, 0x6606a7cc65a5b392, 0x659401bf6569e7b4, 0x6523e80d65194f42, 0x651911d464c6c6f4, 0x64a40d0c6493235d, 0x646fec6e646a2f8f, 0x640f6aef63e1ea77, 0x63df64fe63851611, 0x63696f98635d2144, 0x6342e10563290fd5, 0x6308e04363045e84, 0x62b91656629e4a47, 0x627a5c9962346f1f], fw [0x76127de3760715ac, 0x7602fa0175ff9657, 0x75fd4e8075e5f05b, 0x75cc7d19758d4f27, 0x7567ca177514617e, 0x750273bb74ac573d, 0x7485a49e74697db6, 0x74612701744aec19, 0x73b99af373b6d5e4, 0x73a6548473a381f6, 0x7387ac3d73307274, 0x732ac97a73232a4a, 0x7313cba27221ea2c, 0x72122d6e71f67b5f, 0x71e4655f719c3856, 0x7182ca3071200efd, 0x7103023270f12e61, 0x70eebda9709822e9, 0x7081b860706a8155, 0x700a42676fe1d8ce, 0x6fba1a356f84c67d, 0x6f212ae66ed41cac, 0x6ea810146e9c639e, 0x6e7974116e71ac86, 0x6e4fc6f86e0946d2, 0x6db7b8686db6f96a, 0x6d9f84dc6d51f093, 0x6cbfde106c747ae3, 0x6c48f6516c413410, 0x6bda24fc6b6f64cd, 0x6b6d116d6b542b43, 0x6b2d8d666b1f428c], fw [0x80368d377fe84c1b, 0x7fbe831b7f587895, 0x7f37bccd7f32ceb5, 0x7f0b5fd77edd7241, 0x7ecf363b7ecada41, 0x7e640ab97e05dcda, 0x7dff01147dd18747, 0x7dc3f0757dc180f3, 0x7da09d477d7763ad, 0x7ca937ca7c936072, 0x7c8dbec97c6ebd16, 0x7c4d963c7c483693, 0x7c3cc4ab7c258a22, 0x7c1c1a477bd3e2a2, 0x7b4ea3a77b15b2ae, 0x7b08235f7ae94df7, 0x7ae7d5117ad736c8, 0x7ac0f2837a961481, 0x7a208a9479f383ea, 0x79b34e8079affacb, 0x792745a47923a997, 0x790942a078d5fbcd, 0x78c56e0278aa8fdb, 0x789c092d789af5c6, 0x783e599f7830c709, 0x7823546577ddb563, 0x77d95e1e77b98ea3, 0x77b53757774db8fd, 0x7701f5dd76ae694d, 0x76a6b324767eced4, 0x763e176c763895b1, 0x762cd3bc76262090], fw [0x8a3afc248a237432, 0x89f1523789e2e69a, 0x89aeed5589361d8e, 0x8933cef688f9be37, 0x88ed41ff88ea2d5b, 0x88a6be2a88481b3e, 0x88451a6a87d00a72, 0x879c5f90879bfdb9, 0x879224cb873aa00e, 0x873a40b1872abff4, 0x86f9b4ed86f17532, 0x86b945d386803e02, 0x866db64586641b54, 0x865eebf7863f37ed, 0x8627ee738627e568, 0x8601ccf085acddf7, 0x85423a188522abde, 0x84c57fe2849fa51e, 0x84930f878404e464, 0x83ef1c7a83e904bd, 0x83e5659583853aa1, 0x837070f28364d4bc, 0x8341687d83356e7c, 0x8331f8c283249332, 0x82f6553782c370fe, 0x829f20eb826f7dd7, 0x8227d6188203a288, 0x81ff4fc381fb87fd, 0x819ee502819a43eb, 0x81975d298167139e, 0x80ea003980e690ec, 0x80d7dd3180b7f292], fw [0x9316a33992cbe001, 0x92b0f0a2929249b6, 0x926054f992263339, 0x921c29b19203a64d, 0x91fb69ce91a80570, 0x91512cc291173a3e, 0x910fdfcb910ab0f8, 0x90bc0443904a58d1, 0x9038a0e8901be78c, 0x90116a6b8fd15dcc, 0x8fc291ab8f450c98, 0x8f0241a38e95743f, 0x8e8770a58e847dfd, 0x8e8218718e809169, 0x8e6479938e6296f5, 0x8e48e2898e34d9cd, 0x8e190ad58deace0a, 0x8de59cb78d6f38c9, 0x8d686bd08d2fa70d, 0x8d1238cb8cfa461d, 0x8ce50d218ce3535a, 0x8cdefe898cad7942, 0x8c91eb7b8c82521a, 0x8c55dacb8c41d4da, 0x8bcaca788babcbd0, 0x8b94a84c8b6d139e, 0x8b5c2e828b3ed1d1, 0x8b358c2f8b236055, 0x8b02fa568aef69b1, 0x8ae06c4f8ac77c85, 0x8a8ac8df8a898d70, 0x8a749db98a58803c], fw [0x9de845d79da8322d, 0x9d9314279d8935dd, 0x9d8135049d804af4, 0x9d4ea2fc9d4ae353, 0x9d4a3f109d27aec7, 0x9ceae5fb9cd9dfe6, 0x9cca31299cc21877, 0x9c8a0d3e9c6c2e13, 0x9c4951749c47ffaf, 0x9c3c63429be32c76, 0x9bd6b92f9bba5bab, 0x9b4ace0f9b39980a, 0x9b0a5f489ac36b69, 0x9ac2f0c19a968acd, 0x9a84bef49a06497c, 0x9a04dd1799634e1e, 0x991ec36198f69d31, 0x98ef577e98c083ec, 0x9826052497cc1ef0, 0x979d1ad19756c0b0, 0x96d58d3696ccf5c4, 0x96ba627d967d32b1, 0x965b218996356bdc, 0x962f63d095d99e5e, 0x95b1724c959ecf68, 0x958f9eb09558ec21, 0x9543ced494eb7085, 0x946b0dcb945ef4be, 0x93eb293a93e2e3f4, 0x93c2004893b63c9b, 0x939f316c938ec8f5, 0x938a82ca93452dc8], fw [0xa7e63106a7ae0a7a, 0xa7a0e698a7944d1b, 0xa789481fa779fda5, 0xa75a71c1a6f94b9b, 0xa6ea9214a67b5df6, 0xa66a18dca64b8008, 0xa63d4a8da634cfa8, 0xa5f87e4aa5ef1481, 0xa5d41dd4a5d111f9, 0xa5674a5fa52f1b00, 0xa528be07a4f4374c, 0xa4e38b72a43397cf, 0xa422b324a40d4c5f, 0xa3fd5671a3f3f726, 0xa3a2cfd5a3026dbf, 0xa2a3b51ba298b10f, 0xa294147da288271c, 0xa273a4a8a262f9f0, 0xa260e762a25da050, 0xa2525279a21bbf8c, 0xa2050a84a1ee25f1, 0xa1ec2d79a1a41a97, 0xa187150ca162c4f9, 0xa1531010a144c356, 0xa1003883a0fa99b6, 0xa0eeb4d5a08e5bcd, 0xa0727f3b9ff83786, 0x9fabe7389f4fe8d1, 0x9f43ed229f3cf5d7, 0x9f1c3def9e9a87b7, 0x9e9970f89e8a8180, 0x9e2d6cb09de89b33], fw [0xb12226feb1205b57, 0xb1103b5cb0e9f72b, 0xb0dddd81b0c74a5b, 0xb096cad0b07c56e6, 0xb0797b7ab0163e20, 0xaff74bcfafe42b1f, 0xafd8e749afba1da6, 0xaf7f65baaf72e7d8, 0xaf5aa769af47c2cd, 0xaf402662af1cf930, 0xaee37312aeb46e33, 0xaea871b6ae82354e, 0xadd04c83adaf422f, 0xad2bc32facfc4fc3, 0xacecd8cdacba0ccf, 0xac94e088ac63242c, 0xac4873f2ac31501e, 0xabfcc938abfaa1fe, 0xabd37308ab6531d5, 0xab2ffe67aaf8734a, 0xaaaeb1f1aa96e3e7, 0xaa767c49aa514de8, 0xaa0f13baaa0b2fb2, 0xa9cba9dfa99c0810, 0xa99600a0a9765bd5, 0xa9742bfda9631a74, 0xa9577d1ca94fab79, 0xa93c90cda90afe2c, 0xa8fa1bf8a8e44251, 0xa8ba2d8ba893fb0d, 0xa87e85d3a8623c71, 0xa8471defa8191ad0], fw [0xbb2992bfbb15ce08, 0xbb0a5adcbaee2bed, 0xbacfe0a1ba84d37e, 0xba7cca33ba787cae, 0xba7214e5b9fa3c16, 0xb99f3e40b98c1412, 0xb9803475b938c5ee, 0xb8a9e839b881b0c3, 0xb872436fb85bfed8, 0xb83778afb819572e, 0xb80b2469b801ac2b, 0xb7f6c721b7ec90e2, 0xb7e4aeb6b7d47e17, 0xb78427fab783ded5, 0xb7652cabb738f043, 0xb72aa49fb7240cc9, 0xb6f3eb1fb6ac9f0f, 0xb6ac1af9b67ed718, 0xb61769e1b59310f0, 0xb573c76eb571a565, 0xb5714bd2b55cf9ab, 0xb552a51ab53da0f0, 0xb526d355b4f920de, 0xb4d99c39b4cd3258, 0xb48be2a1b47e0e58, 0xb459be45b441e802, 0xb3f3e161b3d5ddd0, 0xb3af68ceb39b3c38, 0xb301e2aeb2e37b78, 0xb24349c8b21626aa, 0xb20ddc91b1da043d, 0xb1553546b14234c2], fw [0xc40b6e40c3fc3303, 0xc3f89d26c3e5ec6e, 0xc3d0a530c3be43a7, 0xc3b0e3ebc3952f6f, 0xc38ab473c34bd9c0, 0xc3223522c2cd3a2b, 0xc2a651d6c278a870, 0xc276c05ec218a502, 0xc1f96ac4c1e268bb, 0xc1c0bc83c1c00997, 0xc1b45c1cc187173d, 0xc151e20ec0a52a37, 0xc042fd86c0281663, 0xbfbd7ce1bfbd6b11, 0xbf8f0c6dbf8a9e54, 0xbf50ac49bf42d753, 0xbf2fb743be8b9ba5, 0xbe81df2abe723d57, 0xbe6d1a46be643596, 0xbe30eb53be0cedb5, 0xbe09308fbdc029a4, 0xbd589e1dbd4fe69b, 0xbd13c791bcf910df, 0xbcd1e452bcc4c182, 0xbcc0af7bbcb8297f, 0xbcaef95fbca341dd, 0xbca231ffbc8a6eed, 0xbc649568bc328188, 0xbc0dff61bbff0b0a, 0xbbc066f2bba93b5b, 0xbb911487bb60bb28, 0xbb505d69bb4a766b], fw [0xcffc7d6dcfce8c8a, 0xcf612713cee50b0a, 0xceae8096ce8cda93, 0xce82726dce5be1e9, 0xcda8abe4cda4dd04, 0xcda2e9dacd9cd599, 0xcd153d00cced7ad3, 0xcce93780ccd02f35, 0xcca0d9b8cc9297ec, 0xcc7b7e1bcc75a46b, 0xcc60574dcc492295, 0xcc34baf7cc0d4f66, 0xcc08f43ecc006eb3, 0xcc006cdacbefd49d, 0xcb9b5346cb97e987, 0xcb8dc9f2cb5b7f69, 0xcb14d58ccb0ab5b5, 0xcaa64d57ca7b2146, 0xca135580ca0b4792, 0xc9e3f691c9994f0d, 0xc97d7554c953bff0, 0xc90745a4c8fdcf30, 0xc8ac55cdc864acc9, 0xc850900cc81da9ec, 0xc803294dc7f959d9, 0xc7a615ccc73a172a, 0xc71bf4c6c6d87083, 0xc6d4d430c5d994b9, 0xc594fb91c53e5c31, 0xc4c9cf59c49156d0, 0xc491488cc45766ff, 0xc43a6af2c414945e], fw [0xda06e9b4d9f835f5, 0xd9f77c5ed9ce0587, 0xd9c06f70d96dfaa9, 0xd957811cd91b599d, 0xd8f965b2d8f31f8c, 0xd8ee0d59d8af2863, 0xd88d330ad86d866a, 0xd849712bd8193892, 0xd7fe95d8d7b9cc60, 0xd7b448acd76d8c47, 0xd760bd32d7404a55, 0xd72d7b2cd71fbd66, 0xd6fa1ab4d6ee3040, 0xd6e110f1d6a7b8d9, 0xd674d308d62ceb4e, 0xd5e1d081d5d29c89, 0xd4e849acd4bccef3, 0xd4825616d4823a0a, 0xd43ffe1ed423203c, 0xd3f6d9cbd3a7c1a3, 0xd3865bd4d37ee969, 0xd366c22fd352a339, 0xd2fbf41cd2f13355, 0xd2e09987d2d05c60, 0xd2ccc44cd259e8ee, 0xd1df49c6d1d735d1, 0xd1be01f9d19abcd4, 0xd14e3788d13e9bea, 0xd13217e0d129f53d, 0xd10b687bd10012d4, 0xd0e216bed0b3f822, 0xd0a487e6d0502211], fw [0xe2a020b7e28dd1a6, 0xe28b2047e28a9414, 0xe27b55fbe22c6b07, 0xe20dceece1ee1d26, 0xe1eb13ace1d9c4b4, 0xe1c43334e1b9fe37, 0xe19cfd8fe178db1c, 0xe1740c7ee160a691, 0xe1521eaae10e6590, 0xe0e3f6b1e0c21101, 0xe02a267ae029768f, 0xdff58af5df6df55f, 0xdf5a1d9fdf05a5b1, 0xdefd4d77deebba71, 0xdeb441bade8e5d27, 0xde77db49de71c6ac, 0xde6eae4bde235b92, 0xde1abcdaddd57fca, 0xdda7e398dd6fbf5a, 0xdd5cd275dd2cbcd8, 0xdd0d5595dcd8de49, 0xdca53367dc2b2496, 0xdc297e26dc074a60, 0xdbfcfdd7dbe27abe, 0xdbd477d6dbce734a, 0xdbc61e57dbba950f, 0xdb6127a8db21a5c0, 0xdb1d3759daf39688, 0xdabfff57da7b5c8a, 0xda6e42e2da683641, 0xda5c7727da5041d2, 0xda4b0defda1484da], fw [0xea3e98deea3cc5e9, 0xea25c8e8ea0ee75b, 0xea0dbeb4ea063a32, 0xe9df971ee9d49c0d, 0xe9a33a8ce9a04c6a, 0xe997d8ebe985ba74, 0xe93d89ade92d31ea, 0xe906aaebe901fc88, 0xe84f5ccce81c9521, 0xe7da4e8de7d30809, 0xe76df761e744a81b, 0xe724fd88e72175d5, 0xe72002efe7129c91, 0xe7089e39e6f8421e, 0xe6f6ba07e6c16d5d, 0xe6b448cfe6aa09e3, 0xe6a07247e68ada70, 0xe6325be2e613b6a7, 0xe6137fd8e5f89b63, 0xe5c5a563e5b3c95a, 0xe5682100e5066e0b, 0xe4fd76b1e4f71a0c, 0xe4e2dd8de4b8eacb, 0xe4b5dc1fe43f65c2, 0xe431c008e3ea1751, 0xe3c4a4cce3b6c3be, 0xe3b5b231e3ac10bb, 0xe397ad6de3677a43, 0xe356fb08e354d153, 0xe34b9d47e338a081, 0xe3340ef7e33036e3, 0xe3160bede2f10042], fw [0xf421c771f4031eea, 0xf3ee809ef3e21d64, 0xf3847d74f378a09e, 0xf34da069f1e2df7c, 0xf1e2b3bdf1dcc3ec, 0xf1a95250f14339ca, 0xf12af49bf126cd0e, 0xf0f35ca1f0d484b5, 0xf091ecd0f063416e, 0xf0428decf023132f, 0xf01fa26aefe0dc0b, 0xefcc3f40efc863c1, 0xefb7735bef85b57b, 0xef70ebccef3c8c97, 0xef2aac18eeb6373b, 0xeea8965deea497ea, 0xee9f9bc5ee9ea19a, 0xee87f2deee7a4a96, 0xee4c01c7ee396ed6, 0xee2946dbee133361, 0xedbec65dedb09867, 0xed840cf5ed678e78, 0xed5e53a3ed5d6995, 0xed2ece76ecd8580b, 0xeccb3d70eca5eea8, 0xec3639feec34c81a, 0xec2a968dec278e3b, 0xebcc228aebb03b15, 0xeb7470a0eb3837a7, 0xeb377279eb33498f, 0xeaf60879eaeb7998, 0xea648593ea44833d], fw [0xfe1d8f4dfe117dfa, 0xfe042127fde4dce6, 0xfddd9520fd6e94d3, 0xfd36a11ffc4e78c1, 0xfc336368fc2aaa76, 0xfbfee43cfbf72e57, 0xfbf29e6afbf060e6, 0xfbe59487fbd2ff1e, 0xfba4b5f1fb600712, 0xfb1128e7facbea0c, 0xfa8e41ddfa810c43, 0xfa6435e3fa37eed7, 0xfa306a3cfa2eefab, 0xfa09c15bf9cb3fbd, 0xf9c44775f9a9d9dc, 0xf99c9412f98ae7f7, 0xf96d1fc8f958ce78, 0xf942d9bcf93c95aa, 0xf90f1244f8eae5e0, 0xf8e0f356f8abf715, 0xf89a082cf87f79bd, 0xf8374300f832a808, 0xf76d8e78f73e92b4, 0xf72894f6f71643d2, 0xf6ec8501f6dfb1e5, 0xf6c21f7bf6bf4658, 0xf623ef0cf5e36174, 0xf5b6f10af5a3f41c, 0xf5a3e772f556e61e, 0xf5306c07f4eaa835, 0xf4b27cd5f4ad0f97, 0xf4762109f44df9df], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffdfa30, 0xffc455ccffb8747f, 0xff7e30a4ff7975c0, 0xff437935ff229693, 0xfeefba76feb16b7c, 0xfea68349fe92c490, 0xfe89094efe3c527d]]
def HTl7 : List ℕ := [fw [0xf18a7df0f119cb4, 0xeb6de6c0e92864c, 0xe5ca52b0e4dc841, 0xe27c4bf0e241167, 0xd8941bc0d81e051, 0xd6eaba50cf96e85, 0xc8f934c0c0721eb, 0xbb913c90aa0169f, 0xa86e56f0a817164, 0xa293f950a144f8c, 0xa0fe4be09ff3b3d, 0x9d0c2d0098ab2ea, 0x970aeda0916594b, 0x8f3688308632346, 0x8487a8e080dacdd, 0x7f64abe07d4f8c7, 0x7cfb46207bad68a, 0x7b7c68f074b48ee, 0x6c5098606866b42, 0x5d4ce8c05bd0b7e, 0x5acdf08057a1668, 0x4c0fecb04b19ce7, 0x4aa197b043c696f, 0x3d9ba0b03cbc7ca, 0x3b4492803a05bd8, 0x3834cd902f5a803, 0x2cff0b902b3d5bf, 0x235e6bb01e7a7b9, 0x1a76ace01749ad1, 0x11bec8d01175501, 0xfc963b007c58d0, 0x2a3c20001cde5e], fw [0x1b4ba6291b245f73, 0x1b203a371afb9a17, 0x1af60c8d1ae3edf1, 0x1acb7c7c1aba3aec, 0x1a45905019c56546, 0x19975c831996f56f, 0x197c4693195862f2, 0x1948d489193eae86, 0x18f7d5f918f47930, 0x18eee0ae18c9ad33, 0x189bcaec1872675b, 0x18537dcc1831cafd, 0x1824baaf17eac09d, 0x17e7343a17dad91e, 0x178d3d3c16f5b980, 0x16c2f62416af2cd0, 0x16706c281651eeb5, 0x162c804015dceea0, 0x159f2546158826fa, 0x1565384c154e4c39, 0x14fe7ca314e4bd30, 0x14da162813fad323, 0x13cef0d613c79903, 0x13bbf70a13ae8559, 0x139c643612ddd771, 0x12cb76d8128e9506, 0x1282383f12510a97, 0x1154b7f4113503ea, 0x11143d15109c47e3, 0x1062ce22105af12e, 0xfe97d780faf23a7, 0xf6f81a20f676004], fw [0x28a6000f27fdb9b5, 0x2795c4d826f20bb5, 0x26edebd126dc0d81, 0x26d8f87326d05b80, 0x2691e08a2685f0c9, 0x26854e5d25a7a31e, 0x25a029ff25588f6a, 0x2513ca2b24d8416d, 0x248aa7fb24810df3, 0x24794ce42476bdf1, 0x245845f224538059, 0x23d50e6723613313, 0x2344a307233d345a, 0x232b1f7e231add80, 0x22d2af8122c45ed2, 0x22955c1e227f51f7, 0x223e7a5d21599309, 0x21555c9421524dd2, 0x20cdad3720a84870, 0x2073d83120315880, 0x203147bf201270ae, 0x1fbee2861f9211db, 0x1f2df2c41ea1dd35, 0x1e141ea21e0614a9, 0x1dc1951b1da4a97a, 0x1d8dfd901d800cda, 0x1d5aecf21d245a05, 0x1d0c634b1cdd2350, 0x1cc8464e1c8c522f, 0x1c0d0b421bd22b26, 0x1bb1d0401ba08801, 0x1b96f6461b6369e2], fw [0x3801ab5837f21bc0, 0x37a7cb993788034f, 0x37712619371699da, 0x36d82ae836c1fcb1, 0x366c569c364ef068, 0x362a2adb3612f555, 0x35fa18c335e47170, 0x35a1db3c356b8ead, 0x35076e3534e9670d, 0x33cbe75b3386d372, 0x337451d0336eb462, 0x335dbcaa33464ee7, 0x3331ae9f31b0eaf2, 0x316d092a3157c6e6, 0x31419d3831414c05, 0x310b85ae30d84151, 0x30d75dcf30be8ce5, 0x3091c36b302c0784, 0x2fb5d0402f958a4b, 0x2f5ab77d2f4ea211, 0x2f15dc312ee1f11a, 0x2ebd2ded2e75248e, 0x2dee5ac62dd50970, 0x2cfeab482cce2a98, 0x2cc2f4562c99e694, 0x2c4de3412c289142, 0x2badd4032b20f2bc, 0x2b024d812aed2542, 0x2a8800332a87afc7, 0x2a1d62ae29f703f9, 0x28fa12e928d49653, 0x28cf34dd28b4e249], fw [0x4464b88e44343f7c, 0x4419c4f344117a55, 0x43fe429e43ce6497, 0x43ce5e0143ba473f, 0x432df60b42ef8d99, 0x42ec931e42838451, 0x42330ef341e24b60, 0x4198827e40b1a35f, 0x40a1c1d840934ccb, 0x403fbea33fcf6836, 0x3fa8ba2c3f89ae7a, 0x3f712a253f0c0cd7, 0x3ef5f9543eecab62, 0x3ee9ad5e3ed9dfbe, 0x3ed6454a3e3eb064, 0x3dad7a1b3d0bcbb3, 0x3d06fb493c8fb875, 0x3c7ed3de3c41a89f, 0x3c3ead9a3c3c761d, 0x3bc9061f3b955912, 0x3b8859bc3b79da93, 0x3b630d1b3b312598, 0x3b2f2b7a3b2e7766, 0x3b2a0dd83aeaa9e0, 0x3a9aafe53a5c5cc8, 0x3a22e0aa3a16ca67, 0x39f6277d39e9cab6, 0x39d93f0f39a926c3, 0x3915b7df3914f780, 0x38f73aa438f6c9df, 0x38eb5b8f38980c82, 0x387bf8fa385bbc46], fw [0x530ad140528205bb, 0x51dc5eb951c7e10c, 0x517d6d8151591d6e, 0x5154ba64513d4fc9, 0x50e3076350434a26, 0x50323ae7502c078b, 0x4fe591b34fb89751, 0x4f71fa1f4f54be8c, 0x4f4d32fc4f4c1826, 0x4e9c5b0a4e55be97, 0x4e39f5074e0e49cb, 0x4dd255ac4db07182, 0x4ca96d5f4c3fd3e4, 0x4c29f16e4c05e834, 0x4b859c814b7fa229, 0x4b38c9834b0b68c3, 0x4af4302f4abe6e4a, 0x4a8ed8064a55cc60, 0x496ba092495311a0, 0x492d37b748c12a64, 0x48bf8da9480fdae7, 0x4809912b47cbcd67, 0x47aae9bb4798da36, 0x475d1b12472c5c7c, 0x46f9a45246dfefe6, 0x46c176f846b7a867, 0x4691fb6f4661b90b, 0x460b9a05457c1a7e, 0x4567e0e2452ca9d0, 0x450af69c44ffdea9, 0x44f813ef44f39a6b, 0x4491e2c1448b5a02], fw [0x6093625960893b64, 0x606e776e606201f3, 0x5f4e1b485f27788c, 0x5ee28d655e7968b0, 0x5de6ff525de67555, 0x5d8b78645d4fb4eb, 0x5d338d805d1c9378, 0x5cfb640b5cf3d780, 0x5ce7bf415ce39f5d, 0x5cc3ddd25cc284bc, 0x5cb35e705c9f993a, 0x5bb007975b86a13a, 0x5b4e42f65b3d0776, 0x5b2480205b21aa56, 0x5afa41665ac6cd35, 0x5a862b455a77039a, 0x5a6c717d5a6aa6d3, 0x5a3ebd2d5a3b27f4, 0x5a2634005a1bf806, 0x5a16a477599fe305, 0x597f40d458d49ba1, 0x58a92faf5898b5d7, 0x57e4e4c457cbf446, 0x57c40118577ecf91, 0x574f4695568c9e8e, 0x567d6ea8567af4e0, 0x56698bbd56565c13, 0x5624c0645617cfbb, 0x55d516ec552dacc9, 0x54a99a9f53ef907f, 0x53c003d653b575b8, 0x53467f405341642d], fw [0x6cbfde106cafca34, 0x6c8aeebe6c747ae3, 0x6c539d966c043b93, 0x6bf96c906ba283db, 0x6b6d116d6b5e96a3, 0x6b1f428c6af46b30, 0x6ab0f9b86a572010, 0x6a5670e36a3f4b5d, 0x6a3cfb296a3ccd5c, 0x69fb71ae69de0fff, 0x6970c277695a3545, 0x69268a636925f688, 0x68b608546890b704, 0x6819b6536808faf2, 0x6807b91867fc74cd, 0x677a806f6744ec52, 0x6718316867100585, 0x66cd115b66cc64eb, 0x66a5b5eb665d8bcb, 0x6655c688663dd7c1, 0x662f6a8a6613ab1d, 0x65935d20658f89b9, 0x657c01866544b93e, 0x6534e71564dff778, 0x63d189e1636c7bd1, 0x6330989663290fd5, 0x631aab7f62b8a7e2, 0x62b3eb1062aa14a9, 0x6202425c61d113d9, 0x61ccda7f619be9fa, 0x6175408f613af65b, 0x611c512061159330], fw [0x79734ca279701693, 0x796e09a1795577be, 0x793fa1c0792e3b3d, 0x792a0bcc792745a4, 0x78da0ae378b4925a, 0x7898fe3b77b98ea3, 0x7731d16b76fe4ac5, 0x76da406b76ad506a, 0x765ba0b57659c242, 0x763e176c76074f11, 0x757025b57566ddb1, 0x7544ef6b7514617e, 0x74ee1dde74cf934a, 0x748da4e8743651d5, 0x73acdb6573a65484, 0x7309224272e0ed1f, 0x72c1af9d729d0756, 0x7292f57c71f7a6dc, 0x71b7395a7180a66d, 0x71788ce5716fa5f7, 0x71179cd370eebda9, 0x70c1e5c470baa417, 0x70a30206708dd47e, 0x701894366ff342ae, 0x6f9b040e6eb9d56d, 0x6ea9be026ea1dcb8, 0x6e6136c96e47825d, 0x6e0da9776de82293, 0x6d84b1176d7e4b92, 0x6d7a56156d70a996, 0x6d4697496cfd1115, 0x6ce3acf56cc0b001], fw [0x8839053c880c7592, 0x87e697a4879c5f90, 0x8773210d8769dd7b, 0x8763e4bc87458df3, 0x870121fc86de67e8, 0x86d488bf86beb3de, 0x86b945d3866dead2, 0x864a1fdc8639f737, 0x8621bb1784f27cfe, 0x84cc960884af230f, 0x84912ff98463387b, 0x845dde19842fa893, 0x83f66fd183e0b43c, 0x83c4543883b174b3, 0x83078ec682f42a50, 0x82c370fe829f20eb, 0x829750e3828fda53, 0x82831e79823caddf, 0x8209921081c10497, 0x81a2ba6b8199b32d, 0x817b500d80ed54a9, 0x809827c37ee44c9b, 0x7e816b007e640ab9, 0x7e25c7667cee745c, 0x7cccb7057c4d963c, 0x7c3e1daa7c0146db, 0x7be1cc4a7b8628ca, 0x7b3859e97b100cbe, 0x7b0270757aedc77b, 0x7abe643c7abda5a1, 0x7a29f3087a2411ce, 0x797ecd10797931f4], fw [0x93f2813593bd9726, 0x92dc885b92b83848, 0x92b57d6392199977, 0x9203a64d91ca0b36, 0x91c9b1d291a80570, 0x913b80349132a4f3, 0x912f49e490f66608, 0x90eff4f290e7fd3f, 0x90bf43b190910739, 0x9084aa72905fe01a, 0x904b56099036c48e, 0x903470b98fcdb6e4, 0x8f22d16d8ef43eb4, 0x8ee212e68ec85e7a, 0x8ebfe43f8e7d2216, 0x8e6296f58e317496, 0x8de59cb78db4c1ad, 0x8d85f6c78d839c0e, 0x8d6489128d280c68, 0x8cfaef978ccca4b7, 0x8c94f87f8c662c2f, 0x8c5df7c08c1f4b4b, 0x8c0d83478b8840b2, 0x8b84540f8b7ebe05, 0x8b72e6428b6686db, 0x8b0341c18af0f64b, 0x8ad7fc2d8abbf530, 0x8a9011da8a6f41bd, 0x8a09941e898e786a, 0x893717b98922e240, 0x891e11d6890084cc, 0x887d25a78858bae8], fw [0xa308dd5ca2f2c4a1, 0xa2dab3a0a25da050, 0xa22ee648a2239688, 0xa21cbdaaa1f1fb5b, 0xa1ef201ca11bffd1, 0xa0ea1ebca0419d5a, 0xa0389fd29fec0dbd, 0x9f5e84699f587aba, 0x9f464e489f21e7cd, 0x9eaabaa39e33b9f2, 0x9e2d6cb09d94840e, 0x9d8935dd9d4a3f10, 0x9ceae5fb9c431e18, 0x9be991119bcab170, 0x9b146ddc9b0a5f48, 0x9a753cb99a70b4b9, 0x9a6729c19a510b94, 0x99d453ad993e8846, 0x993470689905d56e, 0x98ef577e98d7386e, 0x98cdeeaf98cd5203, 0x98c083ec987000f9, 0x9819ed4997f566f5, 0x97bddf3097b576ed, 0x979cb30e97216d96, 0x9702c85b96f94037, 0x96eda01c96d58d36, 0x96d25d3096642afa, 0x96009b2095b47caf, 0x959af602957dcccb, 0x94e6aa6c94d83c0d, 0x94c44dbc94aa4756], fw [0xb0c02181b08bd4dc, 0xb038f403b00bc27c, 0xafb12b0daf70f95d, 0xaf6f7b5daf5fa92f, 0xaf5480dcaf440f6b, 0xaf2ce76caeaf3833, 0xae9e34d5ae4b0f88, 0xae0ed738adbe0824, 0xadb84273adb82cc8, 0xada24d3aada189ae, 0xad7bcbb4ad562293, 0xad303ffcad184e64, 0xacda09b3acbfa020, 0xac94e088ac93c7a5, 0xac858dfbac7dcd8e, 0xac4873f2ac42826a, 0xac40397dac06c7b7, 0xabe6b95bab9b431a, 0xaaa19a50aa8a2ade, 0xaa505574aa45f060, 0xa9dba243a9d4f00e, 0xa9cf3abda98dba42, 0xa8fe01c4a8f9a09b, 0xa8d99b49a8995d0c, 0xa71157f3a6d08875, 0xa6cafbf9a6a4b0ce, 0xa655d3baa6508fb8, 0xa6060208a5dcf516, 0xa5d9b9e9a534380e, 0xa4c6414fa469db58, 0xa4671d7ba45606d3, 0xa3ddd61fa329b382], fw [0xc0c27977c0a86d6b, 0xc0281663c005e7bc, 0xbff00b59bfd03440, 0xbfc8a12ebf044585, 0xbe44af52be2ae84f, 0xbd599848bd210ffc, 0xbd0458cabcf86b87, 0xbcd8b77dbcc4c182, 0xbc468e14bc218afb, 0xbb9e71c5bb9549f9, 0xbb92548ebaf190d6, 0xbab97d15baadf2f4, 0xba8ff9dfba68fd70, 0xba05b57ab9ff3920, 0xb9ed4612b9cb7852, 0xb9aa5343b99db5a4, 0xb98bac40b9743413, 0xb958148bb949bf24, 0xb91427a2b9069a20, 0xb8ff85f8b8a9e839, 0xb89d2218b8932d85, 0xb8764312b85b2eef, 0xb810831db7b2e880, 0xb5d09761b59742c3, 0xb57b69e0b5789d88, 0xb559182ab491d4b9, 0xb4735d52b461e3f4, 0xb3d5ddd0b390d4d4, 0xb377bf6eb2efd329, 0xb26faeb4b26ef69d, 0xb25888c2b217a2fc, 0xb15d814ab0ce27fa], fw [0xd07df1a9d0412dc0, 0xd01e423ecf9848ae, 0xcf26cfa4ceb84d49, 0xceb465eace7af97f, 0xce78ea6ace2265cb, 0xcdbd6631cd5b225a, 0xcd1a7040cd172122, 0xccf87be7cc07d072, 0xcbaa303bcb97e987, 0xcb099cd2cab60eaa, 0xca135580ca09d44a, 0xc9f1b5f5c99678bf, 0xc97ede0ec955d41d, 0xc8c2ff96c8b94e29, 0xc877f963c84ce013, 0xc8185d68c805297c, 0xc7b08271c7565686, 0xc75583d3c6fd2fcb, 0xc6c00d31c690e5b7, 0xc6897a44c6777e74, 0xc6759ef7c66b21ad, 0xc619041cc4fc1685, 0xc4e26219c4ddeb8f, 0xc4d6e2f0c44f8f16, 0xc4065038c3aab08f, 0xc3a4a4b8c37e8cb1, 0xc3730c52c3374055, 0xc27b6fbac278a870, 0xc2628226c24ab72e, 0xc1b89e0bc16ec8ae, 0xc16ac9bfc0f505a7, 0xc0f1ffccc0e6375f], fw [0xe07bba19e036ccaf, 0xdff82382df8521a2, 0xdf781594df180563, 0xdeeea8e6deb3b422, 0xde65e086dd7321ec, 0xdd6fbf5add6b25b3, 0xdd2cbcd8dce4ff98, 0xdc4ff7abdbcf6d75, 0xdbba950fdb73b758, 0xdb673643db568566, 0xdb4b471adb21a5c0, 0xdad3bdbfda710b92, 0xda32b155da19a4bb, 0xd9abb841d8f2bde8, 0xd8c12adbd849712b, 0xd83d9a27d833c49d, 0xd81de15ad810ff76, 0xd801816dd76d8c47, 0xd71fbd66d702770c, 0xd6eb24d5d6e110f1, 0xd67e7770d674d308, 0xd6682387d63c689f, 0xd605456cd5f24b40, 0xd5a81c4fd5688251, 0xd49131ded41a312d, 0xd3ed2072d37afb49, 0xd370af46d339e205, 0xd32f5947d31374e9, 0xd2d964dfd2c72124, 0xd1fc403dd1c9e12c, 0xd15978a0d0efe339, 0xd0a487e6d092a2d7], fw [0xecf8ab15ecd8580b, 0xecce85e2ecbab42d, 0xec66fe72ebc10cbe, 0xebaf2c29eb731bc9, 0xeb3c99dfeb33498f, 0xea8d60f1ea648593, 0xea1754dce9100fa4, 0xe8e9b362e8c0ebd2, 0xe8adfbf3e7cba94a, 0xe7bf609ce7a5a18b, 0xe740e94ee738d4c3, 0xe70a5661e709cb6c, 0xe7089e39e6f6ac10, 0xe6ebc77be6c16d5d, 0xe698fd8be626579e, 0xe57cf2a2e569294e, 0xe555f298e52a86a6, 0xe4ed53a1e4e0f6da, 0xe4474b1de42b8cac, 0xe41f34cae3c5dc71, 0xe3b6c3bee3b5b231, 0xe39eb9aee39e5694, 0xe395cf53e38fbd38, 0xe3388423e323cf00, 0xe319dee8e2fec59f, 0xe2fc3b12e2a6175b, 0xe2897b31e26881d7, 0xe2634956e2397a28, 0xe235ed09e1fad231, 0xe166cb97e0fddfbc, 0xe0f144e7e0ed75e7, 0xe0e26058e09d806a], fw [0xf7de85c2f7dc871d, 0xf784cee9f775d90e, 0xf76d8e78f76701b5, 0xf7370008f6dc7d16, 0xf6d87707f623ef0c, 0xf62225fcf61daa6f, 0xf5e5bee5f5a3f41c, 0xf58a57fef53f4adb, 0xf4eaa835f4e55cd0, 0xf4de2811f4c838d7, 0xf46dfc8ff3cfdb1b, 0xf36a5855f34f4bd4, 0xf32532bcf307070b, 0xf2dee2c2f2bf2eb8, 0xf2b14a46f290065a, 0xf2745c88f2546357, 0xf1f0d076f1ee70e8, 0xf1e51bfcf1de2387, 0xf1af4d98f188081a, 0xf1394e75f10ea4ab, 0xf10b9475f0ff486f, 0xf0c209ddf06c92db, 0xf063416eeffb6906, 0xefb1ef8def8a2cc5, 0xef87a9b5ef85b57b, 0xef72182aef71432a, 0xef70ebccef3f0606, 0xeef9c687ee9f9bc5, 0xee9046b1ee839953, 0xee3e424eed88d6b7, 0xed678e78ed45d435, 0xed2a3b17ecfb5530], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffff8f1b1, 0xffa25a67ff4bbfe9, 0xfefd6709feb8b322, 0xfeaca1dcfe8d6947, 0xfe4398fcfe042127, 0xfdd28ef2fdc08bc4, 0xfda635fdfd682dc5, 0xfd3bfb0efd257ba9, 0xfd055953fc6e28b0, 0xfc6d3200fc60d539, 0xfc0f8951faf0e68f, 0xfae28dc0fac8d954, 0xf980afc4f966cf9b, 0xf96503ecf8b0950c, 0xf8aade32f8712346, 0xf86c3060f864a32c, 0xf857500af8432b0f, 0xf7e1e17ff7e19b50]]
def HTl8 : List ℕ := [fw [0xf2bf2eb8efb1ef8d, 0xee9f9bc5ee839953, 0xe555f298e52a86a6, 0xe2fec59fe2a6175b, 0xe036ccafd8c12adb, 0xd71fbd66d49131de, 0xd41a312dd37afb49, 0xceb465eac8c2ff96, 0xc7b08271c6777e74, 0xc66b21adc27b6fba, 0xbff00b59bd599848, 0xb8a9e839ac93c7a5, 0xac40397da5d9b9e9, 0x97216d969702c85b, 0x8763e4bc82c370fe, 0x6de822936cfd1115, 0x6bf96c90606e776e, 0x5cc284bc5afa4166, 0x5a3ebd2d5617cfbb, 0x5341642d530ad140, 0x517d6d81502c078b, 0x4e39f5074ca96d5f, 0x4b859c8144343f7c, 0x44117a553f712a25, 0x3ed9dfbe3a22e0aa, 0x30d75dcf2cc2f456, 0x2c2891422795c4d8, 0x26f20bb525588f6a, 0x2476bdf121599309, 0x2073d831197c4693, 0x14fe7ca312cb76d8, 0xe24116704c0fecb], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfd3bfb0efae28dc0, 0xfac8d954f96503ec, 0xf6d87707f2dee2c2]]
def NB : ℕ → ℕ
  | 3 => 1
  | 4 => 1
  | 5 => 6
  | 6 => 27
  | 7 => 19
  | 8 => 2
  | _ => 0
def HB : ℕ → ℕ
  | 3 => 0x1fa39b45
  | 4 => 0xee8981
  | 5 => fw [0xd6088dd0a937224c, 0x8247ba2250a1b725, 0x27905cbe02487a26]
  | 6 => fw [0xfe3c527d, 0xf44df9dfea44833d, 0xe2f10042da1484da, 0xd0502211c414945e, 0xbb4a766bb14234c2, 0xa8191ad09de89b33, 0x93452dc88a58803c, 0x80b7f29276262090, 0x6b1f428c62346f1f, 0x5690a16e4b1437f3, 0x41efd113365d2576, 0x2ca896bb2296c24d, 0x1b330dfc12731566, 0xa988f4b0052e01b]
  | 7 => fw [0xf7e19b50, 0xecfb5530e09d806a, 0xd092a2d7c0e6375f, 0xb0ce27faa329b382, 0x94aa47568858bae8, 0x797931f46cc0b001, 0x611593305341642d, 0x448b5a02385bbc46, 0x28b4e2491b6369e2, 0xf676004001cde5e]
  | 8 => 0xf2dee2c204c0fecb
  | _ => 0
def HT (s b : ℕ) : ℕ :=
  match s with
  | 3 => HTl3.getD b 0
  | 4 => HTl4.getD b 0
  | 5 => HTl5.getD b 0
  | 6 => HTl6.getD b 0
  | 7 => HTl7.getD b 0
  | 8 => HTl8.getD b 0
  | _ => 0
def PTl3 : List ℕ := [0xd231000c230]
def PTl4 : List ℕ := [fw [0x8833400262300, 0x19230001a351016, 0xc23000af32100333, 0x2000cf3310165203, 0x83313001a31400, 0x263410062320014f, 0x3210064203004f34, 0x4535100fa2410, 0xd924100ad310002, 0x2220001023000713, 0x50002d2010005321]]
def PTl5 : List ℕ := [fw [0x39e205033120204, 0x5b30404d2240020a, 0x2030022260032220, 0x404da20402ca2500, 0x2a5241027f213003, 0x521001dba5200dd0, 0x20f20403e9302, 0x55234001a921400, 0x735200dda03036f, 0xa15016a341025f31, 0x2039e20404912210, 0xba3200183205066, 0xe2400020223037c3, 0x1400dc2210131341, 0x28b205032331205, 0xdf2040536203026f, 0x20505aab04007c33, 0x28e34001492050, 0x2583310263234004, 0xf000024222102ee3, 0x21024521404a7331, 0x1dbb0200ac21601, 0x15340030c21500c1, 0x350029f32004ee30, 0x3033620400141000, 0xdc203060f340022, 0xe22400bb20402152, 0x5002a420404aa331], fw [0x17b351060622001, 0x48231063420400cb, 0x2140678240019525, 0x210000af2040, 0x1a6323056f216036, 0x1250000923006322, 0x500b422104a5335, 0x8822103f921406, 0x5c3300322205003f, 0x330006822105cf30, 0x2006020301ea2060, 0x5921403f636100d, 0xdb2300bb25002db2, 0x41026f2040237204, 0x48b33000c221603, 0x3424006832040270, 0x203013921500b524, 0x2021634000212130, 0xb424004fd231001, 0xc224007935202e72, 0x500010224000c235, 0x9221007425200, 0x6d2500412335005b, 0x25100c7331030c21, 0x404bd20602b1a150, 0x40431402eb312037, 0x93500366a1301cb3, 0x4001e1231049a232], fw [0x34636100dc24002, 0x6925301992050632, 0x20404b2226011b20, 0x5039424002592230, 0x257241020f205014, 0x4230034033201d52, 0x24039531201ea204, 0x3f8330037b20400, 0x124300332060237, 0x2160223250021925, 0x301aa22401423310, 0x265342026ab4100b, 0x334101dbb3100dda, 0x5301fd253055d204, 0x39c360019022400, 0x722140008301033c, 0x2320201213018221, 0x3002621204a53030, 0x28e3600438312044, 0xb24001642040527a, 0x1500b522101ac253, 0x1ea20500ad32001, 0x7620201a921603fb, 0x221053a240006623, 0x13020403d92210, 0x5f2030316313056, 0x620301dbb4204592, 0x2400f22030341260], fw [0x12240036e25001, 0x6c23202672060169, 0x2130012352020a20, 0x5013033504422030, 0x28b20402ec21301c, 0xb3600258332044c2, 0x20004fa150110324, 0x4f623058e22600, 0x2ba15012124100d4, 0x32405be250013321, 0x6029e204029c2130, 0x76321002233501d, 0xb6120267204027a2, 0x300ad32100e1231, 0x12624102e126304, 0x8531305aa72001db, 0xb410139212000732, 0x400f824005942140, 0x1723100070321041, 0x6232013323201902, 0x21017f3320061314, 0x2b3242000332100, 0xba351002620201ab, 0x221011c21202a921, 0x60149203008b2320, 0x4831504e1340028, 0xc252028423100732, 0x2105372250044240], fw [0x1e532102da22104, 0xaa35100e82140336, 0x20500c221500ac21, 0x5004425000592130, 0x128214005b213013, 0x1361053920301142, 0x6009e230044c240, 0x2f9213002022604, 0x4124101d1313014c, 0x32101b130100ab24, 0x203d1204001c2210, 0x892410324204002, 0xa302016332002052, 0x3058f33000d4362, 0x66e250037f21402, 0x4421001ba33603e8, 0x251037c224037221, 0x4037120301313150, 0x199221000725003c, 0x135000cf20505212, 0x3203eab020375204, 0x267221006f32103, 0xe62300061361026a, 0x630018722103bd32, 0x1066020404412210, 0xaaa150015215038, 0x34000cf20406602, 0x5014b3510311203], fw [0xa234005a425001, 0x1b20400af205011f, 0x240054e206019022, 0x603ee21305df2050, 0x62d33000c2214041, 0x4224033b33101413, 0x2100893010137331, 0x19632000c021202, 0x4c350053e320017b, 0x312054f240003f35, 0x26f20601ed2040, 0xbb221004f720019, 0x9204004920102322, 0x2605362500170361, 0x174330004d31400, 0x3921204142260245, 0x2150480331019724, 0x1051324004d63210, 0x5d03030172332020, 0x722101fc20503b12, 0x402213130056240, 0x33b22003ea75000, 0x124201a1361004b, 0x20200b4250018025, 0x4a935005d13320, 0x21c250023b33201f, 0xc203019322001ef3, 0x2100092400311202]]
def PTl6 : List ℕ := [fw [0x61a6001b0a5003, 0xc03400060704000a, 0x20300be204007835, 0x1024a315019e2210, 0x1182030249324015, 0xe332004432100ef3, 0x3001e02050023000, 0x8434100f422100, 0x4923001da221001e, 0x222a6501d7a4, 0x33c330000e2200, 0x22db60006636002c, 0x720500a061502b97, 0x35016126200b9204, 0x4443400216b6003, 0x18330042e2050140, 0x3600216a6500dda5, 0x10015000015d6030, 0x31e21502e2650001, 0xe100047f20400123, 0x30000d0000198207, 0x30b320010162300, 0x900000103700052, 0x32002262250165f1, 0x201a671201f77300, 0x2d124001cca16010, 0x92210165e5001651, 0x501fca6503d5340], fw [0x4f312029d34000, 0x7734301536310280, 0x20401e021402d231, 0x3033d2050107a210, 0x1ee1401cca13019, 0x537000dd7040238a, 0x3007520403f4350, 0x28e305014620402, 0xe7734023c30603f4, 0x370012f340016510, 0x165f040416a500, 0x113320024a332002, 0x5243001e50302226, 0x21025273101e6313, 0x96350029c25001, 0x59a500319303024b, 0x206022622600ce22, 0x6013863404102170, 0x2be31202bc32600f, 0xf25200bf37002243, 0x2100663120246321, 0x1ec203016550003, 0x125201cd2030196, 0x32103d6a5101d230, 0x4003100001b12210, 0x25320401d9304009, 0x6330049920402452, 0x4002bc30202be340], fw [0x7a000016120200, 0xa33210366212001e, 0xf3001f824100c730, 0x3007f36201f42210, 0x10e6050256250001, 0xef20025271401783, 0x4003b720302c3206, 0x8f321001922104, 0x3e603042e2240232, 0x3720108203006800, 0x6633001303700, 0x1620402a161502a, 0x1a61001e40504022, 0x41028c2060255321, 0x28e3400023b6202, 0xe520604a135001d2, 0x214006100000a510, 0x100600000238a040, 0x320205021724001b, 0x2232020f31303fd3, 0x50018e710014b321, 0x3d6a21041c22101, 0x99230001560201fc, 0x603028020701f771, 0x4000622100893200, 0x2030051000004, 0x922002f7227038b3, 0x3003f360301e3213], fw [0x36024003d6a4102, 0xb973103f3a600042, 0x22002a1a65021521, 0x3001cb3000f12600, 0x10521200c631302a, 0x2332015b340000db, 0x23029fa65049c360, 0xef35002a733002, 0x66340033e3050134, 0x250015c330043c20, 0x601f7b5101813300, 0x9b000018e63402b, 0xc32501dc63001c73, 0x2102703300111206, 0x187634022b21302, 0x523610165f020012, 0x34302a1a41005060, 0x3003f25000c82600, 0x1452060231230025, 0x2630001e10402c52, 0x700aa330018a232, 0xa0b2101ca21203, 0x31330024a3710249, 0x372039735000c827, 0x2e520702737200, 0x2e520400a3330008, 0xa3310234a030108a, 0x50137a61024e640], fw [0x8d221024120303, 0x22207000130201ec, 0x605006e24303efa0, 0x4049c340023c2250, 0x2387210244370007, 0x22300030253002e2, 0x500031b150031b23, 0x3f573000c731202, 0x7a34003e2a03016d, 0x2040353207006931, 0x201eca0600a42320, 0x2eb64001ec603005, 0xa232026c204001e4, 0x202703600024207, 0x29fb21003331202, 0xe52050056b600009, 0xb600078301024d21, 0x30037360001d2020, 0x2f24300a0603001, 0xef10034c20303152, 0x31013530200ba331, 0x27f350013d22100, 0xaa37001a42140220, 0x2140028362031434, 0x56b51001ef150, 0x31130602bb350035, 0xf207002360202192, 0x1400923040190350], fw [0xfc33200f200002, 0xf933202952020061, 0xb240416603000db0, 0x1027a305047a3700, 0x14a35001ce204023, 0xd22100c820400102, 0x3501af220000e223, 0x28621403e426000, 0x1120301472020108, 0x603022d750017562, 0x4002522701e96130, 0x23725002cb205005, 0x1b62000822100062, 0x3100052130006230, 0x17a321010520701, 0x4032102e7a26025c, 0x2410272214024b20, 0x50348203008f2200, 0x2a7340025824100e, 0x4313024c22100e53, 0x6002a23710436b60, 0x219312015da4001, 0xee603001ee4200da, 0x321012e3600222b6, 0x2010a22103b22430, 0x273730009ba40004, 0x534101cc62302eb7, 0x51023c3210143340], fw [0x15a4000ba36200, 0x1e50503dd20700d7, 0x2210031a63004033, 0xa4214001e4000, 0x25d321025c321004, 0x222401e1321003e3, 0x6000962530000205, 0x9523103d337000, 0xae2040343204001e, 0xf4301982060108a0, 0x4028d33002226310, 0x1a674001e2340003, 0x4231001e50000a33, 0x600031b1400b3202, 0x89241009a22102, 0x8a23203fd330019c, 0x206021a20200a070, 0x4044c36002b97140, 0xf321300b570400a, 0xb20013873000243, 0x1000da630072250, 0x1f210047a30604, 0x1821200bd3210145, 0x2050068603027737, 0x197340001ef400, 0xc43120222b01000, 0xa205024eb6201ba3, 0x7003113050061b40], fw [0x7630101c433003, 0xbe3040175b620062, 0x320000422101e834, 0x3d8732016d2500, 0x24f2030286212031, 0x1370007222400702, 0x24015f3130266330, 0x494350006530101, 0xdc710008d20400c3, 0x2210165f50011a34, 0x61b2103d53700, 0x1e102049437003e, 0xd23003f924003df2, 0x500042050107b61, 0x2a5221015400000, 0xac360035530202fc, 0x23003d023002f220, 0x402f620702d12410, 0xd433000b9207023, 0xc3300058231018b3, 0x20019ba600124221, 0x4a1340031525000, 0xb8a01029d370001e, 0xe400038205041122, 0x1023862301002040, 0x7230034d305020, 0x62300101a0201a22, 0x3004062320049224], fw [0x38207026420500, 0x26204023e20200f3, 0x26300c8230007520, 0x203d53500132b600, 0x4693700016205010, 0xd321043c205010c3, 0x7000f2b6202bb340, 0x16aa4000e136201, 0xa6b6000ea2120476, 0xb60002a212002921, 0x30107a400137b510, 0xf5212003c303003, 0x176103f5731007aa, 0x4200693430370a65, 0x29d360024ea4200, 0x2220201b0704000d, 0xa530038203032c36, 0x43c20700373400, 0x662420159704008, 0xf2240241204002e2, 0x20025624000a4217, 0x10e704021924000, 0x23604000310004a1, 0x330001ef42000922, 0x2e9620001ef500, 0x19b630034320602e, 0xb721017723002c72, 0x4027d2210310207], fw [0xce225018532102, 0x2c30400e2203043b, 0x3500137b63029425, 0x1013420300be2050, 0x2ea3120110204005, 0x1a5203aea26016b3, 0x400494360044bb60, 0x2af314005c23000, 0x5c22101843400244, 0x340022d33003be30, 0x500e6203001ef130, 0x262020408303004, 0xa204002920503423, 0x3002d9b03011c252, 0x617620165e0202, 0xe322000c42320113, 0x242025533002f425, 0x2cab03024b2040, 0x9a4000e4303041, 0x82060443a40007aa, 0x62007a7230301202, 0x1ec612003731200, 0x1924002912210142, 0xa1402d5730031133, 0x417a6001086050, 0x2d125000b9224043, 0xea40019636000392, 0x2103973600374226], fw [0x30221000826001, 0x920400623210104, 0x30103443600015b6, 0x3dcb5102227500, 0x1242070050605006, 0x5202018d22102bf3, 0x200023212001e502, 0xff231020625002, 0xbb33004443050156, 0x26300162030108a0, 0x3024a34102e96230, 0x1522420325a13038, 0x8b60032d23000252, 0x21007aa020038204, 0x962310154b6200, 0xac3300135372037a, 0x31300e231200f022, 0x402ac25100783320, 0x2663600230350002, 0x73300022204044c3, 0x4036a2250142a15, 0x96200056a4000, 0x1ee45015622101ec, 0x704039733001b421, 0x3005b33002b03400, 0x3822102d9623025, 0x9226035a22302463, 0x4000823040133241], fw [0x26c221014336000, 0x1ef3203712030118, 0x22101e0206021422, 0x302c320704312400, 0x13930100ce227042, 0x930502c8303001e1, 0x302873200083206, 0x2273120165e3100, 0xcf204019431300a5, 0xa31010332102b220, 0x4002921204393400, 0x16e60300f6330034, 0x4340029c23003d92, 0x503be370033e360, 0x240221032920600, 0x3b21003272040175, 0x750001ef52007437, 0x17c21403b63720, 0x1ee13000825003f, 0x6350008320501112, 0x50228a6000b4221, 0x140304036620700, 0xd7230009c20401b3, 0x34103dc730011621, 0x1570303c72270, 0x165401022a31301d, 0xa2300167b0403d86, 0x3002a73500109301], fw [0x10a203001e40101, 0x2f370043f2060031, 0x735023224003a620, 0x6015960301313300, 0x507040167b03022, 0xdb30021130200db3, 0x2101bbb630154a52, 0x153a5301de20401, 0x5b35001b8214047a, 0x30503da207021930, 0x2017c217015b3700, 0x32026003f436000a, 0x5b4102fca4000237, 0x3037f2720226231, 0x2a234101a6b3203, 0x7da5201442160026, 0x2070186a060061b2, 0x138a5300143010, 0x30121200e533100d, 0x6230023b32101655, 0x5019bb63005b321, 0x186751016822101, 0x220700b92210063, 0x232004a301034b32, 0x4025b204000d7340, 0x357321001ee43016, 0x5f42002822004873, 0x300153a600165104], fw [0x198224037f22504, 0x3463001f5b240060, 0xb600108604001ee1, 0x201b821700162060, 0x1f5a0303c1b6002c, 0xb270012f30501b42, 0x27018a3120336330, 0x10e203005172401, 0x17360034e212029d, 0x330018a214009e22, 0x103f634001eb2040, 0x31315007ab42016, 0x550400e720401442, 0x1403ae73003a6204, 0xce224006e20300, 0x1232004393210119, 0x2210023612006321, 0x7002e20302b33040, 0x2fa227032b242036, 0x6204047a34001c43, 0x4001cd2130117321, 0xf2603001233201, 0x67a6201d433001d9, 0x21701c7223030130, 0x400f2a4200ce2130, 0x2f32260051a0201a, 0x934001de20704423, 0x32026070503cb302], fw [0x16aa50003423002, 0x7a3060140370029f, 0xa4000aa340016122, 0x5008d302025f2500, 0x5a20203e271501a, 0x1340020e204003c3, 0x210165f3100a7204, 0x242230019ba2300, 0x912320138a1301ba, 0x2130137a43020322, 0x1041820502f93410, 0x159a6000a5a5102b, 0x9a030033370007a7, 0x21020a2300162332, 0x1c760001ef1400, 0xcc602001ee200144, 0x217024b221019820, 0x501eca0301651010, 0x3df20703f5b04043, 0x67030418204013d2, 0x270187a030128204, 0xe7205035624000, 0x7522100ca221036b, 0x25002ba370032920, 0x40186a5201712020, 0xfc341007b34002d, 0xd22101ffa120165e, 0x402cb2600165e42], fw [0x1bc330014421502, 0x5a212017d101042e, 0x206042634002e2a0, 0x3001ee5200c23010, 0x1f7b14006630201f, 0x5b23018d231013d2, 0x250183221009b602, 0x15a2050023a1600, 0x31731024b2510137, 0xb41001ea15001ca1, 0x6024b20700f13010, 0x10305002420601e, 0xd204024e620013d2, 0x2001442320280205, 0x13d24303efa0500, 0xbc2210015a650329, 0x207002e221008322, 0x1008934000156130, 0x443a300185350008, 0x431603b82300009a, 0x650234b230469340, 0x2522501b921202, 0x42204029636001bb, 0xa530320203023521, 0x7043532000b8a500, 0x2e63210153a43024, 0x436003e7305045c2, 0x300137a21001e404], fw [0x1d02040050a2600, 0x4232103df20600f4, 0x227003e321004531, 0x5005662302512040, 0x317150146206007, 0xa102019ba53014d2, 0x600352500036321, 0x123620154a0202, 0x7ca13012c24300a5, 0xb510277230027d20, 0x400c4330042e2040, 0x3e7360030034002c, 0xf3120130330010e6, 0x3018ea13025f252, 0x388704043b34003, 0xf3a500025226027a, 0x3210114301001e40, 0x3001ef4501a42150, 0x43f205015a204025, 0x923000ba32501f7a, 0x6301c53040186a42, 0x46930500ff24202, 0x5624201a670202cb, 0x204008c332029730, 0x301eaa1302c32040, 0x1ee3501e9a61026, 0x70202f337001ca2, 0x2000ac32102ae312], fw [0x42763101ef21400, 0x3020301262320117, 0x30401f7761001ee3, 0xc822001f57620, 0x1282070033340003, 0x1a0300a421501ad2, 0x1402542040084332, 0x14a25201cf34001, 0x9c2210014213007a, 0xa6501ea710018320, 0x402be36003393600, 0x234a630112231016, 0x550102ed20400082, 0x4000cf22102c3205, 0x14e3010068a6502, 0x463600101724001e, 0xe1501bba43008d31, 0x500693020060a610, 0x101a6001f024003d, 0x536000da360001ef, 0x3503af32101ca225, 0x258240048230500, 0x8431500f27230107, 0x703001e504029fb6, 0x1d9313028b3300, 0x56a650108a0600b, 0x8a400165e34009bb, 0x6003d920401de205], fw [0x15373202e323000, 0x1ef1200f120400b8, 0xa2600b5a6100ba34, 0x3028020602e02300, 0x3b323003e1226041, 0x237002e2b2300b92, 0x60000201027d224, 0xf3321001b22102, 0x7c21300ab3020361, 0x36003462230165e1, 0x201be20701bb7210, 0x31623001f7a53020, 0xe213001032101cf3, 0x4100a5a260216a40, 0x1a340013773200, 0xcd33000a0a2603f4, 0x340021233000f121, 0x201e835001eaa630, 0x1ad215014030501e, 0x9a51028620401462, 0x50165f41009ba65, 0xb206001924102, 0x52a6301e837002bf, 0x23001bd321048f34, 0x14a2420153a510, 0x19c204007f325014, 0xd3300021330007b3, 0x3001bb63002b6b32], fw [0x39230004533201, 0x327040329205004a, 0x2140252761017573, 0x1039920301282210, 0x7f3020225202040, 0xb302001023200273, 0x20030c21201ba330, 0x2cb230004523403, 0xa8203048a2040101, 0xa12004e231045a25, 0x2ac23202f42230, 0xcca650047231022, 0x2a230473302043e6, 0x40008a22002de330, 0x3df20402e2a0400, 0xa061402ba3300067, 0x312016ab6002d433, 0x33b20302422060, 0x165e30002420502f, 0x8204008437100a5b, 0x310320204005d302, 0xe920303ec22601, 0x8f2430135343043e, 0x24000a4216029423, 0x20037242001e1010, 0xe370001d221023, 0xa20403a620701b42, 0x2400292340154724], fw [0x26212017563003, 0x97340007f3430165, 0xf01009b70302c033, 0x10ea160108a160, 0x19b7340165e51000, 0xd63100ca204028e3, 0x60427a0301e0204, 0x289350049730201, 0x1a650111204006f, 0x2070343203030333, 0x23a0601082050, 0x10e6120418207006, 0x5212037071501242, 0x5043f204016e704, 0x1e8360003432100, 0x9c2500252a530032, 0x320018e73500f2a6, 0x5009321201952200, 0x187731042c226028, 0xe370022933100e53, 0x402d022400ba372, 0xe1303008d22400, 0x2a204025622100c8, 0x20502fcb41010c22, 0x500d631402227300, 0xcd321024e630014, 0x620700dda2601654, 0x5026c207001ca50], fw [0x42e207043c20400, 0x960302a633200d8, 0x330029d35000fe20, 0x2026635001f83600, 0x18c32102e763001a, 0xd232006060300273, 0x12002a2020070221, 0x10ea030138a2601, 0x65403003330200f2, 0x75102e4330000827, 0x5100027e2040, 0x1be303020824001c, 0xc72400c43020186b, 0x20132a650031634, 0xa0605004c31202, 0x3530403e42300327, 0x207019f343007f24, 0x44227010c2260, 0x7d3720088340020, 0xd20400422270165e, 0x3202262240204221, 0x1bb7310165f5302, 0x68302001ca4003ab, 0xa4000d436000be20, 0x70077321048a2030, 0x49221027230402e, 0x2a53044ea0304a13, 0x6000bc2030234715], fw [0x1fca40029134000, 0xe121400ad34300d6, 0x3320437204016aa6, 0x202fca3003952130, 0x3ab60201de206016, 0x5e4102db2170153b, 0x210007231016e614, 0x31b207008f22700, 0x42310023a120114, 0x2400165a5401d336, 0xd321403e73400, 0x7a6250222a41029, 0x1341016a603015da, 0x26017726001fc221, 0x494340020a22102, 0xb9a63005162300a1, 0x24001f9207008323, 0x159a2100173400, 0x1ea735007222700f, 0x1205033d20400c62, 0x1403d922101d7a30, 0x1ca2000b920501, 0x2204010d360027f, 0x33000c7302049920, 0x501a423204823400, 0x3524001c4350014, 0x520402db214033e3, 0x401dc73402a8330], fw [0x118241022d73000, 0xb922701ef23201b4, 0x225024f242030831, 0x20187a6503eab600, 0xe33700165f32027, 0xa3700142a1203b42, 0x170213230028c205, 0x14c362015b36000, 0x222120259220002d, 0x304031020502be34, 0x100f121401682270, 0x18672100a3320002, 0x420400433300009a, 0x2003a6205011b212, 0x424b600165f3400, 0xa5b21034e20401ee, 0xa400310206024f25, 0x200ba32001222030, 0xe5321007a623033, 0xb204011120700af3, 0x304933400137630, 0x175a65033333003, 0x1020400453010067, 0x302038e223034120, 0x4043a36002ff2030, 0x476703016ea2600c, 0x3321035c24001313, 0x12018d23000be206], fw [0x112221013421300, 0x7a62103a4204015d, 0xa5000f262101bba6, 0x20056b3002527340, 0x2db215023232500b, 0x5b6003513400370b, 0x6001b0a26030a204, 0x4a1370000230101, 0x65e5400e131202a1, 0x61303efa03019630, 0x40145207006c3300, 0x382060073220006, 0x1a310068a40000b2, 0x303ae710033b207, 0x13101010820400, 0x9124003b722302f4, 0x20301cca14003b23, 0x202fc61201655030, 0x12f360019f30202b, 0x83020056a6102c12, 0x150305217003d302, 0x1ee50018232102, 0xdd240017562100ed, 0x371000724002d572, 0x11f22100ce2030, 0x234735017c216005, 0xa21002fcb5101982, 0x400193010212321], fw [0x1ce205031c33001, 0x68220005333001ec, 0xa160305214031534, 0x1021670303dca010, 0x190330025f221037, 0x920701ec62401f77, 0x310288227010ea06, 0x1ee1000a5b3002, 0x3531301dca260107, 0xa50049aa0300af20, 0x702c223101943620, 0x1d7a65014c31201c, 0xca1201c72300159a, 0x1033930301eeb60, 0x7f303029424102, 0x78231029fa4101f7, 0x314031524001dc61, 0x4010f32100b5a500, 0x168230014c214006, 0xa50004e210005c2, 0x2702fa2130023605, 0x2a1b4103ca20400, 0x3e34001b422600cf, 0x2030249325006e20, 0x200182100142a160, 0x2952520347341004, 0x4210041434100252, 0x2001f3204005d303], fw [0x2833102fc, 0x6300244350004c33, 0x165f510165f300, 0x4a21203e7370046, 0x93060068b60033e3, 0x7001fc62101eea65]]
def PTl7 : List ℕ := [fw [0x6b300022e4000, 0x36a520000e64001a, 0xa0300126230035f5, 0x400010000039a700, 0xe050021b30003, 0x5e420006a7000005, 0x10014750000bf62, 0x34a73002472400, 0x9a700002b500033, 0xa520005b60003bb5, 0x10010631002aa510, 0x2ab70000f634001, 0xf7030022b600007b, 0x500009100003f704, 0x25603003520200, 0x2a706003a2200000, 0xf400025604001d70, 0x40039a21003e6050, 0x3fb600000000003, 0x7b21001b212000e6, 0x34003fb200035e43, 0x6b70003550100, 0x252070003a300007, 0x100002fb50003b33, 0x14f4300377040, 0x35f620035106000, 0xa7140014101001d7, 0x21002e704001bb50], fw [0x3ba53001ba2000, 0x3aa620002b60001b, 0xa500044240000010, 0x4002873000166340, 0x13b21000a705003, 0xaa30000400000267, 0x14000eb300026b51, 0x1eb700039a6300, 0x810200391000038, 0xa510040603001563, 0x400452030043a700, 0x10a71001db30003, 0x51030025a0300266, 0x40014623001c203, 0x3604002fa2000, 0x37a2300017170013, 0x62300396300011a3, 0x35e6200030000, 0x6020000405000, 0x2b20002bb4000005, 0x20003321002c303, 0x25607002562100, 0x2000002ea51002d, 0xa42001db600026b6, 0x1003550600396210, 0xa603003b760003, 0x5e02002fa400035e, 0x50031103002fa50], fw [0x3aa60000f70700, 0xa0000009000002a, 0xb50001d6340035f0, 0x30028330003ab200, 0x321000018203003, 0xdf14002250000080, 0x1c6340000403, 0x2fb700041b6000, 0x3ca530007000001b, 0x623003aa40000372, 0x100381030015b600, 0x2eb500035602000, 0xfa04000a6240037b, 0x6000167040035605, 0x2c705000600000, 0x28b400009704001b, 0x3200000f65000500, 0x1a63100004020, 0xbe62000b102000, 0x400002eb60001aa, 0x7000096040001603, 0x35e04002c70700, 0x14f60002cb030019, 0x6230018634000b50, 0x136030015b300, 0x2a1000006100001, 0xd7600035f53001ca, 0x7000176200014402], fw [0x216310004b7200, 0x111010041b400016, 0x1000020612003171, 0x8710000a7260, 0x1a1000016b70001, 0xf634000be6400103, 0x210028b500035e03, 0x4a700007b3000, 0x3a6200009a210003, 0xb73000b5030004b5, 0x2ba20003df130, 0x3ab500000e13003, 0x9a6000005060002b, 0x710007a42002a714, 0x1602002ab5100, 0x3560400426100000, 0xe020022e20003d10, 0x3000a7160000f520, 0x3b7300000105002, 0xfa700006a51002da, 0x500018703003de52, 0xc0000001b2300, 0xe43000b000000f, 0x6030014f13001db3, 0x1001450000176230, 0x6a500004606001, 0x7a71000be30002ab, 0x210006a61003d505], fw [0x246040003b2000, 0x1a630011000003c, 0xb300008b610017b2, 0x1000120500212500, 0xe520007b73000, 0x4b40000b1040000a, 0x40000ea610026100, 0x56050014e1300, 0x141030006b73001a, 0x6030022f40001000, 0x3df600032b510, 0x9a030005b23000, 0xd7060000505003ab, 0x60003df050005603, 0x327030010b3000, 0x3aa70000b4050002, 0xa50000ea600000f4, 0x100067240000e030, 0x266210008104002, 0x2f20000b50200327, 0x40001703000a704, 0xe12003db6000, 0xd604000f614002e, 0x714002d7230014f1, 0x2000bb6000252030, 0x40100003bb70003, 0x7b30003de050032b, 0x70000a3210028b60], fw [0x12706003d50000, 0x20760000fa050017, 0x14e62001072, 0x10005604000e1000, 0x46200045204001, 0x6000001eb6000097, 0x30004a520008105, 0xdb02000120300, 0xc7030010b610015, 0x15330003d10, 0xf717000d2070, 0xb401000b230002, 0x4a6000130000005b, 0x3000cb730013321, 0x3a23003c63000, 0xe330001ba40000e, 0xa700000f43001d33, 0x2a51003fb700, 0xbf65001f603001, 0x63210007360000b4, 0x20002b40000ca21, 0x327140032b2100, 0x10100000ea51003d, 0xe400021a71000ab7, 0x300001030009b730, 0x1f704000f704000, 0x1a060010a30000f2, 0x210003b300014e20], fw [0x20102002bb7000, 0x1e0000017b610015, 0x34000355000002a4, 0x1000fa060010b730, 0x16b30000aa23000, 0xfb23000e76000446, 0x40002e703000f203, 0x9a53003df4000, 0x45a03000d6070000, 0xe400044603001450, 0x300171000008a410, 0x22a610013721000, 0xc6500019706003f7, 0x300186050014e12, 0x7a530014f2300, 0x121000000f610010, 0x36000111040004a4, 0x35f04001f6040, 0xbe31000b506000, 0xeb23001672100001, 0x7b60001ba30, 0x6a63000120700, 0xbf520014e160005, 0xa630026a07000b10, 0x5001270300452050, 0xe3210022e60001, 0x4505002c706000be, 0x41002f6060001601], fw [0x262210015b7300, 0xe6100007030004, 0xa50002a721000d70, 0x400456040014b040, 0x1e7030014b12002, 0xa7030006b50000be, 0x520004b200010b60, 0xca03003733000, 0x13b720000b600024, 0xb70000f207002620, 0x7001d60400431000, 0x1db210014403000, 0x37050013b6000136, 0x40014e52000eb60, 0x3fa20000170400, 0xda6200012040001, 0x6070040714000ca7, 0xb50500073300, 0x81030000503003, 0x26240007a30001f6, 0x500241000016b60, 0x1605004070400, 0xbf4300012210034, 0x100000ca53001410, 0x60012b72000be320, 0x40a70003ea70000, 0xc100002d6060022f, 0x6100177260000e45], fw [0xf607001cb7300, 0x22f500014e540026, 0x607003cb50001450, 0x100373210000f120, 0x1bb720045a70001, 0xd3600006604001d7, 0x1400371000022e61, 0x18606002210100, 0x102300018a700017, 0xb500010a23000e72, 0x100173210021a600, 0xfa13001ab73001, 0x4e640000e41000c2, 0x40000f13000f606, 0x6a30000050000, 0xca5000351000019, 0xb720018b730021a4, 0x1010017b300, 0x1a203001eb40000, 0xbf4100046030000e, 0x32000ea630017b72, 0x25a21003bb5000, 0x57040016b73000b, 0x4000043714001110, 0x500210000011a400, 0x3ab400039a50000, 0xf53001871400200, 0x43210014404], fw [0x2ba40000eb5000, 0x35f060035a060017, 0xa520014e50000210, 0xf03001f1000, 0x14f620014100001, 0xd1010006221001f6, 0x600027130000e63, 0x16a63004060600, 0x111020000f600038, 0xa6000446060044a7, 0x15a6300167050, 0x2ba600040605001, 0x4f6500201050002a, 0x3000172200014a62, 0xbf05001eb2100, 0x14e5300016040018, 0x7040003b70000173, 0x500037040013a620, 0xbf02003b624001, 0xeb720003b600014b, 0x30007b400000406, 0x21b61003b30400, 0x1eb500032706000b, 0xf60001db05001db2, 0x3000160600327210, 0x3de020015b40000, 0x7a700012a02003b1, 0x151000022f30], fw [0x5735000c60400, 0x22405001da730045, 0x1000025100001476, 0x2250100377300, 0x22b510014f64003, 0xe6030005a6000187, 0x6001ca630021a70, 0x1fa070017a7200, 0x1772100216300000, 0x4040018604001ba1, 0x20007a5100211000, 0x287500014f24001, 0x4f520002a20001db, 0x4000b6300043606, 0xb602002560500, 0x110000281000014, 0x1040041b70000472, 0x100221000022e640, 0xa6040021b73002, 0x1640001aa230000e, 0x420014f040044a50, 0x351010014e6000, 0x2f6030000f64001d, 0x61400436040017a7, 0x1fb2300225030, 0x1db700019a52000, 0xe600000f020018a, 0x2300037350006704], fw [0x2fb400020a5100, 0x224020022b200000, 0xf420001a27001d77, 0x41b50001fa630, 0x22f60003df02000, 0xbf320001615000a7, 0x600096030000f10, 0x3b210000f4500, 0x22f650022f100007, 0x3210017a42003a37, 0x2a321000f2040, 0xe150006b60001, 0xc100000a73500283, 0x5000057070009731, 0x45a050000e5300, 0x14f0300377210001, 0xa050041b30000922, 0x1000871300221040, 0x2bb200000a65002, 0xba30000ca5100077, 0x32003b7040035e06, 0x13a52000d70300, 0x237060020106001d, 0x10000006130006a2, 0x1001ea52000cb500, 0x1ea500037b70003, 0xfa50000170700067, 0x310045a04003fa70], fw [0x81010013a7000, 0x1a704003c1000004, 0xb70001c7030022e3, 0x20017b400017b600, 0x225060003100001, 0xc604001ba70003fa, 0x6000181000024603, 0x22e30002010300, 0x3ab70000be610004, 0xa76002bb60000c70, 0x60022f510010b700, 0x22105000c221000, 0xd603001ea42001bb, 0x700032321003fb50, 0x270000001a0700, 0x14f20003f6040007, 0xb70002f7060022e4, 0x20002a600021a300, 0x2c1000010b40004, 0x41000003a71003bb, 0x40000e65000f705, 0xf15000662100, 0x2a760013b700000, 0x5040014f500025b7, 0x1000aa72000d7020, 0x28b700001a03001, 0xa606003e100000b4, 0x60021a53001a604], fw [0xca760002b3000, 0xba650011a100008, 0x500002da700002b7, 0x137240007b210, 0x4a200012602000, 0xfa21002e7070017b, 0x520022505000ba40, 0x1a04002fb2000, 0x20610000aa76002a, 0x7040009a76002e10, 0x32b500002a100, 0x3cb70002aa70000, 0xf320039a300022f, 0x43000a6150007721, 0x257030002a7000, 0x8a65003e6040000, 0x1060009621001ca0, 0x300012010022e310, 0x3cb600007a76000, 0xf6040000f63000b4, 0x400346050025b23, 0x44a400024b7200, 0x6a720006b710005, 0xa270040604001e32, 0x10006b5200077600, 0xbe420005703000, 0x7a40000bf64002ba, 0x70002c704000aa03], fw [0xf621000be6500, 0xbe020006a60000e, 0xb700021a50002910, 0x4002bb30000bf350, 0xea27000b504000, 0xeb2100047060025a, 0x630024a62000e730, 0x3de03000f20500, 0x28b230027b61002b, 0x320003a770001370, 0x3000bf4200131000, 0xf7030003b10002, 0x5707002d100000c6, 0x60000f05000c621, 0x27500003f60300, 0x22f420028a51000b, 0x403000cb41000bf4, 0x5000d602001ba600, 0x237020015b70001, 0x77230017b42000c6, 0x3000da070026b01, 0xab21000be3500, 0x26a030022102000a, 0x100000bf30000d60, 0x6003e203001b7200, 0x27104000be51001, 0xb210013a50001a6, 0x50022e510018a03], fw [0xb106001260400, 0x2ba500013a71000b, 0xf610003634000e70, 0x4001bb60002bb720, 0x3605001f207001, 0x4e04001472000026, 0x1200057050026a61, 0xe360001062400, 0x1bb300001a210009, 0xa500021230000b10, 0x2da40000a6050, 0x2d6030008106003, 0xab300004100000f2, 0x600016340012a76, 0x17060011a6500, 0x35f02001d305000d, 0x3020017b70000bf4, 0x21240001ca600, 0x262030010a70002, 0x7105003aa20002f7, 0x300346030004703, 0xd7070007b1000, 0x1e72100196020010, 0xa760010b500003a6, 0xa721000fa270, 0x256060007730000, 0x2b10002b720003bb, 0x3000092030039604], fw [0x1fb03003d70300, 0x3460600017050015, 0xa50000ea30000f60, 0x500066340015b500, 0x392300005634001, 0xd3040014f6300456, 0x6003cb40001e100, 0x3e7030035f0500, 0xca0400017140014, 0x4050030b720018a7, 0x10043603000c2500, 0x22e500045603000, 0xba30003e606002fb, 0x720014e23001c603, 0x19604000d10000, 0x26a2100267130034, 0x6070016a710002a4, 0xab70003b3600, 0x53030017a40001, 0x57300004623003aa, 0x500000f62000fa03, 0x24a520029f5100, 0x1660400291050028, 0xa63002c7030016b2, 0x10015a720027a410, 0x25a07000bf12002, 0x7710002cb2300107, 0x600024a70000a725], fw [0x37b50000be6000, 0x1d70500137040025, 0x2210003a70003540, 0x3000c6310029e510, 0xc203001bb40001, 0xa703002ba5200392, 0x210028b300018603, 0x35a020043a5000, 0x157400005a610014, 0xe24003bb60000560, 0x7002a6100024a500, 0x34b230012702002, 0x950500411000033b, 0x720013b500009606, 0x26a510011b2000, 0x266030005100000a, 0x634003df03002660, 0x60011b6000096340, 0xa7030014400004, 0x5605001d321003de, 0x600012705000fa07, 0x1bb20000120600, 0x8612001ea400004, 0x2200024703001ca7, 0x1001220200076310, 0x196030014506001, 0xf607002f320001d7, 0x300031b610027102], fw [0x14f, 0x14000f1000026605, 0xbe400030a6200, 0x35e530007a500034, 0x604001d3700009b5, 0x1621002fa520, 0x39a510012704001, 0x4e030010630002f7, 0x20002aa71002a713, 0x7a60000d62300, 0x237030019702003e, 0xa03002bb50002910, 0x200311050000e620, 0x2ca130021650001, 0x11060000102001c6, 0x5000be05000f715]]
def PTl8 : List ℕ := [fw [0x5050000f4300, 0xa400000e310000, 0xe3200005060000f5, 0x100001050000e420, 0x4020000b60000, 0xf6500004010000e, 0x3000001040000405, 0x5010000e6000, 0xf010000e640000, 0x5030000e40000000, 0xe6100001010, 0xf600000f61000, 0xf05000040000006, 0x10000f210000106, 0xf620000e0200, 0xe650000f350000, 0x5040000f41000040, 0x30000f450000e010, 0xe350000e52000, 0xa650000e0500004, 0x400001000000e41, 0xf640000e6200, 0x4060000f310000, 0x7020000e430000f3, 0x200001030000e210, 0xf520000e63000, 0x5020000e4500005, 0xf630000a30], fw [0xf42000, 0xf020000f3000001, 0x20000e510000f40]]
def PT (s b : ℕ) : ℕ :=
  match s with
  | 3 => PTl3.getD b 0
  | 4 => PTl4.getD b 0
  | 5 => PTl5.getD b 0
  | 6 => PTl6.getD b 0
  | 7 => PTl7.getD b 0
  | 8 => PTl8.getD b 0
  | _ => 0
def Z (s : ℕ) := bar 108 (Sgen 108 9 xsT PT) NN (idxGen NB HB HT) id poolT s
theorem z_0 : span (Z 0) 0 0 = true := rfl
theorem z_1 : span (Z 1) 0 0 = true := rfl
theorem z_2 : span (Z 2) 0 0 = true := rfl
set_option maxRecDepth 1000000 in
theorem h_3_0_2 : span (Z 3) 2 0 = true := by decide +kernel
theorem z_3 : span (Z 3) 2 0 = true := h_3_0_2
set_option maxRecDepth 1000000 in
theorem h_4_0_12 : span (Z 4) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_12_12 : span (Z 4) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_24_1 : span (Z 4) 1 24 = true := by decide +kernel
theorem j_4_0_24 : span (Z 4) 24 0 = true := @span_join (Z 4) 12 0 12 h_4_0_12 h_4_12_12
theorem j_4_0_25 : span (Z 4) 25 0 = true := @span_join (Z 4) 24 0 1 j_4_0_24 h_4_24_1
theorem z_4 : span (Z 4) 25 0 = true := j_4_0_25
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
theorem h_5_72_12 : span (Z 5) 12 72 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_84_12 : span (Z 5) 12 84 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_96_12 : span (Z 5) 12 96 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_108_12 : span (Z 5) 12 108 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_120_12 : span (Z 5) 12 120 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_132_12 : span (Z 5) 12 132 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_144_12 : span (Z 5) 12 144 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_156_12 : span (Z 5) 12 156 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_168_12 : span (Z 5) 12 168 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_180_12 : span (Z 5) 12 180 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_192_12 : span (Z 5) 12 192 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_204_12 : span (Z 5) 12 204 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_216_12 : span (Z 5) 12 216 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_228_12 : span (Z 5) 12 228 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_240_12 : span (Z 5) 12 240 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_252_12 : span (Z 5) 12 252 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_264_12 : span (Z 5) 12 264 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_276_12 : span (Z 5) 12 276 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_288_12 : span (Z 5) 12 288 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_300_12 : span (Z 5) 12 300 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_312_12 : span (Z 5) 12 312 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_324_12 : span (Z 5) 12 324 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_336_12 : span (Z 5) 12 336 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_348_12 : span (Z 5) 12 348 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_360_12 : span (Z 5) 12 360 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_372_12 : span (Z 5) 12 372 = true := by decide +kernel
theorem j_5_0_24 : span (Z 5) 24 0 = true := @span_join (Z 5) 12 0 12 h_5_0_12 h_5_12_12
theorem j_5_24_24 : span (Z 5) 24 24 = true := @span_join (Z 5) 12 24 12 h_5_24_12 h_5_36_12
theorem j_5_48_24 : span (Z 5) 24 48 = true := @span_join (Z 5) 12 48 12 h_5_48_12 h_5_60_12
theorem j_5_72_24 : span (Z 5) 24 72 = true := @span_join (Z 5) 12 72 12 h_5_72_12 h_5_84_12
theorem j_5_96_24 : span (Z 5) 24 96 = true := @span_join (Z 5) 12 96 12 h_5_96_12 h_5_108_12
theorem j_5_120_24 : span (Z 5) 24 120 = true := @span_join (Z 5) 12 120 12 h_5_120_12 h_5_132_12
theorem j_5_144_24 : span (Z 5) 24 144 = true := @span_join (Z 5) 12 144 12 h_5_144_12 h_5_156_12
theorem j_5_168_24 : span (Z 5) 24 168 = true := @span_join (Z 5) 12 168 12 h_5_168_12 h_5_180_12
theorem j_5_192_24 : span (Z 5) 24 192 = true := @span_join (Z 5) 12 192 12 h_5_192_12 h_5_204_12
theorem j_5_216_24 : span (Z 5) 24 216 = true := @span_join (Z 5) 12 216 12 h_5_216_12 h_5_228_12
theorem j_5_240_24 : span (Z 5) 24 240 = true := @span_join (Z 5) 12 240 12 h_5_240_12 h_5_252_12
theorem j_5_264_24 : span (Z 5) 24 264 = true := @span_join (Z 5) 12 264 12 h_5_264_12 h_5_276_12
theorem j_5_288_24 : span (Z 5) 24 288 = true := @span_join (Z 5) 12 288 12 h_5_288_12 h_5_300_12
theorem j_5_312_24 : span (Z 5) 24 312 = true := @span_join (Z 5) 12 312 12 h_5_312_12 h_5_324_12
theorem j_5_336_24 : span (Z 5) 24 336 = true := @span_join (Z 5) 12 336 12 h_5_336_12 h_5_348_12
theorem j_5_360_24 : span (Z 5) 24 360 = true := @span_join (Z 5) 12 360 12 h_5_360_12 h_5_372_12
theorem j_5_0_48 : span (Z 5) 48 0 = true := @span_join (Z 5) 24 0 24 j_5_0_24 j_5_24_24
theorem j_5_48_48 : span (Z 5) 48 48 = true := @span_join (Z 5) 24 48 24 j_5_48_24 j_5_72_24
theorem j_5_96_48 : span (Z 5) 48 96 = true := @span_join (Z 5) 24 96 24 j_5_96_24 j_5_120_24
theorem j_5_144_48 : span (Z 5) 48 144 = true := @span_join (Z 5) 24 144 24 j_5_144_24 j_5_168_24
theorem j_5_192_48 : span (Z 5) 48 192 = true := @span_join (Z 5) 24 192 24 j_5_192_24 j_5_216_24
theorem j_5_240_48 : span (Z 5) 48 240 = true := @span_join (Z 5) 24 240 24 j_5_240_24 j_5_264_24
theorem j_5_288_48 : span (Z 5) 48 288 = true := @span_join (Z 5) 24 288 24 j_5_288_24 j_5_312_24
theorem j_5_336_48 : span (Z 5) 48 336 = true := @span_join (Z 5) 24 336 24 j_5_336_24 j_5_360_24
theorem j_5_0_96 : span (Z 5) 96 0 = true := @span_join (Z 5) 48 0 48 j_5_0_48 j_5_48_48
theorem j_5_96_96 : span (Z 5) 96 96 = true := @span_join (Z 5) 48 96 48 j_5_96_48 j_5_144_48
theorem j_5_192_96 : span (Z 5) 96 192 = true := @span_join (Z 5) 48 192 48 j_5_192_48 j_5_240_48
theorem j_5_288_96 : span (Z 5) 96 288 = true := @span_join (Z 5) 48 288 48 j_5_288_48 j_5_336_48
theorem j_5_0_192 : span (Z 5) 192 0 = true := @span_join (Z 5) 96 0 96 j_5_0_96 j_5_96_96
theorem j_5_192_192 : span (Z 5) 192 192 = true := @span_join (Z 5) 96 192 96 j_5_192_96 j_5_288_96
theorem j_5_0_384 : span (Z 5) 384 0 = true := @span_join (Z 5) 192 0 192 j_5_0_192 j_5_192_192
theorem z_5 : span (Z 5) 384 0 = true := j_5_0_384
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
theorem h_6_252_12 : span (Z 6) 12 252 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_264_12 : span (Z 6) 12 264 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_276_12 : span (Z 6) 12 276 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_288_12 : span (Z 6) 12 288 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_300_12 : span (Z 6) 12 300 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_312_12 : span (Z 6) 12 312 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_324_12 : span (Z 6) 12 324 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_336_12 : span (Z 6) 12 336 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_348_12 : span (Z 6) 12 348 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_360_12 : span (Z 6) 12 360 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_372_12 : span (Z 6) 12 372 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_384_12 : span (Z 6) 12 384 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_396_12 : span (Z 6) 12 396 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_408_12 : span (Z 6) 12 408 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_420_12 : span (Z 6) 12 420 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_432_12 : span (Z 6) 12 432 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_444_12 : span (Z 6) 12 444 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_456_12 : span (Z 6) 12 456 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_468_12 : span (Z 6) 12 468 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_480_12 : span (Z 6) 12 480 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_492_12 : span (Z 6) 12 492 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_504_12 : span (Z 6) 12 504 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_516_12 : span (Z 6) 12 516 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_528_12 : span (Z 6) 12 528 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_540_12 : span (Z 6) 12 540 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_552_12 : span (Z 6) 12 552 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_564_12 : span (Z 6) 12 564 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_576_12 : span (Z 6) 12 576 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_588_12 : span (Z 6) 12 588 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_600_12 : span (Z 6) 12 600 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_612_12 : span (Z 6) 12 612 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_624_12 : span (Z 6) 12 624 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_636_12 : span (Z 6) 12 636 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_648_12 : span (Z 6) 12 648 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_660_12 : span (Z 6) 12 660 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_672_12 : span (Z 6) 12 672 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_684_12 : span (Z 6) 12 684 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_696_12 : span (Z 6) 12 696 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_708_12 : span (Z 6) 12 708 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_720_12 : span (Z 6) 12 720 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_732_12 : span (Z 6) 12 732 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_744_12 : span (Z 6) 12 744 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_756_12 : span (Z 6) 12 756 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_768_12 : span (Z 6) 12 768 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_780_12 : span (Z 6) 12 780 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_792_12 : span (Z 6) 12 792 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_804_12 : span (Z 6) 12 804 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_816_12 : span (Z 6) 12 816 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_828_12 : span (Z 6) 12 828 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_840_12 : span (Z 6) 12 840 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_852_12 : span (Z 6) 12 852 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_864_12 : span (Z 6) 12 864 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_876_12 : span (Z 6) 12 876 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_888_12 : span (Z 6) 12 888 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_900_12 : span (Z 6) 12 900 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_912_12 : span (Z 6) 12 912 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_924_12 : span (Z 6) 12 924 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_936_12 : span (Z 6) 12 936 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_948_12 : span (Z 6) 12 948 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_960_12 : span (Z 6) 12 960 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_972_12 : span (Z 6) 12 972 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_984_12 : span (Z 6) 12 984 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_996_12 : span (Z 6) 12 996 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1008_12 : span (Z 6) 12 1008 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1020_12 : span (Z 6) 12 1020 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1032_12 : span (Z 6) 12 1032 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1044_12 : span (Z 6) 12 1044 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1056_12 : span (Z 6) 12 1056 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1068_12 : span (Z 6) 12 1068 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1080_12 : span (Z 6) 12 1080 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1092_12 : span (Z 6) 12 1092 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1104_12 : span (Z 6) 12 1104 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1116_12 : span (Z 6) 12 1116 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1128_12 : span (Z 6) 12 1128 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1140_12 : span (Z 6) 12 1140 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1152_12 : span (Z 6) 12 1152 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1164_12 : span (Z 6) 12 1164 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1176_12 : span (Z 6) 12 1176 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1188_12 : span (Z 6) 12 1188 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1200_12 : span (Z 6) 12 1200 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1212_12 : span (Z 6) 12 1212 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1224_12 : span (Z 6) 12 1224 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1236_12 : span (Z 6) 12 1236 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1248_12 : span (Z 6) 12 1248 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1260_12 : span (Z 6) 12 1260 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1272_12 : span (Z 6) 12 1272 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1284_12 : span (Z 6) 12 1284 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1296_12 : span (Z 6) 12 1296 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1308_12 : span (Z 6) 12 1308 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1320_12 : span (Z 6) 12 1320 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1332_12 : span (Z 6) 12 1332 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1344_12 : span (Z 6) 12 1344 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1356_12 : span (Z 6) 12 1356 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1368_12 : span (Z 6) 12 1368 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1380_12 : span (Z 6) 12 1380 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1392_12 : span (Z 6) 12 1392 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1404_12 : span (Z 6) 12 1404 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1416_12 : span (Z 6) 12 1416 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1428_12 : span (Z 6) 12 1428 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1440_12 : span (Z 6) 12 1440 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1452_12 : span (Z 6) 12 1452 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1464_12 : span (Z 6) 12 1464 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1476_12 : span (Z 6) 12 1476 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1488_12 : span (Z 6) 12 1488 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1500_12 : span (Z 6) 12 1500 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1512_12 : span (Z 6) 12 1512 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1524_12 : span (Z 6) 12 1524 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1536_12 : span (Z 6) 12 1536 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1548_12 : span (Z 6) 12 1548 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1560_12 : span (Z 6) 12 1560 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1572_12 : span (Z 6) 12 1572 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1584_12 : span (Z 6) 12 1584 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1596_12 : span (Z 6) 12 1596 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1608_12 : span (Z 6) 12 1608 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1620_12 : span (Z 6) 12 1620 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1632_12 : span (Z 6) 12 1632 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1644_12 : span (Z 6) 12 1644 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1656_12 : span (Z 6) 12 1656 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1668_9 : span (Z 6) 9 1668 = true := by decide +kernel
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
theorem j_6_240_24 : span (Z 6) 24 240 = true := @span_join (Z 6) 12 240 12 h_6_240_12 h_6_252_12
theorem j_6_264_24 : span (Z 6) 24 264 = true := @span_join (Z 6) 12 264 12 h_6_264_12 h_6_276_12
theorem j_6_288_24 : span (Z 6) 24 288 = true := @span_join (Z 6) 12 288 12 h_6_288_12 h_6_300_12
theorem j_6_312_24 : span (Z 6) 24 312 = true := @span_join (Z 6) 12 312 12 h_6_312_12 h_6_324_12
theorem j_6_336_24 : span (Z 6) 24 336 = true := @span_join (Z 6) 12 336 12 h_6_336_12 h_6_348_12
theorem j_6_360_24 : span (Z 6) 24 360 = true := @span_join (Z 6) 12 360 12 h_6_360_12 h_6_372_12
theorem j_6_384_24 : span (Z 6) 24 384 = true := @span_join (Z 6) 12 384 12 h_6_384_12 h_6_396_12
theorem j_6_408_24 : span (Z 6) 24 408 = true := @span_join (Z 6) 12 408 12 h_6_408_12 h_6_420_12
theorem j_6_432_24 : span (Z 6) 24 432 = true := @span_join (Z 6) 12 432 12 h_6_432_12 h_6_444_12
theorem j_6_456_24 : span (Z 6) 24 456 = true := @span_join (Z 6) 12 456 12 h_6_456_12 h_6_468_12
theorem j_6_480_24 : span (Z 6) 24 480 = true := @span_join (Z 6) 12 480 12 h_6_480_12 h_6_492_12
theorem j_6_504_24 : span (Z 6) 24 504 = true := @span_join (Z 6) 12 504 12 h_6_504_12 h_6_516_12
theorem j_6_528_24 : span (Z 6) 24 528 = true := @span_join (Z 6) 12 528 12 h_6_528_12 h_6_540_12
theorem j_6_552_24 : span (Z 6) 24 552 = true := @span_join (Z 6) 12 552 12 h_6_552_12 h_6_564_12
theorem j_6_576_24 : span (Z 6) 24 576 = true := @span_join (Z 6) 12 576 12 h_6_576_12 h_6_588_12
theorem j_6_600_24 : span (Z 6) 24 600 = true := @span_join (Z 6) 12 600 12 h_6_600_12 h_6_612_12
theorem j_6_624_24 : span (Z 6) 24 624 = true := @span_join (Z 6) 12 624 12 h_6_624_12 h_6_636_12
theorem j_6_648_24 : span (Z 6) 24 648 = true := @span_join (Z 6) 12 648 12 h_6_648_12 h_6_660_12
theorem j_6_672_24 : span (Z 6) 24 672 = true := @span_join (Z 6) 12 672 12 h_6_672_12 h_6_684_12
theorem j_6_696_24 : span (Z 6) 24 696 = true := @span_join (Z 6) 12 696 12 h_6_696_12 h_6_708_12
theorem j_6_720_24 : span (Z 6) 24 720 = true := @span_join (Z 6) 12 720 12 h_6_720_12 h_6_732_12
theorem j_6_744_24 : span (Z 6) 24 744 = true := @span_join (Z 6) 12 744 12 h_6_744_12 h_6_756_12
theorem j_6_768_24 : span (Z 6) 24 768 = true := @span_join (Z 6) 12 768 12 h_6_768_12 h_6_780_12
theorem j_6_792_24 : span (Z 6) 24 792 = true := @span_join (Z 6) 12 792 12 h_6_792_12 h_6_804_12
theorem j_6_816_24 : span (Z 6) 24 816 = true := @span_join (Z 6) 12 816 12 h_6_816_12 h_6_828_12
theorem j_6_840_24 : span (Z 6) 24 840 = true := @span_join (Z 6) 12 840 12 h_6_840_12 h_6_852_12
theorem j_6_864_24 : span (Z 6) 24 864 = true := @span_join (Z 6) 12 864 12 h_6_864_12 h_6_876_12
theorem j_6_888_24 : span (Z 6) 24 888 = true := @span_join (Z 6) 12 888 12 h_6_888_12 h_6_900_12
theorem j_6_912_24 : span (Z 6) 24 912 = true := @span_join (Z 6) 12 912 12 h_6_912_12 h_6_924_12
theorem j_6_936_24 : span (Z 6) 24 936 = true := @span_join (Z 6) 12 936 12 h_6_936_12 h_6_948_12
theorem j_6_960_24 : span (Z 6) 24 960 = true := @span_join (Z 6) 12 960 12 h_6_960_12 h_6_972_12
theorem j_6_984_24 : span (Z 6) 24 984 = true := @span_join (Z 6) 12 984 12 h_6_984_12 h_6_996_12
theorem j_6_1008_24 : span (Z 6) 24 1008 = true := @span_join (Z 6) 12 1008 12 h_6_1008_12 h_6_1020_12
theorem j_6_1032_24 : span (Z 6) 24 1032 = true := @span_join (Z 6) 12 1032 12 h_6_1032_12 h_6_1044_12
theorem j_6_1056_24 : span (Z 6) 24 1056 = true := @span_join (Z 6) 12 1056 12 h_6_1056_12 h_6_1068_12
theorem j_6_1080_24 : span (Z 6) 24 1080 = true := @span_join (Z 6) 12 1080 12 h_6_1080_12 h_6_1092_12
theorem j_6_1104_24 : span (Z 6) 24 1104 = true := @span_join (Z 6) 12 1104 12 h_6_1104_12 h_6_1116_12
theorem j_6_1128_24 : span (Z 6) 24 1128 = true := @span_join (Z 6) 12 1128 12 h_6_1128_12 h_6_1140_12
theorem j_6_1152_24 : span (Z 6) 24 1152 = true := @span_join (Z 6) 12 1152 12 h_6_1152_12 h_6_1164_12
theorem j_6_1176_24 : span (Z 6) 24 1176 = true := @span_join (Z 6) 12 1176 12 h_6_1176_12 h_6_1188_12
theorem j_6_1200_24 : span (Z 6) 24 1200 = true := @span_join (Z 6) 12 1200 12 h_6_1200_12 h_6_1212_12
theorem j_6_1224_24 : span (Z 6) 24 1224 = true := @span_join (Z 6) 12 1224 12 h_6_1224_12 h_6_1236_12
theorem j_6_1248_24 : span (Z 6) 24 1248 = true := @span_join (Z 6) 12 1248 12 h_6_1248_12 h_6_1260_12
theorem j_6_1272_24 : span (Z 6) 24 1272 = true := @span_join (Z 6) 12 1272 12 h_6_1272_12 h_6_1284_12
theorem j_6_1296_24 : span (Z 6) 24 1296 = true := @span_join (Z 6) 12 1296 12 h_6_1296_12 h_6_1308_12
theorem j_6_1320_24 : span (Z 6) 24 1320 = true := @span_join (Z 6) 12 1320 12 h_6_1320_12 h_6_1332_12
theorem j_6_1344_24 : span (Z 6) 24 1344 = true := @span_join (Z 6) 12 1344 12 h_6_1344_12 h_6_1356_12
theorem j_6_1368_24 : span (Z 6) 24 1368 = true := @span_join (Z 6) 12 1368 12 h_6_1368_12 h_6_1380_12
theorem j_6_1392_24 : span (Z 6) 24 1392 = true := @span_join (Z 6) 12 1392 12 h_6_1392_12 h_6_1404_12
theorem j_6_1416_24 : span (Z 6) 24 1416 = true := @span_join (Z 6) 12 1416 12 h_6_1416_12 h_6_1428_12
theorem j_6_1440_24 : span (Z 6) 24 1440 = true := @span_join (Z 6) 12 1440 12 h_6_1440_12 h_6_1452_12
theorem j_6_1464_24 : span (Z 6) 24 1464 = true := @span_join (Z 6) 12 1464 12 h_6_1464_12 h_6_1476_12
theorem j_6_1488_24 : span (Z 6) 24 1488 = true := @span_join (Z 6) 12 1488 12 h_6_1488_12 h_6_1500_12
theorem j_6_1512_24 : span (Z 6) 24 1512 = true := @span_join (Z 6) 12 1512 12 h_6_1512_12 h_6_1524_12
theorem j_6_1536_24 : span (Z 6) 24 1536 = true := @span_join (Z 6) 12 1536 12 h_6_1536_12 h_6_1548_12
theorem j_6_1560_24 : span (Z 6) 24 1560 = true := @span_join (Z 6) 12 1560 12 h_6_1560_12 h_6_1572_12
theorem j_6_1584_24 : span (Z 6) 24 1584 = true := @span_join (Z 6) 12 1584 12 h_6_1584_12 h_6_1596_12
theorem j_6_1608_24 : span (Z 6) 24 1608 = true := @span_join (Z 6) 12 1608 12 h_6_1608_12 h_6_1620_12
theorem j_6_1632_24 : span (Z 6) 24 1632 = true := @span_join (Z 6) 12 1632 12 h_6_1632_12 h_6_1644_12
theorem j_6_1656_21 : span (Z 6) 21 1656 = true := @span_join (Z 6) 12 1656 9 h_6_1656_12 h_6_1668_9
theorem j_6_0_48 : span (Z 6) 48 0 = true := @span_join (Z 6) 24 0 24 j_6_0_24 j_6_24_24
theorem j_6_48_48 : span (Z 6) 48 48 = true := @span_join (Z 6) 24 48 24 j_6_48_24 j_6_72_24
theorem j_6_96_48 : span (Z 6) 48 96 = true := @span_join (Z 6) 24 96 24 j_6_96_24 j_6_120_24
theorem j_6_144_48 : span (Z 6) 48 144 = true := @span_join (Z 6) 24 144 24 j_6_144_24 j_6_168_24
theorem j_6_192_48 : span (Z 6) 48 192 = true := @span_join (Z 6) 24 192 24 j_6_192_24 j_6_216_24
theorem j_6_240_48 : span (Z 6) 48 240 = true := @span_join (Z 6) 24 240 24 j_6_240_24 j_6_264_24
theorem j_6_288_48 : span (Z 6) 48 288 = true := @span_join (Z 6) 24 288 24 j_6_288_24 j_6_312_24
theorem j_6_336_48 : span (Z 6) 48 336 = true := @span_join (Z 6) 24 336 24 j_6_336_24 j_6_360_24
theorem j_6_384_48 : span (Z 6) 48 384 = true := @span_join (Z 6) 24 384 24 j_6_384_24 j_6_408_24
theorem j_6_432_48 : span (Z 6) 48 432 = true := @span_join (Z 6) 24 432 24 j_6_432_24 j_6_456_24
theorem j_6_480_48 : span (Z 6) 48 480 = true := @span_join (Z 6) 24 480 24 j_6_480_24 j_6_504_24
theorem j_6_528_48 : span (Z 6) 48 528 = true := @span_join (Z 6) 24 528 24 j_6_528_24 j_6_552_24
theorem j_6_576_48 : span (Z 6) 48 576 = true := @span_join (Z 6) 24 576 24 j_6_576_24 j_6_600_24
theorem j_6_624_48 : span (Z 6) 48 624 = true := @span_join (Z 6) 24 624 24 j_6_624_24 j_6_648_24
theorem j_6_672_48 : span (Z 6) 48 672 = true := @span_join (Z 6) 24 672 24 j_6_672_24 j_6_696_24
theorem j_6_720_48 : span (Z 6) 48 720 = true := @span_join (Z 6) 24 720 24 j_6_720_24 j_6_744_24
theorem j_6_768_48 : span (Z 6) 48 768 = true := @span_join (Z 6) 24 768 24 j_6_768_24 j_6_792_24
theorem j_6_816_48 : span (Z 6) 48 816 = true := @span_join (Z 6) 24 816 24 j_6_816_24 j_6_840_24
theorem j_6_864_48 : span (Z 6) 48 864 = true := @span_join (Z 6) 24 864 24 j_6_864_24 j_6_888_24
theorem j_6_912_48 : span (Z 6) 48 912 = true := @span_join (Z 6) 24 912 24 j_6_912_24 j_6_936_24
theorem j_6_960_48 : span (Z 6) 48 960 = true := @span_join (Z 6) 24 960 24 j_6_960_24 j_6_984_24
theorem j_6_1008_48 : span (Z 6) 48 1008 = true := @span_join (Z 6) 24 1008 24 j_6_1008_24 j_6_1032_24
theorem j_6_1056_48 : span (Z 6) 48 1056 = true := @span_join (Z 6) 24 1056 24 j_6_1056_24 j_6_1080_24
theorem j_6_1104_48 : span (Z 6) 48 1104 = true := @span_join (Z 6) 24 1104 24 j_6_1104_24 j_6_1128_24
theorem j_6_1152_48 : span (Z 6) 48 1152 = true := @span_join (Z 6) 24 1152 24 j_6_1152_24 j_6_1176_24
theorem j_6_1200_48 : span (Z 6) 48 1200 = true := @span_join (Z 6) 24 1200 24 j_6_1200_24 j_6_1224_24
theorem j_6_1248_48 : span (Z 6) 48 1248 = true := @span_join (Z 6) 24 1248 24 j_6_1248_24 j_6_1272_24
theorem j_6_1296_48 : span (Z 6) 48 1296 = true := @span_join (Z 6) 24 1296 24 j_6_1296_24 j_6_1320_24
theorem j_6_1344_48 : span (Z 6) 48 1344 = true := @span_join (Z 6) 24 1344 24 j_6_1344_24 j_6_1368_24
theorem j_6_1392_48 : span (Z 6) 48 1392 = true := @span_join (Z 6) 24 1392 24 j_6_1392_24 j_6_1416_24
theorem j_6_1440_48 : span (Z 6) 48 1440 = true := @span_join (Z 6) 24 1440 24 j_6_1440_24 j_6_1464_24
theorem j_6_1488_48 : span (Z 6) 48 1488 = true := @span_join (Z 6) 24 1488 24 j_6_1488_24 j_6_1512_24
theorem j_6_1536_48 : span (Z 6) 48 1536 = true := @span_join (Z 6) 24 1536 24 j_6_1536_24 j_6_1560_24
theorem j_6_1584_48 : span (Z 6) 48 1584 = true := @span_join (Z 6) 24 1584 24 j_6_1584_24 j_6_1608_24
theorem j_6_1632_45 : span (Z 6) 45 1632 = true := @span_join (Z 6) 24 1632 21 j_6_1632_24 j_6_1656_21
theorem j_6_0_96 : span (Z 6) 96 0 = true := @span_join (Z 6) 48 0 48 j_6_0_48 j_6_48_48
theorem j_6_96_96 : span (Z 6) 96 96 = true := @span_join (Z 6) 48 96 48 j_6_96_48 j_6_144_48
theorem j_6_192_96 : span (Z 6) 96 192 = true := @span_join (Z 6) 48 192 48 j_6_192_48 j_6_240_48
theorem j_6_288_96 : span (Z 6) 96 288 = true := @span_join (Z 6) 48 288 48 j_6_288_48 j_6_336_48
theorem j_6_384_96 : span (Z 6) 96 384 = true := @span_join (Z 6) 48 384 48 j_6_384_48 j_6_432_48
theorem j_6_480_96 : span (Z 6) 96 480 = true := @span_join (Z 6) 48 480 48 j_6_480_48 j_6_528_48
theorem j_6_576_96 : span (Z 6) 96 576 = true := @span_join (Z 6) 48 576 48 j_6_576_48 j_6_624_48
theorem j_6_672_96 : span (Z 6) 96 672 = true := @span_join (Z 6) 48 672 48 j_6_672_48 j_6_720_48
theorem j_6_768_96 : span (Z 6) 96 768 = true := @span_join (Z 6) 48 768 48 j_6_768_48 j_6_816_48
theorem j_6_864_96 : span (Z 6) 96 864 = true := @span_join (Z 6) 48 864 48 j_6_864_48 j_6_912_48
theorem j_6_960_96 : span (Z 6) 96 960 = true := @span_join (Z 6) 48 960 48 j_6_960_48 j_6_1008_48
theorem j_6_1056_96 : span (Z 6) 96 1056 = true := @span_join (Z 6) 48 1056 48 j_6_1056_48 j_6_1104_48
theorem j_6_1152_96 : span (Z 6) 96 1152 = true := @span_join (Z 6) 48 1152 48 j_6_1152_48 j_6_1200_48
theorem j_6_1248_96 : span (Z 6) 96 1248 = true := @span_join (Z 6) 48 1248 48 j_6_1248_48 j_6_1296_48
theorem j_6_1344_96 : span (Z 6) 96 1344 = true := @span_join (Z 6) 48 1344 48 j_6_1344_48 j_6_1392_48
theorem j_6_1440_96 : span (Z 6) 96 1440 = true := @span_join (Z 6) 48 1440 48 j_6_1440_48 j_6_1488_48
theorem j_6_1536_96 : span (Z 6) 96 1536 = true := @span_join (Z 6) 48 1536 48 j_6_1536_48 j_6_1584_48
theorem j_6_0_192 : span (Z 6) 192 0 = true := @span_join (Z 6) 96 0 96 j_6_0_96 j_6_96_96
theorem j_6_192_192 : span (Z 6) 192 192 = true := @span_join (Z 6) 96 192 96 j_6_192_96 j_6_288_96
theorem j_6_384_192 : span (Z 6) 192 384 = true := @span_join (Z 6) 96 384 96 j_6_384_96 j_6_480_96
theorem j_6_576_192 : span (Z 6) 192 576 = true := @span_join (Z 6) 96 576 96 j_6_576_96 j_6_672_96
theorem j_6_768_192 : span (Z 6) 192 768 = true := @span_join (Z 6) 96 768 96 j_6_768_96 j_6_864_96
theorem j_6_960_192 : span (Z 6) 192 960 = true := @span_join (Z 6) 96 960 96 j_6_960_96 j_6_1056_96
theorem j_6_1152_192 : span (Z 6) 192 1152 = true := @span_join (Z 6) 96 1152 96 j_6_1152_96 j_6_1248_96
theorem j_6_1344_192 : span (Z 6) 192 1344 = true := @span_join (Z 6) 96 1344 96 j_6_1344_96 j_6_1440_96
theorem j_6_1536_141 : span (Z 6) 141 1536 = true := @span_join (Z 6) 96 1536 45 j_6_1536_96 j_6_1632_45
theorem j_6_0_384 : span (Z 6) 384 0 = true := @span_join (Z 6) 192 0 192 j_6_0_192 j_6_192_192
theorem j_6_384_384 : span (Z 6) 384 384 = true := @span_join (Z 6) 192 384 192 j_6_384_192 j_6_576_192
theorem j_6_768_384 : span (Z 6) 384 768 = true := @span_join (Z 6) 192 768 192 j_6_768_192 j_6_960_192
theorem j_6_1152_384 : span (Z 6) 384 1152 = true := @span_join (Z 6) 192 1152 192 j_6_1152_192 j_6_1344_192
theorem j_6_0_768 : span (Z 6) 768 0 = true := @span_join (Z 6) 384 0 384 j_6_0_384 j_6_384_384
theorem j_6_768_768 : span (Z 6) 768 768 = true := @span_join (Z 6) 384 768 384 j_6_768_384 j_6_1152_384
theorem j_6_0_1536 : span (Z 6) 1536 0 = true := @span_join (Z 6) 768 0 768 j_6_0_768 j_6_768_768
theorem j_6_0_1677 : span (Z 6) 1677 0 = true := @span_join (Z 6) 1536 0 141 j_6_0_1536 j_6_1536_141
theorem z_6 : span (Z 6) 1677 0 = true := j_6_0_1677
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
theorem h_7_288_12 : span (Z 7) 12 288 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_300_12 : span (Z 7) 12 300 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_312_12 : span (Z 7) 12 312 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_324_12 : span (Z 7) 12 324 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_336_12 : span (Z 7) 12 336 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_348_12 : span (Z 7) 12 348 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_360_12 : span (Z 7) 12 360 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_372_12 : span (Z 7) 12 372 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_384_12 : span (Z 7) 12 384 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_396_12 : span (Z 7) 12 396 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_408_12 : span (Z 7) 12 408 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_420_12 : span (Z 7) 12 420 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_432_12 : span (Z 7) 12 432 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_444_12 : span (Z 7) 12 444 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_456_12 : span (Z 7) 12 456 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_468_12 : span (Z 7) 12 468 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_480_12 : span (Z 7) 12 480 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_492_12 : span (Z 7) 12 492 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_504_12 : span (Z 7) 12 504 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_516_12 : span (Z 7) 12 516 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_528_12 : span (Z 7) 12 528 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_540_12 : span (Z 7) 12 540 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_552_12 : span (Z 7) 12 552 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_564_12 : span (Z 7) 12 564 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_576_12 : span (Z 7) 12 576 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_588_12 : span (Z 7) 12 588 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_600_12 : span (Z 7) 12 600 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_612_12 : span (Z 7) 12 612 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_624_12 : span (Z 7) 12 624 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_636_12 : span (Z 7) 12 636 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_648_12 : span (Z 7) 12 648 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_660_12 : span (Z 7) 12 660 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_672_12 : span (Z 7) 12 672 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_684_12 : span (Z 7) 12 684 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_696_12 : span (Z 7) 12 696 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_708_12 : span (Z 7) 12 708 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_720_12 : span (Z 7) 12 720 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_732_12 : span (Z 7) 12 732 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_744_12 : span (Z 7) 12 744 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_756_12 : span (Z 7) 12 756 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_768_12 : span (Z 7) 12 768 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_780_12 : span (Z 7) 12 780 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_792_12 : span (Z 7) 12 792 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_804_12 : span (Z 7) 12 804 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_816_12 : span (Z 7) 12 816 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_828_12 : span (Z 7) 12 828 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_840_12 : span (Z 7) 12 840 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_852_12 : span (Z 7) 12 852 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_864_12 : span (Z 7) 12 864 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_876_12 : span (Z 7) 12 876 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_888_12 : span (Z 7) 12 888 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_900_12 : span (Z 7) 12 900 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_912_12 : span (Z 7) 12 912 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_924_12 : span (Z 7) 12 924 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_936_12 : span (Z 7) 12 936 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_948_12 : span (Z 7) 12 948 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_960_12 : span (Z 7) 12 960 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_972_12 : span (Z 7) 12 972 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_984_12 : span (Z 7) 12 984 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_996_12 : span (Z 7) 12 996 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1008_12 : span (Z 7) 12 1008 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1020_12 : span (Z 7) 12 1020 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1032_12 : span (Z 7) 12 1032 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1044_12 : span (Z 7) 12 1044 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1056_12 : span (Z 7) 12 1056 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1068_12 : span (Z 7) 12 1068 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1080_12 : span (Z 7) 12 1080 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1092_12 : span (Z 7) 12 1092 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1104_12 : span (Z 7) 12 1104 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1116_12 : span (Z 7) 12 1116 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1128_12 : span (Z 7) 12 1128 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1140_12 : span (Z 7) 12 1140 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1152_12 : span (Z 7) 12 1152 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1164_12 : span (Z 7) 12 1164 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1176_11 : span (Z 7) 11 1176 = true := by decide +kernel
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
theorem j_7_288_24 : span (Z 7) 24 288 = true := @span_join (Z 7) 12 288 12 h_7_288_12 h_7_300_12
theorem j_7_312_24 : span (Z 7) 24 312 = true := @span_join (Z 7) 12 312 12 h_7_312_12 h_7_324_12
theorem j_7_336_24 : span (Z 7) 24 336 = true := @span_join (Z 7) 12 336 12 h_7_336_12 h_7_348_12
theorem j_7_360_24 : span (Z 7) 24 360 = true := @span_join (Z 7) 12 360 12 h_7_360_12 h_7_372_12
theorem j_7_384_24 : span (Z 7) 24 384 = true := @span_join (Z 7) 12 384 12 h_7_384_12 h_7_396_12
theorem j_7_408_24 : span (Z 7) 24 408 = true := @span_join (Z 7) 12 408 12 h_7_408_12 h_7_420_12
theorem j_7_432_24 : span (Z 7) 24 432 = true := @span_join (Z 7) 12 432 12 h_7_432_12 h_7_444_12
theorem j_7_456_24 : span (Z 7) 24 456 = true := @span_join (Z 7) 12 456 12 h_7_456_12 h_7_468_12
theorem j_7_480_24 : span (Z 7) 24 480 = true := @span_join (Z 7) 12 480 12 h_7_480_12 h_7_492_12
theorem j_7_504_24 : span (Z 7) 24 504 = true := @span_join (Z 7) 12 504 12 h_7_504_12 h_7_516_12
theorem j_7_528_24 : span (Z 7) 24 528 = true := @span_join (Z 7) 12 528 12 h_7_528_12 h_7_540_12
theorem j_7_552_24 : span (Z 7) 24 552 = true := @span_join (Z 7) 12 552 12 h_7_552_12 h_7_564_12
theorem j_7_576_24 : span (Z 7) 24 576 = true := @span_join (Z 7) 12 576 12 h_7_576_12 h_7_588_12
theorem j_7_600_24 : span (Z 7) 24 600 = true := @span_join (Z 7) 12 600 12 h_7_600_12 h_7_612_12
theorem j_7_624_24 : span (Z 7) 24 624 = true := @span_join (Z 7) 12 624 12 h_7_624_12 h_7_636_12
theorem j_7_648_24 : span (Z 7) 24 648 = true := @span_join (Z 7) 12 648 12 h_7_648_12 h_7_660_12
theorem j_7_672_24 : span (Z 7) 24 672 = true := @span_join (Z 7) 12 672 12 h_7_672_12 h_7_684_12
theorem j_7_696_24 : span (Z 7) 24 696 = true := @span_join (Z 7) 12 696 12 h_7_696_12 h_7_708_12
theorem j_7_720_24 : span (Z 7) 24 720 = true := @span_join (Z 7) 12 720 12 h_7_720_12 h_7_732_12
theorem j_7_744_24 : span (Z 7) 24 744 = true := @span_join (Z 7) 12 744 12 h_7_744_12 h_7_756_12
theorem j_7_768_24 : span (Z 7) 24 768 = true := @span_join (Z 7) 12 768 12 h_7_768_12 h_7_780_12
theorem j_7_792_24 : span (Z 7) 24 792 = true := @span_join (Z 7) 12 792 12 h_7_792_12 h_7_804_12
theorem j_7_816_24 : span (Z 7) 24 816 = true := @span_join (Z 7) 12 816 12 h_7_816_12 h_7_828_12
theorem j_7_840_24 : span (Z 7) 24 840 = true := @span_join (Z 7) 12 840 12 h_7_840_12 h_7_852_12
theorem j_7_864_24 : span (Z 7) 24 864 = true := @span_join (Z 7) 12 864 12 h_7_864_12 h_7_876_12
theorem j_7_888_24 : span (Z 7) 24 888 = true := @span_join (Z 7) 12 888 12 h_7_888_12 h_7_900_12
theorem j_7_912_24 : span (Z 7) 24 912 = true := @span_join (Z 7) 12 912 12 h_7_912_12 h_7_924_12
theorem j_7_936_24 : span (Z 7) 24 936 = true := @span_join (Z 7) 12 936 12 h_7_936_12 h_7_948_12
theorem j_7_960_24 : span (Z 7) 24 960 = true := @span_join (Z 7) 12 960 12 h_7_960_12 h_7_972_12
theorem j_7_984_24 : span (Z 7) 24 984 = true := @span_join (Z 7) 12 984 12 h_7_984_12 h_7_996_12
theorem j_7_1008_24 : span (Z 7) 24 1008 = true := @span_join (Z 7) 12 1008 12 h_7_1008_12 h_7_1020_12
theorem j_7_1032_24 : span (Z 7) 24 1032 = true := @span_join (Z 7) 12 1032 12 h_7_1032_12 h_7_1044_12
theorem j_7_1056_24 : span (Z 7) 24 1056 = true := @span_join (Z 7) 12 1056 12 h_7_1056_12 h_7_1068_12
theorem j_7_1080_24 : span (Z 7) 24 1080 = true := @span_join (Z 7) 12 1080 12 h_7_1080_12 h_7_1092_12
theorem j_7_1104_24 : span (Z 7) 24 1104 = true := @span_join (Z 7) 12 1104 12 h_7_1104_12 h_7_1116_12
theorem j_7_1128_24 : span (Z 7) 24 1128 = true := @span_join (Z 7) 12 1128 12 h_7_1128_12 h_7_1140_12
theorem j_7_1152_24 : span (Z 7) 24 1152 = true := @span_join (Z 7) 12 1152 12 h_7_1152_12 h_7_1164_12
theorem j_7_0_48 : span (Z 7) 48 0 = true := @span_join (Z 7) 24 0 24 j_7_0_24 j_7_24_24
theorem j_7_48_48 : span (Z 7) 48 48 = true := @span_join (Z 7) 24 48 24 j_7_48_24 j_7_72_24
theorem j_7_96_48 : span (Z 7) 48 96 = true := @span_join (Z 7) 24 96 24 j_7_96_24 j_7_120_24
theorem j_7_144_48 : span (Z 7) 48 144 = true := @span_join (Z 7) 24 144 24 j_7_144_24 j_7_168_24
theorem j_7_192_48 : span (Z 7) 48 192 = true := @span_join (Z 7) 24 192 24 j_7_192_24 j_7_216_24
theorem j_7_240_48 : span (Z 7) 48 240 = true := @span_join (Z 7) 24 240 24 j_7_240_24 j_7_264_24
theorem j_7_288_48 : span (Z 7) 48 288 = true := @span_join (Z 7) 24 288 24 j_7_288_24 j_7_312_24
theorem j_7_336_48 : span (Z 7) 48 336 = true := @span_join (Z 7) 24 336 24 j_7_336_24 j_7_360_24
theorem j_7_384_48 : span (Z 7) 48 384 = true := @span_join (Z 7) 24 384 24 j_7_384_24 j_7_408_24
theorem j_7_432_48 : span (Z 7) 48 432 = true := @span_join (Z 7) 24 432 24 j_7_432_24 j_7_456_24
theorem j_7_480_48 : span (Z 7) 48 480 = true := @span_join (Z 7) 24 480 24 j_7_480_24 j_7_504_24
theorem j_7_528_48 : span (Z 7) 48 528 = true := @span_join (Z 7) 24 528 24 j_7_528_24 j_7_552_24
theorem j_7_576_48 : span (Z 7) 48 576 = true := @span_join (Z 7) 24 576 24 j_7_576_24 j_7_600_24
theorem j_7_624_48 : span (Z 7) 48 624 = true := @span_join (Z 7) 24 624 24 j_7_624_24 j_7_648_24
theorem j_7_672_48 : span (Z 7) 48 672 = true := @span_join (Z 7) 24 672 24 j_7_672_24 j_7_696_24
theorem j_7_720_48 : span (Z 7) 48 720 = true := @span_join (Z 7) 24 720 24 j_7_720_24 j_7_744_24
theorem j_7_768_48 : span (Z 7) 48 768 = true := @span_join (Z 7) 24 768 24 j_7_768_24 j_7_792_24
theorem j_7_816_48 : span (Z 7) 48 816 = true := @span_join (Z 7) 24 816 24 j_7_816_24 j_7_840_24
theorem j_7_864_48 : span (Z 7) 48 864 = true := @span_join (Z 7) 24 864 24 j_7_864_24 j_7_888_24
theorem j_7_912_48 : span (Z 7) 48 912 = true := @span_join (Z 7) 24 912 24 j_7_912_24 j_7_936_24
theorem j_7_960_48 : span (Z 7) 48 960 = true := @span_join (Z 7) 24 960 24 j_7_960_24 j_7_984_24
theorem j_7_1008_48 : span (Z 7) 48 1008 = true := @span_join (Z 7) 24 1008 24 j_7_1008_24 j_7_1032_24
theorem j_7_1056_48 : span (Z 7) 48 1056 = true := @span_join (Z 7) 24 1056 24 j_7_1056_24 j_7_1080_24
theorem j_7_1104_48 : span (Z 7) 48 1104 = true := @span_join (Z 7) 24 1104 24 j_7_1104_24 j_7_1128_24
theorem j_7_1152_35 : span (Z 7) 35 1152 = true := @span_join (Z 7) 24 1152 11 j_7_1152_24 h_7_1176_11
theorem j_7_0_96 : span (Z 7) 96 0 = true := @span_join (Z 7) 48 0 48 j_7_0_48 j_7_48_48
theorem j_7_96_96 : span (Z 7) 96 96 = true := @span_join (Z 7) 48 96 48 j_7_96_48 j_7_144_48
theorem j_7_192_96 : span (Z 7) 96 192 = true := @span_join (Z 7) 48 192 48 j_7_192_48 j_7_240_48
theorem j_7_288_96 : span (Z 7) 96 288 = true := @span_join (Z 7) 48 288 48 j_7_288_48 j_7_336_48
theorem j_7_384_96 : span (Z 7) 96 384 = true := @span_join (Z 7) 48 384 48 j_7_384_48 j_7_432_48
theorem j_7_480_96 : span (Z 7) 96 480 = true := @span_join (Z 7) 48 480 48 j_7_480_48 j_7_528_48
theorem j_7_576_96 : span (Z 7) 96 576 = true := @span_join (Z 7) 48 576 48 j_7_576_48 j_7_624_48
theorem j_7_672_96 : span (Z 7) 96 672 = true := @span_join (Z 7) 48 672 48 j_7_672_48 j_7_720_48
theorem j_7_768_96 : span (Z 7) 96 768 = true := @span_join (Z 7) 48 768 48 j_7_768_48 j_7_816_48
theorem j_7_864_96 : span (Z 7) 96 864 = true := @span_join (Z 7) 48 864 48 j_7_864_48 j_7_912_48
theorem j_7_960_96 : span (Z 7) 96 960 = true := @span_join (Z 7) 48 960 48 j_7_960_48 j_7_1008_48
theorem j_7_1056_96 : span (Z 7) 96 1056 = true := @span_join (Z 7) 48 1056 48 j_7_1056_48 j_7_1104_48
theorem j_7_0_192 : span (Z 7) 192 0 = true := @span_join (Z 7) 96 0 96 j_7_0_96 j_7_96_96
theorem j_7_192_192 : span (Z 7) 192 192 = true := @span_join (Z 7) 96 192 96 j_7_192_96 j_7_288_96
theorem j_7_384_192 : span (Z 7) 192 384 = true := @span_join (Z 7) 96 384 96 j_7_384_96 j_7_480_96
theorem j_7_576_192 : span (Z 7) 192 576 = true := @span_join (Z 7) 96 576 96 j_7_576_96 j_7_672_96
theorem j_7_768_192 : span (Z 7) 192 768 = true := @span_join (Z 7) 96 768 96 j_7_768_96 j_7_864_96
theorem j_7_960_192 : span (Z 7) 192 960 = true := @span_join (Z 7) 96 960 96 j_7_960_96 j_7_1056_96
theorem j_7_0_384 : span (Z 7) 384 0 = true := @span_join (Z 7) 192 0 192 j_7_0_192 j_7_192_192
theorem j_7_384_384 : span (Z 7) 384 384 = true := @span_join (Z 7) 192 384 192 j_7_384_192 j_7_576_192
theorem j_7_768_384 : span (Z 7) 384 768 = true := @span_join (Z 7) 192 768 192 j_7_768_192 j_7_960_192
theorem j_7_0_768 : span (Z 7) 768 0 = true := @span_join (Z 7) 384 0 384 j_7_0_384 j_7_384_384
theorem j_7_768_419 : span (Z 7) 419 768 = true := @span_join (Z 7) 384 768 35 j_7_768_384 j_7_1152_35
theorem j_7_0_1187 : span (Z 7) 1187 0 = true := @span_join (Z 7) 768 0 419 j_7_0_768 j_7_768_419
theorem z_7 : span (Z 7) 1187 0 = true := j_7_0_1187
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
theorem h_8_60_10 : span (Z 8) 10 60 = true := by decide +kernel
theorem j_8_0_24 : span (Z 8) 24 0 = true := @span_join (Z 8) 12 0 12 h_8_0_12 h_8_12_12
theorem j_8_24_24 : span (Z 8) 24 24 = true := @span_join (Z 8) 12 24 12 h_8_24_12 h_8_36_12
theorem j_8_48_22 : span (Z 8) 22 48 = true := @span_join (Z 8) 12 48 10 h_8_48_12 h_8_60_10
theorem j_8_0_48 : span (Z 8) 48 0 = true := @span_join (Z 8) 24 0 24 j_8_0_24 j_8_24_24
theorem j_8_0_70 : span (Z 8) 70 0 = true := @span_join (Z 8) 48 0 22 j_8_0_48 j_8_48_22
theorem z_8 : span (Z 8) 70 0 = true := j_8_0_70
set_option maxRecDepth 1000000 in
theorem h_9_0_1 : span (Z 9) 1 0 = true := by decide +kernel
theorem z_9 : span (Z 9) 1 0 = true := h_9_0_1

set_option maxRecDepth 1000000 in
theorem lower : ∀ t : ℕ, HasCircuitSize 7 fT t → 10 ≤ t := by
  refine prove_base 7 108 9 fT rowsT xsT poolT NN NB HB HT PT
    ⟨fun i => (6 : ℕ).testBit i.val, fun i => (70 : ℕ).testBit i.val, by decide +kernel⟩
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

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 13]⟩], 16⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (bigNat_0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_104639__k10

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_104639__k10 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366919948281218891645701161222144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366919948281218891645701161222144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_104639__k10.upper, PEqualNP.Outside.V_meta_104639__k10.lower⟩
