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
namespace PEqualNP.Outside.V_meta_94827__k10
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (0x1155135715551757) 64) 0x1155135715551f5f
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
def rowsT : List ℕ := [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124, 0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 16, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 50, 52, 54, 56, 60, 64, 65, 66, 68, 70, 72, 73, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 118, 120, 124]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0x108010804200a, 0x2804200420108028, 0xa0108010804200a2, 0x804200420108028a, 0x108010804200a28, 0x4200420108028a0, 0x108010804200a280, 0x4200420108028a01, 0x8010804200a2804, 0x200420108028a010, 0x8010804200a28042, 0x420108028a0108, 0x10804200a280420, 0x420108028a01080, 0x10804200a2804200, 0x420108028a010801, 0x804200a28042004, 0x20108028a0108010, 0x804200a280420042, 0x108028a01080108, 0x4200a2804200420, 0x108028a010801080, 0x4200a28042004201, 0x8028a0108010804, 0x200a280420042010, 0x8028a01080108042, 0xa2804200420108, 0x28a010801080420, 0xa28042004201080, 0x28a0108010804200, 0xa280420042010802, 0x8a0108010804200a, 0x2804200420108028, 0xa0108010804200a2, 0x804200420108028a, 0x108010804200a28, 0x4200420108028a0, 0x108010804200a280, 0x4200420108028a01, 0x8010804200a2804, 0x200420108028a010, 0x8010804200a28042, 0x420108028a0108, 0x10804200a280420, 0x420108028a01080, 0x10804200a2804200, 0x420108028a010801, 0x804200a28042004, 0x20108028a0108010, 0x804200a280420042, 0x108028a01080108, 0x4200a2804200420, 0x108028a010801080, 0x4200a28042004201, 0x8028a0108010804, 0x200a280420042010, 0x8028a01080108042, 0xa2804200420108, 0x28a010801080420, 0xa28042004201080, 0x28a0108010804200, 0xa280420042010802, 0x8a0108010804200a, 0x2804200420108028, 0xafffffffffffffff, 0xc000000000000000, 0xffffffffffffffff, 0xfffffffffffffff0, 0x3f, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffc0000, 0xfffff, 0xffffffffffffffff, 0xffffffffff000000, 0x3ffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffc00000000, 0xfffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfff0000000000000, 0x3fffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffffffc, 0xf, 0xffffffffffffffff, 0xffffffffffffff00, 0x3ff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffc00000, 0xffffff, 0xffffffffffffffff, 0xfffffffff0000000, 0x3fffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffc000000000, 0xffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xff00000000000000, 0x3ffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff], fw [0x28515250a1454c, 0xb0a1454942851532, 0xc28515250a1454cb, 0xa1454942851532c, 0x28515250a1454cb0, 0xa1454942851532c2, 0x8515250a1454cb0a, 0x1454942851532c28, 0x515250a1454cb0a1, 0x454942851532c285, 0x15250a1454cb0a14, 0x54942851532c2851, 0x5250a1454cb0a145, 0x4942851532c28515, 0x250a1454cb0a1454, 0x942851532c285152, 0x50a1454cb0a14549, 0x42851532c2851525, 0xa1454cb0a145494, 0x2851532c28515250, 0xa1454cb0a1454942, 0x851532c28515250a, 0x1454cb0a14549428, 0x51532c28515250a1, 0x454cb0a145494285, 0x1532c28515250a14, 0x54cb0a1454942851, 0x532c28515250a145, 0x4cb0a14549428515, 0x32c28515250a1454, 0xcb0a145494285153, 0x2c28515250a1454c, 0xb0a1454942851532, 0xc28515250a1454cb, 0xa1454942851532c, 0x28515250a1454cb0, 0xa1454942851532c2, 0x8515250a1454cb0a, 0x1454942851532c28, 0x515250a1454cb0a1, 0x454942851532c285, 0x15250a1454cb0a14, 0x54942851532c2851, 0x5250a1454cb0a145, 0x4942851532c28515, 0x250a1454cb0a1454, 0x942851532c285152, 0x50a1454cb0a14549, 0x42851532c2851525, 0xa1454cb0a145494, 0x2851532c28515250, 0xa1454cb0a1454942, 0x851532c28515250a, 0x1454cb0a14549428, 0x51532c28515250a1, 0x454cb0a145494285, 0x1532c28515250a14, 0x54cb0a1454942851, 0x532c28515250a145, 0x4cb0a14549428515, 0x32c28515250a1454, 0xcb0a145494285153, 0x2c28515250a1454c, 0xb0a1454942851532, 0xcfffffffffffffff, 0xffffffffffffffff, 0x3, 0xffffffffffffffff, 0xffffffffffffffc0, 0xff, 0xfffffffffffffc00, 0xfff, 0xffffffffffffc000, 0xffff, 0xffffffffffffffff, 0xfffffffffff00000, 0x3fffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffff0000000, 0x3fffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffff000000000, 0x3fffffffff, 0xffffff0000000000, 0x3ffffffffff, 0xfffff00000000000, 0x3fffffffffff, 0xffff000000000000, 0x3ffffffffffff, 0xffffffffffffffff, 0xffc0000000000000, 0xffffffffffffff, 0xffffffffffffffff, 0xf000000000000000, 0x3fffffffffffffff, 0xffffffffffffffff, 0xfffffffffffffff0, 0x3f, 0xffffffffffffffff, 0xfffffffffffffc00, 0xfff, 0xffffffffffffc000, 0xffff, 0xfffffffffffc0000, 0xfffff, 0xffffffffffffffff, 0xffffffffff000000, 0x3ffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffff00000000, 0x3ffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffff0000000000, 0x3ffffffffff, 0xfffff00000000000, 0x3fffffffffff, 0xffff000000000000, 0x3ffffffffffff, 0xfff0000000000000, 0x3fffffffffffff, 0xffffffffffffffff, 0xfc00000000000000, 0xfffffffffffffff, 0xc000000000000000], fw [0xb2626462c98990, 0xc2c989918b262643, 0xb2626462c98990c, 0x2c989918b2626430, 0xb2626462c98990c2, 0xc989918b2626430b, 0x2626462c98990c2c, 0x989918b2626430b2, 0x626462c98990c2c9, 0x89918b2626430b26, 0x26462c98990c2c98, 0x9918b2626430b262, 0x6462c98990c2c989, 0x918b2626430b2626, 0x462c98990c2c9899, 0x18b2626430b26264, 0x62c98990c2c98991, 0x8b2626430b262646, 0x2c98990c2c989918, 0xb2626430b2626462, 0xc98990c2c989918b, 0x2626430b2626462c, 0x98990c2c989918b2, 0x626430b2626462c9, 0x8990c2c989918b26, 0x26430b2626462c98, 0x990c2c989918b262, 0x6430b2626462c989, 0x90c2c989918b2626, 0x430b2626462c9899, 0xc2c989918b26264, 0x30b2626462c98990, 0xc2c989918b262643, 0xb2626462c98990c, 0x2c989918b2626430, 0xb2626462c98990c2, 0xc989918b2626430b, 0x2626462c98990c2c, 0x989918b2626430b2, 0x626462c98990c2c9, 0x89918b2626430b26, 0x26462c98990c2c98, 0x9918b2626430b262, 0x6462c98990c2c989, 0x918b2626430b2626, 0x462c98990c2c9899, 0x18b2626430b26264, 0x62c98990c2c98991, 0x8b2626430b262646, 0x2c98990c2c989918, 0xb2626430b2626462, 0xc98990c2c989918b, 0x2626430b2626462c, 0x98990c2c989918b2, 0x626430b2626462c9, 0x8990c2c989918b26, 0x26430b2626462c98, 0x990c2c989918b262, 0x6430b2626462c989, 0x90c2c989918b2626, 0x430b2626462c9899, 0xc2c989918b26264, 0x30b2626462c98990, 0xc2c989918b262643, 0xfffffffffffffff, 0xffffffffffffffff, 0xfffffffffffffffc, 0x0, 0x0, 0xff, 0xffffffffffffffff, 0xfffffffffffff000, 0x0, 0xffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffc00000, 0x0, 0x3ffffff, 0xffffffffffffffff, 0xffffffffc0000000, 0xffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffc000000000, 0x0, 0x3ffffffffff, 0xffffffffffffffff, 0xffffc00000000000, 0x0, 0x3ffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xff00000000000000, 0x3ffffffffffffff, 0xffffffffffffffff, 0xc000000000000000, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffc0, 0x0, 0x0, 0xfff, 0xffffffffffffffff, 0xffffffffffff0000, 0x0, 0xfffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffc000000, 0x0, 0x3fffffff, 0xffffffffffffffff, 0xfffffffc00000000, 0xfffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffc0000000000, 0x0, 0x3fffffffffff, 0xffffffffffffffff, 0xfffc000000000000, 0x0, 0x3fffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff], fw [0xc38387830e0e1f, 0x30e0e1e0c38387c, 0xc38387830e0e1f0, 0x30e0e1e0c38387c0, 0xc38387830e0e1f03, 0xe0e1e0c38387c0c, 0x38387830e0e1f030, 0xe0e1e0c38387c0c3, 0x8387830e0e1f030e, 0xe1e0c38387c0c38, 0x387830e0e1f030e0, 0xe1e0c38387c0c383, 0x87830e0e1f030e0e, 0x1e0c38387c0c3838, 0x7830e0e1f030e0e1, 0xe0c38387c0c38387, 0x830e0e1f030e0e1e, 0xc38387c0c383878, 0x30e0e1f030e0e1e0, 0xc38387c0c3838783, 0xe0e1f030e0e1e0c, 0x38387c0c38387830, 0xe0e1f030e0e1e0c3, 0x8387c0c38387830e, 0xe1f030e0e1e0c38, 0x387c0c38387830e0, 0xe1f030e0e1e0c383, 0x87c0c38387830e0e, 0x1f030e0e1e0c3838, 0x7c0c38387830e0e1, 0xf030e0e1e0c38387, 0xc0c38387830e0e1f, 0x30e0e1e0c38387c, 0xc38387830e0e1f0, 0x30e0e1e0c38387c0, 0xc38387830e0e1f03, 0xe0e1e0c38387c0c, 0x38387830e0e1f030, 0xe0e1e0c38387c0c3, 0x8387830e0e1f030e, 0xe1e0c38387c0c38, 0x387830e0e1f030e0, 0xe1e0c38387c0c383, 0x87830e0e1f030e0e, 0x1e0c38387c0c3838, 0x7830e0e1f030e0e1, 0xe0c38387c0c38387, 0x830e0e1f030e0e1e, 0xc38387c0c383878, 0x30e0e1f030e0e1e0, 0xc38387c0c3838783, 0xe0e1f030e0e1e0c, 0x38387c0c38387830, 0xe0e1f030e0e1e0c3, 0x8387c0c38387830e, 0xe1f030e0e1e0c38, 0x387c0c38387830e0, 0xe1f030e0e1e0c383, 0x87c0c38387830e0e, 0x1f030e0e1e0c3838, 0x7c0c38387830e0e1, 0xf030e0e1e0c38387, 0xc0c38387830e0e1f, 0x30e0e1e0c38387c, 0xfffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffff00, 0x0, 0x0, 0x0, 0xffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffc000000, 0x0, 0x0, 0xffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffc0000000000, 0x0, 0x0, 0x0, 0x3ffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfc00000000000000, 0x0, 0x0, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffff000, 0x0, 0x0, 0x0, 0xfffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffc0000000, 0x0, 0x0, 0xfffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffc00000000000, 0x0, 0x0, 0x0, 0x3fffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xf000000000000000, 0x0], fw [0xfc03f803f00fe0, 0x3f00fe00fc03f80, 0xfc03f803f00fe00, 0x3f00fe00fc03f800, 0xfc03f803f00fe003, 0xf00fe00fc03f800f, 0xc03f803f00fe003f, 0xfe00fc03f800fc, 0x3f803f00fe003f0, 0xfe00fc03f800fc0, 0x3f803f00fe003f00, 0xfe00fc03f800fc03, 0xf803f00fe003f00f, 0xe00fc03f800fc03f, 0x803f00fe003f00fe, 0xfc03f800fc03f8, 0x3f00fe003f00fe0, 0xfc03f800fc03f80, 0x3f00fe003f00fe00, 0xfc03f800fc03f803, 0xf00fe003f00fe00f, 0xc03f800fc03f803f, 0xfe003f00fe00fc, 0x3f800fc03f803f0, 0xfe003f00fe00fc0, 0x3f800fc03f803f00, 0xfe003f00fe00fc03, 0xf800fc03f803f00f, 0xe003f00fe00fc03f, 0x800fc03f803f00fe, 0x3f00fe00fc03f8, 0xfc03f803f00fe0, 0x3f00fe00fc03f80, 0xfc03f803f00fe00, 0x3f00fe00fc03f800, 0xfc03f803f00fe003, 0xf00fe00fc03f800f, 0xc03f803f00fe003f, 0xfe00fc03f800fc, 0x3f803f00fe003f0, 0xfe00fc03f800fc0, 0x3f803f00fe003f00, 0xfe00fc03f800fc03, 0xf803f00fe003f00f, 0xe00fc03f800fc03f, 0x803f00fe003f00fe, 0xfc03f800fc03f8, 0x3f00fe003f00fe0, 0xfc03f800fc03f80, 0x3f00fe003f00fe00, 0xfc03f800fc03f803, 0xf00fe003f00fe00f, 0xc03f800fc03f803f, 0xfe003f00fe00fc, 0x3f800fc03f803f0, 0xfe003f00fe00fc0, 0x3f800fc03f803f00, 0xfe003f00fe00fc03, 0xf800fc03f803f00f, 0xe003f00fe00fc03f, 0x800fc03f803f00fe, 0x3f00fe00fc03f8, 0xfc03f803f00fe0, 0x3f00fe00fc03f80, 0xfffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffff0000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffc000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffff00000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffc0000000000000, 0x0, 0x0, 0x0, 0x0], fw [0xfffc0003fff000, 0x3fff0000fffc000, 0xfffc0003fff0000, 0x3fff0000fffc0000, 0xfffc0003fff00003, 0xfff0000fffc0000f, 0xffc0003fff00003f, 0xff0000fffc0000ff, 0xfc0003fff00003ff, 0xf0000fffc0000fff, 0xc0003fff00003fff, 0xfffc0000fffc, 0x3fff00003fff0, 0xfffc0000fffc0, 0x3fff00003fff00, 0xfffc0000fffc00, 0x3fff00003fff000, 0xfffc0000fffc000, 0x3fff00003fff0000, 0xfffc0000fffc0003, 0xfff00003fff0000f, 0xffc0000fffc0003f, 0xff00003fff0000ff, 0xfc0000fffc0003ff, 0xf00003fff0000fff, 0xc0000fffc0003fff, 0x3fff0000fffc, 0xfffc0003fff0, 0x3fff0000fffc0, 0xfffc0003fff00, 0x3fff0000fffc00, 0xfffc0003fff000, 0x3fff0000fffc000, 0xfffc0003fff0000, 0x3fff0000fffc0000, 0xfffc0003fff00003, 0xfff0000fffc0000f, 0xffc0003fff00003f, 0xff0000fffc0000ff, 0xfc0003fff00003ff, 0xf0000fffc0000fff, 0xc0003fff00003fff, 0xfffc0000fffc, 0x3fff00003fff0, 0xfffc0000fffc0, 0x3fff00003fff00, 0xfffc0000fffc00, 0x3fff00003fff000, 0xfffc0000fffc000, 0x3fff00003fff0000, 0xfffc0000fffc0003, 0xfff00003fff0000f, 0xffc0000fffc0003f, 0xff00003fff0000ff, 0xfc0000fffc0003ff, 0xf00003fff0000fff, 0xc0000fffc0003fff, 0x3fff0000fffc, 0xfffc0003fff0, 0x3fff0000fffc0, 0xfffc0003fff00, 0x3fff0000fffc00, 0xfffc0003fff000, 0x3fff0000fffc000, 0xfffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffff00000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffff000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0], fw [0xfffffffc000000, 0x3fffffff0000000, 0xfffffffc0000000, 0x3fffffff00000000, 0xfffffffc00000003, 0xfffffff00000000f, 0xffffffc00000003f, 0xffffff00000000ff, 0xfffffc00000003ff, 0xfffff00000000fff, 0xffffc00000003fff, 0xffff00000000ffff, 0xfffc00000003ffff, 0xfff00000000fffff, 0xffc00000003fffff, 0xff00000000ffffff, 0xfc00000003ffffff, 0xf00000000fffffff, 0xc00000003fffffff, 0xfffffffc, 0x3fffffff0, 0xfffffffc0, 0x3fffffff00, 0xfffffffc00, 0x3fffffff000, 0xfffffffc000, 0x3fffffff0000, 0xfffffffc0000, 0x3fffffff00000, 0xfffffffc00000, 0x3fffffff000000, 0xfffffffc000000, 0x3fffffff0000000, 0xfffffffc0000000, 0x3fffffff00000000, 0xfffffffc00000003, 0xfffffff00000000f, 0xffffffc00000003f, 0xffffff00000000ff, 0xfffffc00000003ff, 0xfffff00000000fff, 0xffffc00000003fff, 0xffff00000000ffff, 0xfffc00000003ffff, 0xfff00000000fffff, 0xffc00000003fffff, 0xff00000000ffffff, 0xfc00000003ffffff, 0xf00000000fffffff, 0xc00000003fffffff, 0xfffffffc, 0x3fffffff0, 0xfffffffc0, 0x3fffffff00, 0xfffffffc00, 0x3fffffff000, 0xfffffffc000, 0x3fffffff0000, 0xfffffffc0000, 0x3fffffff00000, 0xfffffffc00000, 0x3fffffff000000, 0xfffffffc000000, 0x3fffffff0000000, 0xfffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]]
def NN : ℕ → ℕ
  | 4 => 5
  | 5 => 30
  | 6 => 147
  | 7 => 317
  | 8 => 75
  | 9 => 1
  | _ => 0
def HTl4 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffe9c8ddb7, 0xe02315767e13afe3, 0x402c00330f979613]]
def HTl5 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xf93e1d4af686cc50, 0xf4db6456f34b5c02, 0xebf6fadaebe8e346, 0xeb8a1840e867c22b, 0xe7eb6e72c343d65a, 0xbdb4fab099353292, 0x9586aae694263903, 0x89cc0d1986940b47, 0x7b49557c6f52003a, 0x6e5780ac680de8f2, 0x6032c5b954a2bf32, 0x5220651e50571247, 0x417eb24f3048af97, 0x2863a8df2486772a, 0x1e50c4ed0a6fa805]]
def HTl6 : List ℕ := [fw [0x833d84e482c23d1c, 0x7d6a2f3d7b379c36, 0x79be30cb76c717cc, 0x6f474aac6cf66520, 0x6c953f8c6c7aef22, 0x6bbfc02267feecb2, 0x6117dfe26112c485, 0x605f689f596ebf3a, 0x521a5e12520c467e, 0x4e98c8024c2d448d, 0x474af32246087cb8, 0x45ce36b045b61cde, 0x4513bc2143e6ef0a, 0x40d4d41c4061ed14, 0x3fa628633ecaee36, 0x3e6bbdf43e3ad9c1, 0x3d46192a371cd7b9, 0x3628172235239b43, 0x34bc4d3e345b7298, 0x33f84705332eafee, 0x31a687023089b720, 0x2fc816202e2c0236, 0x2c1f7dd92bfa77ad, 0x2a5225da2a311a48, 0x293c59b128659d64, 0x24a616852497fef1, 0x1d3c74511ba0e93d, 0x18fc00411834e2ca, 0x18073faa168b7d86, 0xe5ab00e0d5e5fe0, 0xb32823a03b1fda0, 0x31a5fc9022f0637], fw [0xdb09dad0da5e81ba, 0xda5cbf35da0ba687, 0xd933cdd7d9154ae5, 0xd72e27acd544e4ca, 0xd3a76214d0872a51, 0xd021bd1dcf06df32, 0xcee7b46dcdef1b6c, 0xcd16b95acc1b881f, 0xcb0bf744c90d7d66, 0xc61b8330c5e3f6d9, 0xc5c25832c5b4409e, 0xc4ef3642c40585f7, 0xc037e784bf4326ed, 0xbd41d1e9baec604d, 0xba3eb6f6b96a78d6, 0xb7f793efb420dbad, 0xb1cb0cdcadbf24a7, 0xad193dcfaa76abb4, 0xa9fd69e5a9151a1a, 0xa5c4dca7a5b6c513, 0xa414575fa2df67dd, 0xa2a908bda0fd8b8e, 0x9b8b06b598d6ce94, 0x9890aac495f3aa6c, 0x928c199e918a081c, 0x91826d6c917455d8, 0x8f333ee68ee347be, 0x8e9f49448e9131b0, 0x8e870c128c0a3f7f, 0x8bbce3ae8b887d73, 0x84f8cd8f84be9065, 0x83b6fdb383446644], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffff9dfd35d, 0xf843a0dcf7d156cd, 0xf720f105f5b90982, 0xf3570a23f23eaee0, 0xef798dd7ecb76e7a, 0xe95accaee8252caf, 0xe7c51ca7e657acdc, 0xe34397d7e2318aa7, 0xe1aa6010e0fdb217, 0xe081055fdeb13100]]
def HTl7 : List ℕ := [fw [0x2a8440212a5a340b, 0x2a311a482a28e92f, 0x29427045293c59b1, 0x29152c7928c8f776, 0x288b2a702823bcf1, 0x27a11bf92764a731, 0x26bce99c265f4c1d, 0x265b4abc262987cf, 0x25f9588f25e5d34e, 0x25c48c71258d0c3e, 0x2536975c24fd70aa, 0x217d9f0f20a259dc, 0x1fd3da101f967dc6, 0x1edb56871e9e62cd, 0x1c22abb51be0fa96, 0x1b37ff801b220b03, 0x197185bb18b7ea35, 0x1866d18718063719, 0x17cffc6f16d97953, 0x1686c59a15ea8104, 0x14d2bd3e130bdae0, 0x12bac23211ef9916, 0x11bc72dd1163998f, 0x10e835110ed8d485, 0xd9337d20d8c795b, 0xc9d6e160c839f29, 0xb3dde970a76b31f, 0x898423d07f75f8e, 0x694b61604caa3ca, 0x3fc77a003cb470e, 0x2ac3bd40260b0f7, 0x24fc21a00ba7f0f], fw [0x6da20ba36d1ec604, 0x6cab00206ca56e93, 0x6c8bd5fc6c872d31, 0x6bcff3986ba20b7f, 0x6b7edaea6b757c81, 0x6b6f696b6aa8bc4f, 0x6990f88968b01832, 0x688c454366db1ddc, 0x66add46165c35a16, 0x6438780f633fd3f5, 0x62e035ee61cd9d7f, 0x60357e205dc270cc, 0x5d8ebc825d825b0b, 0x59ac4e3f56c92a17, 0x5578ba5a51ab1be7, 0x4f9f142b4ce63401, 0x4912a80448455c02, 0x46374024462aad5b, 0x408bda794080226d, 0x402f09bf3db02f44, 0x3d84df803d711357, 0x3bd45a383b47e3c1, 0x3981f195377ac5c9, 0x37157aae367dc04a, 0x36232c1d34325686, 0x3360665833138e6e, 0x32fe8d1132d04de7, 0x323eeb57301f5da6, 0x2f14bca22f0519f8, 0x2dc6fb862cdf99e3, 0x2c982ba82c075a11, 0x2ba3d6ae2b4664a6], fw [0x942aa10293d98854, 0x93a01e959229030c, 0x910ecd1890bdb46a, 0x90547d7b8e9f4944, 0x8e9131b08e34efca, 0x8c9efdb18b277c04, 0x8a9b38f989f0cb10, 0x899fb2628999476d, 0x88451dcb87642f9e, 0x86d2770e8641a912, 0x85e969ec83d63b0f, 0x831302ce82cd9602, 0x828536d180fff58d, 0x80aedcdf7fe831c7, 0x7fb1d8a67f971919, 0x7f1f63747f03d99c, 0x7eb7985e7e01535e, 0x7dd367c47d3a6e0d, 0x7d050d9f7cb3f4f1, 0x7ca2ab077c22e27c, 0x7c10fafe7baf93fa, 0x7ba865cc7b93f0ae, 0x7ab793da7a70167d, 0x7a05c951797d0ce9, 0x7893295a78554409, 0x77c9572e76e9f567, 0x7653ef0575def643, 0x74e201c4739991d2, 0x7371859972bebe77, 0x7265b35b71aaee9b, 0x71a6fab17001fef0, 0x6fcbf35f6ec3d689], fw [0xccd968adccc81ec3, 0xcc7551d4cb0bf744, 0xc849b9f4c7942a04, 0xc52636f1c4b65cd2, 0xc21b3e03c17e85ad, 0xc0366f4dc033b7cc, 0xbf9f3694be8772ce, 0xbc6d6787bc661959, 0xbba44ea6bae264c3, 0xbad08d8ebac932d9, 0xb905ac32b50ac444, 0xb4281c8db3da06ed, 0xb3d703dfb2f1f079, 0xae709346ada275a7, 0xad9bf618ac2bdfeb, 0xaa286f53a99f58a3, 0xa7f66652a7adae6a, 0xa77a10dea72809bf, 0xa6b76ec5a5e6e577, 0xa5c98b96a58427b5, 0xa4dc27aca47f2d9e, 0xa45e3cf4a3c6940a, 0xa23dd6b7a21d2612, 0xa08db87e9faf5431, 0x9f6ab12e9e42eec9, 0x9dd0e34f9d7ce25e, 0x9d5999179d403aec, 0x9c0e75999c01107a, 0x9a0fcf339a0344dc, 0x98dc700f988b5761, 0x95f3aa6c94e773e0, 0x94df2d63944f6569], fw [0xffffffffffffffff, 0xffffffffffd65e80, 0xfe93127ffe25d938, 0xfd995154fd94a791, 0xfcb4a19df9e6f133, 0xf9740a2bf934974a, 0xf808bb89f75c2af2, 0xf6dbf386f684fe6b, 0xf6583641f631b358, 0xf37141bbf2c75d94, 0xf0eab981f04e6312, 0xef7a3d49ef3a3439, 0xecabb30beb93ef45, 0xe9da60e6e8da3337, 0xe8b0cb1de7f9e3fe, 0xe6e22038e6495eb6, 0xe64799ace5e2cc26, 0xe5319af0e4de1014, 0xe3fefc10e3c64c4e, 0xe2f8854be24e76c8, 0xe185d20fe0e32826, 0xdebd39e7ddc00e0c, 0xdca84a46dbff4586, 0xd9c5261ed6caca2d, 0xd68af10ad639d85c, 0xd56aaddfd4c31158, 0xd4aad8d5d3b774c3, 0xd2c9e209d2605461, 0xd207f826d1c7b4ad, 0xd1c3894ad1195cc1, 0xd0d4509bd03dac68, 0xcfbc8cd5cecfc029]]
def HTl8 : List ℕ := [fw [0xd0d4509bcfbc8cd5, 0xccd968adc9619b6d, 0xc51aae0bbc7df0a7, 0xbba44ea6b8b84d7a, 0xae636204ab931205, 0xa0b14ea59fb0adf3, 0x9e8e7bf2951a770f, 0x943f963290547d7b, 0x8f1db97d888b1a90, 0x85876ef07d050d9f, 0x7cb3f4f1793c27b1, 0x78e2516d77ec2b7c, 0x7753273f768b5454, 0x754652fd74700317, 0x6f13be136ec3d689, 0x6a5df2bf688c4543, 0x67051be766add461, 0x64ae097563360721, 0x62e035ee604880e3, 0x5bcabbe556522c3f, 0x559007af536c4245, 0x531295b5459e5c5f, 0x4073ccbc38dcd359, 0x37eb17e534954933, 0x31d94658310f3062, 0x29f12e5a265f4c1d, 0x23bad96b22f9d5ba, 0x1fbff17d1e91c6e9, 0x1d0570e91c28b028, 0x17056ad811ef9916, 0xe77cbd60bd056e2, 0x76ad69903fc77a0], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffe0bafd9, 0xf5f3f8bdf08ce2e0, 0xeb0d70c8e8b0cb1d, 0xe826d9b9e3fefc10, 0xe24e76c8e0e32826, 0xda8fbc26d9c5261e]]
def NB : ℕ → ℕ
  | 4 => 1
  | 5 => 1
  | 6 => 3
  | 7 => 5
  | 8 => 2
  | _ => 0
def HB : ℕ → ℕ
  | 4 => 0xf979613
  | 5 => 0xa6fa805
  | 6 => fw [0xdeb13100, 0x83446644022f0637]
  | 7 => fw [0xcecfc029, 0x944f65696ec3d689, 0x2b4664a600ba7f0f]
  | 8 => 0xd9c5261e03fc77a0
  | _ => 0
def HT (s b : ℕ) : ℕ :=
  match s with
  | 4 => HTl4.getD b 0
  | 5 => HTl5.getD b 0
  | 6 => HTl6.getD b 0
  | 7 => HTl7.getD b 0
  | 8 => HTl8.getD b 0
  | _ => 0
def PTl4 : List ℕ := [fw [0x2331000d203000a3, 0x200072140001342]]
def PTl5 : List ℕ := [fw [0x320400193510008, 0x3300052213003933, 0x2004c213002b3400, 0x2510054352005, 0x2210001d221001a2, 0x3001f2150038342, 0x5251001320400, 0xe303003a320005a, 0x330003a350001c24, 0x1000b20200033520, 0x113500002330001, 0x3220001e341005a2, 0x4100562420016320]]
def PTl6 : List ℕ := [fw [0x38213005536100, 0x34100b23600029, 0x205002c261001720, 0x3009636000253020, 0x2c3520090361011, 0x930400e536000813, 0x50001f3510049341, 0xb8103004236100, 0x4a362002a341003d, 0x650003d105002434, 0x1003d100003a1050, 0x22361003a100003, 0xa103003d74200b81, 0x4001d361003d754, 0x29361011322100, 0x3a65300c3740000e, 0x341008b360002b35, 0xb8750000a3400, 0xb86420009330003, 0xd102003a74200063, 0x3000b8651003d000, 0x29301000236000, 0xb810100b710100c3, 0x75000b8740003d75, 0x300fc602002d3620, 0x51214006836000d, 0x2330005e361003d6, 0x40003a7510011350], fw [0xc3642001b35200, 0x3d104003d103001c, 0x2030019352000a30, 0x200c363000b76510, 0x47350000f35200f, 0xc103000733100fc7, 0x4200c36310083203, 0x36301000033101, 0x32360003d651005f, 0x34000b7642000236, 0x3003d732003d1010, 0x3a1020002330009, 0x235100c3100003a1, 0x100543410065213, 0xb334100e830200, 0xab331004534100a8, 0x34100b7602003933, 0x100a336100343120, 0x96342002f35200e, 0x6204002534200833, 0x420022331002c320, 0x7a361005121300, 0x173420075362003a, 0xa0400fc100001433, 0x5330200ca3500, 0x12d35000d826100c, 0xc204003f21300673, 0x52003b2040007341], fw [0x3a7, 0x5000943410061360, 0x1126100d236000, 0xb8100011f30400fb, 0x330003a104011d20, 0x20076312002b3610, 0xd235000d835000f, 0xc10100b710000523, 0x5000fc753001f313]]
def PTl7 : List ℕ := [fw [0x3e640000b37100, 0x3e202001e104000c, 0x742001e351000410, 0x2003e66000352600, 0x407500027250000, 0x4753003524000093, 0x70001b1030040b60, 0x4765002727000, 0x1c36100436030040, 0xb300022760001eb5, 0x1002123000001060, 0x20b500004662002, 0x21050000b3100047, 0x20000d3600000101, 0x753002010600, 0x2010500007650047, 0x350001e105001e60, 0x2000410300047410, 0x1b105001b104000, 0x3220004261500473, 0x7000006610046b50, 0x47330002275000, 0x372050017260000a, 0x3700020662001e65, 0x3000010300047500, 0x1b6510000000004, 0x6a20001b760001e6, 0x62004a2050003372], fw [0x21260000137000, 0x3f6500010370003e, 0x1000020103002c76, 0x5001f360002a3710, 0x47630020741000, 0xb351001e742000b2, 0x600020000001b102, 0x9350001034100, 0x2b6010035362001b, 0x49370000537, 0x4260300227650, 0x763003ea03002, 0x7204001c372001b7, 0x6400396020017270, 0x6420043a0400, 0xf3600044750001e, 0x760002c104002b10, 0x40040100000c1030, 0x46b30000c761000, 0x4740001a270001ea, 0x41003e6500003370, 0x22100002726000, 0x1bb0400453500046, 0xb600041205002210, 0x40022730001e6130, 0x343600004106002, 0xb105000837000201, 0x400307010014360], fw [0x2c102002b10200, 0x1ba03002b7530025, 0x371002b765003000, 0x433000203600, 0x1f3400039603000, 0x33400022106002c6, 0x62002b6620045360, 0x34370002125000, 0x20b6000306020022, 0x1010005360001f37, 0x1f372001e1060, 0x2c103002b103002, 0xc7410020102002b7, 0x4100307640032205, 0x1b106002076300, 0x1e1030037270002c, 0x2b000002b66, 0x1e751001a3720, 0x226610042100000, 0x4760001e76500207, 0x60001b1010000b41, 0x2ca20001b75200, 0x2bb30001b7650020, 0xb30000f370002c66, 0x1e66300483700, 0x221030023370002, 0x1240002274200143, 0x70001b661001f220], fw [0x1310002a27000, 0x1e7120040350000c, 0x6630040b50004537, 0x2527000041050, 0x33600020100000, 0xc751003910400397, 0x52000c100000c102, 0x2302003430400, 0x41000018340003f, 0x660000b270000010, 0x5000465200001040, 0x43760000c602000, 0x4661004361200301, 0x600001000042602, 0x4101004734000, 0x301020032207000c, 0x7050000651003075, 0x3000c60300391000, 0x212700030765000, 0xb20003f64000182, 0x700046a100000662, 0x44760000b25000, 0x743000c7060010, 0x3050030662002d25, 0x4a27000483600, 0x102002c106002, 0xb106002233000207, 0x4000483500030103], fw [0x441060010, 0x2710043106001020, 0x40019206001b7420, 0x431000043103003, 0x83500042103002d2, 0x70001e1000029270, 0x41372000335000, 0x3527000007640034, 0x2710039713002cb3, 0x40763003f1060, 0x3e106000c104002, 0x2b30003d106003f1, 0x2003e102000b361, 0x4a260003e60200, 0x3e753003f765003d, 0x101003e765001a20, 0x600093600004b300, 0xe3020038370003, 0xf662003e66200013, 0x5000d2200003330, 0xc106000c10500, 0x41040047360003e, 0xa02003e103003910, 0x300063700044b030, 0x272030000612003, 0x9764003d10200047, 0x3000273020008350]]
def PTl8 : List ℕ := [fw [0x102000073000, 0x4040000, 0x4050000f63000076, 0x40000e600000f510, 0xe310000f21000, 0x50100004000000f, 0x610000e650000103, 0xe64000040100, 0xf2000001050000, 0x10400005040000f4, 0xf530000f300, 0xf620000505000, 0x4030000e4100006, 0x510000f100000660, 0xe51000074200, 0xe630000f420000, 0x1000000f500000f6, 0xe100000f310, 0xf320000e30000, 0xe520000f4300005, 0x600005030000500, 0xe420000f6500, 0xe6100007620000, 0x5020000f54000040, 0x20000e5000004060, 0xe430000e62000, 0x6400000e400000f, 0x640000e540000631], fw [0xf410000e5, 0x30000e320000e200, 0x1060000e21000, 0x101000075200007, 0x650000f520000661]]
def PT (s b : ℕ) : ℕ :=
  match s with
  | 4 => PTl4.getD b 0
  | 5 => PTl5.getD b 0
  | 6 => PTl6.getD b 0
  | 7 => PTl7.getD b 0
  | 8 => PTl8.getD b 0
  | _ => 0
def Z (s : ℕ) := bar 4092 (Sgen 4092 9 xsT PT) NN (idxGen NB HB HT) id poolT s
theorem z_0 : span (Z 0) 0 0 = true := rfl
theorem z_1 : span (Z 1) 0 0 = true := rfl
theorem z_2 : span (Z 2) 0 0 = true := rfl
theorem z_3 : span (Z 3) 0 0 = true := rfl
set_option maxRecDepth 1000000 in
theorem h_4_0_5 : span (Z 4) 5 0 = true := by decide +kernel
theorem z_4 : span (Z 4) 5 0 = true := h_4_0_5
set_option maxRecDepth 1000000 in
theorem h_5_0_12 : span (Z 5) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_12_12 : span (Z 5) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_24_6 : span (Z 5) 6 24 = true := by decide +kernel
theorem j_5_0_24 : span (Z 5) 24 0 = true := @span_join (Z 5) 12 0 12 h_5_0_12 h_5_12_12
theorem j_5_0_30 : span (Z 5) 30 0 = true := @span_join (Z 5) 24 0 6 j_5_0_24 h_5_24_6
theorem z_5 : span (Z 5) 30 0 = true := j_5_0_30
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
theorem h_6_144_3 : span (Z 6) 3 144 = true := by decide +kernel
theorem j_6_0_24 : span (Z 6) 24 0 = true := @span_join (Z 6) 12 0 12 h_6_0_12 h_6_12_12
theorem j_6_24_24 : span (Z 6) 24 24 = true := @span_join (Z 6) 12 24 12 h_6_24_12 h_6_36_12
theorem j_6_48_24 : span (Z 6) 24 48 = true := @span_join (Z 6) 12 48 12 h_6_48_12 h_6_60_12
theorem j_6_72_24 : span (Z 6) 24 72 = true := @span_join (Z 6) 12 72 12 h_6_72_12 h_6_84_12
theorem j_6_96_24 : span (Z 6) 24 96 = true := @span_join (Z 6) 12 96 12 h_6_96_12 h_6_108_12
theorem j_6_120_24 : span (Z 6) 24 120 = true := @span_join (Z 6) 12 120 12 h_6_120_12 h_6_132_12
theorem j_6_0_48 : span (Z 6) 48 0 = true := @span_join (Z 6) 24 0 24 j_6_0_24 j_6_24_24
theorem j_6_48_48 : span (Z 6) 48 48 = true := @span_join (Z 6) 24 48 24 j_6_48_24 j_6_72_24
theorem j_6_96_48 : span (Z 6) 48 96 = true := @span_join (Z 6) 24 96 24 j_6_96_24 j_6_120_24
theorem j_6_0_96 : span (Z 6) 96 0 = true := @span_join (Z 6) 48 0 48 j_6_0_48 j_6_48_48
theorem j_6_96_51 : span (Z 6) 51 96 = true := @span_join (Z 6) 48 96 3 j_6_96_48 h_6_144_3
theorem j_6_0_147 : span (Z 6) 147 0 = true := @span_join (Z 6) 96 0 51 j_6_0_96 j_6_96_51
theorem z_6 : span (Z 6) 147 0 = true := j_6_0_147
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
theorem h_7_312_5 : span (Z 7) 5 312 = true := by decide +kernel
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
theorem j_7_0_48 : span (Z 7) 48 0 = true := @span_join (Z 7) 24 0 24 j_7_0_24 j_7_24_24
theorem j_7_48_48 : span (Z 7) 48 48 = true := @span_join (Z 7) 24 48 24 j_7_48_24 j_7_72_24
theorem j_7_96_48 : span (Z 7) 48 96 = true := @span_join (Z 7) 24 96 24 j_7_96_24 j_7_120_24
theorem j_7_144_48 : span (Z 7) 48 144 = true := @span_join (Z 7) 24 144 24 j_7_144_24 j_7_168_24
theorem j_7_192_48 : span (Z 7) 48 192 = true := @span_join (Z 7) 24 192 24 j_7_192_24 j_7_216_24
theorem j_7_240_48 : span (Z 7) 48 240 = true := @span_join (Z 7) 24 240 24 j_7_240_24 j_7_264_24
theorem j_7_288_29 : span (Z 7) 29 288 = true := @span_join (Z 7) 24 288 5 j_7_288_24 h_7_312_5
theorem j_7_0_96 : span (Z 7) 96 0 = true := @span_join (Z 7) 48 0 48 j_7_0_48 j_7_48_48
theorem j_7_96_96 : span (Z 7) 96 96 = true := @span_join (Z 7) 48 96 48 j_7_96_48 j_7_144_48
theorem j_7_192_96 : span (Z 7) 96 192 = true := @span_join (Z 7) 48 192 48 j_7_192_48 j_7_240_48
theorem j_7_0_192 : span (Z 7) 192 0 = true := @span_join (Z 7) 96 0 96 j_7_0_96 j_7_96_96
theorem j_7_192_125 : span (Z 7) 125 192 = true := @span_join (Z 7) 96 192 29 j_7_192_96 j_7_288_29
theorem j_7_0_317 : span (Z 7) 317 0 = true := @span_join (Z 7) 192 0 125 j_7_0_192 j_7_192_125
theorem z_7 : span (Z 7) 317 0 = true := j_7_0_317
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
theorem h_8_72_3 : span (Z 8) 3 72 = true := by decide +kernel
theorem j_8_0_24 : span (Z 8) 24 0 = true := @span_join (Z 8) 12 0 12 h_8_0_12 h_8_12_12
theorem j_8_24_24 : span (Z 8) 24 24 = true := @span_join (Z 8) 12 24 12 h_8_24_12 h_8_36_12
theorem j_8_48_24 : span (Z 8) 24 48 = true := @span_join (Z 8) 12 48 12 h_8_48_12 h_8_60_12
theorem j_8_0_48 : span (Z 8) 48 0 = true := @span_join (Z 8) 24 0 24 j_8_0_24 j_8_24_24
theorem j_8_48_27 : span (Z 8) 27 48 = true := @span_join (Z 8) 24 48 3 j_8_48_24 h_8_72_3
theorem j_8_0_75 : span (Z 8) 75 0 = true := @span_join (Z 8) 48 0 27 j_8_0_48 j_8_48_27
theorem z_8 : span (Z 8) 75 0 = true := j_8_0_75
set_option maxRecDepth 1000000 in
theorem h_9_0_1 : span (Z 9) 1 0 = true := by decide +kernel
theorem z_9 : span (Z 9) 1 0 = true := h_9_0_1

set_option maxRecDepth 1000000 in
theorem lower : ∀ t : ℕ, HasCircuitSize 7 fT t → 10 ≤ t := by
  refine prove_base 7 4092 9 fT rowsT xsT poolT NN NB HB HT PT
    ⟨fun i => (5 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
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

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [15]⟩], 16⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (bigNat_0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_94827__k10

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_94827__k10 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (23038613426553692431985493922895175519 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (23038613426553692431985493922895175519 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_94827__k10.upper, PEqualNP.Outside.V_meta_94827__k10.lower⟩
