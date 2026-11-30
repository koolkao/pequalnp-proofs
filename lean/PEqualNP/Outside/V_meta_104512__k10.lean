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
namespace PEqualNP.Outside.V_meta_104512__k10
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (0xfffffffefffff0f0) 64) 0xffccecccff00a000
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
def rowsT : List ℕ := [2, 3, 4, 5, 5, 6, 6, 7, 7, 7, 8, 9, 9, 10, 10, 11, 11, 11, 12, 12, 12, 14, 14, 14, 14, 16, 16, 17, 17, 18, 18, 18, 19, 19, 19, 20, 20, 21, 21, 22, 22, 22, 23, 23, 23, 32, 33, 33, 36, 36, 37, 37, 37, 40, 40, 40, 41, 41, 41, 41, 44, 44, 44, 44, 48, 48, 48, 49, 49, 49, 52, 52, 52, 53, 53, 53, 64, 64, 65, 65, 65, 66, 66, 66, 67, 67, 67, 72, 72, 72, 73, 73, 73, 74, 74, 74, 75, 75, 75, 96, 96, 96, 96, 96, 34, 35, 68, 13, 69, 38, 70, 15, 39, 71, 24, 13, 25, 26, 42, 15, 27, 43, 13, 28, 76, 15, 30, 46, 78, 24, 80, 25, 81, 26, 50, 82, 27, 51, 83, 28, 84, 29, 85, 30, 54, 86, 31, 55, 87, 34, 35, 97, 38, 100, 39, 45, 101, 42, 56, 104, 43, 45, 57, 105, 45, 46, 60, 108, 50, 56, 112, 51, 57, 113, 54, 60, 116, 55, 61, 117, 68, 80, 69, 81, 97, 70, 82, 98, 71, 83, 99, 76, 88, 104, 77, 89, 105, 78, 90, 106, 79, 91, 107, 97, 98, 100, 104, 112]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0xf1c, 0x71ce381f1cdc6718, 0x279b9a071c71ce38, 0xf1cdc6718039b9a], fw [0x17e0, 0x7e024921257f87e1, 0xe3e3e307e07e0000, 0x1f87e1e3e3e3], fw [0x2124, 0x925fc0f21f1ff801, 0xfc8bfc0000000fc0, 0xf01f1ff801fc03fc], fw [0x47ff, 0x800492ffe804a92b, 0xfffc8807ff800000, 0xffe0000001fffc00], fw [0x8249, 0x24afff44401ffffe, 0x4934000000000fff, 0x1ffffe000000], fw [0xfc92, 0x490fffffffe90240, 0x824123f800000fff, 0xffffe00000000000], fw [0xffff, 0xfff9248892925495, 0x100254fffffff000, 0x0]]
def NN : ℕ → ℕ
  | 4 => 8
  | 5 => 243
  | 6 => 1111
  | 7 => 935
  | 8 => 67
  | 9 => 1
  | _ => 0
def HTl4 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfdc8c4a6baab6ec6, 0xb8bace1ab202143b, 0x996256659315443d, 0x45ac51a40e69fde1]]
def HTl5 : List ℕ := [fw [0x4278c09141dc4543, 0x40e7c9ad40092c7d, 0x3ee288883e64ea6b, 0x3c5e33303c2bae69, 0x3ba3809e3a9e5e21, 0x3a0da9033991693e, 0x3971608638092e96, 0x37c892f737bf9e36, 0x376b209335b8ef45, 0x331b62c1327bac8e, 0x326f9f8b316a1f0e, 0x313f3dbd2f3ac350, 0x2f1f489c2e78988e, 0x2b55504629a18490, 0x281a24a527dee04a, 0x2747a74125dde773, 0x22d0313c2239f77f, 0x20ae3b622024fb43, 0x1df5eaa51cd61f97, 0x1c8300e01c72d8af, 0x1c19f07618be12a9, 0x18470d2916b0691b, 0x15b43c4814249dcf, 0x13aa36ec130dbb52, 0x1294497611f051a2, 0xe18f0920d18aed3, 0xcd38c8b0c2ee3bc, 0xaf31c790a1cbc6e, 0x97b8c7b073e26d5, 0x668851904e8b586, 0x4612cdb026cf2e4, 0x1b7bed7009c6279], fw [0x894e5f8f87f7ad0e, 0x85dc8af485b23271, 0x852d340d840a754a, 0x834f22e3815232c4, 0x7e3adcfa7d8e100c, 0x7bcf0be77b85149b, 0x79ebf2a97993d4dc, 0x75d5dfb57445b5d3, 0x735ff0dc73403556, 0x728d3c6872841e27, 0x7180db1b7097d728, 0x6de741ea6d9bd267, 0x6d97b4f36d740103, 0x68b26fd566fcf60b, 0x65ceb3cc620d649f, 0x6192697e5f8def11, 0x5f21340d5eeb8819, 0x5d5caedf5d2b5e3e, 0x5b187e675a1c3b0b, 0x57ed55ac56b61c7f, 0x5686361c54fdf106, 0x54e3accf53d01ebc, 0x527b98cc521e5640, 0x51bca2835194da41, 0x50a2bb5d509a2dc2, 0x4fd6af724fc321ed, 0x4e25d1c54de7b139, 0x4c0736054b9af0b7, 0x4b6248724b1c17f4, 0x4aed79e449df00ac, 0x470f276946732784, 0x46218d934411e283], fw [0xc4fa44c6c44ed345, 0xc2638120c1013954, 0xbfa89fbdbed07406, 0xbe9a68f2bc36a3ea, 0xb8437795b69e430b, 0xb66985c1b608566f, 0xb4d063cfb3655a40, 0xb246ea6cb165daa7, 0xb1041577b0ba50db, 0xb058010eafa8406c, 0xaeb148beac654c41, 0xab3c429aaaed32b2, 0xaa31a739a8ec09ac, 0xa8a677a2a7f94335, 0xa7283a0aa6e03100, 0xa52aba7fa396e0fb, 0xa2be741ca1c7cd3e, 0xa0cb47b6a0505015, 0x9fd7fb349b90439a, 0x9ad5d86e9a32d54c, 0x9984c7c6996e79b3, 0x99059b969840c2c5, 0x970647c29575b7fc, 0x952480b7949b751a, 0x936cb606927e5331, 0x920d62f290668fef, 0x904d8de3900e5318, 0x8f59855f8ee28454, 0x8e44bf368ddfd0e7, 0x8ccac1c88c4044c9, 0x8c2f6c898bf5a2ca, 0x8b1aa66089be973f], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffef3c26, 0xff9ac3eafbe5aa7a, 0xfbdc6076f9667c64, 0xf8db2887f89ff70c, 0xf89f9e83f64425a9, 0xf2003205f0135d4c, 0xeecffadcedeff287, 0xedd6d767ecb57784, 0xeca28241eab98a0d, 0xe9b589d2e96f61df, 0xe8a82e6ae82d82f3, 0xe803c545e696170a, 0xe508b521e4ec6be4, 0xe461abf1e39f9394, 0xe2edbd2fe04b592c, 0xe020108ddfa894af, 0xdf3d36fedf3b96f8, 0xddb6e0bfdca527f2, 0xdae83264d9a37bb5, 0xd74c6c79d6f85df7, 0xd3ea0cbcd3de25fb, 0xd2db45a2d2cadab2, 0xd219c71ed1ae1709, 0xce5263a8cde00a2c, 0xcab32e1bca3fe5df, 0xc8c0d882c5b7f14e]]
def HTl6 : List ℕ := [fw [0xd9f3c950d3582e3, 0xcf84b3a0ca79815, 0xc99c5060c6ab5b7, 0xc4211b30c3a1070, 0xc00c68a0bfc6ab9, 0xbae4ca00b944489, 0xb55671c0b2d4b8a, 0xb23cecb0a45c6b1, 0xa2ef9ba09d91dc5, 0x9d33a4309b0ccd2, 0x9ab7f3809a98136, 0x92aea2408a4593d, 0x87ff3e508391f1c, 0x7f0242307e2b723, 0x7961e1b0759f932, 0x744706f06453309, 0x641c86a05bf1239, 0x576dd6a0575bdf5, 0x527cbbd04bea4b8, 0x49a7bf1048e4649, 0x429292503f47b41, 0x3e5adb203b94a73, 0x399267a03715524, 0x3392deb032e5c43, 0x302e1cf02ffa630, 0x2fb596302f92f54, 0x2af30c802adc28f, 0x28fe4ec027f2687, 0x26f0474020a0410, 0x1b5f55c012a1921, 0x1049e6c00f05c37, 0x9c62790062a027], fw [0x1e942c141e913f04, 0x1e8a7d441e83ed61, 0x1e185c061e020df3, 0x1ddb33491da18b89, 0x1d8ec11b1d5c1fff, 0x1ce7cf741cdef0f7, 0x1cd33e951c4c4324, 0x1bbb1c2e1ab34d3b, 0x1aa935f21aa7829d, 0x1a4ad9b819ea3b45, 0x19b814f71914df41, 0x18d1bc801880dc76, 0x181397fb18032c93, 0x18004a4617f9cd01, 0x176fcc8d16fdac16, 0x16ec18ff16e506d8, 0x16a0f73215df4bce, 0x15bfa22b158b6136, 0x1540f8f514ce901f, 0x147cb7e61460e27a, 0x1456b25d14332786, 0x13ed199f13dc0b5b, 0x12736527125da320, 0x1208a91e11f2b872, 0x11ecd9a2115e5608, 0x10d3d90910c300c9, 0x107782d4106ad1cc, 0x105a9dd70fced520, 0xfce588c0fba82db, 0xfaf476f0f54d5c1, 0xe9ee9fd0dfe58fb, 0xde1f3cf0dcbc71c], fw [0x2c6bb3ca2c487bbb, 0x2c1f04a32bfe95e3, 0x2af057be2ae395bf, 0x2ad444da2abf6850, 0x2a9b58162a890545, 0x2a82e2e72a04953e, 0x29ed476829ea4a4a, 0x29be4ebf296060fc, 0x29019bb628829468, 0x280b9e2527e4be17, 0x27d5bf062791f375, 0x276f70f82752085c, 0x2724986126e0cb71, 0x26a0b4ea267e315d, 0x265b617e265a6eea, 0x257cfc692540c3c7, 0x25167796250a86d3, 0x24f6355a24e60121, 0x24488a05242b8701, 0x2429a611241d2c21, 0x235d456323437e98, 0x2336bfff232e7b4b, 0x232553a822d0af29, 0x22aa3f082262a959, 0x2257618322527c31, 0x20bb4a492089ecd7, 0x207e64562067fb4a, 0x204b86d720351727, 0x1fc8544b1fc7f8b3, 0x1f8bbaaa1f696cae, 0x1f5ca0891f285a8a, 0x1f15b54a1ec6698c], fw [0x3a521c753a38d327, 0x3a1e7df53a0382ea, 0x3a020a0039fbd066, 0x39a4b4963991693e, 0x398972533963f80f, 0x395321a9393dcf14, 0x3924bd4438d47f8a, 0x386fef8b380e7972, 0x37f8ee8037ea9c8a, 0x37b1e348378c5a8c, 0x375ac2d3370dba2a, 0x36f63b1336beae14, 0x367f945d36554256, 0x362763d83597a9b7, 0x3556aef53545d6b5, 0x3542f4683506459f, 0x34cf22fd349f1d40, 0x3476a5f3343bd4ac, 0x33c4f15933496aae, 0x331b62c132e002dc, 0x32d5016b32b8b590, 0x32879e0a3247e9a4, 0x323019a1320e7b8a, 0x31f199b431a399fd, 0x316d97e3316a68fd, 0x31622a4031409c01, 0x31120a3830b0c051, 0x306ad0e12fd4f19a, 0x2f1f489c2f1cefa5, 0x2ed0fa3c2ea1ef61, 0x2e16832b2d0e053d, 0x2ceb97672ca20707], fw [0x4950ad32492e9167, 0x48e2678548cf14a8, 0x48b89e1e48ac7bfd, 0x4872c7c64861cbe6, 0x47befc7347abb693, 0x478c093b4760965e, 0x46ea8de546d193b2, 0x46a31aad4692bdc6, 0x469005bd46383b0f, 0x45dc604145d7ec20, 0x45cef530458c5a54, 0x4564f3ce4537d315, 0x44b9184344a6adc6, 0x43f826a943ec429a, 0x43e9604d43c72481, 0x43bb22ed43994dd8, 0x437b757e43493f78, 0x434426c44305b013, 0x42d3d7ff42a3ac63, 0x428a0d3942820da0, 0x42731fdc41f6506b, 0x417d2873417c10a0, 0x4159776c40eb5866, 0x40dedd4c40200611, 0x4014e72a3f2ca901, 0x3e763a783e392d66, 0x3e36513d3d2e134d, 0x3cbcef103cb3b63f, 0x3c9d63383c8dda8a, 0x3c8320323c017861, 0x3bdf30363b4f8acc, 0x3b23cd1e3a9beaaf], fw [0x57cc409a57b9f6e7, 0x57899878575e6ef2, 0x56efcd7056d6d205, 0x56a347815641ab49, 0x561f94a956075e2c, 0x55fe33fe55faf85f, 0x55f7e09955f48183, 0x5576772d5543ddd9, 0x5542c73754f4bb4e, 0x54ae453554a897a4, 0x54961255547057e2, 0x54256b5053b62da6, 0x538cb8e852eb2c19, 0x52e5f7e852ce620f, 0x52a58c3e528f6c90, 0x52739e6c5218abcd, 0x51f29fa251bce1ce, 0x51a0c3a1516c2a3c, 0x510fad61508d9ff1, 0x4ff69b2c4fbcee92, 0x4fab47bd4f65251f, 0x4f61290c4f423e3c, 0x4f24d3a54f14a9c9, 0x4efa5ae84eee4ffd, 0x4edc74104e4124ab, 0x4df8394f4d546cc2, 0x4d424e514cb87d52, 0x4beecfdb4bd41b59, 0x4b9af0b74b91168d, 0x4ade376a4a7a8343, 0x4a18b4b649c399b3, 0x497bd1964966ba41], fw [0x683327d467e2cb29, 0x67d82a8c6794d8cb, 0x677fc002670a9596, 0x66d75d8a66cfca9e, 0x66adc7796669241c, 0x6604d38364deed6c, 0x64a9a66e64980d2e, 0x641c07826413d823, 0x63cf2b3862c9aabb, 0x628daacf625669d4, 0x624a74ff6211ecc3, 0x61f1d8c661d84111, 0x61cc50d16176465f, 0x614ba90b6138bc32, 0x60df1bbb609a8ec4, 0x5fcc59625fb4ad37, 0x5f623fc55f40418f, 0x5f2cfb2b5edb9ebc, 0x5e39e23e5e06258f, 0x5d2734235c77bd04, 0x5c62fb0a5c5ebc7f, 0x5bedd2c35b8bf237, 0x5b7b46145b62d57c, 0x5b5a9e195ac1e957, 0x5ac1716c5aa2a3ce, 0x5a5bd19a5a569fbc, 0x5a43b02e5a3d760b, 0x5a1a7fa359cd1a48, 0x59959c9f59558092, 0x5945c699593efbef, 0x58beaa9858ba6468, 0x57ef512a57e60553], fw [0x78436e53780f8ed4, 0x77d8538577b7f211, 0x778ba03b776d6618, 0x76e5e98776b67050, 0x769d88447515a3e9, 0x74bc787774a6f18c, 0x7486d1547458a2c1, 0x74435bd673f6c9e3, 0x73e550d273853f06, 0x7358dbd4732c3bc0, 0x7290a9177258fed4, 0x72546f7f71e80afc, 0x7141eb4071361681, 0x70e03b4a70deebe1, 0x70d6857870b78f5f, 0x709cddb8706f37a9, 0x705c4cb17056f818, 0x6fe321a36fbcf9cf, 0x6ef90dc16e80ec42, 0x6e7cbd1b6e763dad, 0x6e491e126e02f61f, 0x6daf0ae66d3bc2aa, 0x6ce58d746c033b11, 0x6be2f8576bcd0eaf, 0x6b84079d6b75e868, 0x6b41041b6b2f2ab4, 0x6b2baa846ad40aa5, 0x6acbe4c369f7e057, 0x699c49616977c4ca, 0x6940aeae69281ea4, 0x6901ca0c68b3ce19, 0x685946ab6834fed9], fw [0x84c9376f84a0af57, 0x849ac485848fd5cc, 0x8484f9288462864d, 0x8450fedc843bee30, 0x8385fe5c834b72b9, 0x83417c7982c239b8, 0x82b9e5e182a4717a, 0x8293993a82915d55, 0x82885a47827f148c, 0x82735eb3823913c9, 0x821841d481c730e0, 0x81af3b8c81a2c650, 0x8122ad9a8111d55a, 0x80f2763780e87248, 0x80ac6759806ff4b6, 0x8026128a800ec823, 0x8009576c7ff93cb7, 0x7fc79c117f605914, 0x7f2688487eba603f, 0x7ea100107e8c3e94, 0x7e5094607e18b177, 0x7dfa10a47de40f2f, 0x7dd7b47d7dbd9859, 0x7d8457747d3332c3, 0x7ce899977ce59c79, 0x7c9b501f7c19dc95, 0x7c1530c57bf1afce, 0x7b9736577ad8d4f5, 0x7abbb1477a5d82d6, 0x7a179d887a01a444, 0x79c324d078e7a59c, 0x788b3c987884a387], fw [0x958f985895855f68, 0x9545548a9532b8e6, 0x94787aa292ac84cd, 0x9285cc0b91cbd7a7, 0x916720c6911a2f71, 0x90ebcf5290c277f7, 0x909ee05a8fb8413f, 0x8fb1544f8fac8136, 0x8f9b5b078f84f0f7, 0x8f7ca5b18f40e9ab, 0x8f3b8d5e8f153e1d, 0x8eb050a98e673097, 0x8e44bf368e1f1f4d, 0x8e0f20b68df7b981, 0x8dafe14e8d953618, 0x8d5ec19f8c7ba1bd, 0x8c4044c98bc3a1ca, 0x8b295fbe8a9b2edb, 0x8a77dc528a42391d, 0x8a090c5989e5bb9f, 0x89d3c50489d0e2b7, 0x89a200d6897c49c1, 0x89579c9a891c2e39, 0x888190ab8872664e, 0x88520124884f1ed7, 0x880491ec87f4f18b, 0x87daa4c98797bdfd, 0x8717358b86efcbc3, 0x86bac7fa8644bcdd, 0x85bb921e85b407bf, 0x8599bf51854f2523, 0x8509cdb984ec3b92], fw [0xa3c02913a3983f3f, 0xa369d650a3558f65, 0xa3151ed5a2e084ac, 0xa2be741ca2ad7117, 0xa2a2f733a1f43a37, 0xa1f192b3a1a2eae5, 0xa16b0f63a169b3d2, 0xa1248271a0978680, 0xa061ba38a0429f7f, 0xa04179e7a00c1f24, 0xa00b318ca0029987, 0x9f9ef14e9f6072d9, 0x9e8fc5749e03aba2, 0x9dad280b9da3ece7, 0x9d7420109cdaa164, 0x9c7754389c5d8698, 0x9c5a90de9c55c8fd, 0x9c1d422b9bc299d1, 0x9b6d995d9b5edced, 0x9b5e08519b3d51d0, 0x9b169c319ae67914, 0x9aba4ea29a9fadb3, 0x9a9f71d49a73975b, 0x9a0d235099c68815, 0x99b052f1996e79b3, 0x98d3465698d33e4f, 0x98cbb49398be9dc4, 0x98a540849817e640, 0x97aed3b897a14f8d, 0x9737766f97075709, 0x96aa360f967a5dd8, 0x966ae0e895cf2a2e], fw [0xb40f1585b40986a0, 0xb3ce578bb39689b0, 0xb38ee16fb38a7df0, 0xb360e84eb3332695, 0xb326fdafb322cb62, 0xb30c2cc9b308c485, 0xb2d0e231b291f6a2, 0xb281da93b22c7989, 0xb20fc928b1b50615, 0xb16ac86ab0960342, 0xb08f1952b058010e, 0xb01a492fb000072f, 0xaf7eef40af21bcb8, 0xaf0eb1dcaf0dcbf3, 0xaef1e780ae3518cb, 0xae084b76ad72b4e9, 0xad542af8ad38c83a, 0xad1ab00bace9308e, 0xacadb8e0abdb3b7c, 0xab99c2abaaf881da, 0xaaed32b2aaeaa359, 0xaac792c9a9d22434, 0xa9cb5062a9655d68, 0xa8f332c8a8b12e16, 0xa86627dea84cfbbd, 0xa83e1966a7a99764, 0xa6b42b96a6b17fd5, 0xa6590e62a64a06cc, 0xa5e67e48a5b696ad, 0xa5aa6cd1a568cfaa, 0xa4edf1d1a4ec4f06, 0xa48aa93da407ddc7], fw [0xc4fa4420c44301a9, 0xc41950a1c3f0c6cb, 0xc3db8d79c39799e9, 0xc3761cc3c365af5c, 0xc3579ee0c355d437, 0xc2f87ea6c2c50902, 0xc2633bf0c1bddea5, 0xc17c3e71c15b6029, 0xc0fa6ed2c0f1c76b, 0xc0aa5d15c0665447, 0xc03714d9c00bc323, 0xbf6eb575bf26b1bf, 0xbefe8d40beb2eff8, 0xbe2a7ce3be06f2cb, 0xbdf297b2bd1396a3, 0xbcb19a08bc9cc2d1, 0xbc5c2732bc533271, 0xbc242579bc125651, 0xbbaf2048bb477279, 0xbb38ac5abb045f17, 0xbaf1358fbabc6a2c, 0xba4c8380b9ac45e1, 0xb96995b0b9524776, 0xb91e95fdb87b3d95, 0xb72f5ab9b70333c6, 0xb6d3e03bb62f97f0, 0xb62f18fab5fdb349, 0xb5f0b8f2b5e9f6b2, 0xb5223de7b51505e5, 0xb4f4d1efb4f06376, 0xb4c7a300b466bf5f, 0xb446fb3ab41b3cd8], fw [0xd2309148d21b2562, 0xd1cc288ad1c2c271, 0xd18790c3d1416dea, 0xd1307511d121a473, 0xd11efbb5d117a0fa, 0xd09aca40d0637324, 0xd02e84f2d01ca225, 0xcfea0190cfd55cf5, 0xcfc61294cf5e46bf, 0xce9292b8ce8c72f7, 0xce4f8d2ace3c6ea3, 0xcdc3bad8cda046f5, 0xcd5754e4ccb22a20, 0xcc614e55cc4b77b4, 0xcbdac6c8cbca3cdf, 0xcba2bba4cb95ecd0, 0xcb201a55cb06bbbf, 0xcac3a997cab521ce, 0xca8e7df8ca8c7345, 0xca058970c9cfa95f, 0xc93b656ac8f90ef5, 0xc8ae5d5ec88ab3b3, 0xc84d261bc84a9ef7, 0xc83ea107c8317e81, 0xc80f307ac7bdae73, 0xc7630eb2c7304703, 0xc6f21c12c6cca7bc, 0xc69c433ec66fd97e, 0xc6633e51c622f0ff, 0xc606291ec5b7f14e, 0xc5858a42c557e8b5, 0xc5305a9dc507da5f], fw [0xdf353f8adecf596c, 0xdecc36a3dea847c9, 0xde681ddbde51cab0, 0xde4927a1de24b1ed, 0xdd9df464dd359d0c, 0xdd0db5aedd0985c9, 0xdcd99f66dc80fdf0, 0xdc5d3c5bdbf53d2e, 0xdbd2b739db8609b2, 0xdb76bcdadb2ff394, 0xdb1b29e7daffe41b, 0xda6ef61eda1287ba, 0xd9eb1df2d9b58092, 0xd9a6daf1d977410a, 0xd8dfbcd1d8b6a33e, 0xd8854fdbd87814d5, 0xd869c988d863b2f7, 0xd85b92f0d8512d77, 0xd831a3ecd7e8438b, 0xd7d0ee99d7a005e2, 0xd79c0186d6fd9c2c, 0xd65036bed635a73f, 0xd63460c3d60df214, 0xd59fc3a9d53465f8, 0xd52dc1fdd50afbd6, 0xd496a141d48d87ac, 0xd46a43add456b628, 0xd45597fcd43b1a83, 0xd41dffc9d3ec1c84, 0xd396bf82d390a1df, 0xd318eedfd30396d5, 0xd28bf300d2360f49], fw [0xed4342a8ecffc573, 0xecf27928ece1dd1c, 0xecd557e8ec617f89, 0xec3156cdec1e9de0, 0xebe610a4eb9d1544, 0xeb8903e7eb6e22ad, 0xeb588bb3eb2c717e, 0xeb2082eaeaf2af6a, 0xeadb824feaa88fdf, 0xe9ab3f12e960064d, 0xe92be557e91f96a4, 0xe90b3239e9022c11, 0xe8f41d48e86b8fd2, 0xe850a61de8088310, 0xe7e39635e7e090bd, 0xe7cfcd4be7ac8330, 0xe7a90362e76b2251, 0xe7140432e6e29ad6, 0xe6a0f8dae63837c5, 0xe61f30d7e5d79b53, 0xe5af5f68e591b001, 0xe5749d57e5474c73, 0xe526a460e4ef4a56, 0xe4b69114e421834c, 0xe4067d52e3d3140c, 0xe3c35be0e3b4c848, 0xe37f1c54e2aca67e, 0xe2a7d365e236df8d, 0xe1ff98c0e1ab4d26, 0xe11f98bde0d6085d, 0xdfbafd6edf68d04c, 0xdf46b514df3b96f8], fw [0xfc60af97fc001d3e, 0xfbff08b4fbefe752, 0xfbdfb7e9fbc81c40, 0xfb8a2af5fb835d30, 0xfb6b4a19fb4aede5, 0xfb493c86fb19ca9d, 0xfadd9ff2facdf0a8, 0xfa22046ef9b92584, 0xf94ae455f90711b6, 0xf8ed1999f8d94a0e, 0xf8c70ef9f87e159f, 0xf843df03f7f38517, 0xf7eecddcf7d3c991, 0xf7adb1cef796e613, 0xf7835c76f71d6282, 0xf6d91b41f6c9beaf, 0xf6a6f972f693916e, 0xf6333f33f610bee5, 0xf5a010b5f59e6bcc, 0xf5777592f4b0645f, 0xf490b707f47d2cbb, 0xf3ef3bb1f37572ee, 0xf35d0c67f2e8381f, 0xf27ad625f24f6fb8, 0xf207953ef1bdc60f, 0xf1b27c2bf18da589, 0xf1831b2ff1532893, 0xf1120e39f10cc1f6, 0xf0e5beacf0d9ce79, 0xef23e76dee3e9106, 0xee1b82f7edf50674, 0xed6ee98aed56e1be], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffd58545, 0xffc9ac4bff708b10, 0xff699235ff2ce6f3, 0xfeff253afed96378, 0xfec95da2fe5df547, 0xfe4e321cfe499ade, 0xfe276917fe145b2d, 0xfdd9c00cfdc3f666, 0xfd84e71ffd793605, 0xfd7159bdfc96b8de, 0xfc86bc91fc6bb407, 0xfc69d2ebfc63d690]]
def HTl7 : List ℕ := [fw [0x10d3d90910a6f0df, 0x1057360a1034f530, 0x102d9f8d1020ffc2, 0xfcb0a060fbad41a, 0xfa022840f572904, 0xf4e49f80e652404, 0xd3271ae0d1524eb, 0xce595640ce36306, 0xcdc35d20cc0e6a2, 0xc98262c0bce81d0, 0xbb790dc0ba414fb, 0xb27fc9f0abb0ce2, 0xa63d80a0a405d4d, 0xa2d539109fe2bfb, 0x9ea3e4309cba769, 0x92e58c5090ff479, 0x8f1ac3808e2c38e, 0x8ae602b07f02423, 0x7acd317076c356b, 0x754319406eb11ef, 0x64b9076060925d5, 0x6031e240588b2d7, 0x5860a770559eba5, 0x5486cbe050dc98e, 0x49cebac0474c171, 0x3399b9702fb5963, 0x2e80c1302e38474, 0x26d5ebe0255661b, 0x1b5f55c01aa976e, 0x17c2dd7017bbea1, 0x166a5f201247a84, 0xd0611300ad70d5], fw [0x23690348234da55f, 0x231e2cce22d0af29, 0x2250842322378127, 0x217c328e217192b7, 0x216a2958210e8c06, 0x20f11ad81fe17944, 0x1fcbb34d1f7a0d54, 0x1f5ca0891ea20081, 0x1e43e7311e276f4b, 0x1e020df31d38d4c4, 0x1d2732db1d028732, 0x1ceae9201cbfeb97, 0x1c90362f1c6f4600, 0x1c6899741c418fea, 0x1c2f529a1c070132, 0x1bc2f1281afe7528, 0x1ab70c201aa273d7, 0x1a754dba1a58556c, 0x19ecefa419d8e8ca, 0x19d89e2b196196a0, 0x183fae341832edd0, 0x18032c9317491336, 0x1735180c16ff4063, 0x16ec18ff16d53a8b, 0x16c45f961640db3f, 0x161c92b415fed691, 0x15c9cdb4153ff276, 0x14b344751456b25d, 0x13d47deb1338ae91, 0x12d6867012bc7aba, 0x11f255df116fb0d7, 0x113c468510f93555], fw [0x310a5efb307d02f2, 0x307799ed2fd13226, 0x2fa4dfe32f5b2709, 0x2f45d8412ee472d1, 0x2ec92f4b2eb0297d, 0x2e7422b52e25359a, 0x2db12eb12daab86c, 0x2d7e8f962d0daedf, 0x2d04e9242ceb9767, 0x2cbf6a002ca20707, 0x2c6ec35d2c4c1a9b, 0x2c25419f2b801471, 0x2b579fe12add9b0c, 0x2acc2fd02abcfafd, 0x2a9b58162a68a74d, 0x29ff99dd29eba88e, 0x29e168f129e122da, 0x29db3f78296b19c7, 0x28afe48a28af0a30, 0x2876c3402866542a, 0x2780d5f3276ffdb3, 0x276a06db2752085c, 0x2681db2726673253, 0x263f6a3c25cd6198, 0x25b816b125b3d02d, 0x25932922254d39b2, 0x2516779625096e58, 0x25007487249ec5cc, 0x24962dc724960387, 0x241d2c2123ef3f21, 0x23dd4d112399454f, 0x2375ee2923737242], fw [0x44c0cffe44b91843, 0x4450c07443fce340, 0x43d1667143ba45ff, 0x4320d3a5430b9913, 0x4224b72241f2482e, 0x418afe2c417396cf, 0x410f8d1140b6842a, 0x40b2bb013fff200a, 0x3fba30bb3f226fb1, 0x3ee764143e46d370, 0x3de5dbb63d88fbf6, 0x3ccd8fb63bd68ae8, 0x3bd5fecf3b817e3c, 0x3abec9123ab15e01, 0x3a84e7293a844d32, 0x39e03987387bb6a9, 0x385753d73852d019, 0x382275af37ea9c8a, 0x37e818e437b1e348, 0x379c58c537647671, 0x37156ed33700d8aa, 0x36beae1436752bcb, 0x365267b636489a55, 0x363fe22335c1461d, 0x3556aef53532862e, 0x35026ee234e2d740, 0x34da0bf634b190fa, 0x342d803733e8620c, 0x33cf35663236302e, 0x31ae444b31a399fd, 0x3197fad731409c01, 0x3128004d311afc18], fw [0x5824361f58091bbd, 0x57b9f6e757921144, 0x577013a05701fae1, 0x56efcd70568f6745, 0x56311a3755fe33fe, 0x55faf85f55c40951, 0x5575f811556b9683, 0x54efdb2754df02e7, 0x54b03665548b9cdb, 0x547057e25468f135, 0x5459a6d4539c1cb7, 0x530765175233db35, 0x51eae92451021a53, 0x50bc21965087dbd3, 0x5034a5055010ac15, 0x4fb3ae954f65251f, 0x4f01c6ad4efa5ae8, 0x4eaf83194e2164c0, 0x4e1e23984e03bfea, 0x4d1e47f34d0d9908, 0x4c9c5fb84bc3db43, 0x4ba1cce24b92b05d, 0x4b8445a14b603bfc, 0x4abfa1554abc9785, 0x4aaaab514a81798f, 0x4a3aec9d492e9167, 0x492d219749219bb8, 0x48d1326248ace4e1, 0x4895c5de47b0cae0, 0x47abb693464e930d, 0x45e485ae45b3777a, 0x458bd18c457008c2], fw [0x6ce58d746c772a75, 0x6bfeb6916b99dbb0, 0x6a3a8ad06a03a630, 0x69e1545669bde43c, 0x69281ea468cbc519, 0x68b3ce196860ff18, 0x683b44a56798f7ae, 0x6734e48c66e6e329, 0x66d8b84765ed4979, 0x653ca573652629fd, 0x64ec6bc764d5cbbb, 0x64781b3c645ddca5, 0x64067baa63da4954, 0x63cf2b386390adb0, 0x638c294a62fbb21b, 0x62e014c762df968c, 0x62c9aabb6268b1a2, 0x625f01ab615d1b38, 0x60f0d09b609a8ec4, 0x60019e965fbc38d1, 0x5f93785b5f07231e, 0x5e234ece5dc1cc66, 0x5d3baf7c5d31a704, 0x5cfd5dc85cf6b7a1, 0x5cc6f9985cc533fa, 0x5ca54b9b5c1f2eb1, 0x5becfe675bd1598b, 0x5b9844bf5b7b4614, 0x5b395e185acb7041, 0x5aa7ccf75a81312b, 0x59b3e74b58fe7053, 0x58ba646858488d75], fw [0x7d63f97c7d11a9df, 0x7ce899977ce6fabd, 0x7c2a7a537bfdec02, 0x7b9d30cb7b6ee33d, 0x7b625ff97b081ac5, 0x7b013d967af749a2, 0x7a7c28227a60d56f, 0x7a46df3d7a20b5c6, 0x79cfc04679b3abd5, 0x797d2d56791aa17b, 0x790558b978c3e709, 0x78b9eaef78749331, 0x783325bb78309fbf, 0x77ab46e276f94199, 0x76e303f876d4626e, 0x768c993d766dbf10, 0x766a92b976633823, 0x763fd9db75759f8a, 0x756d62b974750d37, 0x7436848173fc1d39, 0x73178bb37304582f, 0x72f5f3727204cf01, 0x71a3a3ea719498a8, 0x70f513c970d68578, 0x709d03d670770617, 0x6fbb3dc66f9e0aee, 0x6f62654a6f3e6b86, 0x6f0df7146ee21e4c, 0x6e763dad6e6a5008, 0x6ddfff826da78c9f, 0x6d95c0516d41a1fd, 0x6d0730f76cf44fe6], fw [0x8e6cb2008e48962b, 0x8e44610d8daf7322, 0x8daeb6008d9eeebc, 0x8d8ee2c38d262a36, 0x8cdb8bb68bed8d6d, 0x8ba010568b4e682a, 0x8ae942b38ae1ee95, 0x8ad98b4089caacd7, 0x895238f388b6b5d1, 0x88520124884f1ed7, 0x884cdeae88238f84, 0x87ccc22687b03d95, 0x879733d7877e8807, 0x874156ca8714ddf5, 0x86efcbc386dd3a53, 0x8597681c8509cdb9, 0x84e7f04c845d408b, 0x843bee308423527c, 0x84164e4784136bfa, 0x83c7dc8683585931, 0x834eda688318b4a9, 0x83054cab82f5b91a, 0x82c239b882b418e6, 0x8251391182412a70, 0x82187b5f8145046c, 0x8122ad9a8111d55a, 0x80df136980bca51a, 0x80b678cd80a60a9b, 0x804f347d80140658, 0x8009576c7fa18343, 0x7f4c116b7e8686db, 0x7d9f51c17d845774], fw [0x9bf859ad9bc02b62, 0x9b7fad3a9b65d9e4, 0x9ae810e19ada105f, 0x9aba4ea29aae0768, 0x9a652c419a0d2350, 0x99f038a5999c8ab1, 0x996818b298fc692d, 0x98eedfaf97dcf6a3, 0x97db5c6197da6537, 0x96e0d6ae96aa360f, 0x969c3d5996864cad, 0x96806ddd9606eb42, 0x95d33a3395d17073, 0x958f98589577e9b5, 0x956db313950b170f, 0x94ed9a5d94787aa2, 0x944e17169442dbaa, 0x9436865a938a5cc6, 0x9370bea692c48fcb, 0x92c0e51b92b10f8d, 0x926e833292572b57, 0x9218963d920a8774, 0x91ee3f6891852117, 0x9153e57b9136b7f3, 0x912d594190fa0061, 0x90d5a5ee90cda4ab, 0x90818c7d906ae66a, 0x902a6e5e9028c8c7, 0x9027d8c48fce91b1, 0x8fc8e1e58fb8413f, 0x8f6a78e98f6918b1, 0x8f62231a8f153e1d], fw [0xae292850adb0e618, 0xada0548aad432bdb, 0xad20fc10ac64b9af, 0xac6362eaac4f9812, 0xac3d5634abb82c9c, 0xab97e36faaed57b1, 0xaaeaa359aad321c3, 0xaa368f30aa3052cf, 0xaa21f9e7a9d22434, 0xa99e1b0ea9410fcf, 0xa8fda5a9a8f332c8, 0xa8714a40a8486d90, 0xa7f0d99ea7eb2d56, 0xa7db2f1da7b8e7e3, 0xa7a99764a7644364, 0xa6eb7832a697e68e, 0xa6976ee6a5e67e48, 0xa5ac73f7a596c46a, 0xa5822953a554be50, 0xa5204488a4fb8f85, 0xa4edf1d1a4960f76, 0xa48aa93da3983f3f, 0xa3067afaa3067a21, 0xa1fd18dca1bc589a, 0xa1947fcba0adbba4, 0xa0abdb93a04ef660, 0xa02d2b0ba0101f19, 0x9ffc7a229f727ec9, 0x9f5c8c629d5ea406, 0x9d0d856d9c96c0ce, 0x9c8d613c9c59ef52, 0x9c2ef77b9c191eac], fw [0xbf207767be959e3b, 0xbd6d10c0bd09dd24, 0xbcc409bcbc1feec7, 0xbbd5ba2abbd01046, 0xbbbf5257bbaf2048, 0xbb997ff7bb56cce9, 0xbaf44b5fb9ea4330, 0xb9e0e39eb99bc470, 0xb997f858b995183d, 0xb98decfbb97d8c2d, 0xb909e192b8d32f9c, 0xb8d0ed02b85b6cd1, 0xb85482b4b7f576d1, 0xb7b9d96eb734c313, 0xb6e23143b6a65dae, 0xb69c7a03b684f054, 0xb66de3f6b60d788f, 0xb6012c1eb5b02f2d, 0xb5587bdab544548c, 0xb534d976b4fe651c, 0xb4991b99b446fb3a, 0xb42bd94fb4091a90, 0xb3fa8a3db3428a13, 0xb2e59dccb2ca0e87, 0xb2c736f9b25e9971, 0xb237bd7cb1abf0cd, 0xb1a19978b14bbca1, 0xb0706359b068fc74, 0xb040ef80b029db4a, 0xaf0ce2cdaef62dbf, 0xaebacd31ae80dba3, 0xae6347faae34b047], fw [0xd0b0822dd067af94, 0xd046a8c9d03b0288, 0xd02e84f2d024aac8, 0xcff7dafbcfe24cec, 0xcef43822ce795849, 0xce572deece20f0fa, 0xce0c9f81cddf7285, 0xcd4c3259cd401038, 0xcd0ff177cc9845ee, 0xcc73af8acc591f82, 0xcbdac6c8cb791380, 0xcb3af0f9ca6ff47c, 0xca62896bca5c4fbc, 0xc9f55cefc98dc371, 0xc9188e64c90baefe, 0xc9058b4cc8ed2aaa, 0xc8dff2a8c82ce213, 0xc7e38509c79f13eb, 0xc799444ec778bad2, 0xc715a1dbc713dcec, 0xc6f21c12c6f19d70, 0xc612dde2c5d7d16b, 0xc5727187c5445c00, 0xc4dea8f8c4b39a4c, 0xc4a87b65c3db8d79, 0xc357f2dcc3579ee0, 0xc2fcce32c239bdb5, 0xc11996bac1103728, 0xc0b72e13c072c471, 0xc02a167dc00bc323, 0xc0028326bf67b11e, 0xbf552b2ebf38fed5], fw [0xe1ca0544e1c9ff6a, 0xe1c2ebaee1b63ec6, 0xe143e85ae1322e03, 0xe0a2c4b3df965649, 0xdf5a1966df3b96f8, 0xde60ae83de51cab0, 0xdde494e2ddd68619, 0xddd2902add4c1bf0, 0xdd25447ddcc5ff06, 0xdc9e73d3dc5fd4d5, 0xdc4d8b22dc46d747, 0xdbf66d03dbe9209d, 0xdbbd51abdb9e0831, 0xdaf13be1da56eb01, 0xda1617d3d9eb1df2, 0xd9813b08d9737129, 0xd918eeaed8449228, 0xd7a9ef6bd7a321a6, 0xd77a03ded761f64a, 0xd72300cbd70c10ba, 0xd6c886ebd604116f, 0xd5ffbe77d5f10b49, 0xd5d51b03d59fc3a9, 0xd5748a3ad564a2e4, 0xd521342cd507c56d, 0xd44b1fb9d440569b, 0xd41dffc9d3d5d277, 0xd34a86acd34484de, 0xd313f8b4d251e77e, 0xd21b2562d18790c3, 0xd178021dd16366c1, 0xd14c118dd1178f16], fw [0xf4ea8580f4be6af1, 0xf4b578acf4ac2fcd, 0xf415f81af406de2e, 0xf3a72dc2f332f8f7, 0xf329ce11f2b82546, 0xf274b68ef0cfc4c4, 0xf078fd31efb984d4, 0xef537b22eee55f57, 0xeebb7d91edbffaca, 0xedbcf75fedbb31f6, 0xed6ee98aed607e70, 0xececdae6eceaa6d2, 0xecafb7ffec91dfa5, 0xec54828aec1c1a3a, 0xebfc90afebf77d3c, 0xeb9e29d1eb6af2a5, 0xeb57341deab25b70, 0xeaa30deeeaa1efb6, 0xea82ebf2ea5c16fa, 0xe9f30c51e9b69983, 0xe954e562e941e156, 0xe9367038e8fab74a, 0xe8af9bbde7ef7edf, 0xe7b735f6e7b60bcd, 0xe731d889e7213f0a, 0xe6ca5af0e5bc374a, 0xe5806475e56a367c, 0xe50ffea2e4ecc6b0, 0xe3187427e31591da, 0xe2a7d365e29b255b, 0xe25d7f7be236df8d, 0xe216970ee2071cae], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffb464d4, 0xff6c6930ff6c06d5, 0xff2ce6f3ff1b82de, 0xff195288feff253a, 0xfea29e14fe93359e, 0xfe710362fe5df547, 0xfdc0cf62fd8d3b00, 0xfd882da3fd7a427a, 0xfd2af310fca3230f, 0xfc95b160fc6fe9af, 0xfc6ecab9fc3c61fe, 0xfbe4cc36fb37883e, 0xfb26128cfaf13416, 0xfadc914dfac3725d, 0xfa22426af9a40a18, 0xf9a10d84f89bb33f, 0xf81b96b7f7ec700f, 0xf7bc4525f79e00cf, 0xf78e48a3f693916e, 0xf658b878f59e5e6a]]
def HTl8 : List ℕ := [fw [0xf3a72dc2ed607e70, 0xe731d889e5bc374a, 0xe143e85adde494e2, 0xdcc5ff06dc4d8b22, 0xd41dffc9d34a86ac, 0xcfe24cecc612dde2, 0xc239bdb5c0028326, 0xae34b047aad321c3, 0xa8714a40a7eb2d56, 0xa7644364a6976ee6, 0xa1fd18dc9606eb42, 0x94ed9a5d8fc8e1e5, 0x8cdb8bb688520124, 0x8423527c82412a70, 0x8122ad9a80a60a9b, 0x7d63f97c7ce6fabd, 0x7a7c2822797d2d56, 0x6fbb3dc6683b44a5, 0x63cf2b385d3baf7c, 0x5becfe6758fe7053, 0x577013a04e2164c0, 0x4c9c5fb847b0cae0, 0x45b3777a457008c2, 0x40b6842a3ab15e01, 0x387bb6a937e818e4, 0x35026ee22ee472d1, 0x2c6ec35d254d39b2, 0x1c07013219ecefa4, 0x183fae340ce59564, 0xcdc35d20bce81d0, 0x559eba5049cebac, 0x17c2dd701247a84], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffe93359e, 0xfc3c61fef81b96b7]]
def NB : ℕ → ℕ
  | 4 => 1
  | 5 => 4
  | 6 => 18
  | 7 => 15
  | 8 => 2
  | _ => 0
def HB : ℕ → ℕ
  | 4 => 0xe69fde1
  | 5 => fw [0xc5b7f14e89be973f, 0x4411e283009c6279]
  | 6 => fw [0xfc63d690ed56e1be, 0xdf3b96f8d2360f49, 0xc507da5fb41b3cd8, 0xa407ddc795cf2a2e, 0x84ec3b927884a387, 0x6834fed957e60553, 0x4966ba413a9beaaf, 0x2ca207071ec6698c, 0xdcbc71c0062a027]
  | 7 => fw [0xf59e5e6a, 0xe2071caed1178f16, 0xbf38fed5ae34b047, 0x9c191eac8f153e1d, 0x7d8457746cf44fe6, 0x58488d75457008c2, 0x311afc1823737242, 0x10f9355500ad70d5]
  | 8 => 0xf81b96b701247a84
  | _ => 0
def HT (s b : ℕ) : ℕ :=
  match s with
  | 4 => HTl4.getD b 0
  | 5 => HTl5.getD b 0
  | 6 => HTl6.getD b 0
  | 7 => HTl7.getD b 0
  | 8 => HTl8.getD b 0
  | _ => 0
def PTl4 : List ℕ := [fw [0x13400, 0x453420022324005, 0x6351001b34500383, 0x2400733310076314]]
def PTl5 : List ℕ := [fw [0x101361014834300, 0xff3500118210015c, 0x3150289332025f74, 0x1014020601dd3200, 0xda35100d635100b, 0x832102a021001482, 0x350050361031e314, 0x1c6330031531300, 0xd430202eab01003b, 0x360003436100b235, 0x1011c21400c70000, 0x5034101e531200c, 0xa2150034341008c3, 0x52000a3130045312, 0xd9a5002c635003, 0x4933102b3314005f, 0x3610111232036232, 0x100ba33203413120, 0x1eb351001423201d, 0xa34102e134100673, 0x5000df332026c315, 0x39d260005e35001, 0xc1343014b32101ed, 0x204011c20302fe33, 0x4009734202653140, 0x349314009d21500d, 0x133001ee31400c77, 0x25012a2130001000], fw [0x41315027c20601, 0x1530300303310252, 0x3500106331002432, 0x1011932300183130, 0x1b040000331005, 0x9321007536100913, 0x240069361003b340, 0x2a0232003435100, 0xd732301cc3210059, 0x33101f3352003b35, 0x1fa35000743320, 0x15c314003536103b, 0xd35203b735000313, 0x1300183630028324, 0x17f351001331201, 0xa5360001f31400c7, 0xb500217360002a35, 0x15536101fa3600, 0xda304003833100b, 0x333003b936100be3, 0x30011823202d2351, 0x2fb21002f320502, 0x6c36100b33600072, 0x313013035100f432, 0x13b31000153310, 0x122351014f350011, 0x9352009330400b33, 0x5000103120109351], fw [0x1f8352013d31501, 0x633400069341033a, 0x350005f351000720, 0x40001a1200dd3160, 0x112030109361010, 0x31300f631500ef3, 0x15016f321008c314, 0xe434100ea36100, 0x5d32000dc31500dd, 0x31400d636100a931, 0x500cc35101953510, 0x8d3520040330015, 0xb314015f31201593, 0x3400b13340001724, 0xa832500a334500, 0x203320140324011b, 0x3210126312008431, 0x50080315007b3340, 0x4f3010104361007, 0xf352027135200ff3, 0x3006b325003a351, 0x65334006935100, 0x5f34500e1323005f, 0x34100f3323005534, 0x500ef31400cc3610, 0x39243004e314001, 0xa301004c345023e3, 0x2100c333100d7334], fw [0xcb3, 0x1502d03340168351, 0x1fe325021531502, 0xb5323005d30300c2, 0x3400365303029733, 0x401f4315020e3310, 0x1f136102e5321000, 0x1b0301e633500c7a, 0x1201d731401d6341, 0x7533001da36100, 0x9d232007934301c7, 0x345010934102eaa5, 0x101bf312010a3320, 0x1182150027343023, 0x233100ea35100112, 0x101ab31501a4335, 0xd6341023331400, 0xc6321011c2040001, 0x72001eb361020a33, 0x4015a20300b23310, 0x10d30300ca232010, 0xf31201d5321005f3, 0x31014c335008b301]]
def PTl6 : List ℕ := [fw [0x7721301c0b1200, 0x7520301693410055, 0x6140019312020d31, 0x5020c31200732150, 0x31b3400085b0301b, 0xd7510111371027f3, 0x700139b5402c6370, 0x135b1401ff31300, 0xa133000557140285, 0x3300120a21015520, 0x600662350148a530, 0x20340001c000005, 0xa304014036000557, 0x130041313026c372, 0x2f0306013320603, 0x5820502b72600314, 0x36000cf714022232, 0x100c272500ec3040, 0x139a63022cb0301e, 0xb3350120b5101782, 0x12013db61011eb54, 0x11f3500135a2300, 0xc00001d43500293, 0x37001e531200ec30, 0x5019c2120139b210, 0x3143700007000002, 0x9270035934003803, 0x401e336102c6340], fw [0xaf332036f35000, 0x17315008d206029a, 0x20400053300190a5, 0x2002920501442300, 0x177b2400cfb24017, 0xa341008ba01000cb, 0x120148b3100e5312, 0xb5215005230301, 0xb220500683430128, 0x30400b021600c2b1, 0x3015520400dca030, 0x550000025321013, 0xdb310083332015fb, 0x25005100002b1370, 0x3f760014320501, 0x48a62004e3400007, 0xb0300cb34300aeb0, 0x3024033000173010, 0xacb01002d360039, 0xb35001d3b42023f3, 0x4022b32401bd741, 0x1bdb31015b33000, 0x2d2100025360013d, 0x101037a30501d3b6, 0x22723200822150, 0x121221013da20007, 0xe21602a036001982, 0x402f03040243212], fw [0x1d33000da61501, 0x59360009030402e9, 0x20601d2351015934, 0x30a31200413030, 0x1c0a530141710001, 0x420500cf61500857, 0x6001a334000bb214, 0x59204009030600, 0xae7140188206027f, 0x360031434002ceb1, 0x40005370013da410, 0xa3a04028420400c, 0x9221019b20500a42, 0x1201af20400c5321, 0x8b000020b22102, 0xf3334012231202b6, 0xb61000771000dd20, 0x4002233002673150, 0x1aa26002c6360029, 0xf20600b6312007c0, 0xc034302ea314, 0x1c9350015935001, 0x853400254b040175, 0xb61023c340037430, 0x40257a1202302030, 0x186206029e204020, 0x4b63000532100f52, 0x4008e3040200b53], fw [0x204a21009b32100, 0xd8205028420302be, 0x31501f534001ee20, 0x50190331025c2210, 0x1e3b610204b41003, 0x3225004032101882, 0x400c036201c4203, 0xae71600dc00000, 0x873020055101020f, 0x35200c276101d3b4, 0x300d5000031b3500, 0x207361034a206013, 0x436000c023200b63, 0x6200963320109214, 0x67315013432102, 0xce7610255b530104, 0x306003f730014832, 0x1020322102143060, 0xae7200326323014, 0x5332028131600152, 0x2401522040019320, 0x29d31402e920401, 0xaf20500103020220, 0x760029a335029831, 0x5012537001e33410, 0x2e370023a203025, 0xc230009736201812, 0x21009b2100098210], fw [0x358203002421003, 0x5322000e33140203, 0x203014d204030c37, 0x3620500c13050, 0xab202024735101f, 0x8207012536001593, 0x7003361000085750, 0x124331035e20302, 0xe8335039b340013d, 0xa31021833202a821, 0x2008334100143010, 0xa635001e9205020, 0x4b6401eca1601233, 0x3102ae36002de315, 0x366314004232603, 0x653500051b5101ce, 0x350026133001e3a0, 0x202d933502122040, 0x4c3700133207014, 0x350021730400bb2, 0x3202d333402d0314, 0x13d604015520302, 0x143040312b2101e3, 0x713002632000ae71, 0x22a35101403400, 0x22c75000b6343012, 0xdb03008421202012, 0x400cf7620166340], fw [0xcf712000131201, 0x23360030f22000a4, 0x301014722102d7b1, 0x30119304013c2300, 0x169332008330100e, 0x5302019730503143, 0x5000232140283221, 0x1ce30402f720502, 0x63a5401dda010097, 0x312004a210015527, 0xc275100473210, 0x197360029a221005, 0x5a51004521200c33, 0x2100eb20302bf330, 0x19732102a334000, 0xaa2030315335008b, 0xb500051b61015220, 0x70021221031b3600, 0x4520200ae760003, 0xa21202c020400a22, 0x12007e21000df324, 0x2182040236b5300, 0x48b2100dd2030336, 0xe0202ad221039020, 0x402fe31601c53210, 0x2fa315022cb6401c, 0x9330015835001373, 0x21030020300cf730], fw [0x87304004033403, 0x5e2060277206039c, 0xa60003a313012535, 0x22371029f2030, 0x16370006831202d, 0x9206012da61010b2, 0x4003331502e4332, 0x21201000536000, 0x2a3130104304006c, 0x3040010371028131, 0x50192313003f7400, 0xea2050259205019, 0x1321014320300773, 0x1001e3140278203, 0x1bb35001a720503, 0x4b370006e2030074, 0x321015e22101b130, 0x40220b04025b3030, 0x6b34000a131202d, 0xb22501453010254b, 0x61009a35000ed360, 0x30130401ac20503, 0x3204024120702b0, 0x340012d76001b136, 0xa33102ae3700, 0x35e205009e370000, 0x8314003322600a13, 0x2001f243028c204], fw [0x48a5100df33100, 0xaa22502ff3040137, 0x340032c221012d72, 0x22f33201a72030, 0x223320287312001, 0x33040296b31011f3, 0x30018776102d7a24, 0x1332040382b0400, 0x55b5102ff3050071, 0x761026d342004521, 0x30060313005c3320, 0x11237100c1321019, 0xc203005b32102f03, 0x7001552050078221, 0x11f340015fa0400, 0xc032500b12120281, 0x371017576101a831, 0x300b930101bb3400, 0x13430501ce360003, 0xf72000f1301002e3, 0x60021e33200af314, 0x2a6316003620601, 0xa2204023e36002a2, 0x20300173710148b2, 0x1022c716002d3700, 0x236a410071721000, 0x5340031b37000a03, 0x300423150188205], fw [0x210332023e37000, 0x2134200ff2120097, 0x33002a933202f720, 0x300af30100933700, 0x2a5332008e370000, 0x22210141b5000973, 0x24009631400bf350, 0x19330005332100, 0x2323200c27410158, 0x37000a6312023f30, 0x60085a130007a200, 0x62020013316008, 0x312015b350001c7, 0x21035b20402ebb51, 0xf321001d34002, 0xc6350009933200d6, 0x3400010361033230, 0x6001521300e82040, 0x3032030094b2100a, 0xe740000ca02026b2, 0x4006e201028b352, 0x5325007437000, 0x9e3600000332021a, 0x3040214305020121, 0x40051a41022f3140, 0x2a22600013306021, 0x7360023b33202ae3, 0x402a63710243203], fw [0x211301020472000, 0x5a32100857150176, 0x210000cb5201b130, 0x500743310007b130, 0x214321018775102d, 0xb2200090307009b3, 0x200254b0302d6352, 0x154324001936001, 0xf82040047315004a, 0x2130056301026734, 0x2008d20400c23610, 0xc0372004730400e, 0xf305008bb61020a3, 0x2100433450236a60, 0x3f334003d31501, 0x7575102023030111, 0x332033230400af37, 0x10305b6100b63250, 0x1ba33202ef36000c, 0x4b50027c205026aa, 0x100323310365360, 0x133200e022100, 0x2d34502a22040198, 0x205000ca04002e34, 0xa037000bc3340, 0x2d3400033243009, 0xb330002534501b22, 0x400232100052305], fw [0x12931200a036002, 0xa4213014f2120010, 0x2210016360009432, 0x5011631400e93300, 0x9c2320168321004, 0x2325010e31200fa3, 0x21008f335021a312, 0x23e340035b20502, 0x1733100133310088, 0x3350087312024120, 0x40336e0101a93120, 0x128305011d232007, 0xa3320006203012b3, 0x21022c7200075336, 0x1a212002033002, 0xf0305026b20701b8, 0x340008e306000621, 0x2003627001522060, 0x72335004630100f, 0xea04011523200263, 0x25019c202037a312, 0x6f315006d32401, 0x18340012534001ca, 0x205021a350004231, 0x202ef35001513210, 0x1cb130036204010, 0x431200973200048b, 0x30060315030c350], fw [0xb3203015220500, 0x3f714003a20300dd, 0x346011420302c824, 0x302ed352023b3140, 0x29f204011234100d, 0x9335007c70300df3, 0x250055b6101d4360, 0x34572100d233400, 0x9030501ddb510324, 0x3400296350022f31, 0x5000ca6302f32060, 0x257b0301d4370013, 0xf3130020350029a2, 0x600717510230204, 0x20e221012337000, 0x5561301223300112, 0x36101e5304007f35, 0x3920500c23510, 0x7f21000ba315006, 0x2321016a23001e37, 0x61001a2020214370, 0x56314035137103, 0xc3040005350010c, 0xa1200af361000a22, 0x100a631500ec3030, 0xff20502ef370012, 0xd740010021202f13, 0x12009c2100119314], fw [0x111314016a22101, 0x8332003f7340070, 0x301001a203031530, 0x602b530400e73010, 0xca05000cb51034, 0x920401ca20401d43, 0x2101693710048a64, 0x178207003f75003, 0xc360022d204002d, 0x330011c321018773, 0x100fa33401583600, 0x4b340036f36002b, 0x9303000cb1300cc3, 0x500332312003fa61, 0x12f35100acb5100, 0x1cb15016a2270050, 0x3020168334011020, 0x500ea2040177a500, 0xdc74100a3b63017, 0x5731030327000eb3, 0x150103232009a370, 0xcb540094b2301, 0xab207002920600bc, 0x221012f37100e232, 0x30007b1402592040, 0x2df212001ca64002, 0x2221002d35000717, 0x3100452030152334], fw [0x70325002230201, 0x1e710007c6120142, 0x22103983500051a6, 0x10373203006d7240, 0x39420401e0b50036, 0x2050000301012f3, 0x360334a60007ca64, 0x12b335018820701, 0x2332101113160359, 0x3600220b03016337, 0x7c60501273240, 0x19c2070071a5302b, 0x36000bb210021d3, 0x300025330023e350, 0x51b01006da5302, 0xb0350011eb500374, 0x303035e270003620, 0x302d9205010e3050, 0x9e35000ba212004, 0x8b010197303001ca, 0x1034a2070296750, 0x14e312033230500, 0x47305011631600e3, 0x30101123350220b0, 0x500d5b6202b93500, 0x1c330300a8321017, 0x53610029204009a3, 0x6001c6305003fb34], fw [0x30020500a3b6101, 0x8533000c4a230162, 0x31301b630201ce32, 0x101693610139a410, 0x2f3204037c35000a, 0xe750039b37001e13, 0x3400fc230004c350, 0x486130094b2500, 0x89350005420301c9, 0x3600157334009472, 0x5015834000ca3010, 0x277204013e212020, 0xc340010cb52004c3, 0x60001b20402b0370, 0x51a21028230201, 0x293040085b520187, 0xa6001e374102ef34, 0x197340036f3700, 0x1c631202d9221003, 0x2203038d340037a3, 0x4011b30100af351, 0xd820600e333201, 0xd434000163400047, 0x3700094a64031e36, 0x8574000022010, 0x35204007e215013, 0xf315008e30501153, 0x5000ff332006db24], fw [0x4e370018020301, 0xb6312009831201dd, 0xb610191346002920, 0x300dcb53009a3400, 0xc1303004c340039, 0x5304035e20400516, 0x202f031200d5b64, 0x16350004e35001, 0xccb2100292200017, 0x3140296b5000c2b6, 0x10051a5102143340, 0xdd20600a9205036, 0x23600051b41034a2, 0x400ef3040094a02, 0x3983040055b2101, 0x3da21026b2060139, 0xb5102bf340001736, 0x100c4b5100c53400, 0x1d634000c2b54004, 0xe360001733200dca, 0x6200c1306003f713, 0xec313030631202, 0x1922100c2b510120, 0xb500382b03003a20, 0x20060301003c3030, 0x8220500aeb6400a, 0xcb5302bb20303593, 0x5000b32120051301], fw [0x1d2371003921501, 0x1ea6300382140105, 0xb1300a8304036534, 0x3521400673320, 0x592060303205014, 0x370012f36100d33, 0x320054205014d203, 0xd5a0302ae30500, 0xdf3720177b230129, 0x313013db510200a6, 0x7522103732050, 0x20735102a633201b, 0xb31501ca203002e3, 0x5002bf3600050312, 0x37436000ba30100, 0x242140148a610194, 0x204009e34001ce37, 0x105a5202547410, 0x332370039b360035, 0x9370036f34000717, 0x41015fb23013da61, 0x315304001421502, 0xb530501123510115, 0x3040303206024921, 0x4013c22101782030, 0x19b346000d34000a, 0x8306028133201543, 0x2301293020186205], fw [0x26b20500cb312006, 0x73140011330002f2, 0x2100031000007740, 0x1f4350016a22001, 0x11315034a205002d, 0x32100cf70200dc72, 0x1024c32101bdb610, 0x3653700041235017, 0xe22101a930302853, 0x400120a630067361]]
def PTl7 : List ℕ := [fw [0x1ba520005a3000, 0x22b61002a6030017, 0x1010019b520002b6, 0xba60003a7040, 0x251000036b60000, 0xab300018b65001b5, 0x30001b200010b30, 0x50000023e3000, 0x1be520002b10000d, 0x1020017b53002350, 0x2bb7000037040, 0x1aa74001be62000, 0xea210018a030023f, 0x30001bf320007a60, 0x19a63003ab6000, 0xe10000253060021, 0xb600019b710022a4, 0x1003810000347600, 0x1fa600018a24002, 0x5b70001860600030, 0x121000023f40, 0x2000000721300, 0x3c100001a321002b, 0xb500026f02002ab7, 0x16b52001c2040, 0xb720001000000, 0x1000030a5000000, 0x15b530002730], fw [0x19621002fa0300, 0xd1040026b610009, 0x7210002b700021b7, 0x347030022b210, 0x1fb40002d726000, 0xe6240012607001b5, 0x600013210025b21, 0x2a705000210000, 0x1330001ab600007, 0xa50003bb60000510, 0x1da6400347700, 0x1cb150013102002, 0xaa70003e60500090, 0x101000014721, 0x6030014b7000, 0x311000008b400006, 0x602002d605001270, 0x6002410000070000, 0x1ab04001bb13001, 0xf100003c605002a6, 0x5001b7130005a60, 0x3ea70001a60500, 0x411000008a700009, 0xa70001ca24002a60, 0x20034360001be610, 0x257030036b70003, 0xc603001bf52001ab, 0x65000ea700026e50], fw [0x10a300016b7000, 0x3bb700026f03000e, 0xa040020b600020b2, 0x1000c00000117030, 0x1fb64002d607001, 0x7102001eb520022a, 0x230000b51002fa05, 0x20750001121400, 0x24603003e2030006, 0x10000187260022b7, 0x1003c6070009b410, 0x31a500003703003, 0xdb5000343700021a, 0x63001da710020610, 0x5b600001a7000, 0x3a700018a040011, 0x6140009a40000874, 0x3e603001fa710, 0x1f7500032100000, 0x1370001ea61000b6, 0x300036030011607, 0x1b504001160600, 0x1c703000a0000020, 0x340003a7030008a6, 0x1b40500126060, 0x3b100000e224001, 0xdb51002b7400001b, 0x600016b400041605], fw [0x9b70002537000, 0x126050026506000b, 0xa70001be02000773, 0x2350400326040, 0x23f10002ab60000, 0xb6050026102000c6, 0x7001db21002f604, 0x246060003b7000, 0x22a400039a700031, 0xb51000eb70002350, 0x60011705002bb300, 0x19a400038a60001, 0x14b05001b1, 0x20023102000c703, 0x25b150008b3000, 0x1bf64003d3210004, 0xb600025305001b40, 0x4002d703001bf610, 0x8a300011321002, 0x4b640010b70001b5, 0x2000f7070005b50, 0x23b53002770400, 0xd0000031a410022, 0xb640020b70002070, 0x3002c60400131030, 0x2ca70001be12000, 0xe2030021b5100237, 0x400023e650020b64], fw [0x1b210020b5000, 0x26712001c7140017, 0x9b30003d35, 0xa210026e130, 0x2b3400014303001, 0xbe630023f64003b7, 0x40023404001fb50, 0x1770000d10500, 0x1c2240023f65001b, 0xe0400201010031a7, 0x2d606001b1040, 0x217020014604000, 0xf607001c6240009a, 0x61001bf130012203, 0x20a61002f20300, 0x19b500004603001f, 0x70300117040034b6, 0x2a4000031000, 0x117070019a70000, 0x3b60003960300017, 0x300025b03001cb70, 0x41604003e60600, 0x26504000e2210000, 0xb6000264050031a6, 0x2b30002a7020, 0x6a60000b202003, 0x8a70003ea0300130, 0x171040004b70], fw [0x1d321001bf4300, 0x1b4000028b500020, 0x721003d750001ea4, 0xb7100013400, 0x2fa060023b02001, 0xfb700006b6000421, 0x3fa010042605, 0x19603001a70300, 0x1310400006040001, 0xb40000fb610020b0, 0x30026e0400316030, 0x1ea500006302002, 0x7101000f1000036b, 0x5100426040021a60, 0x13600026f4200, 0x23100001c6060028, 0xa6000223210001a3, 0x16a60001b4020, 0x261030020100001, 0xab21000c6050026f, 0x50001be03001d100, 0x20b400032a6000, 0x26f6400264040004, 0x7020002b500026f6, 0x100363500023f420, 0x265030036750002, 0xd7150031b7100180, 0x2f2050016a70], fw [0x41000038b6100, 0x132500200000000, 0xa50001fb03001eb5, 0x7a400005a400, 0xf604001da60002, 0x7103000c60300187, 0x60032a710019a60, 0x1db600034b5000, 0x47030036100000f, 0x70600007030001a7, 0x2001ca70000b7050, 0x7a300005621001, 0x71050038a71000b7, 0x2001ab030026104, 0x39100001c60300, 0x21a700005b72001b, 0xf650039604002640, 0xe7050023e630, 0x14706001db40000, 0xe70400036020000a, 0x60001be540008321, 0x1a7050042a6000, 0x4a400007b200025, 0x7050023104001c60, 0x50018b7000203210, 0x2f7030036a71002, 0x8b20001be53002d1, 0x23f53002a704], fw [0x1b1000023e1400, 0x1bf140002b40002b, 0xb400016b30003461, 0x3000f70400270000, 0x1bf12000aa70001, 0xa700023e13003b7, 0x3001a7040023f43, 0x23f52000eb7200, 0x6304000f221001b, 0xf04002bb600038b7, 0x1002f60700186050, 0x32613000e606003, 0x1604002376000037, 0x20026f040018203, 0x2a300022b6000, 0x203500006a700026, 0x403000f621004160, 0x3000b3120009b400, 0x1c1000003701002, 0x3e02000022100207, 0x7000177200024000, 0x1b700023e6000, 0x20210001f350000e, 0x621000bb60002f10, 0x15a600023e320, 0x406060002321002, 0xc704002160500006, 0x210009b21000b204], fw [0x41a700023e4000, 0x4b520026e620034, 0xb03000b704002530, 0x30022b700023f120, 0x3d3300026f65002, 0x8a30002cb6000007, 0x40030103002b100, 0x34750000a10000, 0x3db70003c204001b, 0x50000017400001b3, 0x2a000001ca040, 0x3db30002b321002, 0x6e54000ea030003b, 0x510007100002f206, 0x2b230036b5000, 0x23e620005a31000f, 0x605001ea700023f6, 0x1003db21003c6040, 0x18a210032a61002, 0x6e60000ab400011b, 0x21002b721002b730, 0x1b230032b5100, 0xb530039a500026, 0xf12002f6050026e0, 0x20007b6000017600, 0x3db40000c100000, 0xf207003272300216, 0x40008b60001a304], fw [0xa61000370500, 0x5b61001ab70003d, 0x7300027104000f60, 0x30026f62002d7060, 0x9b510023f54001, 0x1100001922100300, 0x28b300007b50, 0xe603000932100, 0x8b210020b61000e, 0x7060034303000c70, 0x5003ca040007b620, 0x602000b314001, 0xfb6000013500006b, 0x70003e100000d103, 0x2c000003435000, 0x24604000e7140021, 0x60300186210023f6, 0x2003db6000122210, 0x1d7210018204002, 0x37500003a600014b, 0x2100066030007b70, 0x26f52004260300, 0x231050018604000a, 0xa400005b30000ba0, 0x2001370400207600, 0x28b60003fa03000, 0x6b020005b51002a7, 0x30005b700007a20], fw [0x7a70000cb6200, 0x22b400003604002c, 0x703000bb12002a60, 0x4001672100217030, 0x203030041a60001, 0x270300091000006a, 0x630005a620001a40, 0x2c602001160500, 0x3b530028a20001c, 0xb720004a630002b2, 0x10005b71000d1060, 0x25b060002721001, 0xb600005a50000b7, 0x30009a71002c603, 0x28b70000810000, 0x10b500001b250000, 0xb54001bf50000b60, 0x4000ab5300017250, 0x40204002d603003, 0x86030009a30003c6, 0x6000ab700010b40, 0x26f140003a6200, 0xb620009b600002, 0xa640022b500026f1, 0x3003d72100406030, 0x326050018100001, 0xa100002f7130001a, 0x640025b040015b40], fw [0xf6060011b7300, 0x34b040009b540002, 0x3300009b50002210, 0x60100141000, 0x14703002bb21000, 0x8b240026f6000207, 0x400038604002f606, 0x11603002c70500, 0x7b64000ab50000e, 0x2040016b50001270, 0x5001be500010b510, 0x30104002aa60001, 0x4b030009a600009a, 0x6300131050040607, 0x16b60000fb6300, 0x12603000e604000e, 0xb63002f603001bf6, 0x2160200143050, 0x8a630004a70002, 0xc702001bf020007a, 0x130036b30000db51, 0x38605002532100, 0x1ea60002b3300019, 0xb4000330000006b0, 0x40005b530012a030, 0x1a50000b602001, 0x63210004b500028a, 0x700028b400018703], fw [0x2fa71003b70500, 0x331040023f600029, 0x6050023f02000bb1, 0x4001e1000001b500, 0x1b313001bf03003, 0x43040004a600032a, 0x700016b53002f715, 0x8b500004b4000, 0x126210023f500006, 0x7020005a41003260, 0x3000ca7300257060, 0x26500001e603000, 0x2a60003470400203, 0x70000ab54000ba63, 0x227210040a0400, 0x3ab50000e6050001, 0xa600014b13002170, 0x50036b40001a7210, 0x3601001be60001, 0xa60000ba04001f3, 0x300191000013b41, 0x12b63000175000, 0x2cb7000116040000, 0x2010019a50000460, 0x2003ab7000406050, 0xaa610023730001, 0x8221003410000327, 0x500036050021704], fw [0x11b75002577000, 0x14a240005a70000f, 0xa070042a70003710, 0x40039a6000017210, 0x13a520012a74002, 0xc605000bb7000261, 0xf7270010b53, 0xaa60000d10100, 0x3a1000011a14001a, 0x3030015b60001ab6, 0x3003e604000fb640, 0x1db500002a70000, 0xeb610024a7000406, 0x40019b510034b70, 0x24605000110000, 0x22b300014704003c, 0x7030000b50003460, 0x3003d10000087210, 0x1db30000db53001, 0x61000018b630008b, 0x700025b050010a62, 0xc6020017b5100, 0x18a70000c707000f, 0xa710000b70000e70, 0x3000ea24000cb640, 0xfa210008340001, 0x9a21001c70400143, 0x21000fb41000da62], fw [0x12a21001be43000, 0x7b4000052210028a, 0x50002fb610007330, 0x14705000670500, 0x1310100253040023, 0xe500012604001860, 0x3001c604002ca600, 0x25721002d604001, 0xdb700028a4000067, 0x30014b150011706, 0x16a610005a2100, 0x401000007b300025, 0x7040012b610015a6, 0x20031b50000c7020, 0x1bf510016b21000, 0xab60001172100203, 0x600026e030000a70]]
def PTl8 : List ℕ := [fw [0x1040000f5000, 0xe600000f650000, 0xe530000e520000f3, 0x20000f4000000000, 0xe200000401000, 0xe6200001030000f, 0x420000f300000101, 0xf63000040300, 0xf6400005010000, 0xe410000503000040, 0x5000050600001000, 0xb420000e64000, 0xf510000a510000e, 0x5000005020000e51, 0xe610000f2100, 0xe320000f540000, 0xb400000e630000f2, 0xf5300001050, 0xe210000400000, 0xe5400001020000f, 0x620000e650000e10, 0xf610000f5200, 0x10600004060000, 0x5040000e310000e3, 0xe4000005050, 0x4040000f10000, 0x40200005000000e, 0x420000e430000f31], fw [0xf, 0x430000f410000f60]]
def PT (s b : ℕ) : ℕ :=
  match s with
  | 4 => PTl4.getD b 0
  | 5 => PTl5.getD b 0
  | 6 => PTl6.getD b 0
  | 7 => PTl7.getD b 0
  | 8 => PTl8.getD b 0
  | _ => 0
def Z (s : ℕ) := bar 104 (Sgen 104 9 xsT PT) NN (idxGen NB HB HT) id poolT s
theorem z_0 : span (Z 0) 0 0 = true := rfl
theorem z_1 : span (Z 1) 0 0 = true := rfl
theorem z_2 : span (Z 2) 0 0 = true := rfl
theorem z_3 : span (Z 3) 0 0 = true := rfl
set_option maxRecDepth 1000000 in
theorem h_4_0_8 : span (Z 4) 8 0 = true := by decide +kernel
theorem z_4 : span (Z 4) 8 0 = true := h_4_0_8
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
theorem h_5_240_3 : span (Z 5) 3 240 = true := by decide +kernel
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
theorem j_5_0_48 : span (Z 5) 48 0 = true := @span_join (Z 5) 24 0 24 j_5_0_24 j_5_24_24
theorem j_5_48_48 : span (Z 5) 48 48 = true := @span_join (Z 5) 24 48 24 j_5_48_24 j_5_72_24
theorem j_5_96_48 : span (Z 5) 48 96 = true := @span_join (Z 5) 24 96 24 j_5_96_24 j_5_120_24
theorem j_5_144_48 : span (Z 5) 48 144 = true := @span_join (Z 5) 24 144 24 j_5_144_24 j_5_168_24
theorem j_5_192_48 : span (Z 5) 48 192 = true := @span_join (Z 5) 24 192 24 j_5_192_24 j_5_216_24
theorem j_5_0_96 : span (Z 5) 96 0 = true := @span_join (Z 5) 48 0 48 j_5_0_48 j_5_48_48
theorem j_5_96_96 : span (Z 5) 96 96 = true := @span_join (Z 5) 48 96 48 j_5_96_48 j_5_144_48
theorem j_5_192_51 : span (Z 5) 51 192 = true := @span_join (Z 5) 48 192 3 j_5_192_48 h_5_240_3
theorem j_5_0_192 : span (Z 5) 192 0 = true := @span_join (Z 5) 96 0 96 j_5_0_96 j_5_96_96
theorem j_5_0_243 : span (Z 5) 243 0 = true := @span_join (Z 5) 192 0 51 j_5_0_192 j_5_192_51
theorem z_5 : span (Z 5) 243 0 = true := j_5_0_243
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
theorem h_6_1104_7 : span (Z 6) 7 1104 = true := by decide +kernel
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
theorem j_6_1056_55 : span (Z 6) 55 1056 = true := @span_join (Z 6) 48 1056 7 j_6_1056_48 h_6_1104_7
theorem j_6_0_192 : span (Z 6) 192 0 = true := @span_join (Z 6) 96 0 96 j_6_0_96 j_6_96_96
theorem j_6_192_192 : span (Z 6) 192 192 = true := @span_join (Z 6) 96 192 96 j_6_192_96 j_6_288_96
theorem j_6_384_192 : span (Z 6) 192 384 = true := @span_join (Z 6) 96 384 96 j_6_384_96 j_6_480_96
theorem j_6_576_192 : span (Z 6) 192 576 = true := @span_join (Z 6) 96 576 96 j_6_576_96 j_6_672_96
theorem j_6_768_192 : span (Z 6) 192 768 = true := @span_join (Z 6) 96 768 96 j_6_768_96 j_6_864_96
theorem j_6_960_151 : span (Z 6) 151 960 = true := @span_join (Z 6) 96 960 55 j_6_960_96 j_6_1056_55
theorem j_6_0_384 : span (Z 6) 384 0 = true := @span_join (Z 6) 192 0 192 j_6_0_192 j_6_192_192
theorem j_6_384_384 : span (Z 6) 384 384 = true := @span_join (Z 6) 192 384 192 j_6_384_192 j_6_576_192
theorem j_6_768_343 : span (Z 6) 343 768 = true := @span_join (Z 6) 192 768 151 j_6_768_192 j_6_960_151
theorem j_6_0_768 : span (Z 6) 768 0 = true := @span_join (Z 6) 384 0 384 j_6_0_384 j_6_384_384
theorem j_6_0_1111 : span (Z 6) 1111 0 = true := @span_join (Z 6) 768 0 343 j_6_0_768 j_6_768_343
theorem z_6 : span (Z 6) 1111 0 = true := j_6_0_1111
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
theorem h_7_924_11 : span (Z 7) 11 924 = true := by decide +kernel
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
theorem j_7_912_23 : span (Z 7) 23 912 = true := @span_join (Z 7) 12 912 11 h_7_912_12 h_7_924_11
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
theorem j_7_0_96 : span (Z 7) 96 0 = true := @span_join (Z 7) 48 0 48 j_7_0_48 j_7_48_48
theorem j_7_96_96 : span (Z 7) 96 96 = true := @span_join (Z 7) 48 96 48 j_7_96_48 j_7_144_48
theorem j_7_192_96 : span (Z 7) 96 192 = true := @span_join (Z 7) 48 192 48 j_7_192_48 j_7_240_48
theorem j_7_288_96 : span (Z 7) 96 288 = true := @span_join (Z 7) 48 288 48 j_7_288_48 j_7_336_48
theorem j_7_384_96 : span (Z 7) 96 384 = true := @span_join (Z 7) 48 384 48 j_7_384_48 j_7_432_48
theorem j_7_480_96 : span (Z 7) 96 480 = true := @span_join (Z 7) 48 480 48 j_7_480_48 j_7_528_48
theorem j_7_576_96 : span (Z 7) 96 576 = true := @span_join (Z 7) 48 576 48 j_7_576_48 j_7_624_48
theorem j_7_672_96 : span (Z 7) 96 672 = true := @span_join (Z 7) 48 672 48 j_7_672_48 j_7_720_48
theorem j_7_768_96 : span (Z 7) 96 768 = true := @span_join (Z 7) 48 768 48 j_7_768_48 j_7_816_48
theorem j_7_864_71 : span (Z 7) 71 864 = true := @span_join (Z 7) 48 864 23 j_7_864_48 j_7_912_23
theorem j_7_0_192 : span (Z 7) 192 0 = true := @span_join (Z 7) 96 0 96 j_7_0_96 j_7_96_96
theorem j_7_192_192 : span (Z 7) 192 192 = true := @span_join (Z 7) 96 192 96 j_7_192_96 j_7_288_96
theorem j_7_384_192 : span (Z 7) 192 384 = true := @span_join (Z 7) 96 384 96 j_7_384_96 j_7_480_96
theorem j_7_576_192 : span (Z 7) 192 576 = true := @span_join (Z 7) 96 576 96 j_7_576_96 j_7_672_96
theorem j_7_768_167 : span (Z 7) 167 768 = true := @span_join (Z 7) 96 768 71 j_7_768_96 j_7_864_71
theorem j_7_0_384 : span (Z 7) 384 0 = true := @span_join (Z 7) 192 0 192 j_7_0_192 j_7_192_192
theorem j_7_384_384 : span (Z 7) 384 384 = true := @span_join (Z 7) 192 384 192 j_7_384_192 j_7_576_192
theorem j_7_0_768 : span (Z 7) 768 0 = true := @span_join (Z 7) 384 0 384 j_7_0_384 j_7_384_384
theorem j_7_0_935 : span (Z 7) 935 0 = true := @span_join (Z 7) 768 0 167 j_7_0_768 j_7_768_167
theorem z_7 : span (Z 7) 935 0 = true := j_7_0_935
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
theorem h_8_60_7 : span (Z 8) 7 60 = true := by decide +kernel
theorem j_8_0_24 : span (Z 8) 24 0 = true := @span_join (Z 8) 12 0 12 h_8_0_12 h_8_12_12
theorem j_8_24_24 : span (Z 8) 24 24 = true := @span_join (Z 8) 12 24 12 h_8_24_12 h_8_36_12
theorem j_8_48_19 : span (Z 8) 19 48 = true := @span_join (Z 8) 12 48 7 h_8_48_12 h_8_60_7
theorem j_8_0_48 : span (Z 8) 48 0 = true := @span_join (Z 8) 24 0 24 j_8_0_24 j_8_24_24
theorem j_8_0_67 : span (Z 8) 67 0 = true := @span_join (Z 8) 48 0 19 j_8_0_48 j_8_48_19
theorem z_8 : span (Z 8) 67 0 = true := j_8_0_67
set_option maxRecDepth 1000000 in
theorem h_9_0_1 : span (Z 9) 1 0 = true := by decide +kernel
theorem z_9 : span (Z 9) 1 0 = true := h_9_0_1

set_option maxRecDepth 1000000 in
theorem lower : ∀ t : ℕ, HasCircuitSize 7 fT t → 10 ≤ t := by
  refine prove_base 7 104 9 fT rowsT xsT poolT NN NB HB HT PT
    ⟨fun i => (2 : ℕ).testBit i.val, fun i => (34 : ℕ).testBit i.val, by decide +kernel⟩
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

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 15]⟩], 16⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (bigNat_0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_104512__k10

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_104512__k10 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366841710229836897489354309541888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366841710229836897489354309541888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_104512__k10.upper, PEqualNP.Outside.V_meta_104512__k10.lower⟩
