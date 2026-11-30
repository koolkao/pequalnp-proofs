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
namespace PEqualNP.Outside.V_meta_94959__k10
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (0x105111501051115) 64) 0x105111501051137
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
def rowsT : List ℕ := [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 116, 116, 116, 116, 116, 116, 116, 116, 116, 116, 116, 116, 116, 116, 116, 116, 116, 116, 116, 116, 116, 116, 116, 116, 116, 116, 116, 116, 116, 116, 116, 116, 116, 116, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 32, 34, 36, 40, 44, 48, 50, 56, 64, 66, 68, 72, 76, 80, 82, 88, 96, 98, 100, 104, 108, 112, 114, 120]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0x4800000, 0x120000000480000, 0x12000000048000, 0x1200000004800, 0x120000000480, 0x12000000048, 0x1200000004, 0x8000000120000000, 0x4800000012000000, 0x480000001200000, 0x48000000120000, 0x4800000012000, 0x480000001200, 0x48000000120, 0x4800000012, 0x480000001, 0x2000000048000000, 0x1200000004800000, 0x120000000480000, 0x12000000048000, 0x1200000004800, 0x120000000480, 0x12000000048, 0x1200000004, 0x8000000120000000, 0x4800000012000000, 0x480000001200000, 0x48000000120000, 0x4800000012000, 0x480000001200, 0x48000000120, 0x4800000012, 0x480000001, 0x2000000048000000, 0x1200000004800000, 0x120000000480000, 0x12000000048000, 0x1200000004800, 0x120000000480, 0x12000000048, 0x1200000004, 0x8000000120000000, 0x4800000012000000, 0x480000001200000, 0x48000000120000, 0x4800000012000, 0x480000001200, 0x48000000120, 0x4800000012, 0x480000001, 0x2ffffffffc000000, 0xffffffffc00000, 0xffffffffc0000, 0xffffffffffff, 0xfffff000000003ff, 0xffffff000000003f, 0xffffffffffffffff, 0xffffffff00000000, 0x3fffffffffffffff, 0xfc00000000ffffff, 0xfffffffffff00000, 0x3ffffffffffff, 0xffffffffffffffff, 0xfffffc00000000ff, 0xffffffc00000000f, 0xfffffffc00000000, 0xffffffffffffffff, 0xf000000003ffffff, 0xff000000003fffff, 0xffffffffffffffff, 0xffff000000003fff, 0xfffffffffffffc00, 0xffffffffff, 0xfffffff000000003, 0xffffffffffffffff, 0xffffffffffffffff, 0xfc00000000ffffff, 0xffc00000000fffff, 0xfffc00000000ffff, 0xfffffffffffff000, 0x3ffffffff00, 0x3fffffffff, 0xffffffffffffffff, 0x3fffffff, 0xfffffffffc000000, 0xffffffffffffff, 0xfff000000003ffff, 0xffffffffffffffff, 0xfffffffffffffc00, 0xffffffffc0, 0xffffffffc, 0xffffffff, 0xfffffffff0000000, 0x3ffffffff000000, 0x3fffffffffffff, 0xffffffffffff0000, 0x3fffffffffff, 0xfffffc00000000ff, 0xfffffffffffffff0, 0x3ffffffff], fw [0x42424241109090, 0x9044242424110909, 0x904424242411090, 0x9090442424241109, 0x909044242424110, 0x9090904424242411, 0x909090442424241, 0x1090909044242424, 0x1109090904424242, 0x4110909090442424, 0x2411090909044242, 0x4241109090904424, 0x2424110909090442, 0x4242411090909044, 0x2424241109090904, 0x4242424110909090, 0x4424242411090909, 0x442424241109090, 0x9044242424110909, 0x904424242411090, 0x9090442424241109, 0x909044242424110, 0x9090904424242411, 0x909090442424241, 0x1090909044242424, 0x1109090904424242, 0x4110909090442424, 0x2411090909044242, 0x4241109090904424, 0x2424110909090442, 0x4242411090909044, 0x2424241109090904, 0x4242424110909090, 0x4424242411090909, 0x442424241109090, 0x9044242424110909, 0x904424242411090, 0x9090442424241109, 0x909044242424110, 0x9090904424242411, 0x909090442424241, 0x1090909044242424, 0x1109090904424242, 0x4110909090442424, 0x2411090909044242, 0x4241109090904424, 0x2424110909090442, 0x4242411090909044, 0x2424241109090904, 0x4242424110909090, 0x4fffffffffffffff, 0xff00000000000000, 0xfffffffffffff, 0xffff000000003fff, 0xfffffffffffffc00, 0x3f, 0xfffffff000000003, 0xffffffffffffffff, 0xc00000000fffffff, 0xffffffffff000000, 0x3fffffffffffff, 0xfffc00000000ffff, 0xffffc00000000fff, 0xffffffffffffff00, 0xf, 0xffffffffffffffff, 0x3fffffff, 0xfffffffffc000000, 0x3fffff, 0xfff000000003ffff, 0xffffffffffffc000, 0xfffffffffff, 0xffffff000000003f, 0xfffffffffffffffc, 0xffffffff, 0xc00000000fffffff, 0xffffffffff000000, 0xfffff, 0xffffffffffff0000, 0x3fffffffffff, 0xfffffc0000000000, 0x3ffffffff0, 0x3ffffffff, 0xffffffffc0000000, 0xfffffffffffffff, 0xff000000003fffff, 0xfffffffffffc0000, 0xffffffffc000, 0xfffffffffff, 0xffffff0000000000, 0xfffffffff, 0xffffffff00000000, 0x3fffffffffffffff, 0xfc00000000000000, 0x3ffffffff00000, 0x3ffffffffffff, 0xffffc00000000fff, 0xffffffffffffff00, 0x3fffffffff, 0xffffffffffffffff], fw [0x14141416050505, 0x581414141605050, 0x5058141414160505, 0x505814141416050, 0x5050581414141605, 0x505058141414160, 0x5050505814141416, 0x505050581414141, 0x6050505058141414, 0x1605050505814141, 0x4160505050581414, 0x1416050505058141, 0x4141605050505814, 0x1414160505050581, 0x4141416050505058, 0x1414141605050505, 0x8141414160505050, 0x5814141416050505, 0x581414141605050, 0x5058141414160505, 0x505814141416050, 0x5050581414141605, 0x505058141414160, 0x5050505814141416, 0x505050581414141, 0x6050505058141414, 0x1605050505814141, 0x4160505050581414, 0x1416050505058141, 0x4141605050505814, 0x1414160505050581, 0x4141416050505058, 0x1414141605050505, 0x8141414160505050, 0x5814141416050505, 0x581414141605050, 0x5058141414160505, 0x505814141416050, 0x5050581414141605, 0x505058141414160, 0x5050505814141416, 0x505050581414141, 0x6050505058141414, 0x1605050505814141, 0x4160505050581414, 0x1416050505058141, 0x4141605050505814, 0x1414160505050581, 0x4141416050505058, 0x1414141605050505, 0x8fffffffffffffff, 0xffffffffffffffff, 0xfff0000000000000, 0x3fff, 0xffffffffffffffff, 0xffffffffffffffc0, 0x3, 0xffffffffffffffff, 0xfffffffff0000000, 0x0, 0x3fffffffffffff, 0xffffffffffff0000, 0xfff, 0xffffffffffffffff, 0xfffffffffffffff0, 0x0, 0x3fffffff, 0xffffffffffffffff, 0xffffffffffc00000, 0x3ffff, 0xffffffffffffffff, 0xfffff00000000000, 0x3f, 0xffffffffffffffff, 0xffffffff00000000, 0xfffffff, 0xffffffffffffffff, 0xfffffffffff00000, 0x0, 0x3fffffffffff, 0xffffffffffffffff, 0xffffffc000000000, 0x3ffffffff, 0xffffffffffffffff, 0xf000000000000000, 0x3fffff, 0xffffffffffffffff, 0xffff000000000000, 0xfffffffffff, 0xffffffffffffffff, 0xfffffff000000000, 0x0, 0x3fffffffffffffff, 0xffffffffffffffff, 0xffc0000000000000, 0x3ffffffffffff, 0xfffffffffffff000, 0x0, 0x3fffffffff, 0xfffffffc00000000], fw [0x98989898262626, 0x2609898989826262, 0x6260989898982626, 0x2626098989898262, 0x6262609898989826, 0x2626260989898982, 0x6262626098989898, 0x2626262609898989, 0x8262626260989898, 0x9826262626098989, 0x8982626262609898, 0x9898262626260989, 0x8989826262626098, 0x9898982626262609, 0x8989898262626260, 0x9898989826262626, 0x989898982626262, 0x6098989898262626, 0x2609898989826262, 0x6260989898982626, 0x2626098989898262, 0x6262609898989826, 0x2626260989898982, 0x6262626098989898, 0x2626262609898989, 0x8262626260989898, 0x9826262626098989, 0x8982626262609898, 0x9898262626260989, 0x8989826262626098, 0x9898982626262609, 0x8989898262626260, 0x9898989826262626, 0x989898982626262, 0x6098989898262626, 0x2609898989826262, 0x6260989898982626, 0x2626098989898262, 0x6262609898989826, 0x2626260989898982, 0x6262626098989898, 0x2626262609898989, 0x8262626260989898, 0x9826262626098989, 0x8982626262609898, 0x9898262626260989, 0x8989826262626098, 0x9898982626262609, 0x8989898262626260, 0x9898989826262626, 0xfffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffc000, 0x0, 0x0, 0x3, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffc0000000000000, 0x0, 0xfff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffc0000000, 0x0, 0x0, 0x3ffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffc0, 0x0, 0x0, 0xfffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffc00000000000, 0x0, 0x0, 0x3ffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffc00000, 0x0, 0x0, 0xfffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xc000000000000000, 0x0, 0x0, 0x3ffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffc000000000, 0x0], fw [0xe0e0e0e0383838, 0x380e0e0e0e038383, 0x8380e0e0e0e03838, 0x38380e0e0e0e0383, 0x838380e0e0e0e038, 0x3838380e0e0e0e03, 0x83838380e0e0e0e0, 0x383838380e0e0e0e, 0x383838380e0e0e0, 0xe0383838380e0e0e, 0xe0383838380e0e0, 0xe0e0383838380e0e, 0xe0e0383838380e0, 0xe0e0e0383838380e, 0xe0e0e0383838380, 0xe0e0e0e038383838, 0xe0e0e0e03838383, 0x80e0e0e0e0383838, 0x380e0e0e0e038383, 0x8380e0e0e0e03838, 0x38380e0e0e0e0383, 0x838380e0e0e0e038, 0x3838380e0e0e0e03, 0x83838380e0e0e0e0, 0x383838380e0e0e0e, 0x383838380e0e0e0, 0xe0383838380e0e0e, 0xe0383838380e0e0, 0xe0e0383838380e0e, 0xe0e0383838380e0, 0xe0e0e0383838380e, 0xe0e0e0383838380, 0xe0e0e0e038383838, 0xe0e0e0e03838383, 0x80e0e0e0e0383838, 0x380e0e0e0e038383, 0x8380e0e0e0e03838, 0x38380e0e0e0e0383, 0x838380e0e0e0e038, 0x3838380e0e0e0e03, 0x83838380e0e0e0e0, 0x383838380e0e0e0e, 0x383838380e0e0e0, 0xe0383838380e0e0e, 0xe0383838380e0e0, 0xe0e0383838380e0e, 0xe0e0383838380e0, 0xe0e0e0383838380e, 0xe0e0e0383838380, 0xe0e0e0e038383838, 0xfffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffffffc, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffc0000, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffc00000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffc000000000000, 0x0, 0x0, 0x0, 0x0], fw [0xff00ff003fc03f, 0xc00ff00ff003fc03, 0xfc00ff00ff003fc0, 0x3fc00ff00ff003fc, 0x3fc00ff00ff003f, 0xc03fc00ff00ff003, 0xfc03fc00ff00ff00, 0x3fc03fc00ff00ff0, 0x3fc03fc00ff00ff, 0x3fc03fc00ff00f, 0xf003fc03fc00ff00, 0xff003fc03fc00ff0, 0xff003fc03fc00ff, 0xff003fc03fc00f, 0xf00ff003fc03fc00, 0xff00ff003fc03fc0, 0xff00ff003fc03fc, 0xff00ff003fc03f, 0xc00ff00ff003fc03, 0xfc00ff00ff003fc0, 0x3fc00ff00ff003fc, 0x3fc00ff00ff003f, 0xc03fc00ff00ff003, 0xfc03fc00ff00ff00, 0x3fc03fc00ff00ff0, 0x3fc03fc00ff00ff, 0x3fc03fc00ff00f, 0xf003fc03fc00ff00, 0xff003fc03fc00ff0, 0xff003fc03fc00ff, 0xff003fc03fc00f, 0xf00ff003fc03fc00, 0xff00ff003fc03fc0, 0xff00ff003fc03fc, 0xff00ff003fc03f, 0xc00ff00ff003fc03, 0xfc00ff00ff003fc0, 0x3fc00ff00ff003fc, 0x3fc00ff00ff003f, 0xc03fc00ff00ff003, 0xfc03fc00ff00ff00, 0x3fc03fc00ff00ff0, 0x3fc03fc00ff00ff, 0x3fc03fc00ff00f, 0xf003fc03fc00ff00, 0xff003fc03fc00ff0, 0xff003fc03fc00ff, 0xff003fc03fc00f, 0xf00ff003fc03fc00, 0xff00ff003fc03fc0, 0xfffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffff000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffff00000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0], fw [0xffff00003fffc0, 0xffff00003fffc, 0xffff00003fff, 0xc0000ffff00003ff, 0xfc0000ffff00003f, 0xffc0000ffff00003, 0xfffc0000ffff0000, 0x3fffc0000ffff000, 0x3fffc0000ffff00, 0x3fffc0000ffff0, 0x3fffc0000ffff, 0x3fffc0000fff, 0xf00003fffc0000ff, 0xff00003fffc0000f, 0xfff00003fffc0000, 0xffff00003fffc000, 0xffff00003fffc00, 0xffff00003fffc0, 0xffff00003fffc, 0xffff00003fff, 0xc0000ffff00003ff, 0xfc0000ffff00003f, 0xffc0000ffff00003, 0xfffc0000ffff0000, 0x3fffc0000ffff000, 0x3fffc0000ffff00, 0x3fffc0000ffff0, 0x3fffc0000ffff, 0x3fffc0000fff, 0xf00003fffc0000ff, 0xff00003fffc0000f, 0xfff00003fffc0000, 0xffff00003fffc000, 0xffff00003fffc00, 0xffff00003fffc0, 0xffff00003fffc, 0xffff00003fff, 0xc0000ffff00003ff, 0xfc0000ffff00003f, 0xffc0000ffff00003, 0xfffc0000ffff0000, 0x3fffc0000ffff000, 0x3fffc0000ffff00, 0x3fffc0000ffff0, 0x3fffc0000ffff, 0x3fffc0000fff, 0xf00003fffc0000ff, 0xff00003fffc0000f, 0xfff00003fffc0000, 0xffff00003fffc000, 0xfffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffff0000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]]
def NN : ℕ → ℕ
  | 4 => 6
  | 5 => 75
  | 6 => 387
  | 7 => 420
  | 8 => 77
  | 9 => 1
  | _ => 0
def HTl4 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xd9346f978bceef09, 0x6ae9e5c263e2d68e, 0x2961dc1b257e59b1]]
def HTl5 : List ℕ := [fw [0xe5a699c5e550ec2f, 0xe1fbafb2d84ec100, 0xd7214437d255f0b6, 0xcfdf555bcf341428, 0xca28c1bcc9e68511, 0xbe880978bd64d3b4, 0xbb73907fb4c39819, 0xb3a6357cb2a9aa9a, 0xb286d91ab1b4ee31, 0xb19d3777b171cc21, 0xa9f1285da92dcbd2, 0xa902607ca4995413, 0xa2b0c7f7a278c93b, 0x9ecd458d9e521d74, 0x9cb6693798e53870, 0x97476e7d95e2b1cf, 0x9350e1fa906a201a, 0x8c3b553f8a5c9c7c, 0x88ac02c187f82ce4, 0x81b126fb7e8635e1, 0x7b12d0c677118279, 0x732919b46f8e1a31, 0x6c59d11863ea6573, 0x5fb914245e6ec22a, 0x54641ec252929c63, 0x5262d6ac4519361d, 0x40e7e4ce374a3874, 0x2efdfe6a2c780647, 0x1fb9037e1b0f1a45, 0x1a61f53e1921bf49, 0x12bab074129faea0, 0x9e7c83207b2b136], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffff701a88, 0xfe61df32fb4d6639, 0xf9158c99f5f2738d, 0xf3ce7f45f214da37, 0xf127200cf0243850, 0xecadcbe1e86c0647]]
def HTl6 : List ℕ := [fw [0x27e37a84278423fe, 0x26ac894125e3e0cd, 0x2505c4602413f03b, 0x2352d2af2186931f, 0x2107668721019921, 0x20b33cd82019661c, 0x1f3db0d61f3d2340, 0x1de83ff41db9038d, 0x1c17827a1c05eaaa, 0x1bea74d91be3ef6d, 0x1aba025f199bf3db, 0x19021d1f1874d835, 0x17e6312b16ccdffd, 0x15bc8b6914e29746, 0x14d0a05a1499fe2f, 0x13bd65f613b45ab7, 0x135c691612342451, 0x11ea9a3d116f3539, 0x1102654c10f4418e, 0x103610b70ffc5996, 0xff786c30fe0ef44, 0xe055ad60d327f77, 0xc6134b50c20154f, 0xb05787909ef0ace, 0x9d77b9409b6a2a6, 0x855371a07c6fd28, 0x783c0d806eb798e, 0x68937e90611060d, 0x4d9581103ec27f5, 0x3446ea302d62898, 0x1ecabd1010a9663, 0xf6174e0092f1da], fw [0x52bcb2d650dc3b06, 0x4f083bbf4e0fced6, 0x4df82e844c7c224f, 0x4bec84f84b6809f7, 0x4af0e51a48f03198, 0x48419ae547fef68f, 0x47ba100246a3d497, 0x46a1b09a45d46893, 0x458c342c44f99e88, 0x4388beb34387dd26, 0x41f612f441b2ff6e, 0x41a678f741833bd9, 0x40db051e40487105, 0x40412e623f2896f0, 0x3cc067373cbf20a5, 0x3c8a32e33b7dacdd, 0x3aa3d2ab3a9af3b2, 0x39a61d1f38d03535, 0x3897afe73672815c, 0x36492ee9360f77c8, 0x35af582d3574cbd0, 0x34f2270831bf0ea5, 0x3171c03d30939785, 0x2f9471382ef02f21, 0x2e60b5b72e1283fa, 0x2df4654d2d406eee, 0x2d1aed292c5e6c5b, 0x2bbc26652b03da12, 0x2ac91cd429c0736d, 0x29272d8528e946ca, 0x28e8abbb28a45be0, 0x28550d58284ed53d], fw [0x7c9a3cf17c4f6859, 0x7c19ed6e7ab80432, 0x79bdc48a79b25c5e, 0x781b4c49771edc90, 0x7716128f7689bb46, 0x75f9d9ed75f6b62d, 0x75cc4d2774d38d95, 0x7457604a73b83fde, 0x7353f0c573189cbc, 0x7275119971e81e74, 0x71210ef77104034c, 0x70ff13ba706c2b70, 0x702db3606e5a51c0, 0x6e45bada6d897614, 0x6d50a17d6d11d74b, 0x6c9c1f076b9e697b, 0x6a68231c691f502e, 0x69142d7368af5150, 0x685d687468093126, 0x674589dd65e84793, 0x64e4be5d63bf72ee, 0x636a0c996369c558, 0x61a60f236180c78a, 0x615ae8d9612f7d83, 0x5dbdfeb45d4f763b, 0x5d2d5ce55c75e867, 0x5c557d385b39c1a1, 0x594c9edf58f7fd7b, 0x573d484e57087052, 0x56a6b5b7549f7629, 0x5473d3e9537a5d6e, 0x5379940252fb37a8], fw [0xa051bcaaa00fcf7b, 0x9fe10b719fd6185a, 0x9f9c47cc9f48edd9, 0x9ed3fde09ed0d654, 0x9e8e96839dc77bf7, 0x9d66b0259d1a1adc, 0x997cefa097aa564e, 0x970720ad96efb82b, 0x95077acc94daaac1, 0x937913e6934d8dab, 0x92fdb64192a3f13b, 0x929cd9df9270ab25, 0x91a8be1790d0e521, 0x9076def38ecc64f2, 0x8e43ab448e0667fa, 0x8db13e5a8d320dfd, 0x8cd20b0b8c799410, 0x8c719bbc8bd4557f, 0x89e266ba89395272, 0x880c726287e8c9f0, 0x87e6c70b87d4cc31, 0x8793e5bc878c71db, 0x86fa0f0085f35a43, 0x85b1156b84cf12d8, 0x83d07c83838f266a, 0x8362946d82c8bdb1, 0x82c36064828091da, 0x8213a21881ebd7d3, 0x817990a8812cc614, 0x80d4b0c780994fe2, 0x7fff79267ebe1828, 0x7de5c6fa7c9c14f8], fw [0xcefa61c3cdf103fc, 0xcdc5f0bdccd74c1b, 0xccabe0c5cca3f1c6, 0xcbae2b39cb872099, 0xcacccba2ca52c9c1, 0xca228c84c923ef31, 0xc8909c47c72eb189, 0xc5d8e3a6c4f6029d, 0xc49ea798c46fd79c, 0xc379ce57c2d53dde, 0xc27f8e70c26bc5ca, 0xc20d1d4ac1a543a1, 0xc06d5649c0534a6a, 0xbf7ed9ddbed42ce7, 0xbea241a4bda411be, 0xbd5871e8bcde37be, 0xbbdab316b98c3218, 0xb8f25b5cb7d9970d, 0xb6ea0b25b5a667ef, 0xb52f4312b3aeffea, 0xb182b7d0ae3bc97e, 0xae1f9094ada58eb3, 0xad67fa01aca15c56, 0xac3d9929abef97fe, 0xaa90df6baa67d9d8, 0xa9543d13a8c4cc2e, 0xa8c0c942a722c2a1, 0xa69889bea685c137, 0xa62a7101a61060c9, 0xa59b0d07a41ab40f, 0xa40769a9a3c428d4, 0xa381cfb8a0e4d16e], fw [0xfef2a629fe61df32, 0xfe5e6fb0fe0cc74c, 0xfd19203ef9a9ae85, 0xf7d521bdf6d2bc81, 0xf696f3f4f66f592a, 0xf635a209f5f2738d, 0xf5d756a2f4641226, 0xf388d5a4f333b431, 0xf19b6cc3f15a864e, 0xf0cc7943efba9b79, 0xee1a8f8eed90055a, 0xed41cfbbed2e7068, 0xe9591bd3e91f64b2, 0xe8d91eece874ff7e, 0xe861b6cfe85b6647, 0xe700e3e8e6b451c1, 0xe5d2f10ae59c00ed, 0xe5441291e52beea1, 0xe465d0c3e3750dc5, 0xe35ba572e0270965, 0xe0050e28df4a26a1, 0xdefbf52ddc109f1a, 0xdacaa3ded9ea3725, 0xd9c21e1cd961aecd, 0xd9284760d914a6a5, 0xd89b0276d815b14a, 0xd80564bed8015f53, 0xd79bb627d7214437, 0xd6aaf43bd6396d26, 0xd62a8d82d5ffb605, 0xd4175371d389378e, 0xd27cf7e6d1656ff8], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffff999078, 0xff81b6eaff58af97]]
def HTl7 : List ℕ := [fw [0x25b217e12505c460, 0x24f0a49d24656659, 0x231c74632300b469, 0x2261920122333958, 0x222f64d022241c30, 0x213710b420da4c74, 0x20bf534e2059dd72, 0x203cd0cd1fe951a6, 0x1fc55a4b1f344ac6, 0x1eb742331e92dabd, 0x1e7c2db51bea74d9, 0x1b7f894e1b51e28f, 0x1b2fe7521b02f977, 0x1adac4a1199bf3db, 0x196fc6d219663b52, 0x19021d1f18dae80d, 0x18a929f817aeea11, 0x17a6c7ca16a97352, 0x16444bcd15ea7712, 0x1343a01b1340ba8d, 0x12f383ea1245ea8f, 0x116eb9380da61210, 0xb29ed150a4d54dc, 0xa4349730a13b1aa, 0xa118dad0a0a1407, 0x7d137f206f89bc6, 0x61c038d058229c2, 0x516560a044ae231, 0x3b090e3038b41e5, 0x350a24a02cac865, 0x2987403020bb456, 0x3e3d7b0023f16e], fw [0x4cd310fd4c7e38eb, 0x4b58a7034b56a41e, 0x4b03c2cf4a36acc8, 0x4a3226854a0982e8, 0x4a01accc49baf8f8, 0x48440d6f482d6ea6, 0x4827ad5b474aee74, 0x46d2718045f06eed, 0x45d83199449ca327, 0x44092cf543ccc658, 0x439f19db430eed0e, 0x425f52ef41dbc341, 0x41cfc82641666f79, 0x3f89ca813f0ecd0f, 0x3de44bc23dc25085, 0x3d2239713cf70af0, 0x3cc76bf13c45a138, 0x3c0da79c3b748583, 0x3ae0ba823a2094fa, 0x38158cfd370b121a, 0x36492ee9360f77c8, 0x35566506353469c9, 0x33d98f1132f7bcfe, 0x31ca2ed331c7d913, 0x3089770a300bfc1a, 0x300ab4fe2ec66baf, 0x2e3a99fb2da46710, 0x2cf1e82b2c840a86, 0x2c54a2a72c507850, 0x2c1f2e632bd2dc51, 0x295824a626f9757c, 0x26f0848126d9a26b], fw [0x7e0da0907cfc0f2b, 0x7ce0ee3a7ca73719, 0x7c01cf447aacc2eb, 0x7a63ca58780fb807, 0x7804ced777d28d41, 0x771edcfd764244c4, 0x741029e6725984ed, 0x71a1aecd71628326, 0x7124fa2e7104034c, 0x70f7567c704bbc14, 0x6d08fd016c9c9962, 0x6c59588d6c2c64c8, 0x6b9d83b169dd57a7, 0x686b4813678f02a0, 0x66f1accb64f0095a, 0x644c45cf637fac8e, 0x635db1516350e884, 0x62dfb57862da8a23, 0x6282342a6243daf3, 0x61e04a3c614f70eb, 0x6137590a6033b32c, 0x6032b4595ff2bfaa, 0x5f4771ce5ef50a1e, 0x5d4858c35cecccb3, 0x5c7b8d3c5b73bfb9, 0x5a5f953e584a87d4, 0x57f8a69f5730abb1, 0x56e8f0f956a6b5b7, 0x5473d3e95440c234, 0x53b7bd81512c9722, 0x50dc3b065041e81e, 0x4f654fe54f141215], fw [0x9eecace69e94e5be, 0x9e61f47e9e400dac, 0x9d805a779d3e7508, 0x9d31fb2f9d13ee71, 0x9c5562f69c498623, 0x9c37bb489bd31e70, 0x9bd10c369b0b933a, 0x99a94a3999874efc, 0x9930530f986ca31f, 0x9635b6559502fe88, 0x94819e9493aa09c2, 0x933fad64932bdca5, 0x923470dc9160e10f, 0x90965b5f905983e2, 0x901bbdd88fe046e2, 0x8f9174ee8f78b873, 0x8f2f02958f217df1, 0x8e623c508e37e496, 0x8d9d2a068cc9865a, 0x8c93cc448c7d2b37, 0x8bbfcd378b4b589b, 0x8b293aae8afdb146, 0x8ac55b9089f96685, 0x89dd7a83889fe8b5, 0x880205328793e5bc, 0x86cfb48986a11bd9, 0x8525f55e84500f04, 0x84495d2583b2b5b2, 0x8362946d826fca8a, 0x81cc89bf81135ab2, 0x8088aea07fadec3c, 0x7f87c5317f65c9f4], fw [0xc9900dc9c980e31b, 0xc96e128cc95656a8, 0xc909be3ec849351f, 0xc6d1bc19c5a2561e, 0xc4ffcb18c48e51b7, 0xc4863a2ac438cf68, 0xc4058b31c38c8b6c, 0xc379ce57c348071b, 0xc2f193fdc15baf09, 0xc1274ef1becad1c2, 0xbdee3989bd417014, 0xbb838177bb44fed0, 0xb9df363db9bd3b00, 0xb98c3218b9656d5e, 0xb9029e04b8996835, 0xb84ca340b724ed6c, 0xb6f8b2b7b5fe72d0, 0xb4ca6361b4a93dd0, 0xb44b02c8b3c20964, 0xb2cf262db1b4946b, 0xb13c58e0af3153b9, 0xae1f9094ae1c08df, 0xace2d2bbacc8f8e6, 0xaca6fda9ac7f7687, 0xac4a0503ac48fbff, 0xac0a3d7eabe892d4, 0xabd193e2ab80d116, 0xab4ebc18aac79357, 0xa7d5add6a73adcbb, 0xa6cb8285a45ef2f2, 0xa420bec2a386e806, 0xa29e8f70a1815f65], fw [0xea149a52e9f11cea, 0xe9ed9497e9bb1aa5, 0xe935a410e8f354b0, 0xe8a5e433e850ed5f, 0xe6c2afbde64dd226, 0xe6026c61e5d84222, 0xe4f6702de471762f, 0xe42319e6e328d9ff, 0xe21cec5ce1ad0626, 0xe18b0ae9e15d3af5, 0xe1581d02e09f1946, 0xe080a2bcdf4e6718, 0xdee39be8dd6bed94, 0xdd0bd0e9dcab6db4, 0xdc119102db18cb2b, 0xda497826d9c21e1c, 0xd8cf5439d8c204cb, 0xd891894ad7f2bc00, 0xd7b7bc1fd72437c5, 0xd602b4dbd446fd9e, 0xd3a5edc5d383f288, 0xd2d52f73d230a52d, 0xd0d27c04d0a25c85, 0xcfcdadf3cf49b419, 0xce755587ce2ba50d, 0xce2ad838cde993ee, 0xccabe0c5cca6560a, 0xcca12ab5cc597184, 0xcbbf2822cbb916e2, 0xcbae2b39cb36da36, 0xcab86a7bca6954fc, 0xca055e1cc9fa53be], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xff9ef9aaff58af97, 0xff37b00bfeed89eb, 0xfea4a77cfe13afb9, 0xfdaa6795fd4625fa, 0xfbd209bafb23f27d, 0xf9e25e6af9b90bf7, 0xf99710baf962b362, 0xf9581580f8becc10, 0xf756619ff58919ae, 0xf56798a6f52eebb3, 0xf5064451f4b74fe5, 0xf436576df388d5a4, 0xf31a3219f2960bc1, 0xf2600c2fef8ea281, 0xed41cfbbed18126c, 0xecd9b1eaeb3c1fc2, 0xeb2579e7eaf4010c, 0xea9ca6edea1c664f]]
def HTl8 : List ℕ := [fw [0xd66360f8cb411500, 0xc4ffcb18c0b6030d, 0xbcc7f293b8f8f6c1, 0xb6f8b2b7b13c58e0, 0xaeabfcd5ad847765, 0xace2d2bbac15c146, 0xa9724974a40ef659, 0x9e88a83e9db95539, 0x9d31fb2f9c5562f6, 0x933d8b06901bbdd8, 0x8cddef9f80b14d27, 0x7ef35e8a7cfc0f2b, 0x7052afce6fb9e216, 0x6f586fe767ced005, 0x67909bd564f13c78, 0x62da8a236033b32c, 0x5fb963365f42fb83, 0x5f40e949569bb9b8, 0x55a44def53c960f5, 0x5301520151d21963, 0x4ebb35ae4e3538a3, 0x4b71e2454b03c2cf, 0x46d27180453c66d2, 0x448337c5431dc94f, 0x417d7da335118be0, 0x3494d7412f9c41db, 0x25b217e123a3903f, 0x23a2916c213710b4, 0x1ee39ccc1aa088c4, 0x199bf3db18a929f8, 0xbb3ea820b978a6e, 0x27eaa220066e803], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffea4a77c, 0xf9b90bf7f99710ba, 0xf537b621f37a920c, 0xefc0555eea69528a, 0xe5d16f0fe3592eb4, 0xe2271f41dd0bd0e9, 0xdc119102db16a4d8]]
def NB : ℕ → ℕ
  | 4 => 1
  | 5 => 2
  | 6 => 7
  | 7 => 7
  | 8 => 2
  | _ => 0
def HB : ℕ → ℕ
  | 4 => 0x257e59b1
  | 5 => 0xe86c064707b2b136
  | 6 => fw [0xff58af97, 0xd1656ff8a0e4d16e, 0x7c9c14f852fb37a8, 0x284ed53d0092f1da]
  | 7 => fw [0xea1c664f, 0xc9fa53bea1815f65, 0x7f65c9f44f141215, 0x26d9a26b0023f16e]
  | 8 => 0xdb16a4d80066e803
  | _ => 0
def HT (s b : ℕ) : ℕ :=
  match s with
  | 4 => HTl4.getD b 0
  | 5 => HTl5.getD b 0
  | 6 => HTl6.getD b 0
  | 7 => HTl7.getD b 0
  | 8 => HTl8.getD b 0
  | _ => 0
def PTl4 : List ℕ := [fw [0x10331000, 0x1342004134000083, 0x4000183020004340]]
def PTl5 : List ℕ := [fw [0x18231006435200, 0x6033200d93520093, 0x30100c9351007b35, 0x1003834000753420, 0xc933100a5341006, 0x3510164304004e3, 0x3000142510140350, 0x7340004833000, 0x913410090351007b, 0x3500091331009033, 0x1003134000042140, 0x17e1000031332007, 0xc3400174740001e3, 0x3000a5351007c320, 0x178352008135000, 0xb534000913510000, 0x3400008351000833, 0x1006b354014b3500, 0x7c3500147350008, 0x9340002f340002f3, 0x30002733000ac330, 0x10b342009b33001, 0x40340002f3500027, 0x350012b341009b35, 0xc534200003300, 0x1373400015352009, 0xa342001920201373, 0x3000943030174100], fw [0xf8330008132, 0x4030401481000, 0xa2010137350007, 0x9342010034100ac3, 0x50007f2030081330]]
def PTl6 : List ℕ := [fw [0x14b61000ce10201, 0x613600109361001f, 0x36000ae10400c710, 0x2005765000593600, 0x14bb30010c351010, 0x93510034341006c3, 0x600bf205018e360, 0xce61200c135200, 0x2a00000c03620037, 0x3400001320002100, 0x4930400c76120, 0x881020125b0100d, 0xa3410136350003a3, 0x41003631200af360, 0x9a35200b221401, 0x5b330002a1000083, 0x10200ae101005775, 0x30056753003e7050, 0x41340005533100d, 0x63620136330010a3, 0x3000f4340001b326, 0x1e320008810501, 0x4a36000c2350001a, 0x351001830600ae74, 0x57b3100642610, 0x8310401a210000b, 0x236000ae100011a3, 0x600021105003e614], fw [0x28360007620100, 0x6306008e2210115, 0xb200038306000336, 0x2013e342011e3300, 0xe23610141331010, 0xa360001336500103, 0x65000f3620037360, 0x87750018e35000, 0xc36500af3300128, 0x330003e742000932, 0x6002a70500083260, 0x233500005351000, 0x33650186360017e3, 0x60018e330012a340, 0xce105002175400, 0xce1010083105002a, 0x73100c7105002473, 0x1002470400217310, 0xc7101016433000d, 0x6250013110200887, 0x52013236000c2360, 0x5f35200dc21401, 0x32304013110300d2, 0x36000e2351003132, 0xd521400837420, 0x23340000a360003, 0xe703008810000583, 0x6200561000050220], fw [0x49360014435200, 0x65365018f3500087, 0x1000061365000534, 0x1013110001522410, 0x1a3310057620013, 0xa330004b306008a2, 0x200115b400115100, 0x88731006020101, 0x3936100566020087, 0x7310005301008775, 0x2015933000403620, 0x513650115102008, 0x3731015335000743, 0x50004e3650125101, 0x66360014935000, 0x483650045362003e, 0x602016b330004f30, 0x600433650145b200, 0x473600004320004, 0x3650115b50003d3, 0x6501157300115105, 0x170361003336500, 0x217520021100002f, 0x36500a4306006420, 0x100ae10500ad3060, 0x9f306000d220001, 0xe330003430101593, 0x60008765100ae750], fw [0x111306005710400, 0x9e365000b316002d, 0x3320004350009a36, 0x50021651009d3600, 0x973650029351008, 0x7105002d35100583, 0x420083100008d365, 0x31350001736200, 0x893650029360002e, 0x306017333000ae75, 0x3016b35200663500, 0x863650027320002, 0x6306004a33100183, 0x3200ae72100f0306, 0x82365001e36001, 0x13600145102002a, 0x1030066330011575, 0x2007d365007c3260, 0x1952200024103002, 0xa70400211030145b, 0x50002a1040147361, 0x187100007433000, 0x1c30100211040036, 0x3420070362011575, 0x18f34000343310, 0x6e3650003331006, 0xd326006a35101451, 0x500053610159350], fw [0x1a36100af34000, 0x2336001363400019, 0x3120029350001420, 0x1008375000576210, 0x41360004a351008, 0xe204011a35001563, 0x600ca306003e102, 0x78360008870400, 0x2930100743600099, 0x332008710300d235, 0x3e100006f3600, 0x131750003a351007, 0x83400036362006a3, 0x6100343510164350, 0x4360000031200, 0x21101006a341002d, 0x230005b331003133, 0x50361019b3600, 0x33520024601001, 0x13600050321001e3, 0x400148360009a362, 0x4733101a275001, 0x15740015b3600003, 0x3410164360004434, 0x10085360006b3600, 0x15b3500145752011, 0xc3600012306000e3, 0x2600a33650115720], fw [0x3e713011534000, 0x99362000a340018b, 0x3600131740012836, 0x5009933000881010, 0x571030056103011, 0x5320002a75200043, 0x4000247520011340, 0xc761000c710400, 0x8310100c836000c8, 0x3040136360000730, 0x2007a35000571050, 0x56105010c361016, 0x61000af35000571, 0x20145601004a361, 0x145b4000fd36001, 0x8f360003e1030107, 0x3620056712005026, 0xc133200293610, 0x217020078330002, 0xa102006f33000343, 0x6100241020188360, 0x21102002175001, 0x86304003e10100d6, 0x230000533100f236, 0x2011535000836510, 0x571010157220005, 0x6102018336000583, 0x1200403520187602], fw [0xf43, 0x3000571000074320]]
def PTl7 : List ℕ := [fw [0xb000000436000, 0x1474200087040021, 0x1000021102000540, 0x3001b370004b6500, 0x217640008000002, 0x1740001374200201, 0x300086620035714, 0x36330001476400, 0x5f510005f030005, 0xf0100213600021b2, 0x4b753004a7640, 0x137640014b65000, 0x5000004a602000bb, 0x4000413500030370, 0x4000000466200, 0x206150013b65004a, 0x7320021105002010, 0x600173720005f230, 0x201000002270000, 0xb106001410200147, 0x6300012700036350, 0x33330002e71400, 0x207120013102002e, 0x1010001260003435, 0x253300005f020, 0x2a3700041720000, 0x7261002a351000b6, 0x6000183700020102], fw [0x28b650005f0400, 0x1634000323600014, 0x5e03000470, 0x50014661000bb600, 0x3720003376000, 0x46020002371000b7, 0x6400130000033360, 0x13661003910000, 0x2534000103700036, 0x3600041730000b73, 0x1003437000381000, 0x35602002a350000, 0x1376000873200087, 0x6100281010000376, 0x21752002876300, 0x262070005f050008, 0x7120020763000626, 0x2176500057310, 0x57040004742000, 0x4763002070300141, 0x5001e3500005502, 0x16370002810400, 0x540000131050007, 0x3060021730004927, 0x28a02002a3620, 0x5f540037350003, 0x8712001633000356, 0x16004b660002a340], fw [0x5f52002800000, 0x2074200123700007, 0x2710037370003db4, 0x2c10500087600, 0x4a1000039101002, 0xe753001b36000397, 0x500005402002f764, 0x5e51004132000, 0x2d3700032370002f, 0xb650014753003c36, 0x2000c327001d3700, 0x8106003b361001, 0x4762002f64000281, 0x500063710013731, 0x13762001e34000, 0x3b27000210000033, 0x3700010330002166, 0x1000410600163500, 0xa3700005e31002, 0xcb65000730700351, 0x3db600043341, 0x2e103000550100, 0x1470100397130016, 0x3600005505002874, 0x1004136000213400, 0x363400013650002, 0x87640041340002c1, 0x2002c764003e270], fw [0x39105002875300, 0x260004c7600040, 0x3700041b60002f00, 0x4ab06000c3020, 0x1f321002f661000, 0x5e21001d37200333, 0x5000073310028761, 0x38106000470300, 0x3db5000411000022, 0x370000b103000471, 0x2001c3720005e540, 0xd3300015360000, 0x5503002c00000217, 0x200005404000b104, 0x8103002c66100, 0x183270039760000b, 0xb200010372000720, 0x30038b0600081000, 0x5f21000f372000, 0x81040005e4100172, 0x700021b50002eb06, 0x5e52000510300, 0x357630004104002f, 0x1050015370002e10, 0x6002f65000051040, 0x41050012372001, 0x13270008b600005e, 0x5300217310021762], fw [0x35742001733100, 0x2b327000c3070041, 0xb2000012500041b4, 0xb101003d0000, 0x5e01002d360001, 0xe360003d66100492, 0x600021320002e705, 0x4b100000bb5000, 0x8102002f753002e, 0x7610005e42000540, 0x10039a03002f7210, 0x493710005101003, 0xa270002e74200041, 0x20004b600031370, 0xe350003966200, 0x131030043260000f, 0x3700017260000d36, 0x2c75400113020, 0x21b600005601003, 0xd6010027307002c7, 0x31002c762000d370, 0x26327002536000, 0x3620025327000d, 0x340000b661004175, 0x5e0400333400, 0x47600049250002, 0x71300054050041b, 0x50002c6600005f42], fw [0x5e23003b26000, 0x25370000b6010036, 0x3700041760003432, 0x7002176000131010, 0x4c1000020612000, 0xb102004b640002cb, 0x2000253500041740, 0x5500003d73100, 0x3d7620008101000f, 0x2040032327000876, 0x4002a36000463700, 0x1e3700000201002, 0xe602002522000206, 0x1600206130005102, 0x4103000b10500, 0x397540004765004c, 0x602000d350003860, 0x2000810500397320, 0x397610038765002, 0xe100001465100173, 0x520005e430004100, 0x1e330001476500, 0x28b0500387420005, 0x1050013660001365, 0x1000027000217500, 0x41010005100001, 0x34000103600021b, 0x40002a3720013765], fw [0xb75200213, 0x500028b06002a330, 0x12302001410400, 0x417640005f430005, 0xe020008751001310, 0x40001302000e3700, 0x3d6600005504004, 0x17310005e0500351, 0x100087650017240, 0x8602002060200, 0x461400057520043, 0x2700004713001035, 0x627000057020, 0x2f6600004761002, 0x614002c65000141, 0x1003db200030360]]
def PTl8 : List ℕ := [fw [0xf120000f5000, 0x1050000f320000, 0x5030000506000074, 0x100007640000e520, 0xe120000b65000, 0xe620000e500000e, 0x610000e540000e51, 0x101000076300, 0xe3200001040000, 0xf610000e31000040, 0x10000004060, 0xf600000e60000, 0xf5100004040000f, 0x3100006500000765, 0xe650000e1000, 0xf540000f520000, 0xe430000502000040, 0x30000e630000f100, 0xe300000e41000, 0x10200001030000f, 0x530000f640000e42, 0xf41000040100, 0xe400000f630000, 0x10600004050000e2, 0x75100005000, 0x5040000365000, 0x7540000f4200005, 0x50000f200000f30], fw [0x7530000, 0x7200000761000050, 0x10000f650000f430, 0xe640000402000, 0xf620000f4000000, 0x6600000e53]]
def PT (s b : ℕ) : ℕ :=
  match s with
  | 4 => PTl4.getD b 0
  | 5 => PTl5.getD b 0
  | 6 => PTl6.getD b 0
  | 7 => PTl7.getD b 0
  | 8 => PTl8.getD b 0
  | _ => 0
def Z (s : ℕ) := bar 3196 (Sgen 3196 9 xsT PT) NN (idxGen NB HB HT) id poolT s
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
theorem h_5_72_3 : span (Z 5) 3 72 = true := by decide +kernel
theorem j_5_0_24 : span (Z 5) 24 0 = true := @span_join (Z 5) 12 0 12 h_5_0_12 h_5_12_12
theorem j_5_24_24 : span (Z 5) 24 24 = true := @span_join (Z 5) 12 24 12 h_5_24_12 h_5_36_12
theorem j_5_48_24 : span (Z 5) 24 48 = true := @span_join (Z 5) 12 48 12 h_5_48_12 h_5_60_12
theorem j_5_0_48 : span (Z 5) 48 0 = true := @span_join (Z 5) 24 0 24 j_5_0_24 j_5_24_24
theorem j_5_48_27 : span (Z 5) 27 48 = true := @span_join (Z 5) 24 48 3 j_5_48_24 h_5_72_3
theorem j_5_0_75 : span (Z 5) 75 0 = true := @span_join (Z 5) 48 0 27 j_5_0_48 j_5_48_27
theorem z_5 : span (Z 5) 75 0 = true := j_5_0_75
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
theorem h_6_384_3 : span (Z 6) 3 384 = true := by decide +kernel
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
theorem j_6_0_48 : span (Z 6) 48 0 = true := @span_join (Z 6) 24 0 24 j_6_0_24 j_6_24_24
theorem j_6_48_48 : span (Z 6) 48 48 = true := @span_join (Z 6) 24 48 24 j_6_48_24 j_6_72_24
theorem j_6_96_48 : span (Z 6) 48 96 = true := @span_join (Z 6) 24 96 24 j_6_96_24 j_6_120_24
theorem j_6_144_48 : span (Z 6) 48 144 = true := @span_join (Z 6) 24 144 24 j_6_144_24 j_6_168_24
theorem j_6_192_48 : span (Z 6) 48 192 = true := @span_join (Z 6) 24 192 24 j_6_192_24 j_6_216_24
theorem j_6_240_48 : span (Z 6) 48 240 = true := @span_join (Z 6) 24 240 24 j_6_240_24 j_6_264_24
theorem j_6_288_48 : span (Z 6) 48 288 = true := @span_join (Z 6) 24 288 24 j_6_288_24 j_6_312_24
theorem j_6_336_48 : span (Z 6) 48 336 = true := @span_join (Z 6) 24 336 24 j_6_336_24 j_6_360_24
theorem j_6_0_96 : span (Z 6) 96 0 = true := @span_join (Z 6) 48 0 48 j_6_0_48 j_6_48_48
theorem j_6_96_96 : span (Z 6) 96 96 = true := @span_join (Z 6) 48 96 48 j_6_96_48 j_6_144_48
theorem j_6_192_96 : span (Z 6) 96 192 = true := @span_join (Z 6) 48 192 48 j_6_192_48 j_6_240_48
theorem j_6_288_96 : span (Z 6) 96 288 = true := @span_join (Z 6) 48 288 48 j_6_288_48 j_6_336_48
theorem j_6_0_192 : span (Z 6) 192 0 = true := @span_join (Z 6) 96 0 96 j_6_0_96 j_6_96_96
theorem j_6_192_192 : span (Z 6) 192 192 = true := @span_join (Z 6) 96 192 96 j_6_192_96 j_6_288_96
theorem j_6_0_384 : span (Z 6) 384 0 = true := @span_join (Z 6) 192 0 192 j_6_0_192 j_6_192_192
theorem j_6_0_387 : span (Z 6) 387 0 = true := @span_join (Z 6) 384 0 3 j_6_0_384 h_6_384_3
theorem z_6 : span (Z 6) 387 0 = true := j_6_0_387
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
theorem j_7_0_48 : span (Z 7) 48 0 = true := @span_join (Z 7) 24 0 24 j_7_0_24 j_7_24_24
theorem j_7_48_48 : span (Z 7) 48 48 = true := @span_join (Z 7) 24 48 24 j_7_48_24 j_7_72_24
theorem j_7_96_48 : span (Z 7) 48 96 = true := @span_join (Z 7) 24 96 24 j_7_96_24 j_7_120_24
theorem j_7_144_48 : span (Z 7) 48 144 = true := @span_join (Z 7) 24 144 24 j_7_144_24 j_7_168_24
theorem j_7_192_48 : span (Z 7) 48 192 = true := @span_join (Z 7) 24 192 24 j_7_192_24 j_7_216_24
theorem j_7_240_48 : span (Z 7) 48 240 = true := @span_join (Z 7) 24 240 24 j_7_240_24 j_7_264_24
theorem j_7_288_48 : span (Z 7) 48 288 = true := @span_join (Z 7) 24 288 24 j_7_288_24 j_7_312_24
theorem j_7_336_48 : span (Z 7) 48 336 = true := @span_join (Z 7) 24 336 24 j_7_336_24 j_7_360_24
theorem j_7_384_36 : span (Z 7) 36 384 = true := @span_join (Z 7) 24 384 12 j_7_384_24 h_7_408_12
theorem j_7_0_96 : span (Z 7) 96 0 = true := @span_join (Z 7) 48 0 48 j_7_0_48 j_7_48_48
theorem j_7_96_96 : span (Z 7) 96 96 = true := @span_join (Z 7) 48 96 48 j_7_96_48 j_7_144_48
theorem j_7_192_96 : span (Z 7) 96 192 = true := @span_join (Z 7) 48 192 48 j_7_192_48 j_7_240_48
theorem j_7_288_96 : span (Z 7) 96 288 = true := @span_join (Z 7) 48 288 48 j_7_288_48 j_7_336_48
theorem j_7_0_192 : span (Z 7) 192 0 = true := @span_join (Z 7) 96 0 96 j_7_0_96 j_7_96_96
theorem j_7_192_192 : span (Z 7) 192 192 = true := @span_join (Z 7) 96 192 96 j_7_192_96 j_7_288_96
theorem j_7_0_384 : span (Z 7) 384 0 = true := @span_join (Z 7) 192 0 192 j_7_0_192 j_7_192_192
theorem j_7_0_420 : span (Z 7) 420 0 = true := @span_join (Z 7) 384 0 36 j_7_0_384 j_7_384_36
theorem z_7 : span (Z 7) 420 0 = true := j_7_0_420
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
theorem h_8_72_5 : span (Z 8) 5 72 = true := by decide +kernel
theorem j_8_0_24 : span (Z 8) 24 0 = true := @span_join (Z 8) 12 0 12 h_8_0_12 h_8_12_12
theorem j_8_24_24 : span (Z 8) 24 24 = true := @span_join (Z 8) 12 24 12 h_8_24_12 h_8_36_12
theorem j_8_48_24 : span (Z 8) 24 48 = true := @span_join (Z 8) 12 48 12 h_8_48_12 h_8_60_12
theorem j_8_0_48 : span (Z 8) 48 0 = true := @span_join (Z 8) 24 0 24 j_8_0_24 j_8_24_24
theorem j_8_48_29 : span (Z 8) 29 48 = true := @span_join (Z 8) 24 48 5 j_8_48_24 h_8_72_5
theorem j_8_0_77 : span (Z 8) 77 0 = true := @span_join (Z 8) 48 0 29 j_8_0_48 j_8_48_29
theorem z_8 : span (Z 8) 77 0 = true := j_8_0_77
set_option maxRecDepth 1000000 in
theorem h_9_0_1 : span (Z 9) 1 0 = true := by decide +kernel
theorem z_9 : span (Z 9) 1 0 = true := h_9_0_1

set_option maxRecDepth 1000000 in
theorem lower : ∀ t : ℕ, HasCircuitSize 7 fT t → 10 ≤ t := by
  refine prove_base 7 3196 9 fT rowsT xsT poolT NN NB HB HT PT
    ⟨fun i => (3 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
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

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [15]⟩], 16⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (bigNat_0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_94959__k10

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_94959__k10 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (1355535945147875195599492406919369015 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (1355535945147875195599492406919369015 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_94959__k10.upper, PEqualNP.Outside.V_meta_94959__k10.lower⟩
