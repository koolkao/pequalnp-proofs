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
namespace PEqualNP.Outside.V_meta_94965__k10
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (0x111011101111111) 64) 0x111011101111115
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
def rowsT : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120, 0, 2, 4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 76, 80, 84, 88, 96, 100, 104, 112, 116, 120]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0x7ffffff000, 0x1ffffffc00000, 0x7ffffff0000001f, 0xffffffffffff8000, 0xfffffffffffff, 0xc0000007ffffffff, 0xffffe0000003ffff, 0xff8000000ffffffe, 0x3fffffffff, 0xffff0000001fffff, 0xffffffff8000000f, 0xffffffffffffc000, 0x7ffffff000000, 0x1ffffffc0000007f, 0xfffffffffffe0000, 0x3fffffffffffff, 0x1fffffffff, 0xffff8000000fffff, 0xffffffffc0000007, 0xffffffffffffe000, 0x3ffffffffffff, 0xf0000001ffffffff, 0xfffff8000000ffff, 0xffe0000003ffffff, 0x8000000fffffffff, 0xffffc0000007ffff, 0xffffffffe0000003, 0xfffffffffffff000, 0x1ffffffc00000, 0x7ffffff0000001f, 0xffffffffffff8000, 0xfffffffffffff, 0xc0000007ffffffff, 0xffffe0000003ffff, 0xff8000000ffffffe, 0x3fffffffff, 0xffff0000001fffff, 0xffffffff8000000f, 0xffffffffffffc000, 0x7ffffffffffff, 0xe0000003ffffffff, 0xfffff0000001ffff, 0xffffffffffffffff], fw [0x10000002000000, 0x4000000800000100, 0x200000040000, 0x80000010000002, 0x4000000800, 0x1000000200000, 0x400000080000010, 0x20000004000, 0x8000001000000, 0x2000000400000080, 0x100000020000, 0x40000008000001, 0x2000000400, 0x800000100000, 0x200000040000008, 0x10000002000, 0x4000000800000, 0x1000000200000040, 0x80000010000, 0x20000004000000, 0x8000001000000200, 0x400000080000, 0x100000020000004, 0x8000001000, 0x2000000400000, 0x800000100000020, 0x40000008000, 0x10000002000000, 0x4000000800000100, 0x200000040000, 0x80000010000002, 0x4000000800, 0x1000000200000, 0x400000080000010, 0x20000004000, 0x8000001000000, 0x2000000400000080, 0x100000020000, 0x40000008000001, 0x2000000400, 0x800000100000, 0x200000040000008, 0x17fffffffff, 0xfffe000000000000, 0x7ffffffffffffe0, 0x3ffffffffff, 0xfff0000001ffffff, 0xfffffff8000000ff, 0xfffffffffffc0000, 0xfffffff, 0xffffffc0000007ff, 0xffffffffffe00000, 0x3fffffffffffff0, 0x1ffffffffff, 0xfff8000000000000, 0x1fffffffffffff80, 0xfffffffffff, 0xffc0000007ffffff, 0xffffffe0000003ff, 0xfffffffffff00000, 0x1fffffffffffff8, 0xffffffffff, 0xfffc0000007fffff, 0xfffffffe0000003f, 0xffffffffffff0000, 0x3ffffff, 0xfffffff0000001ff, 0xfffffffffff80000, 0xfffffffffffffc, 0x7fffffffff, 0xfffe000000000000, 0x7ffffffffffffe0, 0x3ffffffffff, 0xfff0000001ffffff, 0xfffffff8000000ff, 0xfffffffffffc0000, 0xfffffff, 0xffffffc0000007ff, 0xffffffffffe00000, 0x3fffffffffffff0, 0x1ffffffffff, 0xfff8000000ffffff, 0xfffffffc0000007f, 0xfffffffffffe0000, 0x3ffffff8000000], fw [0x1254, 0x92a24a925449524a, 0x892a495125492a24, 0xa925449524a892a4, 0x95125492a24a9254, 0x49524a892a495125, 0x492a24a925449524, 0xa892a495125492a2, 0x4a925449524a892a, 0x495125492a24a925, 0x449524a892a49512, 0x5492a24a92544952, 0x4a892a495125492a, 0x24a925449524a892, 0xa495125492a24a92, 0x5449524a892a4951, 0x25492a24a9254495, 0x24a892a495125492, 0xa24a925449524a89, 0x2a495125492a24a9, 0x25449524a892a495, 0x125492a24a925449, 0x524a892a49512549, 0x2a24a925449524a8, 0x92a495125492a24a, 0x925449524a892a49, 0x5125492a24a92544, 0x9524a892a4951254, 0x92a24a925449524a, 0x892a495125492a24, 0xa925449524a892a4, 0x95125492a24a9254, 0x49524a892a495125, 0x492a24a925449524, 0xa892a495125492a2, 0x4a925449524a892a, 0x495125492a24a925, 0x449524a892a49512, 0x5492a24a92544952, 0x4a892a495125492a, 0x24a925449524a892, 0xa495125492a24a92, 0x5449524a892a4951, 0x25492a7fffffffff, 0xffffffffffffffff, 0xf800000000000000, 0x3ffffffffff, 0xfffffffffe000000, 0xff, 0xffffffffffffffff, 0xfffffffff0000000, 0x7ff, 0xffffffffffffffff, 0xfc00000000000000, 0x1ffffffffff, 0xffffffffffffffff, 0xe000000000000000, 0xfffffffffff, 0xfffffffff8000000, 0x3ff, 0xffffffffffffffff, 0xfe00000000000000, 0xffffffffff, 0xffffffffff800000, 0x3f, 0xffffffffffffffff, 0xfffffffffc000000, 0x1ff, 0xffffffffffffffff, 0xff00000000000000, 0x7fffffffff, 0xffffffffffffffff, 0xf800000000000000, 0x3ffffffffff, 0xfffffffffe000000, 0xff, 0xffffffffffffffff, 0xfffffffff0000000, 0x7ff, 0xffffffffffffffff, 0xfc00000000000000, 0x1ffffffffff, 0xffffffffff000000, 0x7f, 0xffffffffffffffff, 0xffc0000000000000], fw [0x2499, 0x24c4932498926493, 0x124c926249924c49, 0x32498926493124c9, 0x26249924c4932498, 0x926493124c926249, 0x924c493249892649, 0x3124c926249924c4, 0x932498926493124c, 0x926249924c493249, 0x8926493124c92624, 0x9924c49324989264, 0x93124c926249924c, 0x4932498926493124, 0xc926249924c49324, 0x98926493124c9262, 0x49924c4932498926, 0x493124c926249924, 0xc493249892649312, 0x4c926249924c4932, 0x498926493124c926, 0x249924c493249892, 0x6493124c92624992, 0x4c49324989264931, 0x24c926249924c493, 0x2498926493124c92, 0x6249924c49324989, 0x26493124c9262499, 0x24c4932498926493, 0x124c926249924c49, 0x32498926493124c9, 0x26249924c4932498, 0x926493124c926249, 0x924c493249892649, 0x3124c926249924c4, 0x932498926493124c, 0x926249924c493249, 0x8926493124c92624, 0x9924c49324989264, 0x93124c926249924c, 0x4932498926493124, 0xc926249924c49324, 0x98926493124c9262, 0x49924c7fffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffc0000000000, 0x0, 0xff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffff800, 0x0, 0x0, 0x1ffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffff00000000000, 0x0, 0x3ff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffff0000000000, 0x0, 0x3f, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffffe00, 0x0, 0x0, 0x7fffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffc0000000000, 0x0, 0xff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffff800, 0x0, 0x0, 0x1ffffffffff, 0xffffffffffffffff, 0xffffffffffffff80, 0x0, 0x0], fw [0x38e1, 0xc7071c38e0e3871c, 0x1c70e3838e1c7071, 0xc38e0e3871c1c70e, 0x3838e1c7071c38e0, 0xe3871c1c70e3838e, 0x1c7071c38e0e3871, 0xc1c70e3838e1c707, 0x1c38e0e3871c1c70, 0xe3838e1c7071c38e, 0xe3871c1c70e3838, 0xe1c7071c38e0e387, 0x1c1c70e3838e1c70, 0x71c38e0e3871c1c7, 0xe3838e1c7071c38, 0xe0e3871c1c70e383, 0x8e1c7071c38e0e38, 0x71c1c70e3838e1c7, 0x71c38e0e3871c1c, 0x70e3838e1c7071c3, 0x8e0e3871c1c70e38, 0x38e1c7071c38e0e3, 0x871c1c70e3838e1c, 0x7071c38e0e3871c1, 0xc70e3838e1c7071c, 0x38e0e3871c1c70e3, 0x838e1c7071c38e0e, 0x3871c1c70e3838e1, 0xc7071c38e0e3871c, 0x1c70e3838e1c7071, 0xc38e0e3871c1c70e, 0x3838e1c7071c38e0, 0xe3871c1c70e3838e, 0x1c7071c38e0e3871, 0xc1c70e3838e1c707, 0x1c38e0e3871c1c70, 0xe3838e1c7071c38e, 0xe3871c1c70e3838, 0xe1c7071c38e0e387, 0x1c1c70e3838e1c70, 0x71c38e0e3871c1c7, 0xe3838e1c7071c38, 0xe0e3871c1c70e383, 0x8e1c707fffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffff00, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1ffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffffc00, 0x0, 0x0, 0x0, 0x0, 0x3f, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffff8000000000, 0x0, 0x0, 0x0, 0x0, 0xff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffe0000000000, 0x0, 0x0, 0x0, 0x0], fw [0x3f01, 0xf807e03f00fc07e0, 0x1f80fc03f01f807e, 0x3f00fc07e01f80f, 0xc03f01f807e03f00, 0xfc07e01f80fc03f0, 0x1f807e03f00fc07e, 0x1f80fc03f01f807, 0xe03f00fc07e01f80, 0xfc03f01f807e03f0, 0xfc07e01f80fc03f, 0x1f807e03f00fc07, 0xe01f80fc03f01f80, 0x7e03f00fc07e01f8, 0xfc03f01f807e03f, 0xfc07e01f80fc03, 0xf01f807e03f00fc0, 0x7e01f80fc03f01f8, 0x7e03f00fc07e01f, 0x80fc03f01f807e03, 0xf00fc07e01f80fc0, 0x3f01f807e03f00fc, 0x7e01f80fc03f01f, 0x807e03f00fc07e01, 0xf80fc03f01f807e0, 0x3f00fc07e01f80fc, 0x3f01f807e03f00f, 0xc07e01f80fc03f01, 0xf807e03f00fc07e0, 0x1f80fc03f01f807e, 0x3f00fc07e01f80f, 0xc03f01f807e03f00, 0xfc07e01f80fc03f0, 0x1f807e03f00fc07e, 0x1f80fc03f01f807, 0xe03f00fc07e01f80, 0xfc03f01f807e03f0, 0xfc07e01f80fc03f, 0x1f807e03f00fc07, 0xe01f80fc03f01f80, 0x7e03f00fc07e01f8, 0xfc03f01f807e03f, 0xfc07e01f80fc03, 0xf01f807fffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffe0000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x3f, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffff00, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0], fw [0x3ffe, 0x7ffc000fff800, 0x1fff0003ffe0007f, 0xfc000fff8001fff0, 0x3ffe0007ffc000, 0xfff8001fff0003ff, 0xe0007ffc000fff80, 0x1fff0003ffe0007, 0xffc000fff8001fff, 0x3ffe0007ffc00, 0xfff8001fff0003f, 0xfe0007ffc000fff8, 0x1fff0003ffe000, 0x7ffc000fff8001ff, 0xf0003ffe0007ffc0, 0xfff8001fff0003, 0xffe0007ffc000fff, 0x8001fff0003ffe00, 0x7ffc000fff8001f, 0xff0003ffe0007ffc, 0xfff8001fff000, 0x3ffe0007ffc000ff, 0xf8001fff0003ffe0, 0x7ffc000fff8001, 0xfff0003ffe0007ff, 0xc000fff8001fff00, 0x3ffe0007ffc000f, 0xff8001fff0003ffe, 0x7ffc000fff800, 0x1fff0003ffe0007f, 0xfc000fff8001fff0, 0x3ffe0007ffc000, 0xfff8001fff0003ff, 0xe0007ffc000fff80, 0x1fff0003ffe0007, 0xffc000fff8001fff, 0x3ffe0007ffc00, 0xfff8001fff0003f, 0xfe0007ffc000fff8, 0x1fff0003ffe000, 0x7ffc000fff8001ff, 0xf0003ffe0007ffc0, 0xfff8001fff0003, 0xffe0007fffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffc0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]]
def NN : ℕ → ℕ
  | 4 => 15
  | 5 => 184
  | 6 => 530
  | 7 => 456
  | 8 => 78
  | 9 => 1
  | _ => 0
def HTl4 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffff18da3c, 0xdf83b0cbcaf8c152, 0xaaa4c590a5000a7c, 0x967b108393a3b6b7, 0x91ffff0178899ec8, 0x738737046df5617d, 0x6c51a9c763feaf4f, 0x4206fbd700e40c69]]
def HTl5 : List ℕ := [fw [0x55e1e05151d7b01c, 0x5096d4454f7f68ce, 0x4f3814d44dde2cd0, 0x4dd58a3648f5ee82, 0x483a46bd47fb4094, 0x472950ec4710b13b, 0x46ec4df446d4b349, 0x45cf68e845859936, 0x44d23f20442bb132, 0x40be476f3ec8b8c2, 0x3d8aec4d3d4402c8, 0x3d07b1dc388f7a61, 0x377a652b373a30f4, 0x36ebc2ab35d74ea0, 0x3435bfe93288f01d, 0x3285c1c230990b86, 0x302ef3e72f9c4a55, 0x2e6679d52e1db05c, 0x2986b1f8290fa438, 0x27dd71a626efaa29, 0x2680b787254bf273, 0x23e5ffc822c9f8c0, 0x20dbfc732039221b, 0x1e433d111c866700, 0x1b01b7ff19c55c25, 0x10fd00ec10d4755c, 0x108e0e4a0f30bda6, 0xefce0e60e7a6eef, 0xb64a7620a8b50a8, 0xa626a7c095b6694, 0x4c7f35101c1bde8, 0x918110001e0632], fw [0xa836ab9ea609cb91, 0xa5e1cc81a47cee1c, 0xa43e14cba3cb128a, 0xa2c141b3a225af8a, 0xa1e326539f603a4b, 0x9cfa37989c7c1dfa, 0x9c362cf09923f42a, 0x983a140e980c5f1e, 0x9704438e96965c58, 0x96217cb695608bd8, 0x932ebed691a67ffc, 0x8fd463798f402311, 0x8f29919b8dfb1331, 0x8bae45a08acdc51a, 0x881cbead87dc0939, 0x86e106ca86a75079, 0x856ab3e0853d4f14, 0x83ec6b75839f81b8, 0x833485167fa96e87, 0x7b8c10457af4cc33, 0x7ab6a7f17a07f435, 0x79e8588f77452b24, 0x744a8afd73003435, 0x715c7c7f6de31520, 0x6dbcd3e56d486f99, 0x6d2a548f68de0b0f, 0x6746038266a81dd7, 0x65aa3c0b650222f6, 0x62bc437e6194da50, 0x5e5362975b5fa2c2, 0x598616685931e46c, 0x57e25eb2564760c0], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xff379907fd3e6cc7, 0xfc7dc6e9fa8accdc, 0xf80dde7bf79f41f1, 0xf27c08f4f0d8513e, 0xf04d9787ef907e09, 0xef6328f6ef451a32, 0xeda1627cec996d39, 0xe9932f2de88556c6, 0xe7055910e4487825, 0xe1edd071de8b872e, 0xdd319f2adb4d9b7f, 0xda9e4bc1d6c35271, 0xd4ed228fd49b4d38, 0xd3e30318d17ccf52, 0xcf7698cccc8a2cab, 0xcb402462cae213f2, 0xca32a409c93e5c3c, 0xc89dddeac88eec53, 0xc657066ac2905d13, 0xc1bc8445c136750f, 0xc0a26513c080286b, 0xbcebedc0bbef7b74, 0xb81858c7b804fb36, 0xb674a111b58c0a56, 0xb1cc16f1b193b83b, 0xaff00085afb1461f, 0xabede7b5aa8f5565, 0xaa8f2844a9354040]]
def HTl6 : List ℕ := [fw [0x201a06c21fcaaad7, 0x1fa704811f19574a, 0x1e98e6881daa9ba6, 0x1d7957d11d3f0b31, 0x1cc0bb8a1c69b875, 0x1c29c0711b3c2c42, 0x1b1d03d41a002aa4, 0x1999901b18121ee7, 0x16778bb315c2911b, 0x1416060513e85115, 0x13d7e1c31376722e, 0x12e0358512724e4f, 0x11fd6ead11d74800, 0x113c7dcf10c228ff, 0x10ae549a0fea4940, 0xf0ab0cd0da3a605, 0xc81ba220bcb153b, 0xb68039f0b67ae46, 0xb203a650b1c1508, 0xb0583920ab95567, 0x9d7052809ccfaf5, 0x9c3f6900949c9c1, 0x87312f108217ba9, 0x7a36528078a3797, 0x70feffb06a9b711, 0x65669f205f2626f, 0x4603c1304301603, 0x3577f7102bcf8c1, 0x27ed47f01af718b, 0x162890b0119410b, 0xdfaa51002e9656, 0x2ca5ef0012b7c1], fw [0x3c5c1a623c358a88, 0x3c289f613c1df620, 0x3bd136233bbb1d48, 0x3afb488d3a12b1d2, 0x39e22ae7397a08b1, 0x3979392138cbfe42, 0x37a6ccf337181ff2, 0x3680608f3670735f, 0x3652be6d36355b31, 0x361a5fb735ab93f8, 0x35a3de3e347fd3c7, 0x3476a801346bb38c, 0x33e0ed2d33b6267c, 0x327737e5301becc3, 0x2f15cfc02e696a9d, 0x2d8692882d3185f0, 0x2cbfe8332cbd531a, 0x2c634b462c58eed5, 0x2bc4c63f2bb3db5d, 0x2b8d38162aff06d1, 0x2a6873fd291292a0, 0x2903959828c4bc47, 0x286c1398280d28db, 0x2747e92f26ac5706, 0x266b1a3b26697125, 0x25776b2125113237, 0x24cf7f72239e866c, 0x2399aef223883618, 0x230b1a1622ba8a36, 0x21e5bd8821bdbe78, 0x217f9a362114c51d, 0x2058e013203e2646], fw [0x5728ce3656c80f6d, 0x5689b2de5531169e, 0x552e62ec53a8364a, 0x5342e42750773f2f, 0x50660a784f68bb6e, 0x4f3814d44eca7398, 0x4ec34cf74eb94b85, 0x4dde2cd04dc503b8, 0x4dacf63c4d58c149, 0x4d527c974d1593cf, 0x4c28046e4bf48dbf, 0x4af09b524a844cb8, 0x4984b0d3494a1ad8, 0x487bbbc548661ea2, 0x47ff55ee4767ca7b, 0x471c16594717048f, 0x467fe1a7460e9600, 0x45d071be45b0c38e, 0x451113f34506cfe7, 0x44adc42b4479cfe1, 0x446ade4a420c6b57, 0x4172953c4133bbab, 0x3fd141b53fb09583, 0x3f504b403e6c4f0a, 0x3e5ba0523e2fba4e, 0x3e29239f3e0564ff, 0x3df6633c3deb787b, 0x3dd9423e3dc1add6, 0x3d98763c3d126706, 0x3cee4dd63cb3a630, 0x3c9f00433c8537e3, 0x3c7e570a3c787069], fw [0x7bc67c0c7bb89a0e, 0x7b9e57907b79c3e8, 0x7b18bbe97abc02d0, 0x7a6072087741900c, 0x772c1d1676bdbe11, 0x755ce39e753394dd, 0x744ad97f74376244, 0x7417258573e9d072, 0x73a6d279737b33e8, 0x72ede7d8715723b5, 0x6f66d02f6ecd859e, 0x6e316b116db7602b, 0x6cdced826c29897e, 0x6c10a4b36bce79ce, 0x6b6c70006b210c29, 0x6986d7da6981d185, 0x697ea224697d5473, 0x6946678d68cf1fa1, 0x6897d29e6885768a, 0x67ab069d6792c3c7, 0x667477ed63788f19, 0x63122eaa62e14b07, 0x61bf17bc6194da50, 0x611a267960f9a160, 0x60e4ce195f5ec69d, 0x5d90edc45cec2b6e, 0x5cbfc27c5c47acbb, 0x5aecb3095addbe17, 0x59fd331f59a7ed97, 0x5973ca0b5931e46c, 0x5921f4b4582fd21e, 0x57777f5657298d76], fw [0x955b1cd395393e57, 0x946717a093da4286, 0x93b7a7b793b7651d, 0x9383885d93011666, 0x9160d4cd913ee5e3, 0x8ee911f38ea43a68, 0x8e5729478e1ae718, 0x8de20e0b8dce4b55, 0x8dbe44d08d85bdfb, 0x8cd64e128cb0674e, 0x8c72430c8bae45a0, 0x8ba8e3cf8b730033, 0x8b116a6a8b0caf98, 0x8aa23fcb8a5660e1, 0x8a052c19894e9ac8, 0x88fe5aa78778e238, 0x87409954870b623b, 0x86ceba6d8648655f, 0x8518288784c78a2a, 0x84a4ada9836bd624, 0x8323d27482c00a08, 0x829df45d819d5c75, 0x81046e6580fa3ca7, 0x80a3e5438040c395, 0x802b9b90802692e2, 0x7f4a422a7f048b0f, 0x7ea1f6ed7daaa30b, 0x7d9dafda7d69b1f7, 0x7d5f8b987cc6177d, 0x7c802d417c33e177, 0x7c25e96d7c177f21, 0x7bf9f8247bdeb063], fw [0xbeff0462be639c4a, 0xbdf18013bd5977a1, 0xbc9a3961bbeb328d, 0xbb9197b3bb7abbdb, 0xbb6e9ca4bae06444, 0xba4ada75b966de3f, 0xb928b9fdb8ea08a0, 0xb8bc6760b8a722bf, 0xb8060c6ab70c6939, 0xb6d2250fb5e21558, 0xb4b59b5eb422f1cc, 0xb3851588b31622e6, 0xb2ce92c6b21f22dd, 0xb1f3bc5cb1e8c43b, 0xb1816bdeb0ef0bd0, 0xaff0e765af6241f2, 0xaf4d9933addafc40, 0xad1299a1ac0ae5d9, 0xabb8b19daac73ec0, 0xa9f9a24ea86ca73f, 0xa7537e0aa72cee30, 0xa5cf8024a5afc654, 0xa562a3eaa4ff4fc8, 0xa458af81a3b96398, 0xa3743502a2c9e488, 0xa15940f0a127852e, 0xa09faa57a004d79b, 0x9fc1f1ba9ea5eab2, 0x9d69e0bb9c9200fc, 0x9a90629999bcaa93, 0x9980370f984e9732, 0x98451a339827c7b1], fw [0xdc690629dbc97746, 0xdb54e6eedb2744cc, 0xda597905da2f5489, 0xd8e97cead8538f37, 0xd70fad7ed628eba9, 0xd53b7880d523e418, 0xd50dd65ed4fa83c0, 0xd4c47479d474b81b, 0xd3bebc4bd3ba2c50, 0xd3781f60d314a5bb, 0xd12e64edd12d7534, 0xcfd38d30cfc5fae3, 0xcdfbd8d5cdb3a20e, 0xcd7c95f9ccd8829c, 0xcccb8ebfcca83783, 0xcc78f971cbaff863, 0xcb84e11bcb5b5ac0, 0xcb46c191cb1406c6, 0xcacfc795ca32a409, 0xca2057acca0c40ad, 0xc9ba1ec2c8d30909, 0xc88eec53c8895edd, 0xc73eea29c715f8b5, 0xc588cd8bc524e5c0, 0xc4cfde65c46567ec, 0xc41638afc30542de, 0xc2e7eb01c2deb304, 0xc2c71e9cc21193c4, 0xc1caaa3fc1ab5ada, 0xc184cb00c1618b28, 0xc0ae3112c0594e00, 0xc007a324bfc75763], fw [0xfa2887a3f9ff1a44, 0xf9e6ea0df9bb4b5d, 0xf9377a24f8c0f42b, 0xf85b628ef7af9bab, 0xf786dbacf729ddf5, 0xf6c8a69af69299e3, 0xf641dc89f6041340, 0xf5e3e627f5e323f6, 0xf351d182f309922a, 0xf303811df1b0fc06, 0xf143234bf0267cef, 0xef828fd6ef55792a, 0xef43b170ef3daa8c, 0xef0ebb27eedc2627, 0xee9e01e5ee933271, 0xede3c288ed386e71, 0xecca4f7fea75688f, 0xea4378cde9ae3cb7, 0xe998c5d7e993542d, 0xe988ca6de924618b, 0xe8633e57e84c6e93, 0xe842405ee82d6182, 0xe7f03e45e7b7857e, 0xe71d2ee2e6f15bcc, 0xe658a284e61b81c7, 0xe4b9fd01e464866a, 0xe40c7107e3d0a41c, 0xe38a3ab0e2946506, 0xe2840fc9e1862dfd, 0xe13d5f6ce07c1198, 0xdeee1208de983570, 0xde0cbddfdd83f354], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffedf3c3ffc85d67, 0xff959f94ff7b73aa, 0xff54e3d0ff107708, 0xfe8e9bacfe6f0006, 0xfe235cc3fd2d8213, 0xfced8c43fc62e8cd, 0xfc563ee6fb856079, 0xfb332465fa8accdc, 0xfa51bbccfa289cb1]]
def HTl7 : List ℕ := [fw [0x241e5c9923d1f1fc, 0x2308e02722f14bbf, 0x228f6e5121ab721b, 0x20db41bf2034a178, 0x1f5f41201f02d7f8, 0x1e967d1b1dd45147, 0x1d0377251bf3d8ae, 0x1bc0d3d41ab15185, 0x1945d2b215e77c49, 0x15c58d5f15ad081c, 0x14e7b5de142a8929, 0x14210c2a1403b9a8, 0x1376722e13501851, 0x115cf58e11370eca, 0x11107ef0104c89ac, 0xff9a7af0f9811e6, 0xf9399ae0f935714, 0xf335fc10edd085d, 0xecbae770d1ad7da, 0xb07d21d0a802c5f, 0xa331b3e09f6d90f, 0x9aa3d4c099a36c7, 0x8b24009084e3503, 0x8217ba9078a3797, 0x784d5c6075e45ec, 0x5e11e10052a8cbf, 0x40587da038ea89a, 0x38b328b0305f1cd, 0x2aaac6402245756, 0x1fdc77c01f05973, 0xa37c2100809fa0, 0x7cec47006557df], fw [0x45d071be45419e66, 0x44aefb0044adc42b, 0x446ade4a446550d4, 0x4342e869431adc20, 0x42f1eaac42e73ea9, 0x428dee4f40c3be8c, 0x404159e33fc59f99, 0x3ed181f13ec3dcf8, 0x3ea310933e29239f, 0x3ded85bb3dc6f5e1, 0x3d6f76783d2dca3b, 0x3c353ff73adaf659, 0x3a4df60b39cd720a, 0x3935699838338ca3, 0x37c72484376d89aa, 0x36bc563b35e8a82a, 0x3504abf4343d4330, 0x3431394f34148342, 0x33e8e96e32fea2c8, 0x327737e53199411d, 0x30918d55301becc3, 0x2f6215d42e5cbf04, 0x2dfb14d42dcfae53, 0x2dc4b6322d00f06f, 0x2cad6f272c41347f, 0x2bda25862bccd95c, 0x2bb395ac2b298b2a, 0x2a366dd029b6ee37, 0x27fadc7e27cf09cf, 0x26cbbae326c853b2, 0x25c5c1122538dc5c, 0x24cf7f7224489936], fw [0x6b199c836aeaad1e, 0x6a79f3dc69f72813, 0x69bfb47f68931883, 0x6810e22c67f90aae, 0x67cd924666515a86, 0x661f6ac4658a2eae, 0x6409537963937775, 0x6243ae20620a9ad0, 0x61468c3260e68224, 0x5fdb8e6a5f08cc2a, 0x5d7024665d195163, 0x5c58038f5a93a52e, 0x59c21ffc59be0435, 0x59812b3c5959a382, 0x57777f5656c80f6d, 0x56356afc55b41cb0, 0x5558a472549bf5ad, 0x542f812e52eb9f75, 0x50a06670500b8897, 0x4f9aae424f541157, 0x4ef097b24eb94b85, 0x4dd98b154d1593cf, 0x4cf9b4474c289338, 0x4c22f80b4c15b811, 0x4bdd86e84ba1ecda, 0x4a0f750749d7cacc, 0x4988590848a780b6, 0x4884297a47dab45c, 0x478bea5a47655a80, 0x4760d3124722b388, 0x46e045d9460e9600, 0x45fc49a345e832a4], fw [0x8a16dc09885dac14, 0x8743a038871d105e, 0x869485a885a8ece7, 0x859fe8828525bbb3, 0x851ae81184749b3f, 0x844f04e383cfde23, 0x83c8fe35837f571a, 0x82ebe1ed82aa043f, 0x82325be481e18847, 0x818afff9803c2e05, 0x800c07f57fe39005, 0x7f3371637e85c1c0, 0x7e6f5fb37e5f31e6, 0x7e5ac6717d8b637d, 0x7d796c777d3e7afd, 0x7cee847e7ce20a0a, 0x7cbb9c437c0a8848, 0x7bc819d97b71918b, 0x7ac270917a8ababc, 0x7a6a8da3792b64b7, 0x7909740a783230dd, 0x78257585762dadc3, 0x7604799a759ce7f9, 0x75973d5475136c1b, 0x749ce62273c45208, 0x7362cda3733c3dc9, 0x72a49891721dce80, 0x71bf15ed7150f6fb, 0x70d881b86ee58421, 0x6d1f15426d0212bf, 0x6cf011fc6b780348, 0x6b6f184c6b1fa367], fw [0xb2f411e4b2bac9e8, 0xb24c6551b21f22dd, 0xb2114d23b1cfc1cf, 0xb1c21ff4b18785ea, 0xb17fd030b0df964c, 0xaf9505ddaf6241f2, 0xaefff64fae5329d7, 0xac93d052ab0de7ce, 0xaaf1c1b2aaf0189c, 0xa8d6841fa8252de3, 0xa78fcd4fa74131ad, 0xa6c4dfd2a64465ef, 0xa61dd615a4ee8492, 0xa4df878aa4a0ae39, 0xa3aaf68ba2375949, 0xa1535d13a0ab7164, 0xa035581a9f9b3551, 0x9f75a0e49d69e0bb, 0x9d5b8c289c1a1838, 0x9ba69cc99af5493c, 0x9adbe9099a74d87a, 0x995549c3991afd23, 0x989cad7c98761da2, 0x9845aa6796f8f5c6, 0x96c7ec5d95a2bdbb, 0x956bd28e955d9458, 0x93b7a7b790db2db4, 0x9051bcb28fb3d3b5, 0x8f5264208f3ffcde, 0x8e5729478db339f2, 0x8d8217278cd64e12, 0x8c9e1af18c8a468c], fw [0xd583df89d50dd65e, 0xd4fde6a6d3bebc4b, 0xd2a4015fd27ccd9d, 0xd265a4d0d10d0890, 0xd0aeabe5d0881c0b, 0xcf0af42fcd3656f6, 0xcd164c74cc41fc6a, 0xcbcca709cb1406c6, 0xca953d77ca6ead9d, 0xca2057acc9ba1ec2, 0xc988e82ec8f185c1, 0xc8248d13c7ecfe15, 0xc7c5d21ec6cc8d44, 0xc5848513c560a2c5, 0xc4d5152ac3db47e0, 0xc3d6f2b7c38fa627, 0xc3841df2c2f2f681, 0xc2b9bda3c25fe9b5, 0xc1ac63b0c18cb580, 0xc16a1097c0e2c1d9, 0xc0bc31ffc01e83ff, 0xbfde314fbe239f82, 0xbde85d49bca2c44d, 0xbb070806babc02a8, 0xba388e18ba051591, 0xb9e156f1b99d9fc8, 0xb9770feeb903744f, 0xb88f9822b86129d5, 0xb854625bb7f9e812, 0xb7f60c1eb6f76ccf, 0xb555faa3b4a2943a, 0xb46c9845b37c07e6], fw [0xfb446588fad0ca1d, 0xf9eccde7f93b7d8a, 0xf8a2096ff801db5f, 0xf7f37113f7baa255, 0xf7948c00f77d150e, 0xf77a4982f6cda525, 0xf5395846f31d81fe, 0xf1922c84f138d590, 0xf10f86cff0974c2a, 0xeff31777efadd600, 0xef82c46beefcbe81, 0xeec9d9caee7e6ccb, 0xed3315a7ec31ae14, 0xeb42c221eab0d2df, 0xeaa97790ea725198, 0xea479920e9ffc171, 0xe993521de8873d12, 0xe7aa6bc0e65760b4, 0xe61b81c7e55dc377, 0xe55a9416e5421008, 0xe522597fe4b359e3, 0xe461687ce1eb9918, 0xe1c15ae3e1296c04, 0xe08ba158de51173f, 0xde2eb957dd9b09ae, 0xdcc0c00bdcb67995, 0xdc3be516dbaf75ad, 0xdb3ab88fda44e314, 0xd96cdfb6d8bd6fcd, 0xd89bb46ed8239ead, 0xd700fd9ed6c8a4fb, 0xd6b9b009d5d92511], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xff959f94ff47c816, 0xfeffc466fe9bfbfa, 0xfe79e64ffcd62e99, 0xfc078d82fc0284d4]]
def HTl8 : List ℕ := [fw [0xca6ead9dc8f185c1, 0xc8d5a639c7fee9fd, 0xc5644afac1ac63b0, 0xc11d9058bec3309b, 0xbe69e041bc9fb07e, 0xb94b686ab629e7fd, 0xb4a2943aae5329d7, 0xaa38b0f6a8dce261, 0xa8896119a81d2671, 0xa78f879ea2a445a4, 0xa114ce4ea0ab7164, 0x9ffa4e8b9fade3ee, 0x9a726f0d99b04339, 0x97cfcaa091a17f51, 0x8f5264208d38e780, 0x8b0f51b3869485a8, 0x7c4149d17b71918b, 0x72a9971c6a5a5ec2, 0x66238b1765dbb368, 0x5c67934f56c80f6d, 0x549961c44f9aae42, 0x4e58bf944c640e02, 0x48f23e6b46e045d9, 0x464a9f9445fc49a3, 0x40b107213697f49f, 0x34df664633e8e96e, 0x32d35ec62f57f9dd, 0x2dfb14d42b70f7d4, 0x26e9d9c51b772748, 0x1945d2b21139864f, 0xf9399ae0a331b3e, 0x8b2400900f6da08], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfa3b23d8f69e6283, 0xf50756a9efa043fa, 0xe8cc03eee74b0a3e, 0xe3d4fca0dd227e24, 0xdcc27416d8bd6fcd, 0xd599f627d2a4015f, 0xcbe77a89ca953d77]]
def NB : ℕ → ℕ
  | 4 => 1
  | 5 => 3
  | 6 => 9
  | 7 => 8
  | 8 => 2
  | _ => 0
def HB : ℕ → ℕ
  | 4 => 0xe40c69
  | 5 => fw [0xa9354040, 0x564760c0001e0632]
  | 6 => fw [0xfa289cb1, 0xdd83f354bfc75763, 0x9827c7b17bdeb063, 0x57298d763c787069, 0x203e26460012b7c1]
  | 7 => fw [0xfc0284d4d5d92511, 0xb37c07e68c8a468c, 0x6b1fa36745e832a4, 0x24489936006557df]
  | 8 => 0xca953d7700f6da08
  | _ => 0
def HT (s b : ℕ) : ℕ :=
  match s with
  | 4 => HTl4.getD b 0
  | 5 => HTl5.getD b 0
  | 6 => HTl6.getD b 0
  | 7 => HTl7.getD b 0
  | 8 => HTl8.getD b 0
  | _ => 0
def PTl4 : List ℕ := [fw [0x5834300, 0x4434300323430017, 0x3430013343000f32, 0x3001834000163400, 0x1d341004e303002, 0x3420020332001e3, 0x40000b304000d301]]
def PTl5 : List ℕ := [fw [0x10e331015234100, 0x7730500333520011, 0x3120011201014434, 0xf2331002b3510, 0x943500016352003, 0xd352000c350001a3, 0x3100133510016342, 0xc4100001334101, 0x5f314002f3210002, 0x343001e321012a10, 0x2935000d33210, 0x493400025350020, 0x6340010835102021, 0x1a35100c8332, 0x15c343003225200, 0xc632301593540013, 0x350014b21500fe30, 0x5002934000293300, 0x253400149343014, 0x8354001a32100493, 0x3000a733100b1720, 0xdc352009a33101, 0xda352012c35401d8, 0x3520126354013933, 0x200b5703011f3540, 0xc4102006b313007, 0x1351011135401093, 0x54008e3510101354], fw [0x5e341004535200, 0x443510041354003f, 0x351003d354005132, 0x1005033101043500, 0x3435400db35101d, 0x73400030354003a3, 0x41002d354002c354, 0x29354002835400, 0x2735400253540014, 0x35100db313010433, 0x1a35400193540, 0x173250010354000, 0xe3540144350003b2, 0x20000835400bb304, 0x13330000435400, 0x13321003735201b7, 0x315000a332000033, 0x1002d332002b3410, 0xda303008e33101c, 0x420100b5102006b3, 0x53006b3430140301, 0x4935000c634000, 0xb570100b110000bc, 0x310015f351009c22, 0x10087351012a1010, 0x323120152313002, 0x5330003534100403, 0x1003533100c6320], fw [0xb11020, 0x20635000d2740003, 0x8320001334000b57, 0x400373420033342, 0xe635400e335400, 0x1932100e234300de, 0x343002e321002b33, 0x1006f35200d43540, 0x8734100d2100001, 0x6302001333100143, 0x14002235001d7350, 0x230300b834300, 0x5b30500ae3520031, 0x35000a435400a135, 0x4002d35200893120, 0x283520098354007, 0xe312003d34200023, 0x5300873540086354, 0x81354007f34300, 0x183400206303002d, 0x342003b250002834, 0x20078312001a3410, 0x6d3410069341005, 0x9352008a35000853, 0x52004f354004c354]]
def PTl6 : List ℕ := [fw [0x7b75300ae20501, 0x7f34001183540105, 0x72400c2360000020, 0x300b826000417530, 0x4e35100bc35000a, 0x92040041743007e3, 0x3100d13510029340, 0x6e6150105a0201, 0x1333101783040041, 0x1030027000008265, 0x10110331017e1010, 0x204007b651010, 0x13650100365007a3, 0x5000f83400010b54, 0x7fa02005675400, 0x9e3600027752010a, 0x305017e712016c72, 0xb334200393500, 0xfa365002774200f, 0x8365004170300110, 0x7e3610010000, 0xf1354016c10100, 0xef36500f83500027, 0x70200a032100e932, 0x6008210500271020, 0xe4365004f350007, 0xb105007fa0300de3, 0x5401333500011741], fw [0x3331000134300, 0xd530600003410072, 0x340005a260007c73, 0x2000432001b73600, 0x1433620027b10005, 0xd350012d360010bb, 0x15013474000c1330, 0x4350001b31300, 0x6e75200c1350001b, 0x361015d350006e74, 0x2007236001162400, 0x7c1020059000001, 0x3351012f365006e1, 0x6e705006e102, 0x7230300da36000, 0xd136100bc3610029, 0x360012b36501ab35, 0x430300597520, 0x4f3600125365005, 0x9742011ca0200033, 0x5100a3702007c752, 0xb3362012e33101, 0x21354016c103001d, 0x26000e1352007e26, 0x13935000c73500, 0xde34201ab340008, 0x2753005910200393, 0x6001253210041b50], fw [0x134750000b31001, 0x3c71201732610051, 0x35101ab36001a023, 0x7b10000271030, 0xa37420102352006, 0xe614001175400253, 0x50004130300a3732, 0xe626001ab30300, 0x7c1000025340001b, 0x353007fa01004e33, 0x1001b34300277320, 0x2b3500011701002, 0x8340016236500293, 0x500029330015e365, 0xa3102000330100, 0x7f000008b3600011, 0x1020094741007c00, 0x1010100133210, 0x27b400021305004, 0xa350007a36000117, 0x5300e136200de362, 0xf8360001172100, 0x597100076361002b, 0x303009c350000135, 0x3000035100107120, 0x28303005a204010, 0xc361007c742002c3, 0x61016c7300112312], fw [0x1010500d826001, 0xa13130011103006e, 0x103007c712003e33, 0x1a8351010e3500, 0x567530074361005, 0x91010041b20006e7, 0x3200967500010702, 0x59613001a36000, 0x9036100c1340000e, 0x361002710500a370, 0x5000020501303010, 0x633410134105007, 0xfa05008275000513, 0x31013e3610074321, 0x50360005132100, 0x27b5000043400041, 0x7200001361005675, 0x20049341019b1000, 0x111040058306001, 0x103004110100563, 0x4010e360010e330, 0x135341018932601, 0x293120000202007f, 0xa04004e361005c36, 0x1004171301803650, 0x1026510047305004, 0x1350009410001347, 0x54003932000f8303], fw [0x24365009c36000, 0xa31010046361000e, 0x301001e365008d36, 0x1001c365002e3310, 0x1a35400ab316001, 0x8365000530100163, 0x1601513610015361, 0x1435400a371200, 0x1301001a3610012, 0x3650010354000f35, 0x4002133100203320, 0x1e3410031350001, 0xc331000d354000c3, 0x65009e35001b9306, 0x7a304003636200, 0x736500063650011, 0x7510003354000236, 0x501a025000947310, 0x7f102007e351007, 0xc101019b750007e3, 0x41000c332007c750, 0x191340004110501, 0x1436000093320030, 0x305009e303000634, 0x10004313007f7530, 0x206007cb50013, 0x4651002d36000422, 0x6100023310000331], fw [0x68354016c75000, 0x663650023321004a, 0x3030041b03006236, 0x10010104005a2050, 0x613520071331006, 0xd331005f354002b3, 0x600004360006a331, 0x2835000f035201, 0x9236000453600057, 0x3540004362011d35, 0x11d33000a31040, 0x433010052362005, 0x1354006e10400ff3, 0x61004c3540013341, 0x4a365003e36000, 0x58331005732100f0, 0x321009f350007834, 0x1004035400033410, 0x1313003a361004, 0x933100f534000393, 0x26003836501b7304, 0x47331002771200, 0xa3b050033354005a, 0x362007c104004033, 0x1006333100233010, 0x1783500163301001, 0x1650006e105002a3, 0x5400293650028365], fw [0x49352006335100, 0xad331012936200a1, 0x365003930300ab33, 0x2009d354009c3650, 0x116520001303000, 0x321004a32000561, 0x4e3410051341, 0x25360010e34000, 0x983650050340016c, 0x740001b363012932, 0x4008e316008c3160, 0x39340006e712011, 0x2362002232100893, 0x5201783600087365, 0x85354011034200, 0x8436500133610028, 0x3600082343006c30, 0x1008036500293020, 0x7d365007b343007, 0xa365004175000276, 0x30056b04011d360, 0x11105007336501, 0x834100033610070, 0x3250001363000036, 0x1006d35400203610, 0xf53410112324008, 0x331017e10000693, 0x6500f53310026350], fw [0x91306008210300, 0x78361004174000d0, 0x36500cf365007b10, 0x300ae23000cd3360, 0x111010005321001, 0x102007536100983, 0x53003d36000c9336, 0x7235000ae26001, 0x2d321006e7020074, 0x3600051361006e10, 0x100a310000c03540, 0xbf36500be354008, 0x275400bd32600633, 0x6100bb365007b754, 0x56105003e35000, 0xb536500b4365011d, 0x340017f350001075, 0x2017f33000ee2600, 0x12e341015936200b, 0x3354018822100b23, 0x2500783510073353, 0x11f305002532001, 0x6c100004a3600056, 0x1040059100001b30, 0x301b7350004a3400, 0x69321003732100a, 0x9365006e70400101, 0x4d3520056750], fw [0xf632100f5321, 0xcc312001073200, 0x10754009c304004b, 0x361001173100f033, 0x100d736500566510, 0x6e60300c136000e, 0xb331017f36000413, 0x20005035000ea305]]
def PTl7 : List ℕ := [fw [0x293620018e4100, 0x1b41000c1010012, 0x7650010764001e60, 0x3002a1000005b650, 0xb3600027326001, 0x840400091010018e, 0x53001a250002f360, 0x5000000c75100, 0x18f410003b540012, 0x6620028330001660, 0x2001066200181050, 0x303500018401000, 0x571200057650002b, 0x650009751002d372, 0x3000000574200, 0x1840200027020001, 0xb540001b310012b5, 0x2ab3000020000, 0x23b600009764002, 0xf303000100000051, 0x20018100002a330, 0x3731000375400, 0x3721003e760004d, 0x2600012106001610, 0x5002070100101060, 0x27420002765000, 0xc662000173100027, 0x1200017540018501], fw [0x181010018f2100, 0x5100002a3500001, 0x3210010660002010, 0x6002a74000236020, 0x383620037326001, 0x8e4300017620018e, 0x20012741001b340, 0x16101001875000, 0x1073100107540018, 0xf540012731000561, 0x4000730300343620, 0x83700005705001, 0xb360002ab020023b, 0x50001c3400012101, 0x10101002e36000, 0x1a2600009b54000c, 0x18f02003236, 0x1001676100401000, 0x1351001e106001, 0x8f530009000000b3, 0x7000011000018e31, 0x18e32002e36200, 0xc7410008340002d, 0x3620005603000c73, 0x1002837000107510, 0x3720032614002, 0xc3170009754002b3, 0x2600186520009731], fw [0x1b61000310300, 0x1e1020001741000f, 0x3030020751000cb5, 0x3f713000cb210, 0x283400002100000, 0x21040001103001b3, 0x5000321010033760, 0x3fa610018f4200, 0x18f01002f350000e, 0x3720005706000571, 0x30012650002d3600, 0x184030033100001, 0xc360002a36000180, 0x37630016b65, 0x45260002066200, 0x37010009660002e, 0x3400018f31001600, 0x176300303300, 0x187410038360001, 0x8731003d31600483, 0x6000185020010b54, 0x32713003d27000, 0x33b05001e1000018, 0xf430002706001c30, 0x3001270100167410, 0x167650001b21000, 0x2103001200000013, 0x3100100000016731], fw [0x44100003aa0100, 0x2374100237650020, 0x1761002373, 0x1000260300003260, 0xc100002a702000, 0x31050020b500016b, 0x210003102002a762, 0x19340001850000, 0x1eb160023701000e, 0x370003aa05000037, 0x2074100021060, 0x3f1010023101000, 0x21010020660002f3, 0x4000011050020731, 0x3aa02000110200, 0x3f10000063020044, 0x7150005752001670, 0x5001850400073700, 0x483700019370003, 0x340003c30700201, 0x1002a730000f350, 0x51010018f5100, 0x1e75200143720002, 0x7050037370001e74, 0x2002376100037410, 0x452700036370000, 0x3600018f5200027, 0x5200446120010701], fw [0x3b06002a75000, 0x4833000093540001, 0xb51003f760003aa0, 0x4004835000017650, 0xc7610008365000, 0x1341004525000113, 0x7000337410007365, 0x9761003373100, 0x18e04000c105000f, 0x340000c103002ab6, 0x5003275200327610, 0x2f3700016100003, 0x2742001f36100091, 0x50009103000f220, 0x8360000631700, 0x3927000053650032, 0x102002ab40004520, 0x40007340000b3720, 0x2713001f202004, 0x7270002a742002a7, 0x65002e350002a732, 0x283500018e0100, 0x23b6500043210003, 0x354001f206003276, 0x2002a10200230000, 0x97410002365001, 0xf203000510600013, 0x5400051040003761], fw [0x1660002a34000, 0x3e10000163650000, 0x3100015371000970, 0x100132700040b540, 0x14321003eb54000, 0x5105001336500031, 0x600303600001361, 0x22340001136000, 0x10354002a302004d, 0x2700022330001936, 0x1e713003ab540, 0x2e330002a760000, 0x1106000f376001a2, 0x7000127610028360, 0x3104001076100, 0x1f205003f752003a, 0x2704003736, 0x3e731003e7540, 0x447600012660000, 0x21050023b3000011, 0x4000c750000e326, 0x10105001437000, 0x38370001f341003a, 0x754000d376000437, 0x3765002ab500, 0x1f3310020650000, 0xb362001c370000e3, 0x20014371000a376], fw [0x5762001210500, 0x101040002102001f, 0x2070005702002b27, 0x1101004b2700, 0xf370001b303001, 0x84050046370001c3, 0x5000037510002a41, 0x32100000c10600, 0x40760001e1010032, 0x6030008350001076, 0x5001c36200483400, 0x27620003764000, 0x1751000910600073, 0x50001b3260018f32, 0x1f2040033b2100, 0x3aa06003d260000c, 0x3500036321003037, 0x1e6150023b400, 0xf3600001764000, 0x91040018f040018e, 0x30018e510007360, 0x18f50002a10100, 0x8330000c765002c, 0x307000c760001b37, 0x18f03002ab600, 0x14301003aa03002, 0xe3700018e5000097, 0x65002a7120019350], fw [0x1e3160, 0x1a2400001721000, 0x3101003934100393, 0x3100193300009662]]
def PTl8 : List ℕ := [fw [0x754000072000, 0x50500005010000, 0xf3200001000000f1, 0xe420000e530, 0xe320000f63000, 0xf42000075000007, 0x640000f620000e20, 0xe210000e4000, 0xf400000e650000, 0xf5100006610000f4, 0x30000e300000f520, 0x4030000e62000, 0xf30000010600004, 0x4010000104, 0x500000076500, 0x4060000e410000, 0xe510000f210000e6, 0x35400004050, 0x7600000f64000, 0xf54000050200001, 0x500004040000102, 0xe610000f5000, 0xe6300007400000, 0xe430000506000010, 0x30000e100000e310, 0xf650000763000, 0xe54000010100007, 0x6200007100000e52], fw [0x5040000f530000, 0x5030000f600000f6, 0x10000e500000f410, 0xe640000f31000, 0xb54000040200000, 0xf200000730]]
def PT (s b : ℕ) : ℕ :=
  match s with
  | 4 => PTl4.getD b 0
  | 5 => PTl5.getD b 0
  | 6 => PTl6.getD b 0
  | 7 => PTl7.getD b 0
  | 8 => PTl8.getD b 0
  | _ => 0
def Z (s : ℕ) := bar 2727 (Sgen 2727 9 xsT PT) NN (idxGen NB HB HT) id poolT s
theorem z_0 : span (Z 0) 0 0 = true := rfl
theorem z_1 : span (Z 1) 0 0 = true := rfl
theorem z_2 : span (Z 2) 0 0 = true := rfl
theorem z_3 : span (Z 3) 0 0 = true := rfl
set_option maxRecDepth 1000000 in
theorem h_4_0_12 : span (Z 4) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_12_3 : span (Z 4) 3 12 = true := by decide +kernel
theorem j_4_0_15 : span (Z 4) 15 0 = true := @span_join (Z 4) 12 0 3 h_4_0_12 h_4_12_3
theorem z_4 : span (Z 4) 15 0 = true := j_4_0_15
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
theorem h_5_180_4 : span (Z 5) 4 180 = true := by decide +kernel
theorem j_5_0_24 : span (Z 5) 24 0 = true := @span_join (Z 5) 12 0 12 h_5_0_12 h_5_12_12
theorem j_5_24_24 : span (Z 5) 24 24 = true := @span_join (Z 5) 12 24 12 h_5_24_12 h_5_36_12
theorem j_5_48_24 : span (Z 5) 24 48 = true := @span_join (Z 5) 12 48 12 h_5_48_12 h_5_60_12
theorem j_5_72_24 : span (Z 5) 24 72 = true := @span_join (Z 5) 12 72 12 h_5_72_12 h_5_84_12
theorem j_5_96_24 : span (Z 5) 24 96 = true := @span_join (Z 5) 12 96 12 h_5_96_12 h_5_108_12
theorem j_5_120_24 : span (Z 5) 24 120 = true := @span_join (Z 5) 12 120 12 h_5_120_12 h_5_132_12
theorem j_5_144_24 : span (Z 5) 24 144 = true := @span_join (Z 5) 12 144 12 h_5_144_12 h_5_156_12
theorem j_5_168_16 : span (Z 5) 16 168 = true := @span_join (Z 5) 12 168 4 h_5_168_12 h_5_180_4
theorem j_5_0_48 : span (Z 5) 48 0 = true := @span_join (Z 5) 24 0 24 j_5_0_24 j_5_24_24
theorem j_5_48_48 : span (Z 5) 48 48 = true := @span_join (Z 5) 24 48 24 j_5_48_24 j_5_72_24
theorem j_5_96_48 : span (Z 5) 48 96 = true := @span_join (Z 5) 24 96 24 j_5_96_24 j_5_120_24
theorem j_5_144_40 : span (Z 5) 40 144 = true := @span_join (Z 5) 24 144 16 j_5_144_24 j_5_168_16
theorem j_5_0_96 : span (Z 5) 96 0 = true := @span_join (Z 5) 48 0 48 j_5_0_48 j_5_48_48
theorem j_5_96_88 : span (Z 5) 88 96 = true := @span_join (Z 5) 48 96 40 j_5_96_48 j_5_144_40
theorem j_5_0_184 : span (Z 5) 184 0 = true := @span_join (Z 5) 96 0 88 j_5_0_96 j_5_96_88
theorem z_5 : span (Z 5) 184 0 = true := j_5_0_184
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
theorem h_6_528_2 : span (Z 6) 2 528 = true := by decide +kernel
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
theorem j_6_0_96 : span (Z 6) 96 0 = true := @span_join (Z 6) 48 0 48 j_6_0_48 j_6_48_48
theorem j_6_96_96 : span (Z 6) 96 96 = true := @span_join (Z 6) 48 96 48 j_6_96_48 j_6_144_48
theorem j_6_192_96 : span (Z 6) 96 192 = true := @span_join (Z 6) 48 192 48 j_6_192_48 j_6_240_48
theorem j_6_288_96 : span (Z 6) 96 288 = true := @span_join (Z 6) 48 288 48 j_6_288_48 j_6_336_48
theorem j_6_384_96 : span (Z 6) 96 384 = true := @span_join (Z 6) 48 384 48 j_6_384_48 j_6_432_48
theorem j_6_480_50 : span (Z 6) 50 480 = true := @span_join (Z 6) 48 480 2 j_6_480_48 h_6_528_2
theorem j_6_0_192 : span (Z 6) 192 0 = true := @span_join (Z 6) 96 0 96 j_6_0_96 j_6_96_96
theorem j_6_192_192 : span (Z 6) 192 192 = true := @span_join (Z 6) 96 192 96 j_6_192_96 j_6_288_96
theorem j_6_384_146 : span (Z 6) 146 384 = true := @span_join (Z 6) 96 384 50 j_6_384_96 j_6_480_50
theorem j_6_0_384 : span (Z 6) 384 0 = true := @span_join (Z 6) 192 0 192 j_6_0_192 j_6_192_192
theorem j_6_0_530 : span (Z 6) 530 0 = true := @span_join (Z 6) 384 0 146 j_6_0_384 j_6_384_146
theorem z_6 : span (Z 6) 530 0 = true := j_6_0_530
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
theorem j_7_0_48 : span (Z 7) 48 0 = true := @span_join (Z 7) 24 0 24 j_7_0_24 j_7_24_24
theorem j_7_48_48 : span (Z 7) 48 48 = true := @span_join (Z 7) 24 48 24 j_7_48_24 j_7_72_24
theorem j_7_96_48 : span (Z 7) 48 96 = true := @span_join (Z 7) 24 96 24 j_7_96_24 j_7_120_24
theorem j_7_144_48 : span (Z 7) 48 144 = true := @span_join (Z 7) 24 144 24 j_7_144_24 j_7_168_24
theorem j_7_192_48 : span (Z 7) 48 192 = true := @span_join (Z 7) 24 192 24 j_7_192_24 j_7_216_24
theorem j_7_240_48 : span (Z 7) 48 240 = true := @span_join (Z 7) 24 240 24 j_7_240_24 j_7_264_24
theorem j_7_288_48 : span (Z 7) 48 288 = true := @span_join (Z 7) 24 288 24 j_7_288_24 j_7_312_24
theorem j_7_336_48 : span (Z 7) 48 336 = true := @span_join (Z 7) 24 336 24 j_7_336_24 j_7_360_24
theorem j_7_384_48 : span (Z 7) 48 384 = true := @span_join (Z 7) 24 384 24 j_7_384_24 j_7_408_24
theorem j_7_0_96 : span (Z 7) 96 0 = true := @span_join (Z 7) 48 0 48 j_7_0_48 j_7_48_48
theorem j_7_96_96 : span (Z 7) 96 96 = true := @span_join (Z 7) 48 96 48 j_7_96_48 j_7_144_48
theorem j_7_192_96 : span (Z 7) 96 192 = true := @span_join (Z 7) 48 192 48 j_7_192_48 j_7_240_48
theorem j_7_288_96 : span (Z 7) 96 288 = true := @span_join (Z 7) 48 288 48 j_7_288_48 j_7_336_48
theorem j_7_384_72 : span (Z 7) 72 384 = true := @span_join (Z 7) 48 384 24 j_7_384_48 j_7_432_24
theorem j_7_0_192 : span (Z 7) 192 0 = true := @span_join (Z 7) 96 0 96 j_7_0_96 j_7_96_96
theorem j_7_192_192 : span (Z 7) 192 192 = true := @span_join (Z 7) 96 192 96 j_7_192_96 j_7_288_96
theorem j_7_0_384 : span (Z 7) 384 0 = true := @span_join (Z 7) 192 0 192 j_7_0_192 j_7_192_192
theorem j_7_0_456 : span (Z 7) 456 0 = true := @span_join (Z 7) 384 0 72 j_7_0_384 j_7_384_72
theorem z_7 : span (Z 7) 456 0 = true := j_7_0_456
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
theorem h_8_72_6 : span (Z 8) 6 72 = true := by decide +kernel
theorem j_8_0_24 : span (Z 8) 24 0 = true := @span_join (Z 8) 12 0 12 h_8_0_12 h_8_12_12
theorem j_8_24_24 : span (Z 8) 24 24 = true := @span_join (Z 8) 12 24 12 h_8_24_12 h_8_36_12
theorem j_8_48_24 : span (Z 8) 24 48 = true := @span_join (Z 8) 12 48 12 h_8_48_12 h_8_60_12
theorem j_8_0_48 : span (Z 8) 48 0 = true := @span_join (Z 8) 24 0 24 j_8_0_24 j_8_24_24
theorem j_8_48_30 : span (Z 8) 30 48 = true := @span_join (Z 8) 24 48 6 j_8_48_24 h_8_72_6
theorem j_8_0_78 : span (Z 8) 78 0 = true := @span_join (Z 8) 48 0 30 j_8_0_48 j_8_48_30
theorem z_8 : span (Z 8) 78 0 = true := j_8_0_78
set_option maxRecDepth 1000000 in
theorem h_9_0_1 : span (Z 9) 1 0 = true := by decide +kernel
theorem z_9 : span (Z 9) 1 0 = true := h_9_0_1

set_option maxRecDepth 1000000 in
theorem lower : ∀ t : ℕ, HasCircuitSize 7 fT t → 10 ≤ t := by
  refine prove_base 7 2727 9 fT rowsT xsT poolT NN NB HB HT PT
    ⟨fun i => (1 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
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

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [15]⟩], 16⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (bigNat_0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_94965__k10

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_94965__k10 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (1417518671998491679409484178287300885 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (1417518671998491679409484178287300885 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_94965__k10.upper, PEqualNP.Outside.V_meta_94965__k10.lower⟩
