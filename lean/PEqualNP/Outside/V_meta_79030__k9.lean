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
namespace PEqualNP.Outside.V_meta_79030__k9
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
def fT : BFn 6 := fun x => (18368774315436591240 : ℕ).testBit (tableIndex x)
def rowsT : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 3, 7, 11, 14, 15, 17, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 33, 35, 37, 38, 39, 41, 42, 43, 44, 45, 46, 47, 49, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 3, 7, 11, 14, 15, 17, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 33, 35, 37, 38, 39, 41, 42, 43, 44, 45, 46, 47, 49, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 3, 7, 11, 14, 15, 17, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 33, 35, 37, 38, 39, 41, 42, 43, 44, 45, 46, 47, 49, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 3, 7, 11, 14, 15, 17, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 33, 35, 37, 38, 39, 41, 42, 43, 44, 45, 46, 47, 49, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 3, 7, 11, 14, 15, 17, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 33, 35, 37, 38, 39, 41, 42, 43, 44, 45, 46, 47, 49, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 3, 7, 11, 14, 15, 17, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 33, 35, 37, 38, 39, 41, 42, 43, 44, 45, 46, 47, 49, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 3, 7, 11, 14, 15, 17, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 33, 35, 37, 38, 39, 41, 42, 43, 44, 45, 46, 47, 49, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 3, 7, 11, 14, 15, 17, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 33, 35, 37, 38, 39, 41, 42, 43, 44, 45, 46, 47, 49, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 3, 7, 11, 14, 15, 17, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 33, 35, 37, 38, 39, 41, 42, 43, 44, 45, 46, 47, 49, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 3, 7, 11, 14, 15, 17, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 33, 35, 37, 38, 39, 41, 42, 43, 44, 45, 46, 47, 49, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 3, 7, 11, 14, 15, 17, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 33, 35, 37, 38, 39, 41, 42, 43, 44, 45, 46, 47, 49, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 3, 7, 11, 14, 15, 17, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 33, 35, 37, 38, 39, 41, 42, 43, 44, 45, 46, 47, 49, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 3, 7, 11, 14, 15, 17, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 33, 35, 37, 38, 39, 41, 42, 43, 44, 45, 46, 47, 49, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 3, 7, 11, 14, 15, 17, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 33, 35, 37, 38, 39, 41, 42, 43, 44, 45, 46, 47, 49, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 3, 7, 11, 14, 15, 17, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 33, 35, 37, 38, 39, 41, 42, 43, 44, 45, 46, 47, 49, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 3, 7, 11, 14, 15, 17, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 33, 35, 37, 38, 39, 41, 42, 43, 44, 45, 46, 47, 49, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 3, 7, 11, 14, 15, 17, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 33, 35, 37, 38, 39, 41, 42, 43, 44, 45, 46, 47, 49, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 3, 7, 11, 14, 15, 17, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 33, 35, 37, 38, 39, 41, 42, 43, 44, 45, 46, 47, 49, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 3, 7, 11, 14, 15, 17, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 33, 35, 37, 38, 39, 41, 42, 43, 44, 45, 46, 47, 49, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 3, 7, 11, 14, 15, 17, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 33, 35, 37, 38, 39, 41, 42, 43, 44, 45, 46, 47, 49, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 3, 7, 11, 14, 15, 17, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 33, 35, 37, 38, 39, 41, 42, 43, 44, 45, 46, 47, 49, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 3, 7, 11, 14, 15, 17, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 33, 35, 37, 38, 39, 41, 42, 43, 44, 45, 46, 47, 49, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 3, 7, 11, 14, 15, 17, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 33, 35, 37, 38, 39, 41, 42, 43, 44, 45, 46, 47, 49, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0x2adeadea, 0xdef56f56f56f7ab7, 0xab7ab7bd5bd5bd5b, 0xdeadeadeadef56f5, 0x6f56f7ab7ab7ab7b, 0xd5bd5bd5bdeadead, 0xeadef56f56f56f7a, 0xb7ab7ab7bd5bd5bd, 0x5bdeadeadeadef56, 0xf56f56f7ab7ab7ab, 0x7bd5bd5bd5bdeade, 0xadeadef56f56f56f, 0x7ab7ab7ab7bd5bd5, 0xbd5bdeadeadeadef, 0x56f56f56f7ab7ab7, 0xab7b800000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x7, 0xfffffffffc000000, 0xff, 0xffffffff80000000, 0x1fff, 0xfffffff000000000, 0x3ffff, 0xfffffe0000000000], fw [0x336b36b3, 0x6bf9b59b59b5fcda, 0xcdacdafe6d66d66d, 0x7f36b36b36bf9b59, 0xb59b5fcdacdacdaf, 0xe6d66d66d7f36b36, 0xb36bf9b59b59b5fc, 0xdacdacdafe6d66d6, 0x6d7f36b36b36bf9b, 0x59b59b5fcdacdacd, 0xafe6d66d66d7f36b, 0x36b36bf9b59b59b5, 0xfcdacdacdafe6d66, 0xd66d7f36b36b36bf, 0x9b59b59b5fcdacda, 0xcdaf800000000000, 0x1fffffff, 0xfff0000000000000, 0x0, 0x1ffffffffff0000, 0x0, 0x1fffff, 0xfffff00000000000, 0x0, 0x1ffffffffff00, 0x0, 0x3fffffffffe000, 0x0, 0x7fffffffffc0000, 0x0], fw [0x3c73c73c, 0x735e39e39e39af1c, 0xf1cf1cd78e78e78e, 0x6bc73c73c735e39e, 0x39e39af1cf1cf1cd, 0x78e78e78e6bc73c7, 0x3c735e39e39e39af, 0x1cf1cf1cd78e78e7, 0x8e6bc73c73c735e3, 0x9e39e39af1cf1cf1, 0xcd78e78e78e6bc73, 0xc73c735e39e39e39, 0xaf1cf1cf1cd78e78, 0xe78e6bc73c73c735, 0xe39e39e39af1cf1c, 0xf1cd00000000003f, 0xffffffffe0000000, 0x0, 0x3ffffffff, 0xfe00000000000000, 0x0, 0x3fffffffffe00000, 0x7, 0xffffffffffffffff, 0xfffe000000000000, 0x0, 0x3fffffffffffff, 0xffffffffffffffff, 0xf800000000000000, 0x0], fw [0x3f83f83f, 0x839fc1fc1fc1cfe0, 0xfe0fe0e7f07f07f0, 0x73f83f83f839fc1f, 0xc1fc1cfe0fe0fe0e, 0x7f07f07f073f83f8, 0x3f839fc1fc1fc1cf, 0xe0fe0fe0e7f07f07, 0xf073f83f83f839fc, 0x1fc1fc1cfe0fe0fe, 0xe7f07f07f073f83, 0xf83f839fc1fc1fc1, 0xcfe0fe0fe0e7f07f, 0x7f073f83f83f839, 0xfc1fc1fc1cfe0fe0, 0xfe0e7fffffffffc0, 0x0, 0x7ff, 0xfffffffc00000000, 0x0, 0x7fffffffff, 0xc000000000000000, 0x7, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffc0000000000000, 0x0, 0x0, 0x0], fw [0x3ffc003f, 0xfc1ffe001ffe0fff, 0xfff07ff8007ff, 0x83ffc003ffc1ffe0, 0x1ffe0fff000fff0, 0x7ff8007ff83ffc00, 0x3ffc1ffe001ffe0f, 0xff000fff07ff8007, 0xff83ffc003ffc1ff, 0xe001ffe0fff000ff, 0xf07ff8007ff83ffc, 0x3ffc1ffe001ffe, 0xfff000fff07ff80, 0x7ff83ffc003ffc1, 0xffe001ffe0fff000, 0xfff07fffffffffff, 0xffffffffffffffff, 0xfffffffffffff800, 0x0, 0x0, 0x7fffffffff, 0xffffffffffffffff, 0xfffffffffffffff8, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0], fw [0x3fffffc0, 0x1fffffe0000fff, 0xfff00007fffff800, 0x3fffffc0001ffff, 0xfe0000ffffff0000, 0x7fffff80003fffff, 0xc0001fffffe0000f, 0xfffff00007fffff8, 0x3fffffc0001ff, 0xfffe0000ffffff00, 0x7fffff80003fff, 0xffc0001fffffe000, 0xffffff00007ffff, 0xf80003fffffc0001, 0xfffffe0000ffffff, 0x7fffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffff8000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]]
def NN : ℕ → ℕ
  | 2 => 12
  | 3 => 70
  | 4 => 430
  | 5 => 1029
  | 6 => 683
  | 7 => 54
  | 8 => 1
  | _ => 0
def HTl2 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xed06f64beb74c1b0, 0xde0e9344dc325a58, 0xb788ca71a72b446c, 0xa100205a7538d225, 0x67ba22c93466795e, 0x1ae5fdbe07bba7a5]]
def HTl3 : List ℕ := [fw [0xf242e0e7f0b0ac4c, 0xec4cd194e8b49bc9, 0xe77be206e40c25d1, 0xdfac9b91db11270e, 0xd8efb98dcf149c5a, 0xcecaaff0c855a0c5, 0xc749caf0bc63cdec, 0xbb7a37d6bb03b4a3, 0xba7a8b53b7a1e698, 0xb6f246cdb5601232, 0xb54b9618b3aa47c0, 0xaecdbc37a855cee7, 0xa6c39a4ca48d5915, 0xa3fe519e9ceff6db, 0x9cc516af9b7ed6a7, 0x9b528b6d976490af, 0x9509d10291c477c9, 0x9140058188e8c70f, 0x80b8070b8016ac98, 0x7fbe50817f2673c6, 0x7d943f2b7645129d, 0x71c0a21765f4f1c9, 0x5ea76c32513efb2c, 0x4a0bf573467607c1, 0x420aaf463ed39fdf, 0x3d6e58353c24118c, 0x38393df9329848e3, 0x2f861a0f2198f948, 0x210efb4f1d76e2c6, 0x1917cd43114a1913, 0xb051ad108bf36a3, 0x7c6c26d07403ba8], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfeed4f14fc32709f, 0xfbd54852f8adf0c7, 0xf8abb324f55078c3]]
def HTl4 : List ℕ := [fw [0x235f82fc22b2cd62, 0x22293aee2220af78, 0x22108caf220a01b3, 0x1fac63bb1f1ba5ac, 0x1e0a8d6b1dd0df18, 0x1d88cfc91d5def9d, 0x1c15b5d71beb645b, 0x1b37cc641a187326, 0x19fc0ed21898b5fd, 0x1876a98d165d414e, 0x15deb4ad15a2a9f0, 0x149a0fb21465b62f, 0x11c7685a11693a11, 0x10d98a5510bba233, 0xfb90b6f0e41ff07, 0xdfb213f0d469f2f, 0xc1af1310bac775f, 0xb1254020a6367ec, 0xa18fbc309d6a68c, 0x9819ffd09756901, 0x8f975f008f58153, 0x8d441d208c0766d, 0x8bf36a307b23f42, 0x6f4f152069f9725, 0x6035bfc0528d716, 0x491208e04757c38, 0x459979c0427830c, 0x3aef682033cbc86, 0x31b8f9d0215a39e, 0x113ae2d011185b9, 0x1076e8d007d5894, 0x640e620005353f], fw [0x4883fe514881a7fe, 0x485f16a947e2a3de, 0x469183d2463f846c, 0x4611929445c9c53b, 0x4535ab3444ae8a7a, 0x4481d6c7440f0be6, 0x4365205e432a527b, 0x42bdc76d4239655b, 0x420be359405f7a70, 0x3f05014c3ec24058, 0x3e7a98ad3dd9cf19, 0x3da3c94e3d6aa413, 0x3d1b2e423b8b09cb, 0x3b0b8b3f398c995d, 0x39619ca13884878a, 0x383abf8637f3a14d, 0x37b2525c37ac59b3, 0x378b1fbb366c5097, 0x35f8eb2035e46f06, 0x35820275347a79d4, 0x3416b06333feddb2, 0x32e625ba3226635e, 0x3121388a31211339, 0x30d044fb307a2cca, 0x2fa013682f8f74ee, 0x2f3f98872efb660d, 0x2d7658282d29d494, 0x2b3a2c552b1ceed7, 0x29ccd98529c9c65d, 0x2902c7182781bf08, 0x26934d44260df6d1, 0x24efde412408b71a], fw [0x6fab9cfd6f4d01ad, 0x6f3225ff6ef9205c, 0x6e3986176cbd9dec, 0x6ba18b2d6b6294bf, 0x6b25ef0b6ac4123e, 0x696a3667696878e5, 0x694d74b765aba614, 0x634bafec62e28ac2, 0x62dec3816256c40b, 0x62124469615acebf, 0x60b2c8995fd1c4a5, 0x5e8408125d3f5712, 0x5d32464a5cdf09d1, 0x5cd5c8485be62aeb, 0x5bbeb3fc5ba9fffc, 0x5b2b56035afde680, 0x5af683055ae4daf2, 0x5a76121c5a3c531f, 0x5988927b59758b91, 0x56e7874d567ae5c8, 0x565fe6c3561f5ca7, 0x55cf97785529e174, 0x5476e2615365f70b, 0x531cb6e45319d161, 0x5254c77b52252682, 0x512bae0e50b4be55, 0x50b203384fbc1b13, 0x4f4f8a534f47e00f, 0x4e9c7bde4c8ede1d, 0x4c43060e4c2d271a, 0x4aaaebc549e47abf, 0x49c5cc2f4895d5c7], fw [0x9021980b8fe7cf51, 0x8df218548d86f81c, 0x8cc45ed58c6aef47, 0x8c50f2cd8c093836, 0x8b9df3ba8b7c76d6, 0x8a43c83d89de1fc6, 0x895b5b2d887aea6d, 0x885f9b56884d592a, 0x8845676f8815564a, 0x87d9149186dac453, 0x86cea76086798a45, 0x863a4d5785d68483, 0x8554c6cc8531df7f, 0x84ae941c848e45c2, 0x83d3b74f83462f1c, 0x833250a682d3ef82, 0x82cfabe982b01163, 0x81c9380481ab0589, 0x81a91c1f80be3ed0, 0x7f8628027f6dddde, 0x7f2222b27f06ab74, 0x7ebe3e137e772d2f, 0x7d9598427d3ce11f, 0x7d2c09787c11c090, 0x79a5defa79905337, 0x788be96677b381e1, 0x770edcac75ee1af2, 0x75e951b175ba1c72, 0x75a4143774bc2258, 0x74866793737a0da3, 0x7373eaad71de1e9b, 0x716ed10870a57265], fw [0xb5d3b61db5a4adfc, 0xb562c653b48257a4, 0xb3e432adb36b6753, 0xb0ea21d9b0a1bd50, 0xb09b973db080930f, 0xafb16816aeda933a, 0xacff8bbcac4be974, 0xac41abe1aad18adc, 0xaacb73deaa9afc06, 0xaa94d810aa11e1d9, 0xa9945c06a9578328, 0xa6ee4920a5b8bcc4, 0xa4a6505aa3db03d0, 0xa3b65cf9a346ad1e, 0xa245d2e9a201b702, 0xa133517ba068a730, 0x9e3f9c9f9d6efdd9, 0x9d6571789d2efd19, 0x9cebcc029c934dde, 0x9c74a5d09b347c7f, 0x9adeb4199adb5e8d, 0x9a87ca0f99b0a62c, 0x9921bb3698d2dae2, 0x98d2c65f986ae90a, 0x97765cc497068d3b, 0x970036009696a736, 0x968d742c9682a8ab, 0x967bf01d965a7f50, 0x960a3aa79552a9ff, 0x9482662094186e83, 0x930f0a5b92aa5c5f, 0x926f59c091796bdd], fw [0xe1cb52a4e0d692f5, 0xdf0cf84ade7b9892, 0xde42eaf1de2c05ae, 0xdd6f33efdd20fbce, 0xdce1675fdc3858a4, 0xdb8dda61db8c75fb, 0xd995af95d87fceb2, 0xd6c56b55d6bfde52, 0xd60875a2d5aa3575, 0xd541b6fed45086f6, 0xd3caf6ccd3561666, 0xd2aa8720d25a8e9f, 0xd1f48b83d0f4bcae, 0xd08aaa36cff9ec3b, 0xcf0c32e9ce8fb787, 0xcd0751a7cb8a4b09, 0xc8108b91c796b62c, 0xc722d524c70ee0aa, 0xc6b9db0fc6b9465a, 0xc6a24e1bc6708e30, 0xc6364cc6c6180d1a, 0xc555ab78c4a260e2, 0xc40e0f3ac3911921, 0xc330498fc0e376d7, 0xc0e13934c0a2c590, 0xc077aa6abfb675ef, 0xbdca4039bdc1fcff, 0xbcbcea75bc877d5e, 0xbb3ab13aba959d71, 0xb9ef1044b8e6325c, 0xb8d216e2b7f8d4a9, 0xb702799bb6c6c9d7], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xff60b0d2ff453f39, 0xfeeaffeffed1d9c2, 0xfebdc785febd5da8, 0xfe7888cefe5263e2, 0xfe506eeffde9db63, 0xfd744742fbc9723b, 0xfb47449efa644024, 0xf9fb185df8590830, 0xf8000eabf7d1ebb8, 0xf72620e6f6e61917, 0xf6d1ebdbf6760878, 0xf4e90e58f22c97f1, 0xf209bfbaf1b34482, 0xef21b643ee773e18, 0xee117bb0eccbbf55, 0xec40d67fea973c0e, 0xe9818a44e9023279, 0xe8fdd40ce8ed67dd, 0xe8daf290e8b49bc9, 0xe7a7a468e786e24a, 0xe6ac6915e5ac68d1, 0xe4c452fde35ae7b2, 0xe3388d42e257d59d]]
def HTl5 : List ℕ := [fw [0xd5085630d13213e, 0xd03c8350ce2b2a0, 0xcdca7090c7f31c4, 0xc4313d60c0da3a3, 0xc0b08de0b923070, 0xb5fd88b0b125402, 0xafa93ce0af649c1, 0xa6eeb6b0a416969, 0xa055ca109d7da9f, 0x913c35b08e63218, 0x8de1dd508ae2f38, 0x8712c8e082b71b6, 0x7e5443907739d41, 0x7706b0c07584f48, 0x73c07ce073a875c, 0x725bb7e07126333, 0x6d3264506d0f892, 0x62ee07c062e746f, 0x60f552906035bfc, 0x5f944f305cab86d, 0x5a02a2305707b87, 0x54c5e9f05476d0a, 0x5369b59052bd5cb, 0x4f6649b04b4442f, 0x49c9b73043e53b3, 0x4240a3403c08fdb, 0x36cc87002d78285, 0x2c6b1c202775095, 0x26210f2015717be, 0x124ceb70113ae2d, 0xf74a1300ba0d9a, 0x7441300029275d], fw [0x1b523cf41b4f5771, 0x1b4498cf1b125349, 0x1a98e9131a8a4d8b, 0x1a7ce2821a5aac92, 0x19ba9424196b9f4d, 0x18e7894818a6470e, 0x188bb8981861f746, 0x17f1a12317e903be, 0x17dc5e8717c5b413, 0x179f662917881259, 0x1781bb7817239229, 0x171e7a1a171b8199, 0x1692872c1650d7e2, 0x151b3f0e14c4642d, 0x14b1477114a6d955, 0x1462ad2a1426e80d, 0x13f91e6013e3c664, 0x13c68d3e12e071d5, 0x1276e30b125ec127, 0x121a00cf11d2d59a, 0x11cde21a116545eb, 0x10cb5bd710949cb9, 0x1061cd0d104d9f44, 0x10032d9c0fe255c5, 0xfd4532b0fa8145b, 0xf4f00110ef4d3af, 0xede93a50ec7730d, 0xec709e20e985b7b, 0xe8af1420e750a7c, 0xe5d7b180e5d6f40, 0xdfb213f0d9f03e3, 0xd6b31440d5d37c3], fw [0x2a33bd662a1b634b, 0x29f05c16299054cf, 0x2926c60528e84ea9, 0x28611430282fc2a9, 0x28074ab52787220e, 0x26e8100226d85add, 0x26b98e22264fff58, 0x25c5268625aa2039, 0x2567cc5a25676cec, 0x250b4e5824fe3d90, 0x24acd41d2473dcbe, 0x241bb0fb23df860c, 0x23cdfeb723aa3b84, 0x238aab422360dc13, 0x23336c90231a6102, 0x22f74d4922ab982c, 0x22a136c72271d92f, 0x22420962220789a9, 0x21f196472073b700, 0x203bd1382031a5e7, 0x1f8489861f6ff405, 0x1f427c9c1f30b717, 0x1f1d0d5d1ed8758d, 0x1e956cd31e626e5b, 0x1e54e2b71e051d88, 0x1dfe4a661deb53ed, 0x1dc7d6071d91ad27, 0x1d5f67841d055e71, 0x1cd056191ca2c8ef, 0x1c93ff6c1c7e5591, 0x1c40ac0d1c376e3c, 0x1c1c4eb51b9b7d1b], fw [0x393ac84e38daf875, 0x387169ab38334dc9, 0x37e905ad37e1230d, 0x379b528937834345, 0x3767ac0f36d6b9ed, 0x36bedc0c36af5752, 0x366f0c27366c8f0b, 0x34f323fc347a79d4, 0x340c7504340903a3, 0x33d7113d33ad805a, 0x33981acf335b751b, 0x32bdf71a32900984, 0x32834512326f9ba1, 0x324a325d323fa780, 0x3226635e31ec0c1a, 0x31b32bcb319fbc77, 0x319dfef53182fac7, 0x315b7f60313a963e, 0x3134702b3133c457, 0x312d6c8331211339, 0x31196bfd30f8a9df, 0x30d3fad830c06845, 0x3058d97330141bd8, 0x2f0c0fc82de12c24, 0x2dd1e2ed2ccebf04, 0x2cccaf472caa54d7, 0x2c88e58e2b8135fc, 0x2b49e16d2b3a2c55, 0x2b1810d22b17a732, 0x2b1449912aba68e2, 0x2aaabac72a8c4a1b, 0x2a69ee9a2a47ca79], fw [0x4cfdd6c54ce41a2c, 0x4c8d572d4c7a8b62, 0x4b876b2e4b866376, 0x4b67d6b64b097592, 0x4a9fe6c84a2a3031, 0x4985d28049802598, 0x4958507e48a94517, 0x48a10afa489bbcce, 0x488a36164888ec83, 0x485f16a947d7ac57, 0x47c42b7747bbae12, 0x47b1b6a947815488, 0x476ce5ef4757a8c2, 0x47315d2a46e60ed7, 0x46d2a2ba46cf25b4, 0x46acb33f45ee8466, 0x4572672f45618f88, 0x45532fc7449b3425, 0x440a306843449912, 0x42799035421d8eee, 0x41ed531d4143b34d, 0x40c16f76407ac2e4, 0x3fe907f13e631927, 0x3e5ee33b3e33186d, 0x3dd99a473d700b7d, 0x3d393a543d20564c, 0x3cbbeda33ca4b303, 0x3c525ed93c1460ad, 0x3baf93b33ba970bd, 0x3b9e5f863a7de5aa, 0x3a4937643a13a4ab, 0x39ac90b639a45718], fw [0x5bcfe5bd5b86eb7b, 0x5b44906b5b127f11, 0x5afc2be25adfe26f, 0x5abe937e5a342771, 0x59aef1ed5928528a, 0x5918a7a0581cb0b5, 0x57cdd51a578db144, 0x5758b740574c04c3, 0x57074f8356f215f3, 0x56e7874d566798aa, 0x56279e6455be0f9a, 0x55bc7e2c558d7b4e, 0x558cb8c1554ca1a4, 0x5529e17454f9e4e5, 0x54a075575490561b, 0x548678dd54841b92, 0x543ebe4653d44b12, 0x537ecb6d5367b93f, 0x53529d5c5343600e, 0x531cb6e45213a5d6, 0x51c93a0251a69a8d, 0x5190d13c51455627, 0x5127527351170a3b, 0x50b203385066b8e2, 0x504d3737504adc5a, 0x501950704f8449b9, 0x4f75238c4f6a0462, 0x4f042d704eaf1055, 0x4ea6bb994e85f781, 0x4e6fd3674e45818b, 0x4e408aa24e06449d, 0x4d97e4894d8a4cdc], fw [0x6968d78b696244e7, 0x694d74b7691ff2b5, 0x68ad34e0689e2d40, 0x68407d56681fbb38, 0x672ecc07671cac0b, 0x66d7b609667522af, 0x660b93e565add6d7, 0x65a483e9659af788, 0x658f2e3165877d67, 0x64faf45f64aa2be0, 0x649c133e645f4524, 0x643769b2642cfe73, 0x63f3c0a063d16630, 0x63a3e42e6384d7a2, 0x63143a296310e49d, 0x62bd501f62b26993, 0x62817a0161e8711d, 0x61a6da5a616e07c7, 0x61574146610860f2, 0x60edb27c60b2c899, 0x609ebda55fbc2dfe, 0x5f8b2f1d5f54fbc9, 0x5f507c3d5f3c134b, 0x5ed284815ecc2d46, 0x5eb1762d5de2aa76, 0x5dd631ed5d88300f, 0x5d690d855d32464a, 0x5d26a6a95cd13192, 0x5cb7ec305c990477, 0x5c88972a5c5f6c12, 0x5c4e5d665c4df493, 0x5c254ee95c0b6313], fw [0x7d9ce0047d984c63, 0x7d2ebd997ce6f13f, 0x7c8acbe57c19b8bd, 0x7bb029f37b51ba31, 0x7ac35a577a93001a, 0x7a92dac97a810678, 0x7a71595b7a420c8b, 0x79453f8178fb2508, 0x78f1bc5378d74360, 0x78d11d4d78b6191f, 0x789aec4b788be966, 0x786db496786ac4a6, 0x780cfd4677f6a985, 0x77b381e17710194a, 0x751b26f37436477b, 0x7417e0ba73c2e9ba, 0x73a6a3c07373eaad, 0x733e203f733b8ded, 0x7300f9ee72d08216, 0x72c570df72976b24, 0x7278a1a2724767e9, 0x71c6d481718d0938, 0x7188524470f38698, 0x70b5bc47706b7712, 0x70644b5d6f165791, 0x6f1017066eba4066, 0x6eaa549e6e61a5d1, 0x6e00c3666cdbd66a, 0x6c1089e06c0fa641, 0x6bebe3096b3014fc, 0x6a7b58f96a373d12, 0x6a130b086996acfa], fw [0x8d923a148d8b3188, 0x8d21a2be8cb3ca1a, 0x8c9c1a0b8c43954a, 0x8c3331e98c11eb79, 0x8c0938368bc69f31, 0x8bbf67988bab2ceb, 0x8b7daae98afc40d5, 0x8a9eb30889a14ce7, 0x8921731288ad307a, 0x8876c8dc88042160, 0x87ebfbff87b37187, 0x878dca3b8772f929, 0x87113a6887054638, 0x86dc6ba386cea760, 0x869c34e585f7830f, 0x85ca0f1c8596377f, 0x8574f23a85551008, 0x8554c6cc84f27085, 0x84a9e824847d52cf, 0x845374a483f79934, 0x83b468868370374a, 0x831080cd8309f8e1, 0x82ae7c878278cbbb, 0x8224965481b3b428, 0x81ab0589819419d8, 0x816568dd811e2143, 0x8090ee99802e5ab9, 0x7fb0256d7f98c123, 0x7f8ffe7e7f5ea6d9, 0x7efc4fe77ece70e1, 0x7e140faa7e0188c7, 0x7dda340c7d9fad63], fw [0x9f9124379f784871, 0x9f77d2049f53feb8, 0x9f48bb979f428afc, 0x9ef9c5b79e995fb6, 0x9e8bd5989ddfbb85, 0x9d9658df9d773d0e, 0x9d6886b89cd7be9b, 0x9c93115f9c2c228a, 0x9c007cdc9b892e4f, 0x9ae9a19a9ae00d30, 0x9ab6061a9a767e66, 0x992de2a3991e7aa3, 0x98d2dae298c20e93, 0x989ff9ca9802ba04, 0x979e1c2896c53d97, 0x96778d9695daa994, 0x953cd7b79502420f, 0x9481785694788fca, 0x941cb35593eb9958, 0x93cb052893bfd119, 0x937f5dbb933a407b, 0x930f0a5b9262bcce, 0x92079d5791f36f8e, 0x90d48c6490cb8e14, 0x90c2aadb901701d0, 0x90034b628fcc3c3c, 0x8f8dd5298f6206e1, 0x8eef611f8eeecc6a, 0x8ed7d42b8ea61440, 0x8e6bd2d68e4d932a, 0x8e3c85768e02440c, 0x8df39e578ddba2bf], fw [0xb05af29dafdd2a78, 0xafbc685aaf739bae, 0xaf52d990af00617e, 0xaee1ef25ae74e4fa, 0xad09bd61acc588bc, 0xacbd777cac4ae484, 0xabd98db0ab906dc2, 0xab840bf9ab26def8, 0xab0db48cab048488, 0xaacc964faa8d5bad, 0xaa876f3caa629f46, 0xaa2fa587a957f864, 0xa92c5f94a91f4004, 0xa90c1905a8f82450, 0xa8b459aca81a97f1, 0xa7f5cfa2a7b27f00, 0xa780d0e5a6b11ea2, 0xa6a40ddaa6787101, 0xa65d7f29a5b60245, 0xa5a90122a5a4b9ff, 0xa59ebdb5a588b72a, 0xa55681dea541ff3e, 0xa53b2b35a5307b8c, 0xa504c961a49d1d93, 0xa468e6f3a41d678e, 0xa4044feaa3c1fc0b, 0xa3b65cf9a3586d41, 0xa350ddb5a2e2e84e, 0xa2bd87e0a2b8fe21, 0xa2a386faa24ad70a, 0xa0b554c2a04bc5f8, 0x9fc99ee99fb38ae1], fw [0xbf9de2febf7292c9, 0xbf350c29bf2be402, 0xbf1c1503bf1b9f27, 0xbf0771ebbeab8e88, 0xbe9ee4b5be037cfc, 0xbdf82f23bde74dcb, 0xbdc1fcffbd31eebb, 0xbd246b81bd1e9468, 0xbbe06218bba46428, 0xbafe5e22baf7ecd5, 0xbae09898ba3f45ca, 0xba1739f5b9f88f37, 0xb9e8ca92b91d648d, 0xb88c7a36b84b2b45, 0xb845329cb7ef5cee, 0xb7bda1a8b79c3dad, 0xb77f2a96b6debcc8, 0xb6acc428b643355e, 0xb6219b10b5dd72f6, 0xb5c8a43bb5a4adfc, 0xb56cc28fb5014565, 0xb4c3abd7b497b69b, 0xb435d9ceb411edff, 0xb37efea3b363520f, 0xb335f6ceb29f02e9, 0xb24e7a27b24206a8, 0xb1ba1173b1b9ec22, 0xb1691de4b145b9da, 0xb137b889b1335a1c, 0xb1248e00b122eded, 0xb0ea21d9b0c9cb52, 0xb080930fb05dca89], fw [0xcf3b1ecbcf2b8bd2, 0xcf17ab7ecf08b913, 0xcea3a70fce38e207, 0xce244f60ce205bac, 0xcdd7a365cdcf533d, 0xcdc13e37cd897699, 0xccc6a699cc698786, 0xcc5d0917cc45b712, 0xcbe47c8dcbb8932a, 0xcb724291cb16062a, 0xca47fc82ca300660, 0xca177cf4c9e289e3, 0xc9e19adfc9b62912, 0xc9a78bf0c95ed1e3, 0xc9470bc4c93cf498, 0xc92eaeb0c91a80e7, 0xc8787304c805b7b1, 0xc7dfee6fc79d7eec, 0xc79a6160c796b62c, 0xc77ac549c7780dd4, 0xc72a5cbbc72085ff, 0xc7075fd2c6f34d95, 0xc6ae0edec687e9f2, 0xc685f4ffc627a2db, 0xc61f6173c61e5b28, 0xc614152dc5a9cd52, 0xc5403e88c51aafb0, 0xc3c32b64c384535c, 0xc37ccaaec2d23e44, 0xc2a4bc42c1716f2a, 0xc1051d27c0f860d1, 0xc01ff94cc00771c8], fw [0xde7b9892ddf42db0, 0xddd82ffbddcb1f33, 0xddbf928eddbd07f4, 0xddaaabeedd4ddf13, 0xdd48d268dccf95bd, 0xdcceafaddc578ce5, 0xdbc42eecdbb3a3ca, 0xdb7b81c6db10bd2d, 0xdacecb9ddac342f9, 0xd9e28ce9d99ec01c, 0xd94bd0abd90f1060, 0xd8fd56eed8f1283e, 0xd7ff614bd766b93c, 0xd763dfe4d6dfe24d, 0xd6b83590d6362665, 0xd630a74ad5dcb6d7, 0xd52d9653d52bee13, 0xd475afa1d450773c, 0xd41b4201d3fecff4, 0xd3e6e872d3caf6cc, 0xd3a80beed35697fa, 0xd347da0dd2f36e2a, 0xd2de4b43d2d479cc, 0xd2cd22bdd1ecb1fd, 0xd1e7d15dd1bf20ba, 0xd1aaef0cd176277f, 0xd12efbfbd12b075e, 0xd109c7ddd0f4bcae, 0xd088f9c2d054f3fc, 0xd04c8be3cfeb51d5, 0xcfe7c54dcfb6364a, 0xcfac14e7cf8529b3], fw [0xee230096edfbfb90, 0xed4ccb60ed2714ff, 0xed25644cecbbd582, 0xec5119d9ec3e3d25, 0xec312c5dec22d464, 0xec1a1d9eec173cc0, 0xeb950907eb5ceb27, 0xeb53f9bbeb239907, 0xeaf61f18eaec15de, 0xeae8536dea5ec0f9, 0xea595106ea563583, 0xea4612bae8b49bc9, 0xe7f19529e7b1642f, 0xe7a7a468e77a2266, 0xe7512bb7e70ca9ac, 0xe6d73908e6a0c4a9, 0xe6447efde6401376, 0xe605156ee52d2c3e, 0xe4e5765ae42c1b8b, 0xe4206a53e3e488d5, 0xe3e1ad18e3b5b468, 0xe3856997e36d526f, 0xe3546dfde3009f09, 0xe2d31d07e2ab1d52, 0xe29382c6e27b0c23, 0xe271b46ce25ce66a, 0xe2448defe1f3a7a8, 0xe1c8740fe13f524d, 0xe116e257e0ce3c08, 0xe07854cbe042bc8e, 0xe042a0cedf876d98, 0xdf7cc78bdf7c0237], fw [0xff7850f4ff457dad, 0xff453f39ff07f11e, 0xfe2e712bfe112567, 0xfdfaf9bdfdf1dca4, 0xfd9d58f7fd55fa3d, 0xfd058a2efd012557, 0xfcafffdffc4c366e, 0xfc3463bdfbca58c0, 0xfb1babc5fb198315, 0xfa78fde6fa5be969, 0xfa1d9d2bfa1384e0, 0xf956be95f9569944, 0xf8fca11bf8ed2fcb, 0xf8ed0a7af8e43e17, 0xf8afb2d5f89c3c3c, 0xf839bc2df7c4faf9, 0xf6797a52f652f55b, 0xf628af00f60d4c6a, 0xf5ea1660f5c3c5d8, 0xf5bdb104f5abde33, 0xf55f5a9ff54888a2, 0xf519177ff4b62e16, 0xf3b1b988f36fb260, 0xf35274e2f2f56278, 0xf2bbea92f21eefb0, 0xf207a9f1f2025f90, 0xf1ff4c68f13e4b4e, 0xf1384d23f119b6fa, 0xf106db01f081c40e, 0xf06010b0f04475e6, 0xefb74513eef54403, 0xeec5c435ee67e470], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffe7d867, 0xffe5f4a9ffe1dfbe, 0xffbf988eff9f845d]]
def HTl6 : List ℕ := [fw [0x1b78e61e19c6574c, 0x194c904b18f6f148, 0x18b903531882bd47, 0x1857c94518188c57, 0x17aaa99c17624513, 0x168cd31c167b079b, 0x167610b2163bcaad, 0x14b22e8214b01172, 0x13bcf13e12d56cd8, 0x129c7dd0129b3c6a, 0x125ec12711bb5890, 0x118dd68e10decb27, 0x10d142de10949cb9, 0xff9b1870fb6da98, 0xfa8145b0f66e33a, 0xf1b94e70f04abc4, 0xec7730d0e240a76, 0xdaed0e30d992f75, 0xd88b5d70c3fb678, 0xb7a1f220b453dcf, 0xa5314fe09b94a63, 0x979395d08b048f4, 0x73c07ce0694694b, 0x6689e7d05f944f3, 0x5a5918d056ec064, 0x512450405002462, 0x4da39130487e4e9, 0x449e6bd03d3e596, 0x34d10080283b165, 0x1e216c601704e5e, 0xa6efbb00744130, 0x68d3d9001e8bbd], fw [0x31cc330a3197caf7, 0x3182fac7315578c5, 0x31196bfd30f8a9df, 0x309c973830760366, 0x30554148301ddb9f, 0x2fad81552f645217, 0x2f0d3c192e4119f5, 0x2dc4b4412cf6d489, 0x2cccaf472caa54d7, 0x2c6cefc22c2946b0, 0x2c16333b2afffa36, 0x2ae7efa32ab1055f, 0x29dc606a29a38dd7, 0x2923388c28e4cc3b, 0x2893fdfd27c0b52d, 0x278a81d927080a91, 0x2660a52025aa2039, 0x2567cc5a255c2cb9, 0x24fe3d9024ce8a87, 0x24be1d3a2483e376, 0x245ad4f92440e923, 0x24056bcd23bc718b, 0x234805212331b1f2, 0x22f4198e2269ad81, 0x21f19647214e2db0, 0x20edfbeb1fd05754, 0x1f3cd5931f1d0d5d, 0x1ea29dd51df395aa, 0x1dc3015e1dc23ed1, 0x1d5f67841cc5dc2b, 0x1cb9a1a21c943de0, 0x1c1c4eb51b88236c], fw [0x4ff0809f4fe8f797, 0x4fbe5bcf4fa8a48a, 0x4fa87f394f75238c, 0x4f11f1b34ed1baf5, 0x4e682c2b4e476a0d, 0x4d8a4cdc4b876b2e, 0x4aae51cb4a1b6f75, 0x49f9150549e93a38, 0x49c99fe8499aeeed, 0x4953a75348c674a9, 0x47e5ab7d47ce4733, 0x47c5848e47b1f51d, 0x47942ce9464995ba, 0x45d26614456443a9, 0x43e5b00343874041, 0x42f8e06742c8862a, 0x42c860d9427ffc50, 0x424cfdbe417ac591, 0x4143b34d4130ab18, 0x4127426341167b5b, 0x40d0725b40c16f76, 0x40a33aa640a04ab6, 0x3fe907f13f405675, 0x3d50ad033ba970bd, 0x3b9e5f863b7113fd, 0x3accf13439fc5a91, 0x396b0ee339290ca8, 0x38eb425738cc8820, 0x38c6a00437e905ad, 0x37834345374bdda1, 0x37459d1636972be1, 0x326f9ba13226635e], fw [0x6dbe3d3a6d77854e, 0x6d70b1456d6ab4fb, 0x6cd2a3a36cc3e3ba, 0x6c9e6d036bebe309, 0x6b9778766b8df351, 0x6b8663c56b186e5e, 0x6a5e0db2694d74b7, 0x691ff2b568d62b5c, 0x68814c0867ff24f9, 0x67c6aa47650d44ab, 0x6488c6206461a89a, 0x631f27aa62ac0476, 0x616368b360f794a3, 0x603840145fd3a238, 0x5f507c3d5e92737b, 0x5cae15da5c523965, 0x5c211f685c008b38, 0x5b44906b5acb3892, 0x5a3d236758ed1fb4, 0x584c87e05838d172, 0x58148bc657c35b39, 0x57978cf15733ea78, 0x56720b865637ca1c, 0x561128cf55c7c024, 0x558cb8c1555728ce, 0x5537c5db54e9502a, 0x54d2037354d1a01b, 0x54841b925468b7f9, 0x5447718953f4eda8, 0x53e0b2fb53b330f9, 0x51d6d2f75156f922, 0x50ac4eec501e02a1], fw [0x840ad6f183161ea8, 0x824cc005816568dd, 0x8152ea9d811e2143, 0x80c200468080b155, 0x807ab8ac80557d18, 0x8024e2fe7ff327b8, 0x7fefbab07fd1c3bd, 0x7fb4b0a67f1442d8, 0x7e78bb6e7dfe2a4b, 0x7dda340c7da2489f, 0x7cf931e77ccd3cab, 0x7c6b5fde7c47740f, 0x7bb484b37b98d81f, 0x7b6b7cde7adc130c, 0x7a93001a7a92dac9, 0x7a778cb87a420c8b, 0x79ef978379ef7232, 0x7985e3687965214a, 0x78ff516278e59271, 0x78b6191f789078ad, 0x77a921be77885fa0, 0x7735e78e76aa6b0a, 0x753926b27516cc42, 0x74fb0ecc74f2fd8c, 0x740f13c073b99209, 0x735c650873433a9c, 0x73021c5f72db78ef, 0x72bcf54c72982556, 0x71d2dbc0712daa60, 0x70501e01702b55b2, 0x6fe805106ed993ea, 0x6e61a5d16dde8732], fw [0x9c1c6e829c007cdc, 0x9bdd91fe9b13d153, 0x99abad8f992de2a3, 0x988a7a0c988211f3, 0x9820d7e597e1c048, 0x97e19af797b611dd, 0x976111e2975120f9, 0x974d318e973e3f23, 0x9659d5709655e1bc, 0x960d29759604d94d, 0x95befca9949f0d96, 0x947b3d2293f3e299, 0x93ee193a92aa1b9a, 0x92658c7092180ff3, 0x92079d5791f36f8e, 0x91ebaf2291dd1200, 0x916434c0903b3dc1, 0x9015747f90034b62, 0x8fd304fc8fcc3c3c, 0x8fad93e48f5fe2cb, 0x8e53e1388e499b3d, 0x8d75c4988c9c1a0b, 0x8bf8b1748bb065ff, 0x8bab2ceb8b7daae9, 0x8b5f1aad8b07c454, 0x8ada425289b02ab8, 0x89a6f53a87d3690e, 0x86dc6ba386d46ac5, 0x869c34e5866eb2e3, 0x8639030c862db533, 0x861cd3db85f7830f, 0x8559f191847d52cf], fw [0xafafa876af565d85, 0xaf422fbcaf0cbf18, 0xae7a050dad62b24e, 0xad520b90acbd777c, 0xac61a19bac1a0ee5, 0xabeb3a78abd98db0, 0xabbaefa7ab362519, 0xab08a317aae0a362, 0xaacc964faac908d6, 0xaab09233aa926c7a, 0xaa7a13ffaa292db8, 0xa9fdfa1fa9fa2287, 0xa9eada39a94c6867, 0xa8f9ed19a8cc6b17, 0xa8addadba7bcf3a8, 0xa6b11ea2a6a40dda, 0xa629b3c0a600a543, 0xa5f5189ea5f28e04, 0xa5836523a57e5878, 0xa5307b8ca50435bd, 0xa42b2bd1a3f9b4fc, 0xa3e929daa30451ad, 0xa2f8c909a21812f9, 0xa18156bba132dcfe, 0xa034e75ba01898a7, 0x9f9c3f4c9f9965f4, 0x9f9124379f15685d, 0x9eedbba09eb4290b, 0x9e6ce1719e6bac75, 0x9e123ce79df9302c, 0x9d631c639d617423, 0x9cf092fd9c345604], fw [0xc98a98aec92cd01e, 0xc9284ddec8787304, 0xc81b567dc7f51e9e, 0xc7add704c77b03bd, 0xc73d772ec6307fcd, 0xc5d2df07c58b804d, 0xc53b103ec536ab67, 0xc3f2ce08c36f0eb0, 0xc2ff7785c2ff5234, 0xc2ae83f6c2862c06, 0xc258aa04c253233b, 0xc2490af0c122b5db, 0xc122908ac06f423d, 0xbe5e3510be346dce, 0xbe1f9c70bd7e0eb2, 0xbcdfe465bbe73f98, 0xbb2ae888bae09898, 0xba5475c0ba3d3001, 0xba1739f5b973d15e, 0xb93c6111b8b74a1e, 0xb89596c0b879fbf6, 0xb6ce1d3cb69fc88d, 0xb69d6a80b67ca2d1, 0xb65886a6b5825170, 0xb55c9b0fb4f15b92, 0xb4869fe9b466b26d, 0xb44fa3aeb44cc2d0, 0xb435d9ceb3591f17, 0xb32ba528b1b9ec22, 0xb18c6a20b0ea21d9, 0xb080930fb0271b39, 0xafe6ea3fafdd2a78], fw [0xda085ba5d8975318, 0xd86fc2cdd82f58c6, 0xd817dbd0d7dd9a66, 0xd784861cd765fa23, 0xd763dfe4d6fcf918, 0xd6cde186d6c0774d, 0xd6930123d692f54b, 0xd6362665d630a74a, 0xd5d489eed592bdce, 0xd548a749d5394e40, 0xd5089176d4b4b7cf, 0xd47899e1d4408ee9, 0xd417a456d3ea2254, 0xd3c7b67bd3bc584e, 0xd347da0dd33019d9, 0xd32bcfccd23ae2ac, 0xd20d60aad1bf20ba, 0xd18499fcd0e3b543, 0xd0a6b299d04c8be3, 0xd01aca44cfeb51d5, 0xcfac14e7cfa5f117, 0xcf8dd553cf48e30e, 0xcf47e93ecf08ac50, 0xcf067e9dce646687, 0xce205baccdcf533d, 0xcda60192cd81e4aa, 0xcd7cf315cd6c2164, 0xcd615bd6cce9ca3a, 0xcc59903fcc45b712, 0xcba24e7bcafc37cd, 0xcaacd6a0ca300660, 0xca0c37aac9d1e048], fw [0xf225e221f15c4c10, 0xf0751215f06548b4, 0xf06010b0f05a2894, 0xef108545ef0de0e8, 0xee858563ee71bba6, 0xed9cf2f7ed9b4c11, 0xed3a1203ed33c39b, 0xecfad515ece25a28, 0xeca962c9ec0384c2, 0xeb6f1bdaeb2cd354, 0xead6bcd2ea778f6d, 0xea3d0fb4ea271c52, 0xe9947740e8a93d0b, 0xe7fd9ba2e7b1642f, 0xe77ec68ee70dfb98, 0xe6a0c4a9e633d071, 0xe620d9f8e5c73332, 0xe4d84efae4b3db9c, 0xe4763218e451d4c0, 0xe347d954e2ce6f1e, 0xe29382c6e2448def, 0xe1f01a2fe19a5a0e, 0xe0977d51e07854cb, 0xdfd4ec34dfbd9864, 0xdfb74183df540025, 0xdec80d37de865ded, 0xddf42db0dd50c519, 0xdd1550dadce6cd7c, 0xdc5c6e18dc2ea46b, 0xdc194c6fdbfc1349, 0xdb04c6cddaac6916, 0xda944732da7414c2], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffe242f4, 0xffb8c950ff934e1d, 0xff457dadff0c3ff8, 0xfef46217fee4dd5d, 0xfdc714f9fd156ab4, 0xfcafffdffca25139, 0xfc41fb0ffbe30665, 0xfb42eddefaf37d25, 0xfab8cb1dfaa521ac, 0xfa7fb868fa752d8b, 0xfa5be969fa1384e0, 0xf9701c49f969f636, 0xf9694a62f962f28e, 0xf94ef208f92f4f0c, 0xf92e2feaf90980e3, 0xf8f5ee50f8ed0a7a, 0xf88e5f7ef529eee7, 0xf504450ff5023552, 0xf4b2a012f446051b, 0xf384e693f34d2d3d, 0xf3390dbaf2e040d2, 0xf29f74a5f2694371]]
def HTl7 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfaa521acfa5be969, 0xf94ef208f92e2fea, 0xf5023552ed33c39b, 0xea271c52e451d4c0, 0xda944732d7dd9a66, 0xd6fcf918c2490af0, 0xafe6ea3faac908d6, 0xa8addadba629b3c0, 0x9f9965f49e6bac75, 0x9820d7e597e19af7, 0x9655e1bc947b3d22, 0x8b5f1aad83161ea8, 0x824cc0057a92dac9, 0x78b6191f74f2fd8c, 0x740f13c073021c5f, 0x6ed993ea67c6aa47, 0x616368b35a3d2367, 0x5838d17254d1a01b, 0x53e0b2fb53b330f9, 0x4f75238c4f11f1b3, 0x499aeeed4953a753, 0x42c8862a42c860d9, 0x36972be13226635e, 0x3182fac7315578c5, 0x1dc23ed11cb9a1a2, 0x18f6f14817aaa99c, 0x979395d001e8bbd]]
def NB : ℕ → ℕ
  | 2 => 1
  | 3 => 2
  | 4 => 7
  | 5 => 17
  | 6 => 11
  | 7 => 1
  | _ => 0
def HB : ℕ → ℕ
  | 2 => 0x7bba7a5
  | 3 => 0xf55078c307403ba8
  | 4 => fw [0xe257d59d, 0xb6c6c9d791796bdd, 0x70a572654895d5c7, 0x2408b71a0005353f]
  | 5 => fw [0xff9f845d, 0xee67e470df7c0237, 0xcf8529b3c00771c8, 0xb05dca899fb38ae1, 0x8ddba2bf7d9fad63, 0x6996acfa5c0b6313, 0x4d8a4cdc39a45718, 0x2a47ca791b9b7d1b, 0xd5d37c30029275d]
  | 6 => fw [0xf2694371, 0xda7414c2c9d1e048, 0xafdd2a789c345604, 0x847d52cf6dde8732, 0x501e02a13226635e, 0x1b88236c001e8bbd]
  | 7 => 0x1e8bbd
  | _ => 0
def HT (s b : ℕ) : ℕ :=
  match s with
  | 2 => HTl2.getD b 0
  | 3 => HTl3.getD b 0
  | 4 => HTl4.getD b 0
  | 5 => HTl5.getD b 0
  | 6 => HTl6.getD b 0
  | 7 => HTl7.getD b 0
  | _ => 0
def PTl2 : List ℕ := [fw [0x18, 0x3120017312000c23, 0xf232000c2320, 0x12120003232000, 0xd3320009332000a2, 0x2100052320014302]]
def PTl3 : List ℕ := [fw [0x1232010920400, 0x8e2240006302008f, 0x2240082232007630, 0x40082314001c3400, 0x13a210092221003, 0x3214007c331004f2, 0x13002d33200df343, 0x31312006134100, 0x5d313005b3140007, 0x3040078302003a21, 0x3005d221005b2210, 0xe212001a221001, 0x1232003434100612, 0x20003234300e2204, 0x2a341003521400, 0x123210019313007f, 0x3410061331000b22, 0x1003f213003f2140, 0x6b3430011210001, 0x422400c922100983, 0x2300733130022323, 0x1a343001034301, 0x24221000b3430000, 0x341013f21000e220, 0x3003521301513400, 0x3e3040114343007, 0x1341001121400123, 0x1000e3030006342], fw [0x6034200d, 0x822000e830400136, 0x1300a92320092220]]
def PTl4 : List ℕ := [fw [0xa122100d521300, 0x652400339251028b, 0x7420004a03012735, 0x17834003573500, 0x743410229221019, 0x8703039735301c43, 0x50009a3050347350, 0x347304023535103, 0x8335300623050148, 0x351000b34002af35, 0x2a325001ae2040, 0x1e9350036a35102c, 0xf341021f204013f3, 0x5000430000096341, 0x1f4313015435000, 0x2f3010200204006f, 0x31200b2204017130, 0x5034d351005d2400, 0x12240034935401d, 0x9230004330300437, 0x3022935301e1350, 0x1130100e820501, 0x8035103803050080, 0x232006635100bb25, 0x201eb35200802150, 0x213351000400002c, 0xf351003930401b62, 0x2102902040144301], fw [0x159703005233200, 0x5435200047120011, 0x331004632502a323, 0x11e22100413350, 0x2ec25001c7350012, 0xc312013132400323, 0x310237730002f331, 0x2e331002835100, 0x1e35202722040169, 0x2210012250003b31, 0x3001335200563400, 0xc3350000351026, 0x770303e430400023, 0x5400047420000352, 0x2e212015d31403, 0x7320302133520373, 0x2050217305000e35, 0xf000001e32140, 0x3461002d1342000, 0x1320001a62400d23, 0x23019225102e4351, 0x4a04009f30403, 0x81305000530501ef, 0x304026422500c800, 0xd3304009d3500, 0x2aa3540326341018, 0xaa020267a2100c93, 0x4002f2310058341], fw [0xd871303be20400, 0xf7335006420300f3, 0x33500f131500ed35, 0x400eb35300ea3540, 0xe8353005d23000d, 0xb351000730200133, 0x2000c635200c7353, 0xc335100c233500, 0xc033500bb35100ba, 0x33100b731500b235, 0x300ad34100ac3510, 0x27a35000ad32500a, 0x9354008f35000a83, 0x54003472000a3313, 0x4a0200a231300, 0x9d351009e3350232, 0x3500064312000833, 0xf33000913540, 0x8c352008e352008, 0x9352015020400803, 0x54006f302007e315, 0x7a354007835401, 0x6c3140277305003b, 0x303006c351002630, 0x4013130303e43500, 0x6435402ba201005, 0xf341005b35300593, 0x54011c3410053351], fw [0x397204033b35000, 0x4734301693540040, 0x354003d353016135, 0x3009420202292040, 0x2a120400f2205004, 0xd350005c350002d3, 0x530224703002c353, 0x3d9350002a35101, 0x517410026354002b, 0x2100020351001ab1, 0x201e7205007c1000, 0x183130014325005, 0x6350015e20503833, 0x210139353000b351, 0x18d305022b30300, 0x735100943010099, 0x2150006353012a35, 0x3000473201263350, 0x12335200a1204012, 0x135300a4203011f3, 0x5400a1205006f303, 0x1ae205028620500, 0x66301005830103d5, 0x3500136350035a20, 0x303a8e12003d3300, 0x2862040109354010, 0x735300bb20201023, 0x1300ff3420034624], fw [0xf2354011131200, 0x143050078213001a, 0x6200237740000030, 0x100dc32100db3410, 0xa323007a213000, 0xb350009921400b32, 0x400592210172340, 0x1d835201da35401, 0x51a0100c334100c8, 0x74100bd35100b631, 0x402e822001302510, 0x1a6230122212005, 0x9303003930501c23, 0x5101bf31501ba354, 0x1a72401b135400, 0x1a7230035351027a, 0x34001aa353005835, 0x1000e330012b3240, 0x1a235401a135400f, 0x22030077314000f3, 0x20034a3203be205, 0x265350001a10200, 0x80210019035402f2, 0x2050068341004371, 0x3015c25000b32050, 0x5d2500065325006, 0x3351015a21300ce3, 0x50021f2050043b03], fw [0x1d335002a535401, 0x9874300b5332029c, 0x35403da340007730, 0x4029535401723500, 0x148341020fa01018, 0x1332025620501452, 0x3202f220400a4205, 0x18e205011a34101, 0x373510043a210082, 0x33403da350015a32, 0x4009830500e82120, 0x11f3120224a2101d, 0x9225015173101302, 0x4100083500258354, 0x66341005133400, 0x34100183500249, 0x353012d732024735, 0x4001a72000b93420, 0x9f30500d8614015, 0x205015a23201ce3, 0x5100f2204030f303, 0xb3221006230400, 0xb2221009a3120112, 0x351001c334021c35, 0x4010c35100c13400, 0xcf2140211353018, 0xf2030020330020a3, 0x5300f93510205354], fw [0xf32400743010316, 0x353029020501c021, 0x5013d30503133540, 0x34620022f351003, 0x723200d871202292, 0x500162510200203, 0x12c303007435103, 0x9720500d23130218, 0x3500144351002720, 0x5018321400203500, 0x34b3202ea35302e, 0x7353000e340015d2, 0x1401cb351018aa01, 0x3b2203008021402, 0xa324002063510034, 0x72402c4335023234, 0x1a31200113230, 0x1b83540180341029, 0x533000ee35001a73, 0x5201a634102ac354]]
def PTl5 : List ℕ := [fw [0x8f605003634000, 0xf2501002b101006f, 0xa300214212000724, 0x1e626000416050, 0x15c1000153353015, 0x1351004f60501547, 0x53014e342014d341, 0x151751015075301, 0xb0360017926001c9, 0xa050154703008b24, 0x27b70300237040, 0xf2e0301afa30008, 0x6714001300001c45, 0x1f326000f2e32, 0xf240001c350002, 0x1036100393500209, 0x2400147353001000, 0x196205005d1010, 0x20d365020c36500f, 0x2e43005b10201afb, 0x300147753009ba01, 0x1dea3102a710002, 0x736200f535001c6, 0x6130140741020432, 0x6013a61302567030, 0xf25000289360021, 0xa32101fe31600843, 0x3000020000139351], fw [0x1f820500a620501, 0x9036000f1b21004f, 0x702007f221025610, 0x5824201c66150, 0x151a32002f34000b, 0x4740022a36001a43, 0x3001793530002721, 0x20fa32007426001, 0x47101017a7420086, 0x71502293600149b5, 0x21a70300d72300, 0x21875000f2f43010, 0x5321008671301dea, 0x3001c41000150b40, 0x1c3100024536301, 0x3c10101c4e400242, 0x326002b000027720, 0x4020674001112600, 0xb4a50015f354002, 0x23010163743012f3, 0x620124206009d340, 0x289350002300000, 0x8110002042600068, 0x331001f000015835, 0x10150b5000f21030, 0x27230015c74100f, 0x11030041221022f3, 0x36001935000f2503], fw [0x1af341008560501, 0xdb70401aa34101af, 0x74101f820601a536, 0x100cf61501713040, 0xf2e040031340017, 0xaa0101c4f0201c3f, 0x3026e360005e000, 0x57301008833000, 0x2e340005b00001b8, 0x615014761201dd23, 0x17e70300b22400, 0x1673600199713005, 0xdb21012834001283, 0x5001c3f400145230, 0x15460500f534001, 0x49a300049230004f, 0x1db62502a7a0, 0x400fb20602922600, 0x1f03600161360021, 0x8b30004a00001477, 0x1400ec2040042221, 0x5da41028135001, 0x47712009d2420153, 0x360001d330004500, 0x1936001913600, 0x19721200f0350014, 0x9b40015c604005f2, 0x6000410000180343], fw [0x4365000332400, 0x336500013360000, 0x32601c4f41000275, 0x3007bb2001613500, 0x1d231200e2221004, 0xf704004b20500f2f, 0x300a62040101350, 0x2d22000ec20500, 0xff3420231a4000e4, 0x34101c4e10018722, 0x1005bb32017ab210, 0x7ab500113240021, 0x8b40000232000762, 0x210150b200244230, 0x11f304001e31000, 0x3b33100f2e420123, 0x7130023604012310, 0x101c4b43005b6010, 0x1fb10020fb50006, 0xfa400041a2101c0b, 0x5400e3b0501bb321, 0x2a7a050101a4000, 0x6f000006e0000171, 0x360005db51008b22, 0x100b435000503500, 0xfc342001e304018, 0xe361001f70300993, 0x500252a2001b0353], fw [0x26c205003034100, 0xec2060030365002f, 0x332018e35100c630, 0x4002e351002e3260, 0x1c9603002a354003, 0xb321002935400283, 0x1601dea320027326, 0x1c350200f036000, 0x2635201dba320025, 0x3650026741016835, 0x24365008f1000, 0x1342050022363002, 0x1336006536200203, 0x610135350001e326, 0xb3323026c20400, 0x1b36500b4750001a, 0x3360019336024ba3, 0x1736100163420, 0x15326007f202001, 0x4336009300000137, 0x5300123650011362, 0xf321000f36500, 0xe3630010751000a, 0x343000b331000a36, 0x5000936501353040, 0x8c1000008331017, 0xd36001cd36001283, 0x6000053620004331], fw [0x55326005436500, 0x3f20200107200052, 0x3650289340005133, 0x6003624000123320, 0x2a7a03004e321004, 0x1b30025d36000b4a, 0x40019620600d6360, 0x4b336005036000, 0x4a32500073210048, 0x3320048354018020, 0x4000272000463620, 0x856040045352004, 0x434301c450100443, 0x6500457410023601, 0x1f820401dbb3002, 0x23b54027b7040006, 0x340003f36502a720, 0x4023934001523620, 0xe1360003e326011, 0x52600242360003d3, 0x5400b43300085705, 0x3a365021c35102, 0x1e74200b4b30000c, 0x20100f5360012920, 0x6003434101c3e230, 0x1c96040032364003, 0x4365003331300323, 0x2100b4b5000b5000], fw [0x171350007e36100, 0x7b350007c3540231, 0xb2001e2340007836, 0x5007736500743260, 0x857230068330007, 0x2354007236200267, 0x52011b20301c4f31, 0x71363005bb3002, 0x2136201d9351027b, 0xb5000a3360001fb5, 0x244260006c3650, 0x6e741006e104008, 0x1a30002531301152, 0x40017b340002d320, 0x299360005ba3000, 0x673260066365005d, 0xa510008206006533, 0x602a720501c3e240, 0x202a400062316006, 0x1363004d20200603, 0x530060361015a703, 0x4330020fb3002, 0x7720602442500256, 0x705005b351005c36, 0x5005e74100583410, 0x5a3650023100020, 0x2a500058365012f3, 0x2100573650056363], fw [0xa536300a434100, 0xa436501d53620028, 0x36000a335300a336, 0x200a236200a13610, 0xa03620002b20005, 0xd754005526000181, 0x1009c336009a363, 0x6240005722101, 0xe832100033100097, 0x3360096354005b62, 0x10094336021ab500, 0x2693600093325009, 0x37410091361004a7, 0x25027720500b4b40, 0x168360009035402, 0x2b50008e365008d, 0x3510090731008f71, 0x3008d36300457520, 0xce304002bb20000, 0x330400c2350008a3, 0x6500893650042205, 0x149b20008436500, 0x83336005ba320085, 0x751007ba5000f034, 0x2725001c4e310, 0x1f03510020202018, 0x205022930500912, 0x500b4730007f365], fw [0xd0365001e35400, 0x1f74300cc3640098, 0x303003f22100c836, 0x2002b10202a72030, 0x8434000c6363007, 0xbb50008050402a76, 0x301f036100c3365, 0xc2365000a32100, 0x5b1000141360016d, 0x23100be36100f2f0, 0x10013b0201deb300, 0x264a21002b50001c, 0x9205007d75400543, 0x100993600013743, 0x6fb300150a2000, 0xb535401083210202, 0xb30002f330001074, 0x101c910001802060, 0x28134002a7605020, 0x2b4000b475100416, 0x2100e435100b0361, 0x5e35000af31300, 0xae36200ad31600ac, 0x36201c720500ab33, 0x600aa365005bb510, 0xa733600de204000, 0x274300a631600422, 0x6001230101c3f23], fw [0x1d230001372100, 0x3e2600031360001d, 0x3310202a2000a136, 0x21ab21026c2060, 0x193400045b52002, 0xe3500023a21006fb, 0x500085100009b613, 0xaa21000a820500, 0xe9365003f31300e4, 0x3610041714008732, 0x168340008f2050, 0xe6361008f603008, 0x162100e436300272, 0x4000e37410096754, 0x203350009372500, 0x526000e131600e0, 0x31600df32600de36, 0x50104204029b2600, 0x25670400dd354013, 0x26000db32600003, 0x6000272600026b52, 0x9075400d936300, 0xb7330000921000d6, 0x36100d536100f935, 0x1002673101cb2410, 0xd33530020353026, 0xb30500d336200237, 0x5301d036000d1336], fw [0x118336005730200, 0x77343007b740007a, 0x7430115365005634, 0x114365008f6040, 0x1f1000110326013, 0x53600080101006c3, 0x41010e316006f741, 0xcf613006e73100, 0x7b100018f2400109, 0x32600f2e130149a2, 0x4220401c96050, 0xa820601ea304010, 0x1b5000b410000f2e, 0x14005b7040103365, 0xf9361009730100, 0x416010115230006e, 0x101024c361010036, 0x300fd351005db540, 0xff365012d613009, 0xb10100fd336000b3, 0x300202a300041704, 0xf9363021d20600, 0x34350005732100f8, 0x352005b721001f60, 0x300f436201afa200, 0x1c970400b5754008, 0xfa05004e36400322, 0x21009b61401f5260], fw [0x9b742021b36002, 0x7b1000151a300194, 0x2600034340021920, 0x500582030123b510, 0xf2504005b604014, 0x3365014235401afb, 0x2001413160142731, 0x90b54013936002, 0x2b20021ab400007, 0x334019c350000633, 0x4008f75301e03400, 0x9b7150139362013, 0x836501373360123a, 0x510124340002b103, 0x131336008610100, 0x83351008675300da, 0x2060085741006f10, 0x12d354012c3650, 0x5da20009e340012, 0xa3650080f03004f6, 0x200f21010126365, 0x125326005636000, 0x973610121316011f, 0x362007db54012075, 0x2005435100a73500, 0x7f3430178331017, 0xd340005d30100817, 0x54005b3020036360], fw [0x2a0206004110000, 0x1fa40004f60300fb, 0x20500b8351016f36, 0x50035334016d3650, 0x3230200b5b54000, 0x73400056350004f7, 0x300543410031220, 0xb5731016736100, 0x973510231a20005e, 0x750002d312003933, 0x16433600b47410, 0x161336013cb41008, 0xfa21012535002293, 0x4015f3260083362, 0xaf303013a10100, 0x81a05015b36502a7, 0x6040081205002f35, 0x150a5001477130, 0x1e035000fb204007, 0xf204015b24001573, 0x2300c234000c6360, 0x228232015736501, 0x3cb5101553530155, 0x326026f360015336, 0x100a2260017e6210, 0xf2401014d365014, 0xb36300f875200393, 0x6000313500094351], fw [0x1a1325005f33401, 0xa174100f2404006f, 0xa500023603003436, 0x19b33600236050, 0x10c350004f604018, 0x936000f2f1401953, 0x65009e3600142754, 0x194362004170500, 0x4f7050095342013c, 0xa510191340019036, 0x1012534001011000, 0x17aa51004c312004, 0x1604014761500493, 0x2300b33010151100, 0x4933000cf61400, 0xa8204005db4100c2, 0x36000f2f13009d34, 0x2017e354009e2400, 0x1e036000a9301012, 0xd75400c97530296b, 0x3000e0360010e360, 0x6e102001c10001, 0x9135000816040244, 0x240020923001d834, 0x12d32101dba300, 0x179316003b323003, 0x9334012a33200856, 0x3001fb2000c0341], fw [0x1636140081b3001, 0xa524001b463000ff, 0x341010175101cd36, 0x1009734101cc3360, 0xf8b5201af64001c, 0xa365015732100f2f, 0x400d93600076230, 0xcf714005436101, 0xac330024a23000b4, 0xa31016f24000f874, 0x100f234201afa400, 0xc30200f274200f, 0x174200503400023a, 0x2000237030073301, 0x149b30017d35001, 0xf4360005f24000bd, 0x206004f100006236, 0x1b632601c3f200, 0x18bb5000b2342012, 0xd623007e36000f21, 0x200f110201b0326, 0x6a22001ad33100, 0x41a3001ac3650068, 0x32300f2502016310, 0x1013f20601a63160, 0xc63500063320021, 0xa10001c3e2000393, 0x4001ea3600104206], fw [0x13a753004230300, 0xb434001b46400196, 0x204000730501af65, 0x1c9a2101f53620, 0x9d24001f3362001, 0xfb40002530300912, 0x4000432101a1725, 0x127331006fb3200, 0x64220000031001db, 0xa500036334011f35, 0x4011e353026b3600, 0x1237430032301020, 0xfa30013834000602, 0x600154100026b304, 0x8833100f2e0101, 0xe536501df3610035, 0x34000b4a30010420, 0x5009930400e52040, 0x1e2365011525001b, 0xa36001e0363002f3, 0x60012db21013c751, 0xea36001dd36501, 0x51625026a3400108, 0x3430151624016134, 0x17e75401d93360, 0x1d8365001d32301c, 0x6712005da210101b, 0x3001ea350018b704], fw [0x13, 0x8341021a72101373, 0x51013c74201fc753]]
def PTl6 : List ℕ := [fw [0x117240015b4000, 0x191010003000001c, 0xe030024b30001ce3, 0x2001c40000020000, 0xfe42001ce43001, 0xbe210013a60001bf, 0x54001ce120021723, 0x22603001be5100, 0x1c50000167600008, 0x1030007103000610, 0x30018a6000201000, 0xd3300030a40000, 0xeb10000f715000db, 0x3000017040011b52, 0x1c6130007e5200, 0xfe04001fb500009, 0xb300001703000060, 0x3001f650001db500, 0x1b1040001000000, 0xc604000b360001eb, 0x30027a500020360, 0x10b20000570500, 0x19104000ff13001a, 0x606001be02003560, 0x4000c706001ce540, 0x1ce530027b50001, 0xe713001be32002b3, 0x6000146050000000], fw [0x117230035a5000, 0x700000060000008, 0x4010008402001f10, 0x2000740100074020, 0x22714000f104001, 0x5b500012b60001bf, 0x420029604000ff15, 0x8f21000810000, 0x2bb500007f210022, 0x624001ce140027b6, 0x1ce050015a300, 0x10a300028713002, 0x210100276600035a, 0x600012704001b504, 0x1cf43002335000, 0x7b310009a400008, 0xf31000ea30002c10, 0x267230007f310, 0xb6030015b30002, 0x37300020b60002a7, 0x400001605000da40, 0x222210007e5400, 0x1723001c1030014, 0x7040020350001c50, 0x3001b102002bb600, 0x2704000d340001, 0xb5020000b10000ff, 0x30008f43001db60], fw [0x31040021b5000, 0xff53000b760000b, 0xb600002360000e00, 0x2752000f4020, 0xf4030018240000, 0x8e01001e721000ff, 0x32000f100000eb50, 0x5a60000260200, 0x4b600027a30000c, 0x70500266400011b4, 0x1001cf03001a6030, 0x18b60000bb40002, 0x1703001be4000161, 0x23b500002603, 0xb20001ce4200, 0xff420020b500001, 0x3260013703000060, 0x4001276000207300, 0x23340002a721000, 0x1751002034000226, 0x210018b500018230, 0x8f04001160300, 0x16703002db10000f, 0xf540011604000974, 0x1ce0400156600, 0x3260008f01002, 0x4a20000071300046, 0x20008f420008000], fw [0x9721000110000, 0x28703001cf420011, 0x7040002760000d74, 0xd350001f1030, 0x1b4000020a30002, 0x7a400022a2100073, 0x540006354000fe02, 0x1be54000160400, 0x26040011703001c, 0xf5400016030023b4, 0x2e71300035000, 0x24b50001d721000, 0xd730002336000017, 0x26002ea600030a60, 0x15a400018b4000, 0x2a340001c104000a, 0x703000ff05001360, 0x3000270200227160, 0x24a500009b50001, 0xce13001bf40001bf, 0x430014713002ab30, 0x5362001be5200, 0x7260005753000f, 0xf020002605000436, 0x5000510000191020, 0xba400004702000, 0x41000024b2000216, 0x300301000003741], fw [0x1cf05000460400, 0x4603000d3620001, 0x705000c3260007e4, 0x10010a20000c7130, 0xb26000ba50000, 0xc704001cf0200251, 0x2001a6040000100, 0x753003110000, 0x1e303002ab40002a, 0xb60001e7030005b6, 0xda6000071000, 0x24a400015a20001, 0xcf53000b362000a3, 0x60009b600027260, 0x7e42000740500, 0x1c402001c403001b, 0xf320028760001b00, 0xc605001b4010, 0x1b4020023100001, 0xe704001cf32001c1, 0x2b100000a704, 0x190000011a6000, 0x1bf2100056030018, 0x5762001a10, 0x7e0200047650, 0x9b400007e03002, 0x67030018a4000056, 0x10008e410012705], fw [0x5713002624000, 0x20a4000047420035, 0x6030015316000750, 0x5002260400230000, 0xb7620002b60000, 0x760002e10000037, 0x310021a60000ba60, 0x2a100001760300, 0x1db400002742001e, 0xb60002f704000a60, 0x2001ce020018a500, 0x31010022100002, 0x8b50001432600003, 0x600014603000db40, 0x7f52000c10000, 0x35a04000f7120018, 0xb3000352040010a4, 0x7f41001be300, 0xdb50001bf50000, 0xf6150011a5200097, 0x650008f410008504, 0x1f000000740000, 0x107120001b260013, 0x6050001741000850, 0x3000bb5000077540, 0x67540007503003, 0x603000ea4000233, 0x300010a60000d360], fw [0x6731001472600, 0xb600011b50000e, 0xb200026a60000ff1, 0x2001a326002f1000, 0x7f530016b50000, 0x8101002971300071, 0x100061010007e50, 0x8501000a60400, 0x14606001e6140022, 0x6060007501001410, 0x3105000fe150, 0xeb60000ff52000, 0xf50500021000023b, 0x6000203300008403, 0x17703000740300, 0x31a40002c6030020, 0xb30002c605001636, 0x16a60000e7650, 0x7f030024b40002, 0x7b200026b40002f7, 0x60009a500010a50, 0x9100002076000, 0x15a500025000000f, 0x614002e6030007e4, 0x3000d762000c7260, 0x240000011100000, 0x5b620024b6000056, 0x40004b650007f02], fw [0xcb260010b6000, 0xf1020028360000f, 0x502000d741000c75, 0x3001470600196300, 0x186400027b30003, 0xa500027b40002bb, 0x40000f4040023750, 0xbb62000ab0600, 0x27a6000071040006, 0x104001da40001760, 0x2000b743000a7420, 0x121000026a40000, 0x31020021b6000261, 0xfe140029603, 0xd7500008e4300, 0x1e10000116240008, 0xe420011623002075, 0x2660300226050, 0x7f500009b65000, 0x3b50001670400157, 0x1600146040011a50, 0x19620000974100, 0x26a500020b400018, 0x630001d1000008f0, 0x30029a6000057040, 0x7b540006b54000, 0x733100087310018a, 0x3000027030007731], fw [0x20740001474300, 0x13b62000fe540005, 0x7030002705003510, 0xfe5300081020, 0xa6030010b40000, 0x7102001374100061, 0x20008502001e321, 0x28704000750200, 0x2ab5000075000012, 0xb62000ea60000060, 0x5002e6040011b650, 0x10b650013100000, 0xd76000113410000a, 0x6000127530011741, 0x10742001526000, 0xff040012703002e, 0xa500008e02002970, 0x50008e2100084000, 0x18a200000704000, 0xeb650007e210007f, 0x54001b500001eb50, 0x8e32000f74200, 0x2172100211000007, 0xe32000e7120018b2, 0xdb6000291000, 0x1c6120007e51002, 0x8100000c60300085, 0x1a726000db62], fw [0x1d703001873100, 0x1372300056050008, 0xe0300036500017b6, 0x50015a60001bf020, 0x146210016b60000, 0xfe03000fe3200177, 0x2000f400001a605, 0x7e400031a5000, 0xfe43001bf300012, 0x605000ea200024a6, 0x2a6000207260, 0x1d6240016b62000, 0xf713000f5000007f, 0x4200123600007f40, 0x167130028b6000, 0xea50000eb300013, 0x60400047040006b1, 0x2f703001c6140, 0x8e040007e53001, 0x5b160010b50000f1, 0x100075040015742, 0x705000eb4000, 0x2ca6000237400008, 0xf320007f32002b76, 0x7030010b300, 0x1b1000029605000, 0xd100000b721001be, 0x50002d0000014b26], fw [0x22625000170, 0x6000fe050008f020, 0x15b600001606002, 0xf705000f50100237, 0x600009340001cf04, 0xea100024a3000, 0xff43000c6060015, 0xb2000047030031a6, 0x23b3000003100, 0x8e310007e31000, 0xb703002c604000b1, 0x16010003103, 0xbb100021b4000, 0x31a30001bb54001e, 0xb21001ab260009a3, 0x31000000f1030, 0x19b54000f503001, 0xa7130018b65002b7, 0x30027a200018331]]
def PTl7 : List ℕ := [fw [0xf31000, 0x40000004, 0x10000f100000f20, 0xe540000f3200, 0x1020000f430000, 0xe510000e200000f4, 0x10000e5200005040, 0xf210000101000, 0x5010000e100000f, 0x540000e210000e50, 0x1040000e3200, 0xe310000b540000, 0x7200000f52000010, 0x50000004020, 0xe420000505000, 0xf510000f400000e, 0x430000f300000503, 0x754000050200, 0xe400000f530000, 0xe4100004050000e3, 0x35400007300, 0x1030000f42000, 0x403000010500004, 0x40000f500000e53]]
def PT (s b : ℕ) : ℕ :=
  match s with
  | 2 => PTl2.getD b 0
  | 3 => PTl3.getD b 0
  | 4 => PTl4.getD b 0
  | 5 => PTl5.getD b 0
  | 6 => PTl6.getD b 0
  | 7 => PTl7.getD b 0
  | _ => 0
def Z (s : ℕ) := bar 943 (Sgen 943 8 xsT PT) NN (idxGen NB HB HT) id poolT s
theorem z_0 : span (Z 0) 0 0 = true := rfl
theorem z_1 : span (Z 1) 0 0 = true := rfl
set_option maxRecDepth 1000000 in
theorem h_2_0_12 : span (Z 2) 12 0 = true := by decide +kernel
theorem z_2 : span (Z 2) 12 0 = true := h_2_0_12
set_option maxRecDepth 1000000 in
theorem h_3_0_12 : span (Z 3) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_12_12 : span (Z 3) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_24_12 : span (Z 3) 12 24 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_36_12 : span (Z 3) 12 36 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_48_12 : span (Z 3) 12 48 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_60_10 : span (Z 3) 10 60 = true := by decide +kernel
theorem j_3_0_24 : span (Z 3) 24 0 = true := @span_join (Z 3) 12 0 12 h_3_0_12 h_3_12_12
theorem j_3_24_24 : span (Z 3) 24 24 = true := @span_join (Z 3) 12 24 12 h_3_24_12 h_3_36_12
theorem j_3_48_22 : span (Z 3) 22 48 = true := @span_join (Z 3) 12 48 10 h_3_48_12 h_3_60_10
theorem j_3_0_48 : span (Z 3) 48 0 = true := @span_join (Z 3) 24 0 24 j_3_0_24 j_3_24_24
theorem j_3_0_70 : span (Z 3) 70 0 = true := @span_join (Z 3) 48 0 22 j_3_0_48 j_3_48_22
theorem z_3 : span (Z 3) 70 0 = true := j_3_0_70
set_option maxRecDepth 1000000 in
theorem h_4_0_12 : span (Z 4) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_12_12 : span (Z 4) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_24_12 : span (Z 4) 12 24 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_36_12 : span (Z 4) 12 36 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_48_12 : span (Z 4) 12 48 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_60_12 : span (Z 4) 12 60 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_72_12 : span (Z 4) 12 72 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_84_12 : span (Z 4) 12 84 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_96_12 : span (Z 4) 12 96 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_108_12 : span (Z 4) 12 108 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_120_12 : span (Z 4) 12 120 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_132_12 : span (Z 4) 12 132 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_144_12 : span (Z 4) 12 144 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_156_12 : span (Z 4) 12 156 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_168_12 : span (Z 4) 12 168 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_180_12 : span (Z 4) 12 180 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_192_12 : span (Z 4) 12 192 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_204_12 : span (Z 4) 12 204 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_216_12 : span (Z 4) 12 216 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_228_12 : span (Z 4) 12 228 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_240_12 : span (Z 4) 12 240 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_252_12 : span (Z 4) 12 252 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_264_12 : span (Z 4) 12 264 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_276_12 : span (Z 4) 12 276 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_288_12 : span (Z 4) 12 288 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_300_12 : span (Z 4) 12 300 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_312_12 : span (Z 4) 12 312 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_324_12 : span (Z 4) 12 324 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_336_12 : span (Z 4) 12 336 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_348_12 : span (Z 4) 12 348 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_360_12 : span (Z 4) 12 360 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_372_12 : span (Z 4) 12 372 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_384_12 : span (Z 4) 12 384 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_396_12 : span (Z 4) 12 396 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_408_12 : span (Z 4) 12 408 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_420_10 : span (Z 4) 10 420 = true := by decide +kernel
theorem j_4_0_24 : span (Z 4) 24 0 = true := @span_join (Z 4) 12 0 12 h_4_0_12 h_4_12_12
theorem j_4_24_24 : span (Z 4) 24 24 = true := @span_join (Z 4) 12 24 12 h_4_24_12 h_4_36_12
theorem j_4_48_24 : span (Z 4) 24 48 = true := @span_join (Z 4) 12 48 12 h_4_48_12 h_4_60_12
theorem j_4_72_24 : span (Z 4) 24 72 = true := @span_join (Z 4) 12 72 12 h_4_72_12 h_4_84_12
theorem j_4_96_24 : span (Z 4) 24 96 = true := @span_join (Z 4) 12 96 12 h_4_96_12 h_4_108_12
theorem j_4_120_24 : span (Z 4) 24 120 = true := @span_join (Z 4) 12 120 12 h_4_120_12 h_4_132_12
theorem j_4_144_24 : span (Z 4) 24 144 = true := @span_join (Z 4) 12 144 12 h_4_144_12 h_4_156_12
theorem j_4_168_24 : span (Z 4) 24 168 = true := @span_join (Z 4) 12 168 12 h_4_168_12 h_4_180_12
theorem j_4_192_24 : span (Z 4) 24 192 = true := @span_join (Z 4) 12 192 12 h_4_192_12 h_4_204_12
theorem j_4_216_24 : span (Z 4) 24 216 = true := @span_join (Z 4) 12 216 12 h_4_216_12 h_4_228_12
theorem j_4_240_24 : span (Z 4) 24 240 = true := @span_join (Z 4) 12 240 12 h_4_240_12 h_4_252_12
theorem j_4_264_24 : span (Z 4) 24 264 = true := @span_join (Z 4) 12 264 12 h_4_264_12 h_4_276_12
theorem j_4_288_24 : span (Z 4) 24 288 = true := @span_join (Z 4) 12 288 12 h_4_288_12 h_4_300_12
theorem j_4_312_24 : span (Z 4) 24 312 = true := @span_join (Z 4) 12 312 12 h_4_312_12 h_4_324_12
theorem j_4_336_24 : span (Z 4) 24 336 = true := @span_join (Z 4) 12 336 12 h_4_336_12 h_4_348_12
theorem j_4_360_24 : span (Z 4) 24 360 = true := @span_join (Z 4) 12 360 12 h_4_360_12 h_4_372_12
theorem j_4_384_24 : span (Z 4) 24 384 = true := @span_join (Z 4) 12 384 12 h_4_384_12 h_4_396_12
theorem j_4_408_22 : span (Z 4) 22 408 = true := @span_join (Z 4) 12 408 10 h_4_408_12 h_4_420_10
theorem j_4_0_48 : span (Z 4) 48 0 = true := @span_join (Z 4) 24 0 24 j_4_0_24 j_4_24_24
theorem j_4_48_48 : span (Z 4) 48 48 = true := @span_join (Z 4) 24 48 24 j_4_48_24 j_4_72_24
theorem j_4_96_48 : span (Z 4) 48 96 = true := @span_join (Z 4) 24 96 24 j_4_96_24 j_4_120_24
theorem j_4_144_48 : span (Z 4) 48 144 = true := @span_join (Z 4) 24 144 24 j_4_144_24 j_4_168_24
theorem j_4_192_48 : span (Z 4) 48 192 = true := @span_join (Z 4) 24 192 24 j_4_192_24 j_4_216_24
theorem j_4_240_48 : span (Z 4) 48 240 = true := @span_join (Z 4) 24 240 24 j_4_240_24 j_4_264_24
theorem j_4_288_48 : span (Z 4) 48 288 = true := @span_join (Z 4) 24 288 24 j_4_288_24 j_4_312_24
theorem j_4_336_48 : span (Z 4) 48 336 = true := @span_join (Z 4) 24 336 24 j_4_336_24 j_4_360_24
theorem j_4_384_46 : span (Z 4) 46 384 = true := @span_join (Z 4) 24 384 22 j_4_384_24 j_4_408_22
theorem j_4_0_96 : span (Z 4) 96 0 = true := @span_join (Z 4) 48 0 48 j_4_0_48 j_4_48_48
theorem j_4_96_96 : span (Z 4) 96 96 = true := @span_join (Z 4) 48 96 48 j_4_96_48 j_4_144_48
theorem j_4_192_96 : span (Z 4) 96 192 = true := @span_join (Z 4) 48 192 48 j_4_192_48 j_4_240_48
theorem j_4_288_96 : span (Z 4) 96 288 = true := @span_join (Z 4) 48 288 48 j_4_288_48 j_4_336_48
theorem j_4_0_192 : span (Z 4) 192 0 = true := @span_join (Z 4) 96 0 96 j_4_0_96 j_4_96_96
theorem j_4_192_192 : span (Z 4) 192 192 = true := @span_join (Z 4) 96 192 96 j_4_192_96 j_4_288_96
theorem j_4_0_384 : span (Z 4) 384 0 = true := @span_join (Z 4) 192 0 192 j_4_0_192 j_4_192_192
theorem j_4_0_430 : span (Z 4) 430 0 = true := @span_join (Z 4) 384 0 46 j_4_0_384 j_4_384_46
theorem z_4 : span (Z 4) 430 0 = true := j_4_0_430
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
set_option maxRecDepth 1000000 in
theorem h_5_384_12 : span (Z 5) 12 384 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_396_12 : span (Z 5) 12 396 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_408_12 : span (Z 5) 12 408 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_420_12 : span (Z 5) 12 420 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_432_12 : span (Z 5) 12 432 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_444_12 : span (Z 5) 12 444 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_456_12 : span (Z 5) 12 456 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_468_12 : span (Z 5) 12 468 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_480_12 : span (Z 5) 12 480 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_492_12 : span (Z 5) 12 492 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_504_12 : span (Z 5) 12 504 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_516_12 : span (Z 5) 12 516 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_528_12 : span (Z 5) 12 528 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_540_12 : span (Z 5) 12 540 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_552_12 : span (Z 5) 12 552 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_564_12 : span (Z 5) 12 564 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_576_12 : span (Z 5) 12 576 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_588_12 : span (Z 5) 12 588 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_600_12 : span (Z 5) 12 600 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_612_12 : span (Z 5) 12 612 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_624_12 : span (Z 5) 12 624 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_636_12 : span (Z 5) 12 636 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_648_12 : span (Z 5) 12 648 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_660_12 : span (Z 5) 12 660 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_672_12 : span (Z 5) 12 672 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_684_12 : span (Z 5) 12 684 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_696_12 : span (Z 5) 12 696 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_708_12 : span (Z 5) 12 708 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_720_12 : span (Z 5) 12 720 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_732_12 : span (Z 5) 12 732 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_744_12 : span (Z 5) 12 744 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_756_12 : span (Z 5) 12 756 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_768_12 : span (Z 5) 12 768 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_780_12 : span (Z 5) 12 780 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_792_12 : span (Z 5) 12 792 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_804_12 : span (Z 5) 12 804 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_816_12 : span (Z 5) 12 816 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_828_12 : span (Z 5) 12 828 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_840_12 : span (Z 5) 12 840 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_852_12 : span (Z 5) 12 852 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_864_12 : span (Z 5) 12 864 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_876_12 : span (Z 5) 12 876 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_888_12 : span (Z 5) 12 888 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_900_12 : span (Z 5) 12 900 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_912_12 : span (Z 5) 12 912 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_924_12 : span (Z 5) 12 924 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_936_12 : span (Z 5) 12 936 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_948_12 : span (Z 5) 12 948 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_960_12 : span (Z 5) 12 960 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_972_12 : span (Z 5) 12 972 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_984_12 : span (Z 5) 12 984 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_996_12 : span (Z 5) 12 996 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1008_12 : span (Z 5) 12 1008 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1020_9 : span (Z 5) 9 1020 = true := by decide +kernel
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
theorem j_5_384_24 : span (Z 5) 24 384 = true := @span_join (Z 5) 12 384 12 h_5_384_12 h_5_396_12
theorem j_5_408_24 : span (Z 5) 24 408 = true := @span_join (Z 5) 12 408 12 h_5_408_12 h_5_420_12
theorem j_5_432_24 : span (Z 5) 24 432 = true := @span_join (Z 5) 12 432 12 h_5_432_12 h_5_444_12
theorem j_5_456_24 : span (Z 5) 24 456 = true := @span_join (Z 5) 12 456 12 h_5_456_12 h_5_468_12
theorem j_5_480_24 : span (Z 5) 24 480 = true := @span_join (Z 5) 12 480 12 h_5_480_12 h_5_492_12
theorem j_5_504_24 : span (Z 5) 24 504 = true := @span_join (Z 5) 12 504 12 h_5_504_12 h_5_516_12
theorem j_5_528_24 : span (Z 5) 24 528 = true := @span_join (Z 5) 12 528 12 h_5_528_12 h_5_540_12
theorem j_5_552_24 : span (Z 5) 24 552 = true := @span_join (Z 5) 12 552 12 h_5_552_12 h_5_564_12
theorem j_5_576_24 : span (Z 5) 24 576 = true := @span_join (Z 5) 12 576 12 h_5_576_12 h_5_588_12
theorem j_5_600_24 : span (Z 5) 24 600 = true := @span_join (Z 5) 12 600 12 h_5_600_12 h_5_612_12
theorem j_5_624_24 : span (Z 5) 24 624 = true := @span_join (Z 5) 12 624 12 h_5_624_12 h_5_636_12
theorem j_5_648_24 : span (Z 5) 24 648 = true := @span_join (Z 5) 12 648 12 h_5_648_12 h_5_660_12
theorem j_5_672_24 : span (Z 5) 24 672 = true := @span_join (Z 5) 12 672 12 h_5_672_12 h_5_684_12
theorem j_5_696_24 : span (Z 5) 24 696 = true := @span_join (Z 5) 12 696 12 h_5_696_12 h_5_708_12
theorem j_5_720_24 : span (Z 5) 24 720 = true := @span_join (Z 5) 12 720 12 h_5_720_12 h_5_732_12
theorem j_5_744_24 : span (Z 5) 24 744 = true := @span_join (Z 5) 12 744 12 h_5_744_12 h_5_756_12
theorem j_5_768_24 : span (Z 5) 24 768 = true := @span_join (Z 5) 12 768 12 h_5_768_12 h_5_780_12
theorem j_5_792_24 : span (Z 5) 24 792 = true := @span_join (Z 5) 12 792 12 h_5_792_12 h_5_804_12
theorem j_5_816_24 : span (Z 5) 24 816 = true := @span_join (Z 5) 12 816 12 h_5_816_12 h_5_828_12
theorem j_5_840_24 : span (Z 5) 24 840 = true := @span_join (Z 5) 12 840 12 h_5_840_12 h_5_852_12
theorem j_5_864_24 : span (Z 5) 24 864 = true := @span_join (Z 5) 12 864 12 h_5_864_12 h_5_876_12
theorem j_5_888_24 : span (Z 5) 24 888 = true := @span_join (Z 5) 12 888 12 h_5_888_12 h_5_900_12
theorem j_5_912_24 : span (Z 5) 24 912 = true := @span_join (Z 5) 12 912 12 h_5_912_12 h_5_924_12
theorem j_5_936_24 : span (Z 5) 24 936 = true := @span_join (Z 5) 12 936 12 h_5_936_12 h_5_948_12
theorem j_5_960_24 : span (Z 5) 24 960 = true := @span_join (Z 5) 12 960 12 h_5_960_12 h_5_972_12
theorem j_5_984_24 : span (Z 5) 24 984 = true := @span_join (Z 5) 12 984 12 h_5_984_12 h_5_996_12
theorem j_5_1008_21 : span (Z 5) 21 1008 = true := @span_join (Z 5) 12 1008 9 h_5_1008_12 h_5_1020_9
theorem j_5_0_48 : span (Z 5) 48 0 = true := @span_join (Z 5) 24 0 24 j_5_0_24 j_5_24_24
theorem j_5_48_48 : span (Z 5) 48 48 = true := @span_join (Z 5) 24 48 24 j_5_48_24 j_5_72_24
theorem j_5_96_48 : span (Z 5) 48 96 = true := @span_join (Z 5) 24 96 24 j_5_96_24 j_5_120_24
theorem j_5_144_48 : span (Z 5) 48 144 = true := @span_join (Z 5) 24 144 24 j_5_144_24 j_5_168_24
theorem j_5_192_48 : span (Z 5) 48 192 = true := @span_join (Z 5) 24 192 24 j_5_192_24 j_5_216_24
theorem j_5_240_48 : span (Z 5) 48 240 = true := @span_join (Z 5) 24 240 24 j_5_240_24 j_5_264_24
theorem j_5_288_48 : span (Z 5) 48 288 = true := @span_join (Z 5) 24 288 24 j_5_288_24 j_5_312_24
theorem j_5_336_48 : span (Z 5) 48 336 = true := @span_join (Z 5) 24 336 24 j_5_336_24 j_5_360_24
theorem j_5_384_48 : span (Z 5) 48 384 = true := @span_join (Z 5) 24 384 24 j_5_384_24 j_5_408_24
theorem j_5_432_48 : span (Z 5) 48 432 = true := @span_join (Z 5) 24 432 24 j_5_432_24 j_5_456_24
theorem j_5_480_48 : span (Z 5) 48 480 = true := @span_join (Z 5) 24 480 24 j_5_480_24 j_5_504_24
theorem j_5_528_48 : span (Z 5) 48 528 = true := @span_join (Z 5) 24 528 24 j_5_528_24 j_5_552_24
theorem j_5_576_48 : span (Z 5) 48 576 = true := @span_join (Z 5) 24 576 24 j_5_576_24 j_5_600_24
theorem j_5_624_48 : span (Z 5) 48 624 = true := @span_join (Z 5) 24 624 24 j_5_624_24 j_5_648_24
theorem j_5_672_48 : span (Z 5) 48 672 = true := @span_join (Z 5) 24 672 24 j_5_672_24 j_5_696_24
theorem j_5_720_48 : span (Z 5) 48 720 = true := @span_join (Z 5) 24 720 24 j_5_720_24 j_5_744_24
theorem j_5_768_48 : span (Z 5) 48 768 = true := @span_join (Z 5) 24 768 24 j_5_768_24 j_5_792_24
theorem j_5_816_48 : span (Z 5) 48 816 = true := @span_join (Z 5) 24 816 24 j_5_816_24 j_5_840_24
theorem j_5_864_48 : span (Z 5) 48 864 = true := @span_join (Z 5) 24 864 24 j_5_864_24 j_5_888_24
theorem j_5_912_48 : span (Z 5) 48 912 = true := @span_join (Z 5) 24 912 24 j_5_912_24 j_5_936_24
theorem j_5_960_48 : span (Z 5) 48 960 = true := @span_join (Z 5) 24 960 24 j_5_960_24 j_5_984_24
theorem j_5_0_96 : span (Z 5) 96 0 = true := @span_join (Z 5) 48 0 48 j_5_0_48 j_5_48_48
theorem j_5_96_96 : span (Z 5) 96 96 = true := @span_join (Z 5) 48 96 48 j_5_96_48 j_5_144_48
theorem j_5_192_96 : span (Z 5) 96 192 = true := @span_join (Z 5) 48 192 48 j_5_192_48 j_5_240_48
theorem j_5_288_96 : span (Z 5) 96 288 = true := @span_join (Z 5) 48 288 48 j_5_288_48 j_5_336_48
theorem j_5_384_96 : span (Z 5) 96 384 = true := @span_join (Z 5) 48 384 48 j_5_384_48 j_5_432_48
theorem j_5_480_96 : span (Z 5) 96 480 = true := @span_join (Z 5) 48 480 48 j_5_480_48 j_5_528_48
theorem j_5_576_96 : span (Z 5) 96 576 = true := @span_join (Z 5) 48 576 48 j_5_576_48 j_5_624_48
theorem j_5_672_96 : span (Z 5) 96 672 = true := @span_join (Z 5) 48 672 48 j_5_672_48 j_5_720_48
theorem j_5_768_96 : span (Z 5) 96 768 = true := @span_join (Z 5) 48 768 48 j_5_768_48 j_5_816_48
theorem j_5_864_96 : span (Z 5) 96 864 = true := @span_join (Z 5) 48 864 48 j_5_864_48 j_5_912_48
theorem j_5_960_69 : span (Z 5) 69 960 = true := @span_join (Z 5) 48 960 21 j_5_960_48 j_5_1008_21
theorem j_5_0_192 : span (Z 5) 192 0 = true := @span_join (Z 5) 96 0 96 j_5_0_96 j_5_96_96
theorem j_5_192_192 : span (Z 5) 192 192 = true := @span_join (Z 5) 96 192 96 j_5_192_96 j_5_288_96
theorem j_5_384_192 : span (Z 5) 192 384 = true := @span_join (Z 5) 96 384 96 j_5_384_96 j_5_480_96
theorem j_5_576_192 : span (Z 5) 192 576 = true := @span_join (Z 5) 96 576 96 j_5_576_96 j_5_672_96
theorem j_5_768_192 : span (Z 5) 192 768 = true := @span_join (Z 5) 96 768 96 j_5_768_96 j_5_864_96
theorem j_5_0_384 : span (Z 5) 384 0 = true := @span_join (Z 5) 192 0 192 j_5_0_192 j_5_192_192
theorem j_5_384_384 : span (Z 5) 384 384 = true := @span_join (Z 5) 192 384 192 j_5_384_192 j_5_576_192
theorem j_5_768_261 : span (Z 5) 261 768 = true := @span_join (Z 5) 192 768 69 j_5_768_192 j_5_960_69
theorem j_5_0_768 : span (Z 5) 768 0 = true := @span_join (Z 5) 384 0 384 j_5_0_384 j_5_384_384
theorem j_5_0_1029 : span (Z 5) 1029 0 = true := @span_join (Z 5) 768 0 261 j_5_0_768 j_5_768_261
theorem z_5 : span (Z 5) 1029 0 = true := j_5_0_1029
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
theorem h_6_672_11 : span (Z 6) 11 672 = true := by decide +kernel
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
theorem j_6_0_96 : span (Z 6) 96 0 = true := @span_join (Z 6) 48 0 48 j_6_0_48 j_6_48_48
theorem j_6_96_96 : span (Z 6) 96 96 = true := @span_join (Z 6) 48 96 48 j_6_96_48 j_6_144_48
theorem j_6_192_96 : span (Z 6) 96 192 = true := @span_join (Z 6) 48 192 48 j_6_192_48 j_6_240_48
theorem j_6_288_96 : span (Z 6) 96 288 = true := @span_join (Z 6) 48 288 48 j_6_288_48 j_6_336_48
theorem j_6_384_96 : span (Z 6) 96 384 = true := @span_join (Z 6) 48 384 48 j_6_384_48 j_6_432_48
theorem j_6_480_96 : span (Z 6) 96 480 = true := @span_join (Z 6) 48 480 48 j_6_480_48 j_6_528_48
theorem j_6_576_96 : span (Z 6) 96 576 = true := @span_join (Z 6) 48 576 48 j_6_576_48 j_6_624_48
theorem j_6_0_192 : span (Z 6) 192 0 = true := @span_join (Z 6) 96 0 96 j_6_0_96 j_6_96_96
theorem j_6_192_192 : span (Z 6) 192 192 = true := @span_join (Z 6) 96 192 96 j_6_192_96 j_6_288_96
theorem j_6_384_192 : span (Z 6) 192 384 = true := @span_join (Z 6) 96 384 96 j_6_384_96 j_6_480_96
theorem j_6_576_107 : span (Z 6) 107 576 = true := @span_join (Z 6) 96 576 11 j_6_576_96 h_6_672_11
theorem j_6_0_384 : span (Z 6) 384 0 = true := @span_join (Z 6) 192 0 192 j_6_0_192 j_6_192_192
theorem j_6_384_299 : span (Z 6) 299 384 = true := @span_join (Z 6) 192 384 107 j_6_384_192 j_6_576_107
theorem j_6_0_683 : span (Z 6) 683 0 = true := @span_join (Z 6) 384 0 299 j_6_0_384 j_6_384_299
theorem z_6 : span (Z 6) 683 0 = true := j_6_0_683
set_option maxRecDepth 1000000 in
theorem h_7_0_12 : span (Z 7) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_12_12 : span (Z 7) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_24_12 : span (Z 7) 12 24 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_36_12 : span (Z 7) 12 36 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_48_6 : span (Z 7) 6 48 = true := by decide +kernel
theorem j_7_0_24 : span (Z 7) 24 0 = true := @span_join (Z 7) 12 0 12 h_7_0_12 h_7_12_12
theorem j_7_24_24 : span (Z 7) 24 24 = true := @span_join (Z 7) 12 24 12 h_7_24_12 h_7_36_12
theorem j_7_0_48 : span (Z 7) 48 0 = true := @span_join (Z 7) 24 0 24 j_7_0_24 j_7_24_24
theorem j_7_0_54 : span (Z 7) 54 0 = true := @span_join (Z 7) 48 0 6 j_7_0_48 h_7_48_6
theorem z_7 : span (Z 7) 54 0 = true := j_7_0_54
set_option maxRecDepth 1000000 in
theorem h_8_0_1 : span (Z 8) 1 0 = true := by decide +kernel
theorem z_8 : span (Z 8) 1 0 = true := h_8_0_1

set_option maxRecDepth 1000000 in
theorem lower : ∀ t : ℕ, HasCircuitSize 6 fT t → 9 ≤ t := by
  refine prove_base 6 943 8 fT rowsT xsT poolT NN NB HB HT PT
    ⟨fun i => (0 : ℕ).testBit i.val, fun i => (3 : ℕ).testBit i.val, by decide +kernel⟩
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
    )

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 10]⟩], 14⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368774315436591240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_79030__k9

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_79030__k9 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368774315436591240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368774315436591240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_79030__k9.upper, PEqualNP.Outside.V_meta_79030__k9.lower⟩
