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
namespace PEqualNP.Outside.V_meta_95119__k10
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (0x1357135713575777) 64) 0x1357577713575777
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
def rowsT : List ℕ := [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 14, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 46, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 69, 70, 72, 73, 74, 76, 78, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 14, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 46, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 69, 70, 72, 73, 74, 76, 78, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 14, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 46, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 69, 70, 72, 73, 74, 76, 78, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 14, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 46, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 69, 70, 72, 73, 74, 76, 78, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 14, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 46, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 69, 70, 72, 73, 74, 76, 78, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 14, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 46, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 69, 70, 72, 73, 74, 76, 78, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 14, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 46, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 69, 70, 72, 73, 74, 76, 78, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 14, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 46, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 69, 70, 72, 73, 74, 76, 78, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 14, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 46, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 69, 70, 72, 73, 74, 76, 78, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 14, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 46, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 69, 70, 72, 73, 74, 76, 78, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 14, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 46, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 69, 70, 72, 73, 74, 76, 78, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 14, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 46, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 69, 70, 72, 73, 74, 76, 78, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 14, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 46, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 69, 70, 72, 73, 74, 76, 78, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 14, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 46, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 69, 70, 72, 73, 74, 76, 78, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 14, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 46, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 69, 70, 72, 73, 74, 76, 78, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 14, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 46, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 69, 70, 72, 73, 74, 76, 78, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 14, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 46, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 69, 70, 72, 73, 74, 76, 78, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 14, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 46, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 69, 70, 72, 73, 74, 76, 78, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 14, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 46, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 69, 70, 72, 73, 74, 76, 78, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 14, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 46, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 69, 70, 72, 73, 74, 76, 78, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 14, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 46, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 69, 70, 72, 73, 74, 76, 78, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 14, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 46, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 69, 70, 72, 73, 74, 76, 78, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 14, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 46, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 69, 70, 72, 73, 74, 76, 78, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 14, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 46, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 69, 70, 72, 73, 74, 76, 78, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 14, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 46, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 69, 70, 72, 73, 74, 76, 78, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 14, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 46, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 69, 70, 72, 73, 74, 76, 78, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 14, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 46, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 69, 70, 72, 73, 74, 76, 78, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 14, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 46, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 69, 70, 72, 73, 74, 76, 78, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 14, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 46, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 69, 70, 72, 73, 74, 76, 78, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 14, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 46, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 69, 70, 72, 73, 74, 76, 78, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 14, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 46, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 69, 70, 72, 73, 74, 76, 78, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 14, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 46, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 69, 70, 72, 73, 74, 76, 78, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 14, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 46, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 69, 70, 72, 73, 74, 76, 78, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 14, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 46, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 69, 70, 72, 73, 74, 76, 78, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 14, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 46, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 69, 70, 72, 73, 74, 76, 78, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 14, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 46, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 69, 70, 72, 73, 74, 76, 78, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 14, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 46, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 69, 70, 72, 73, 74, 76, 78, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 14, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 46, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 69, 70, 72, 73, 74, 76, 78, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 14, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 46, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 69, 70, 72, 73, 74, 76, 78, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 14, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 46, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 69, 70, 72, 73, 74, 76, 78, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 14, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 46, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 69, 70, 72, 73, 74, 76, 78, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 14, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 46, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 69, 70, 72, 73, 74, 76, 78, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 14, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 46, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 69, 70, 72, 73, 74, 76, 78, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 14, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 46, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 69, 70, 72, 73, 74, 76, 78, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 14, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 46, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 69, 70, 72, 73, 74, 76, 78, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 14, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 46, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 69, 70, 72, 73, 74, 76, 78, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 14, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 46, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 69, 70, 72, 73, 74, 76, 78, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 14, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 46, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 69, 70, 72, 73, 74, 76, 78, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 14, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 46, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 69, 70, 72, 73, 74, 76, 78, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 14, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 46, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 69, 70, 72, 73, 74, 76, 78, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 14, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 46, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 69, 70, 72, 73, 74, 76, 78, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 14, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 46, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 69, 70, 72, 73, 74, 76, 78, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 14, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 46, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 69, 70, 72, 73, 74, 76, 78, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 14, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 46, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 69, 70, 72, 73, 74, 76, 78, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 124, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 14, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 46, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 69, 70, 72, 73, 74, 76, 78, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 124]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0x10909084, 0x9210924212484848, 0x4249084921092424, 0x2421248424908492, 0x1212109242124842, 0x4909090849210924, 0x2124848484249084, 0x9210924242421248, 0x4249084921212109, 0x2421248424909090, 0x8492109242124848, 0x4842490849210924, 0x2424212484249084, 0x9212121092421248, 0x4249090908492109, 0x2421248484842490, 0x8492109242424212, 0x4842490849212121, 0x924212484249090, 0x9084921092421248, 0x4848424908492109, 0x2424242124842490, 0x8492121210924212, 0x4842490909084921, 0x924212484848424, 0x9084921092424242, 0x1248424908492121, 0x2109242124842490, 0x9090849210924212, 0x4848484249084921, 0x924242421248424, 0x9084921212109242, 0x1248424909090849, 0x2109242124848484, 0x2490849210924242, 0x4212484249084921, 0x2121092421248424, 0x9090908492109242, 0x1248484842490849, 0x2109242424212484, 0x2490849212121092, 0x4212484249090908, 0x4921092421248484, 0x8424908492109242, 0x4242124842490849, 0x2121210924212484, 0x2490909084921092, 0x4212484848424908, 0x4921092424242124, 0x8424908492121210, 0x9242124842490909, 0x849210924212484, 0x8484249084921092, 0x4242421248424908, 0x4921212109242124, 0x8424909090849210, 0x9242124848484249, 0x849210924242421, 0x2484249084921212, 0x1092421248424909, 0x908492109242124, 0x8484842490849210, 0x9242424212484249, 0x8497fffffffffff, 0xffffffc000000000, 0x1fffffff, 0xffffffffffffffff, 0xfffffffffffff800, 0x3, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffc0000000, 0x1fffff, 0xffffffffffffffff, 0xfffffffffffffff8, 0x0, 0x3ffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffc00000, 0x1fff, 0xffffffffffffffff, 0xffffffffffffffff, 0xf800000000000000, 0x3ffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffe00000000, 0xffffff, 0xffffffffffffffff, 0xffffffffffffffc0, 0x0, 0x1fffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffff00000000000, 0x7ffffffff, 0xffffffffffffffff, 0xfffffffffffe0000, 0xff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff], fw [0x5050529, 0x20a52414a4828282, 0x949052920a524141, 0x414a482949052920, 0xa0a0a52414a48294, 0x90505052920a5241, 0x4a48282829490529, 0x20a524141414a482, 0x949052920a0a0a52, 0x414a482949050505, 0x2920a52414a48282, 0x82949052920a5241, 0x41414a4829490529, 0x20a0a0a52414a482, 0x9490505052920a52, 0x414a482828294905, 0x2920a524141414a4, 0x82949052920a0a0a, 0x52414a4829490505, 0x52920a52414a482, 0x8282949052920a52, 0x4141414a48294905, 0x2920a0a0a52414a4, 0x829490505052920a, 0x52414a4828282949, 0x52920a524141414, 0xa482949052920a0a, 0xa52414a48294905, 0x5052920a52414a4, 0x828282949052920a, 0x524141414a482949, 0x52920a0a0a52414, 0xa482949050505292, 0xa52414a48282829, 0x49052920a5241414, 0x14a482949052920a, 0xa0a52414a482949, 0x505052920a52414, 0xa482828294905292, 0xa524141414a4829, 0x49052920a0a0a524, 0x14a4829490505052, 0x920a52414a482828, 0x2949052920a52414, 0x1414a48294905292, 0xa0a0a52414a4829, 0x490505052920a524, 0x14a4828282949052, 0x920a524141414a48, 0x2949052920a0a0a5, 0x2414a48294905050, 0x52920a52414a4828, 0x282949052920a524, 0x141414a482949052, 0x920a0a0a52414a48, 0x29490505052920a5, 0x2414a48282829490, 0x52920a524141414a, 0x482949052920a0a0, 0xa52414a482949050, 0x5052920a52414a48, 0x28282949052920a5, 0x24141414a4829490, 0x52927fffffffffff, 0xffffffffffffffff, 0xffffffffe0000000, 0xfffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfe00000000000000, 0xffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffe00000, 0xfff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffe000000000000, 0xffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffe000, 0xf, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffe0000000000, 0xffffffff, 0xffffffffffffffff, 0xffffffffffffc000, 0x1f, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffff000000, 0x7fff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfff0000000000000, 0x7ffffffffff, 0xffffffffffffffff, 0xfffffffffe000000, 0xffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffff800000000, 0x3ffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0x8000000000000000, 0x3fffffffffffff, 0xffffffffffffffff, 0xfffffff000000000, 0x7ffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff], fw [0x26262631, 0xc4c63898c7131313, 0x18e2631c4c638989, 0x898c71318e2631c4, 0xc4c4c63898c71318, 0xe26262631c4c6389, 0x8c713131318e2631, 0xc4c638989898c713, 0x18e2631c4c4c4c63, 0x898c71318e262626, 0x31c4c63898c71313, 0x1318e2631c4c6389, 0x89898c71318e2631, 0xc4c4c4c63898c713, 0x18e26262631c4c63, 0x898c713131318e26, 0x31c4c638989898c7, 0x1318e2631c4c4c4c, 0x63898c71318e2626, 0x2631c4c63898c713, 0x131318e2631c4c63, 0x8989898c71318e26, 0x31c4c4c4c63898c7, 0x1318e26262631c4c, 0x63898c713131318e, 0x2631c4c638989898, 0xc71318e2631c4c4c, 0x4c63898c71318e26, 0x262631c4c63898c7, 0x13131318e2631c4c, 0x638989898c71318e, 0x2631c4c4c4c63898, 0xc71318e26262631c, 0x4c63898c71313131, 0x8e2631c4c6389898, 0x98c71318e2631c4c, 0x4c4c63898c71318e, 0x26262631c4c63898, 0xc713131318e2631c, 0x4c638989898c7131, 0x8e2631c4c4c4c638, 0x98c71318e2626263, 0x1c4c63898c713131, 0x318e2631c4c63898, 0x9898c71318e2631c, 0x4c4c4c63898c7131, 0x8e26262631c4c638, 0x98c713131318e263, 0x1c4c638989898c71, 0x318e2631c4c4c4c6, 0x3898c71318e26262, 0x631c4c63898c7131, 0x31318e2631c4c638, 0x989898c71318e263, 0x1c4c4c4c63898c71, 0x318e26262631c4c6, 0x3898c713131318e2, 0x631c4c638989898c, 0x71318e2631c4c4c4, 0xc63898c71318e262, 0x62631c4c63898c71, 0x3131318e2631c4c6, 0x38989898c71318e2, 0x631c7fffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffff00000, 0x0, 0x3, 0xffffffffffffffff, 0xffffffffffffffff, 0xffff000000000000, 0x7fffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffff000, 0x0, 0x0, 0x3ffffffffffffff, 0xffffffffffffffff, 0xffffff0000000000, 0x7fffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffffff0, 0x0, 0x0, 0x3ffffffffffff, 0xffffffffffffffff, 0xffffffff00000000, 0x7fffff, 0xffffffffffffffff, 0xffffffffffffffe0, 0x0, 0xfffffffffffffff, 0xfff8000000000000, 0x3ffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffff8000, 0x0, 0x0, 0x1fffffffffffffff, 0xffffffffffffffff, 0xfffff80000000000, 0x3ffffffff, 0xffffffffffffffff, 0xffffffffffff0000, 0x7f, 0xffffffffffffffff, 0xc000000000000000, 0x1fffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffc000000, 0x0, 0xff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffc0000000000000, 0x1fffffffffff, 0xffffffffffffffff, 0xfffffffff8000000, 0x3ffff, 0xfffffffffffffe00, 0x0], fw [0x3838383e, 0x707c0e0f81c1c1c, 0x1f0383e0707c0e0e, 0xe0f81c1f0383e07, 0x70707c0e0f81c1f, 0x3838383e0707c0e, 0xf81c1c1c1f0383e, 0x707c0e0e0e0f81c, 0x1f0383e07070707c, 0xe0f81c1f0383838, 0x3e0707c0e0f81c1c, 0x1c1f0383e0707c0e, 0xe0e0f81c1f0383e, 0x7070707c0e0f81c, 0x1f03838383e0707c, 0xe0f81c1c1c1f038, 0x3e0707c0e0e0e0f8, 0x1c1f0383e0707070, 0x7c0e0f81c1f03838, 0x383e0707c0e0f81c, 0x1c1c1f0383e0707c, 0xe0e0e0f81c1f038, 0x3e07070707c0e0f8, 0x1c1f03838383e070, 0x7c0e0f81c1c1c1f0, 0x383e0707c0e0e0e0, 0xf81c1f0383e07070, 0x707c0e0f81c1f038, 0x38383e0707c0e0f8, 0x1c1c1c1f0383e070, 0x7c0e0e0e0f81c1f0, 0x383e07070707c0e0, 0xf81c1f03838383e0, 0x707c0e0f81c1c1c1, 0xf0383e0707c0e0e0, 0xe0f81c1f0383e070, 0x70707c0e0f81c1f0, 0x3838383e0707c0e0, 0xf81c1c1c1f0383e0, 0x707c0e0e0e0f81c1, 0xf0383e07070707c0, 0xe0f81c1f03838383, 0xe0707c0e0f81c1c1, 0xc1f0383e0707c0e0, 0xe0e0f81c1f0383e0, 0x7070707c0e0f81c1, 0xf03838383e0707c0, 0xe0f81c1c1c1f0383, 0xe0707c0e0e0e0f81, 0xc1f0383e07070707, 0xc0e0f81c1f038383, 0x83e0707c0e0f81c1, 0xc1c1f0383e0707c0, 0xe0e0e0f81c1f0383, 0xe07070707c0e0f81, 0xc1f03838383e0707, 0xc0e0f81c1c1c1f03, 0x83e0707c0e0e0e0f, 0x81c1f0383e070707, 0x7c0e0f81c1f0383, 0x8383e0707c0e0f81, 0xc1c1c1f0383e0707, 0xc0e0e0e0f81c1f03, 0x83e07fffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffffffc, 0x0, 0x0, 0x0, 0x7fffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfc00000000000000, 0x0, 0x0, 0x7fffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffc000000000000, 0x0, 0x0, 0x7fffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xf000000000000000, 0x0, 0x3ffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xe000000000000000, 0x0, 0x0, 0x3ffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffff80, 0x0, 0x0, 0x1fffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffff00, 0x0, 0x0, 0x0, 0x1fffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffc0000, 0x0, 0x0], fw [0x3fc03fc0, 0x7f800ff001fe01f, 0xe003fc007f800ff0, 0xff001fe003fc007, 0xf807f800ff001fe0, 0x3fc03fc007f800f, 0xf001fe01fe003fc0, 0x7f800ff00ff001f, 0xe003fc007f807f80, 0xff001fe003fc03f, 0xc007f800ff001fe0, 0x1fe003fc007f800f, 0xf00ff001fe003fc0, 0x7f807f800ff001f, 0xe003fc03fc007f80, 0xff001fe01fe003f, 0xc007f800ff00ff00, 0x1fe003fc007f807f, 0x800ff001fe003fc0, 0x3fc007f800ff001f, 0xe01fe003fc007f80, 0xff00ff001fe003f, 0xc007f807f800ff00, 0x1fe003fc03fc007f, 0x800ff001fe01fe00, 0x3fc007f800ff00ff, 0x1fe003fc007f80, 0x7f800ff001fe003f, 0xc03fc007f800ff00, 0x1fe01fe003fc007f, 0x800ff00ff001fe00, 0x3fc007f807f800ff, 0x1fe003fc03fc00, 0x7f800ff001fe01fe, 0x3fc007f800ff00, 0xff001fe003fc007f, 0x807f800ff001fe00, 0x3fc03fc007f800ff, 0x1fe01fe003fc00, 0x7f800ff00ff001fe, 0x3fc007f807f800, 0xff001fe003fc03fc, 0x7f800ff001fe01, 0xfe003fc007f800ff, 0xff001fe003fc00, 0x7f807f800ff001fe, 0x3fc03fc007f800, 0xff001fe01fe003fc, 0x7f800ff00ff001, 0xfe003fc007f807f8, 0xff001fe003fc03, 0xfc007f800ff001fe, 0x1fe003fc007f800, 0xff00ff001fe003fc, 0x7f807f800ff001, 0xfe003fc03fc007f8, 0xff001fe01fe003, 0xfc007f800ff00ff0, 0x1fe003fc007f807, 0xf800ff001fe003fc, 0x3fc007f800ff001, 0xfe01fe003fc007f8, 0xff00ff001fe003, 0xfc007fffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffff8000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x7fffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffff800000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x3ffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffc00000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1fffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffe00000000000, 0x0, 0x0, 0x0, 0x0, 0x0], fw [0x3fffc000, 0x7ffff00001fffe0, 0x3ffff80000fff, 0xf00001ffffc00007, 0xfff80000ffffe000, 0x3fffc00007ffff0, 0x1fffe00003fff, 0xf80000ffff00001f, 0xfffc00007fff8000, 0xffffe00003fffc0, 0x7ffff00001fff, 0xe00003ffff80000f, 0xfff00001ffffc000, 0x7fff80000ffffe0, 0x3fffc00007fff, 0xf00001fffe00003f, 0xfff80000ffff0000, 0x1ffffc00007fff80, 0xffffe00003fff, 0xc00007ffff00001f, 0xffe00003ffff8000, 0xffff00001ffffc0, 0x7fff80000ffff, 0xe00003fffc00007f, 0xfff00001fffe0000, 0x3ffff80000ffff00, 0x1ffffc00007fff, 0x80000ffffe00003f, 0xffc00007ffff0000, 0x1fffe00003ffff80, 0xffff00001ffff, 0xc00007fff80000ff, 0xffe00003fffc0000, 0x7ffff00001fffe00, 0x3ffff80000ffff, 0x1ffffc00007f, 0xff80000ffffe0000, 0x3fffc00007ffff00, 0x1fffe00003ffff, 0x80000ffff00001ff, 0xffc00007fff80000, 0xffffe00003fffc00, 0x7ffff00001fffe, 0x3ffff80000ff, 0xff00001ffffc0000, 0x7fff80000ffffe00, 0x3fffc00007ffff, 0x1fffe00003ff, 0xff80000ffff00001, 0xffffc00007fff800, 0xffffe00003fffc, 0x7ffff00001ff, 0xfe00003ffff80000, 0xffff00001ffffc00, 0x7fff80000ffffe, 0x3fffc00007ff, 0xff00001fffe00003, 0xffff80000ffff000, 0x1ffffc00007fff8, 0xffffe00003ff, 0xfc00007ffff00001, 0xfffe00003ffff800, 0xffff00001ffffc, 0x7fffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffff80000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x3ffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffe0000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0], fw [0x3fffffff, 0xf8000000001fffff, 0xfffc000000000fff, 0xfffffe0000000007, 0xffffffff00000000, 0x3ffffffff800000, 0x1ffffffffc000, 0xffffffffe0, 0x7fffffff, 0xf0000000003fffff, 0xfff8000000001fff, 0xfffffc000000000f, 0xfffffffe00000000, 0x7ffffffff000000, 0x3ffffffff8000, 0x1ffffffffc0, 0xffffffff, 0xe0000000007fffff, 0xfff0000000003fff, 0xfffff8000000001f, 0xfffffffc00000000, 0xffffffffe000000, 0x7ffffffff0000, 0x3ffffffff80, 0x1ffffffff, 0xc000000000ffffff, 0xffe0000000007fff, 0xfffff0000000003f, 0xfffffff800000000, 0x1ffffffffc000000, 0xffffffffe0000, 0x7ffffffff00, 0x3ffffffff, 0x8000000001ffffff, 0xffc000000000ffff, 0xffffe0000000007f, 0xfffffff000000000, 0x3ffffffff8000000, 0x1ffffffffc0000, 0xffffffffe00, 0x7ffffffff, 0x3ffffff, 0xff8000000001ffff, 0xffffc000000000ff, 0xffffffe000000000, 0x7ffffffff0000000, 0x3ffffffff80000, 0x1ffffffffc00, 0xffffffffe, 0x7ffffff, 0xff0000000003ffff, 0xffff8000000001ff, 0xffffffc000000000, 0xffffffffe0000000, 0x7ffffffff00000, 0x3ffffffff800, 0x1ffffffffc, 0xfffffff, 0xfe0000000007ffff, 0xffff0000000003ff, 0xffffff8000000001, 0xffffffffc0000000, 0xffffffffe00000, 0x7fffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffc0000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]]
def NN : ℕ → ℕ
  | 4 => 11
  | 5 => 104
  | 6 => 263
  | 7 => 258
  | 8 => 71
  | 9 => 1
  | _ => 0
def HTl4 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffc257c5d7, 0x7978b75674553464, 0x6e52d10967d184a4, 0x5cb262255786290a, 0x25bb4d7121a67c43, 0x1fa9417a0256cbba]]
def HTl5 : List ℕ := [fw [0x845f516081e29a9a, 0x7ca0998f7bdc7976, 0x7b888e2c795fcafa, 0x79396b13785d02c6, 0x771a358674ec49bf, 0x72b81eae67d184a4, 0x6677bc4262c38001, 0x626cc3145e9d68b5, 0x5d70dbd35d380f7b, 0x5a8ed4f3590d523d, 0x5290e4744ee1492c, 0x4cd9a12c46cf9bc8, 0x430e1f93429f2370, 0x4174d98d3bf33f47, 0x3bd944ed3a4c2ff3, 0x39bb9e8035ff40aa, 0x35bb53e932653cfd, 0x30a1e77b2f7df445, 0x2f64fdaf2cc6e4fd, 0x2a8fdb84293eaee9, 0x277903a626920212, 0x25e468f124580df8, 0x243f176223e631dc, 0x1e5221ab1dd6c193, 0x1dbdcafd1aee4c51, 0x1abe82a41a36b16a, 0x143d363f0f740f38, 0xf10cb1d0d8b65f9, 0xd3d65c40c0367f6, 0x88f7eb808768822, 0x76440ad066b24dd, 0x21d0a39004cdb0f], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfef5f35ffda37555, 0xf6689d49f04c5e95, 0xefc3b417ed67bd0d, 0xe3e7d677e241d6c0, 0xdec45385de8599ad, 0xdbc08a5bdba793c5, 0xd5ae7e64d240a3c5, 0xd226ff07cf886df8, 0xcf39dac6cd3e5fe1, 0xcb72e8a6c6794780, 0xc60daeebc5e1ddad, 0xc3cd5c37c34f3d21, 0xbeb6d0c2b85c08a4, 0xb40e88c4b36e7ed2, 0xb30efa88afd7c2ca, 0xadeeaf58ab75932f, 0xa6cacb72a63a53f3, 0xa5286ce6a3523830, 0x902a6c928ebc9d07, 0x8ac731e7879a23e2]]
def HTl6 : List ℕ := [fw [0x30e866a63050fcd3, 0x301b9cd72f7df445, 0x2f2be7a42ecccbe6, 0x2e3c7b5d2d502475, 0x2d2fea952cd83cff, 0x2cc090912cb97f4f, 0x2af186ae2ad89018, 0x2ab4a7d42925efe8, 0x292093db27fd8e80, 0x27672be024d45705, 0x24580df8230dafda, 0x2157fb5a214074a9, 0x1ffae3cc1f632b71, 0x1f3993301ddd9df8, 0x1dd6c1931dcfd617, 0x1dbdcafd1c7cf931, 0x1a5aa9421a46e1f0, 0x19fce5631917bef5, 0x18c8bcf0185dce7e, 0x181c494717413dec, 0x171eda3916e23294, 0x161f7a9c15aa43d3, 0x143d363f143153fe, 0x129e51671151bee7, 0x1139ea9810a97319, 0xf128f2c0ef99896, 0xdc157560cbf6bad, 0xaba8f3409e666be, 0x88f7eb806a3565c, 0x6527fdd057903d8, 0x39faee803817a15, 0x293f45800c7f32a], fw [0x7c9d336d7bbaf865, 0x7ae283407a6ce290, 0x7a5a2a9476728717, 0x7419e49672fe9dd9, 0x72e5a74372b81eae, 0x71d35fce715e564c, 0x709512187088aa8a, 0x6e7c394c6d195efb, 0x6ce0f7986c8c295a, 0x6afea7d16a3ef6e0, 0x6a13c5b36a06ef1b, 0x69facf1d69651285, 0x6824f21c66afe419, 0x6683a4e063f3ec47, 0x63645ccd607a3a5f, 0x5fd8c1845f217426, 0x5f109a375abb7dbb, 0x5aaab6ed5957751f, 0x593e7e8957d6dc33, 0x5616d9aa55f463e4, 0x55a5d44854e5ae2c, 0x54cc82d853dfdc6a, 0x4fbde9cb4df4b99d, 0x4a5525bb46d9d951, 0x463a8c53462fa981, 0x4616b2eb45151d6f, 0x4508dbb944103244, 0x3daf17d23d4bd707, 0x3c98b9603c961e2d, 0x3ab14c1839a8f9ec, 0x3828a2c137ad7f07, 0x342548f331e9e692], fw [0xbc576b31bbdfc0ce, 0xbbb953c5bb9b917c, 0xba118eadb950684d, 0xb8bc40acb77843c3, 0xb6fd254ab4b0708f, 0xb2d6d673b13ebae9, 0xb0320947afe244fe, 0xae6820d2ae38d23a, 0xae3374e3ad7d3eb4, 0xab86fbd8a9449de0, 0xa7291eeca648640e, 0xa16fe923a08f7d83, 0xa02a730a9fd8ff32, 0x9f625e199e3e46c6, 0x9da50fa69d49cc84, 0x9d2db4a09d24fe2b, 0x9cc0ee209c1693e1, 0x9b11069c99ed1366, 0x99d8e58999d41cd0, 0x9823c27b97d53793, 0x967f4dd49256e8d9, 0x91e822c791df5a31, 0x9101213390b8b237, 0x905388128fd4d20f, 0x89b80ab288c140cc, 0x887254ba8845e0b4, 0x882cea1e84fb1fe2, 0x84f2596f84a5d08b, 0x83c61d7883bddbd8, 0x836314ef7fd2e3c9, 0x7eac55607d167acc, 0x7d11fd3e7ced8c8d], fw [0xf9135c7df8fa65e7, 0xf7472f53f2094303, 0xf1f87c31f1df859b, 0xf0eb1e85f044bee7, 0xef79d129eece7081, 0xeea95736ee5ac0f8, 0xec51b9bbeb92a178, 0xe922e284e8db4f76, 0xe86a79e7e85ef0dd, 0xe70fb8b0e5f7ad4d, 0xe3cc19a2e2cc21e7, 0xe22e0064e1607c74, 0xe06cbb2bdfefab33, 0xdfd38112df43ebd3, 0xdf2af53ddf2a3d71, 0xdd273dcfdcb13956, 0xdbdd09b3dbc08a5b, 0xd9f4598ed9eb6ec6, 0xd9d27830d902303b, 0xd7207ed4d5aa607f, 0xd3ec4e0cd3c66130, 0xd240a3c5d051e372, 0xcf384cc6ce179479, 0xcd329f22cadda928, 0xc9fca8f8c90c87d6, 0xc7dffaf4c7a72e9c, 0xc5b955cfc5794c22, 0xc560558cc4a42beb, 0xc37c715ec26fc074, 0xc23aa02ac04d00e7, 0xbfdaa795bef522ce, 0xbd000395bc7061c7], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffff94a8e2, 0xfeb487e3fce58753, 0xfc1d0688f9a3cd35, 0xf9a1f582f92bbc28]]
def HTl7 : List ℕ := [fw [0x43714f61419a10b3, 0x40f2d1723ec29a74, 0x3e7791a93e5e9b13, 0x3d7ee8343d65f19e, 0x3d229d4e3c53aa29, 0x39a76bec37c276c1, 0x3799a956361ee7ba, 0x34de06553494100e, 0x340d8c6233e55ce0, 0x3314e2ed2d792fc2, 0x2b10cc6e2af186ae, 0x2abc200d2a49c6bb, 0x2a161e8729304ece, 0x2689bcec262872eb, 0x260ab0a2253bc816, 0x249ca3ae2480add3, 0x2257268e216c4470, 0x1dd6c1931bcc9744, 0x1ac49f64197af6f8, 0x196999bc1950a326, 0x18a7f16018a29409, 0x15f61afe156c2257, 0x10aff3dc1096fd46, 0xfd00e680eff9475, 0xbdf08490afe9ca9, 0x9d17d3f08142ecc, 0x7cc21620743b951, 0x71668880685b307, 0x645ee95062e219d, 0x4888f9104294447, 0x42256e10292e1a1, 0x22dc96200f9ffb3], fw [0x79265254772e8ace, 0x76d17382764aa11e, 0x7529ae55745585df, 0x72fe9dd97112757d, 0x70c8ae6970c19efe, 0x6fe822f96e4af6d7, 0x6df099366d93dc88, 0x6d90fb3e6b37124b, 0x6aaabd656a875ef6, 0x6a13c5b3668c25ae, 0x66723a3a659150f7, 0x646d5dc1645d4532, 0x6454672b63c1da69, 0x63a084b763827ba3, 0x6369850d622224fe, 0x5efb80f25c686d22, 0x5b816b8e5b38fc92, 0x5ad3d26d5ab3de0d, 0x5a03587a59e8f04f, 0x5957751f5918765c, 0x569d052a54974cea, 0x534f097353418b27, 0x52c62b0f52ad3479, 0x501ec45b4f4561b3, 0x4f261ae64f2584e4, 0x4e75cec04e3b38c8, 0x4de35f4a4da3733f, 0x4c9d1f8a4bcf9b9a, 0x49995c97492c9fbb, 0x485c25c848432f32, 0x462fa981455060a2, 0x445a8dec43bf096d], fw [0xb0a9ab74b077f7a8, 0xb0637692afa73271, 0xaf8e3bdbaf843c90, 0xaf77fadaae7f5165, 0xad4c6c42a88331c4, 0xa8623c0da830668e, 0xa7a7882aa60da71d, 0xa594793fa5206b39, 0xa1a0c92fa0b5e711, 0x9e6c98679d3d82e3, 0x9cc0ee209b58990b, 0x9a8abbf89a5fef96, 0x99ed136697b2e97d, 0x97acfcb6972fafb2, 0x95d8be01938cd231, 0x9358eec4932d3370, 0x9260454f91d64b01, 0x8ff9967d8fe09fe7, 0x8f4376268dfcbbb9, 0x8cb26a2a8baf93ca, 0x8a6a02ed8845e0b4, 0x883ef538882cea1e, 0x86600b29858f9136, 0x846c048483d0b2a8, 0x833c8b078337dc11, 0x828b686881b05d0d, 0x818df95a815151b5, 0x80f274db808e99bd, 0x7eac55607ea0731f, 0x7bbf05447baafd17, 0x7ab253a27981ae4d, 0x7968b7b779518695], fw [0xfc615a71fb68b0fc, 0xfb17ee6dfad14729, 0xf9135c7df8bcc5b3, 0xf7f11553f7cdcc22, 0xf42729d3f3a63a3e, 0xf1f87c31ef6a3f03, 0xef0877e0ee353c99, 0xecda9ddfeaba1b1c, 0xe85de84ee7811c5f, 0xe75cabaee70c528e, 0xe595a77be4daf398, 0xe4c72c46e3a27bed, 0xe2de18d4df43ebd3, 0xde8903b7dd273dcf, 0xdcf45ab1dbba34ee, 0xdb29bd6fdaf7c9ab, 0xd9eb6ec6d9d1e397, 0xd7536284d75016b9, 0xd56dc6f2d482e4d4, 0xd301caf7d0f2c401, 0xce630b68cd351720, 0xc60efb7dc5794c22, 0xc3c69440c3ad9daa, 0xc3ac0683c14e6523, 0xc0638305c014f369, 0xbf54cd4dbc898d5e, 0xbc7061c7bc1e310e, 0xba8086c2ba2d08ec, 0xb94ebadcb8db0b53, 0xb863d8beb6d20416, 0xb52809b5b4c444dc, 0xb2eac442b190030b], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfdb33ad2fcd9b405]]
def HTl8 : List ℕ := [fw [0xd2947922d105fd5d, 0xcd132bf7c3c69440, 0xbea7742eb9ea895e, 0xb8b586f4b20166ba, 0xb1dcf609afa73271, 0xa9094e12a7a7882a, 0xa57814069f032f2f, 0x9b730e5c98e355c3, 0x8ff9967d8e46de9b, 0x8ae3cd608a953dc4, 0x89d517a88845e0b4, 0x7f448f377b29f5cf, 0x7a0486eb79f84535, 0x6fa0b594650b0653, 0x646d5dc163827ba3, 0x5c56955c59c3c081, 0x562fde2554ea4d48, 0x52c62b0f52bf3f93, 0x52ad34794eec4edf, 0x4db8266c4d0bb2c3, 0x4c0e43b54bd19c10, 0x492c9fbb485c25c8, 0x4401f8a843e90212, 0x3ed5d03a3e7791a9, 0x3d7ee8343b92bfd8, 0x3b41e9593a686d54, 0x3870e39135b75ca6, 0x2e02c5fe25342868, 0x2398c0b7196999bc, 0x171d69e5164fe5f5, 0x1419a6f210aff3dc, 0xedad8470427b647], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffff4ca1111, 0xef00f829e322de5f, 0xe0766554d65f529f, 0xd57ee6ffd451c795]]
def NB : ℕ → ℕ
  | 4 => 1
  | 5 => 2
  | 6 => 5
  | 7 => 5
  | 8 => 2
  | _ => 0
def HB : ℕ → ℕ
  | 4 => 0x256cbba
  | 5 => 0x879a23e2004cdb0f
  | 6 => fw [0xf92bbc28, 0xbc7061c77ced8c8d, 0x31e9e69200c7f32a]
  | 7 => fw [0xfcd9b405, 0xb190030b79518695, 0x43bf096d00f9ffb3]
  | 8 => 0xd451c7950427b647
  | _ => 0
def HT (s b : ℕ) : ℕ :=
  match s with
  | 4 => HTl4.getD b 0
  | 5 => HTl5.getD b 0
  | 6 => HTl6.getD b 0
  | 7 => HTl7.getD b 0
  | 8 => HTl8.getD b 0
  | _ => 0
def PTl4 : List ℕ := [fw [0x1a334003410, 0x3003410000341020, 0x23130022221003, 0x1213001d21300072, 0x4100192130007213]]
def PTl5 : List ℕ := [fw [0x3c743002161300, 0xdea03009b3050080, 0x3500040305002b73, 0x2006425000f13500, 0x842030010303007, 0x6203001a23100766, 0x3007435000ce315, 0x773200bc21400, 0x4322100642040015, 0x3500079350009420, 0x5004c34100522140, 0x9730500e8230005, 0x224000230400432, 0x50070301002b104, 0x5214001a25100, 0x7610100033010021, 0x104001a241004830, 0x10041224002c2400, 0x7b030013104002, 0x31000021102003a2, 0x4008e3030000201, 0xc220005633000, 0x1310100071040013, 0x1f204000710, 0x1002035000766200, 0x7a3350007000000, 0x2241007530500102, 0x14003534000a0350], fw [0x71030, 0x2c2300059305001, 0x370300b6350003c1, 0x300b1254002b102, 0xac254008934000, 0x23102002110300ef, 0x301000b221001310, 0x3008620300443050, 0x423050086205000, 0x71020086204003e3, 0x32003932500a3201, 0x30315006423000, 0xc2204002110000f4, 0x310001e305001a33, 0x50092330000f3250, 0xe32500b8350000, 0xb315005d2540021b, 0x300037305002c250]]
def PTl6 : List ℕ := [fw [0x43102002036000, 0x59715001d10400f1, 0x26000df743000d20, 0x4003720600722600, 0x1c206006d61300f, 0x51000010301002a6, 0x3100e61000047214, 0x662060043b0500, 0x59714001df12001d, 0x100007e260002a10, 0x3001d40200591010, 0xcb100001df02009, 0x4101001d00000953, 0x2001d6310055260, 0xd474300e926500, 0x913030088360001d, 0x40100e4a03008d30, 0x60059103008b3020, 0x8a303006d612002, 0xa101001d103006d6, 0x1500f733000a1226, 0x87612001520400, 0x1d403001de310017, 0x224006d101007b31, 0x6001de43001d1010, 0x596150076303001, 0xd50300d0260001d5, 0x1004a260001df42], fw [0x6d714006d10500, 0x89260002ab5000cb, 0x103000c204001de4, 0x2003926500382650, 0x1d732003626500b, 0x4260006d10000e03, 0x26001de040033265, 0x6d61400a434000, 0x5910500a43600024, 0x30100f8260006d64, 0x2002e265002a1050, 0x23300030321001, 0xdf320074203006d1, 0x4005910000b0301, 0xcd330002226500, 0x6a20200143010059, 0x642001f265002126, 0x2730200ce3260, 0x1de41006d10200c, 0xa260005910400c53, 0x2600c23260005260, 0xbf303001326500, 0x1226500ba3260014, 0x3210059102004026, 0xb265002a1040, 0x926500b0303000, 0x4265001df0400012, 0x65000536100ed330], fw [0x3a226008710500, 0x1d40000233260020, 0x3320090265008f26, 0x50048201001e3060, 0x562600031216008, 0x5262007910500712, 0x6000ab1020017306, 0x1632600ab65400, 0x1532600ab1000026, 0x2060073314000f32, 0x6000e326006f2650, 0x86360000d32600c, 0xbb01000c33600b42, 0x130071361000c230, 0xa6210000833600, 0x4734200692650068, 0x2060067265000233, 0x20043705007f2060, 0xab1040060265001, 0xdf03005f265000c2, 0x60005d26500e6101, 0xdf613005426500, 0xa120400023100052, 0x2650059713001de0, 0x2004f26500f23260, 0x1df010043105002, 0xa732004626500652, 0x60001df31001de12], fw [0x42301006330600, 0x1213009b2510014, 0x22000bb260005136, 0x20014221005a3060, 0xa77430058306009, 0xb261009462300a77, 0x5001de01002a102, 0xc126500b226000, 0x43a1300be265004c, 0x30600b7265004930, 0x6001df4300df1000, 0xdc36000e7251001, 0xb312003a363001d5, 0x2001721000a8260, 0xd4b10001d10200, 0xab10300243020094, 0x705003f32600a710, 0x5003136200ad2650, 0x5961000ab254008, 0x7705003530600512, 0x1600a62650061206, 0x26361003534100, 0x797320023204002a, 0x6500000210009410, 0x50079705009a2650, 0x20330001d500002, 0x9326001d504006d7, 0x430088350001a202], fw [0xfb100001de03000, 0xb213002422100842, 0x1600052240094b31]]
def PTl7 : List ℕ := [fw [0x2af02002420700, 0x3f20300141030001, 0x3700010642000f00, 0xb23100253700, 0x341000000227001, 0x4b50000425000332, 0x7000101040032307, 0x10106000f10200, 0xf1050036a600006, 0x104002a100002af0, 0x4002a50400366600, 0xf764003a207002, 0xaf05002af0100157, 0x2002b360002ae51, 0x2103000266500, 0x2a30500453700026, 0x371001c370000600, 0x66310034a650, 0x2a404003c712003, 0xc706000200000026, 0x2100061030006106, 0x3c614003c61200, 0x22712002af410034, 0x6400007370000210, 0x2002ae3200021050, 0x221000034754003, 0xf2040006101002ae, 0x540034630002fa65], fw [0x37370002a50000, 0x426000067650022, 0x1050011276000f26, 0x5000e227000b3030, 0xd276000c276000, 0x6732000b27600373, 0x600002754000a276, 0xd2040014a6000, 0x2ab05002ae05003c, 0x1000003331001d10, 0x3002b370001b1030, 0x3b370003d360000, 0x9270001b66500432, 0x7003d3700020230, 0xfb02003f25000, 0x1510300082270014, 0x1040015665003c30, 0x6000727100061050, 0x202600030270003, 0xb340000031000122, 0x2000101050006a60, 0xf103003f27000, 0x18270000f6650002, 0x1040045360000527, 0x2000427600032760, 0x150000014000001, 0x463100022650022b, 0x600012760017260], fw [0x28276003734000, 0x52700001360001b, 0x7540022613002622, 0x7000fa6500302400, 0x6b500017270003, 0x4660001d72100157, 0x54003cb060025276, 0x23104002210600, 0x3735000147320034, 0x2020010761002422, 0x7000f75400232650, 0x346020010606002, 0xae02003026000003, 0x4000107430008370, 0xf721002122700, 0x1d104001b1040020, 0x2760030203000676, 0x1f276001e2170, 0x1d265001c272001, 0xb265001510400141, 0x5001a2760035340, 0x2b350001927600, 0x182720002a650017, 0x2760016276002f65, 0x2ae0100152650, 0x2ae040027340001, 0x101000f10400132, 0x7600122760040270], fw [0x2764000210100, 0x3610000453500022, 0x3060040204002620, 0x70025360002ae520, 0x32030036260003, 0xa227001010000226, 0x1200173610034650, 0x1b100002af3100, 0x2ae12002af03002f, 0x660002f732003733, 0x10a060034a020, 0x10361002ae42002, 0xa732003f26000156, 0x100432040022715, 0x2a705000427000, 0x2106002ae030023, 0xa650022610002027, 0x31221002af320, 0x2d270001e370002, 0xa105001da65001ba, 0x65001bb200023754, 0x22716002261400, 0x2ae4100202400010, 0x206003b3600010b6, 0x10015a6500237320, 0x202500022743001, 0xb612002270600226, 0x1500302500002a02], 0x212070014760]
def PTl8 : List ℕ := [fw [0xf300000e2100, 0xe430000a650000, 0xe410000f610000e5, 0xf200000e010, 0x7540000e31000, 0x7210000f530000e, 0x650000f650000f21, 0x104000040600, 0xf540000e520000, 0xe3000002650000e5, 0x30000f430000e510, 0xf640000e42000, 0xf63000010300006, 0x650000f620000f01, 0x401000050600, 0xe540000, 0x6200000f42000040, 0xf5100005040, 0xf410000102000, 0x10500004020000e, 0x200000e320000764, 0x1000000e6300, 0xf4000005020000, 0x5000000f31000040, 0x50000e6400005050, 0x1060000f52000, 0xf32000050100001, 0x100004040000e61], fw [0x5030000e40000, 0x4030000f600000e, 0x620000e600000f50]]
def PT (s b : ℕ) : ℕ :=
  match s with
  | 4 => PTl4.getD b 0
  | 5 => PTl5.getD b 0
  | 6 => PTl6.getD b 0
  | 7 => PTl7.getD b 0
  | 8 => PTl8.getD b 0
  | _ => 0
def Z (s : ℕ) := bar 4015 (Sgen 4015 9 xsT PT) NN (idxGen NB HB HT) id poolT s
theorem z_0 : span (Z 0) 0 0 = true := rfl
theorem z_1 : span (Z 1) 0 0 = true := rfl
theorem z_2 : span (Z 2) 0 0 = true := rfl
theorem z_3 : span (Z 3) 0 0 = true := rfl
set_option maxRecDepth 1000000 in
theorem h_4_0_11 : span (Z 4) 11 0 = true := by decide +kernel
theorem z_4 : span (Z 4) 11 0 = true := h_4_0_11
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
theorem h_5_96_8 : span (Z 5) 8 96 = true := by decide +kernel
theorem j_5_0_24 : span (Z 5) 24 0 = true := @span_join (Z 5) 12 0 12 h_5_0_12 h_5_12_12
theorem j_5_24_24 : span (Z 5) 24 24 = true := @span_join (Z 5) 12 24 12 h_5_24_12 h_5_36_12
theorem j_5_48_24 : span (Z 5) 24 48 = true := @span_join (Z 5) 12 48 12 h_5_48_12 h_5_60_12
theorem j_5_72_24 : span (Z 5) 24 72 = true := @span_join (Z 5) 12 72 12 h_5_72_12 h_5_84_12
theorem j_5_0_48 : span (Z 5) 48 0 = true := @span_join (Z 5) 24 0 24 j_5_0_24 j_5_24_24
theorem j_5_48_48 : span (Z 5) 48 48 = true := @span_join (Z 5) 24 48 24 j_5_48_24 j_5_72_24
theorem j_5_0_96 : span (Z 5) 96 0 = true := @span_join (Z 5) 48 0 48 j_5_0_48 j_5_48_48
theorem j_5_0_104 : span (Z 5) 104 0 = true := @span_join (Z 5) 96 0 8 j_5_0_96 h_5_96_8
theorem z_5 : span (Z 5) 104 0 = true := j_5_0_104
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
theorem h_6_252_11 : span (Z 6) 11 252 = true := by decide +kernel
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
theorem j_6_240_23 : span (Z 6) 23 240 = true := @span_join (Z 6) 12 240 11 h_6_240_12 h_6_252_11
theorem j_6_0_48 : span (Z 6) 48 0 = true := @span_join (Z 6) 24 0 24 j_6_0_24 j_6_24_24
theorem j_6_48_48 : span (Z 6) 48 48 = true := @span_join (Z 6) 24 48 24 j_6_48_24 j_6_72_24
theorem j_6_96_48 : span (Z 6) 48 96 = true := @span_join (Z 6) 24 96 24 j_6_96_24 j_6_120_24
theorem j_6_144_48 : span (Z 6) 48 144 = true := @span_join (Z 6) 24 144 24 j_6_144_24 j_6_168_24
theorem j_6_192_48 : span (Z 6) 48 192 = true := @span_join (Z 6) 24 192 24 j_6_192_24 j_6_216_24
theorem j_6_0_96 : span (Z 6) 96 0 = true := @span_join (Z 6) 48 0 48 j_6_0_48 j_6_48_48
theorem j_6_96_96 : span (Z 6) 96 96 = true := @span_join (Z 6) 48 96 48 j_6_96_48 j_6_144_48
theorem j_6_192_71 : span (Z 6) 71 192 = true := @span_join (Z 6) 48 192 23 j_6_192_48 j_6_240_23
theorem j_6_0_192 : span (Z 6) 192 0 = true := @span_join (Z 6) 96 0 96 j_6_0_96 j_6_96_96
theorem j_6_0_263 : span (Z 6) 263 0 = true := @span_join (Z 6) 192 0 71 j_6_0_192 j_6_192_71
theorem z_6 : span (Z 6) 263 0 = true := j_6_0_263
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
theorem h_7_252_6 : span (Z 7) 6 252 = true := by decide +kernel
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
theorem j_7_240_18 : span (Z 7) 18 240 = true := @span_join (Z 7) 12 240 6 h_7_240_12 h_7_252_6
theorem j_7_0_48 : span (Z 7) 48 0 = true := @span_join (Z 7) 24 0 24 j_7_0_24 j_7_24_24
theorem j_7_48_48 : span (Z 7) 48 48 = true := @span_join (Z 7) 24 48 24 j_7_48_24 j_7_72_24
theorem j_7_96_48 : span (Z 7) 48 96 = true := @span_join (Z 7) 24 96 24 j_7_96_24 j_7_120_24
theorem j_7_144_48 : span (Z 7) 48 144 = true := @span_join (Z 7) 24 144 24 j_7_144_24 j_7_168_24
theorem j_7_192_48 : span (Z 7) 48 192 = true := @span_join (Z 7) 24 192 24 j_7_192_24 j_7_216_24
theorem j_7_0_96 : span (Z 7) 96 0 = true := @span_join (Z 7) 48 0 48 j_7_0_48 j_7_48_48
theorem j_7_96_96 : span (Z 7) 96 96 = true := @span_join (Z 7) 48 96 48 j_7_96_48 j_7_144_48
theorem j_7_192_66 : span (Z 7) 66 192 = true := @span_join (Z 7) 48 192 18 j_7_192_48 j_7_240_18
theorem j_7_0_192 : span (Z 7) 192 0 = true := @span_join (Z 7) 96 0 96 j_7_0_96 j_7_96_96
theorem j_7_0_258 : span (Z 7) 258 0 = true := @span_join (Z 7) 192 0 66 j_7_0_192 j_7_192_66
theorem z_7 : span (Z 7) 258 0 = true := j_7_0_258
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
theorem h_8_60_11 : span (Z 8) 11 60 = true := by decide +kernel
theorem j_8_0_24 : span (Z 8) 24 0 = true := @span_join (Z 8) 12 0 12 h_8_0_12 h_8_12_12
theorem j_8_24_24 : span (Z 8) 24 24 = true := @span_join (Z 8) 12 24 12 h_8_24_12 h_8_36_12
theorem j_8_48_23 : span (Z 8) 23 48 = true := @span_join (Z 8) 12 48 11 h_8_48_12 h_8_60_11
theorem j_8_0_48 : span (Z 8) 48 0 = true := @span_join (Z 8) 24 0 24 j_8_0_24 j_8_24_24
theorem j_8_0_71 : span (Z 8) 71 0 = true := @span_join (Z 8) 48 0 23 j_8_0_48 j_8_48_23
theorem z_8 : span (Z 8) 71 0 = true := j_8_0_71
set_option maxRecDepth 1000000 in
theorem h_9_0_1 : span (Z 9) 1 0 = true := by decide +kernel
theorem z_9 : span (Z 9) 1 0 = true := h_9_0_1

set_option maxRecDepth 1000000 in
theorem lower : ∀ t : ℕ, HasCircuitSize 7 fT t → 10 ≤ t := by
  refine prove_base 7 4015 9 fT rowsT xsT poolT NN NB HB HT PT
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

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [15]⟩], 16⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (bigNat_0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_95119__k10

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_95119__k10 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (25707454011224344486942175215238993783 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (25707454011224344486942175215238993783 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_95119__k10.upper, PEqualNP.Outside.V_meta_95119__k10.lower⟩
