import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Tauto

-- Gate elimination and input relabeling: adapted from odinfree (open-goat/pequalnp-proofs PR 73804) via foudress
-- (PR 74916), Apache License 2.0.
namespace PEqualNP.Outside.V_meta_98893__k10
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (0xffffffffffffffff) 64) 0xffffeeeefff0c000
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

open PEqualNP.CircuitLowerBounds

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = wiresFrom C.gates x := rfl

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

end PEqualNP.Outside.V_meta_98893__k10

namespace PEqualNP.Outside.V_meta_98893__k10
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

open PEqualNP.CircuitLowerBounds

variable {n : ℕ}

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

def gateSupp (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def suppsFrom (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom (x y : Fin n → Bool) (gs : List Gate) :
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

theorem agree_inputs (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

end PEqualNP.Outside.V_meta_98893__k10

namespace PEqualNP.Outside.V_meta_98893__k10
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

open PEqualNP.CircuitLowerBounds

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

inductive Stat : Type
  | const (c : Bool)
  | wire (j : ℕ)

def Stat.val (w : List Bool) : Stat → Bool
  | Stat.const c => c
  | Stat.wire j => w.getD j false

def Stat.Valid (m : ℕ) : Stat → Prop
  | Stat.const _ => True
  | Stat.wire j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Stat.const true)
  | Stat.const c :: _ => (none, Stat.const (!c))
  | Stat.wire j :: _ => (some ⟨GateOp.not, [j]⟩, Stat.wire m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Stat.const true)
  | [Stat.const c] => (none, Stat.const c)
  | [Stat.wire j] => (none, Stat.wire j)
  | [Stat.const c, Stat.const d] => (none, Stat.const (c && d))
  | [Stat.const c, Stat.wire j] => (none, bif c then Stat.wire j else Stat.const false)
  | [Stat.wire j, Stat.const c] => (none, bif c then Stat.wire j else Stat.const false)
  | [Stat.wire j, Stat.wire k] => (some ⟨GateOp.and, [j, k]⟩, Stat.wire m)
  | _ => (none, Stat.const false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Stat.const false)
  | [Stat.const c] => (none, Stat.const c)
  | [Stat.wire j] => (none, Stat.wire j)
  | [Stat.const c, Stat.const d] => (none, Stat.const (c || d))
  | [Stat.const c, Stat.wire j] => (none, bif c then Stat.const true else Stat.wire j)
  | [Stat.wire j, Stat.const c] => (none, bif c then Stat.const true else Stat.wire j)
  | [Stat.wire j, Stat.wire k] => (some ⟨GateOp.or, [j, k]⟩, Stat.wire m)
  | _ => (none, Stat.const false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Stat.const false)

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

theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Stat.const c ∈ ins) :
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
    (hv : ∀ s ∈ ins, s.Valid w.length) :
    ((simplify op w.length ins).2).Valid (w.length + (simplify op w.length ins).1.toList.length) ∧
    ((simplify op w.length ins).2).val (wiresFrom (simplify op w.length ins).1.toList w)
      = op.eval (ins.map (Stat.val w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Stat.const false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

theorem elim_getD (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, ih (elimStep n acc g) (by simp [elimStep]; omega)]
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
        (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1
      omega
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, List.length_cons]; omega

theorem elim_len_lt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Stat.const false) = Stat.const c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1 = none := by
        apply simplify_count
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList).length = _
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
          (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1
        omega
      omega

theorem Stat.valid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, s.Valid m → s.Valid m'
  | Stat.const _, _ => trivial
  | Stat.wire _, hj => lt_of_lt_of_le hj h

theorem Stat.val_append (w t : List Bool) : ∀ s : Stat, s.Valid w.length →
    s.val (w ++ t) = s.val w
  | Stat.const _, _ => rfl
  | Stat.wire _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    (acc.1.getD i (Stat.const false)).Valid (n + acc.2.length) ∧
    (acc.1.getD i (Stat.const false)).val (wiresFrom acc.2 y) = w.getD i false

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
    set ins := g.inputs.map fun i => acc.1.getD i (Stat.const false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (Stat.val w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, htl⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show ((acc.1 ++ [r.2]).getD i (Stat.const false)).Valid (n + (acc.2 ++ r.1.toList).length) ∧
      ((acc.1 ++ [r.2]).getD i (Stat.const false)).val (wiresFrom (acc.2 ++ r.1.toList) y) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨Stat.valid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, Stat.val_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

def initStats (n : ℕ) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => Stat.wire i) ++ [Stat.const b]

theorem inv_init (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (initStats n b, []) := by
  refine ⟨by simp [initStats], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => Stat.wire i)).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [initStats]
    rw [getD_snoc_len _ _ _ _ l1, getD_snoc_len _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [initStats]
    rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, Stat.Valid, Stat.val, wiresFrom]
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

theorem gate_elim (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (b : Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f (s + 1)) :
    HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s + 1 := hsz
  set gs := C.gates.map normGate with hgs
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  set acc := elim n gs (initStats n b, []) with hacc
  have hinv : ∀ y : Fin n → Bool,
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool))) acc := by
    intro y
    rw [ofFn_snoc]
    exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ y : Fin n → Bool,
      (acc.1.getD C.output (Stat.const false)).val (wiresFrom acc.2 (List.ofFn y))
        = f (Fin.snoc y b) := by
    intro y
    rw [((hinv y).2 C.output).2, hevg]
  have hvalid : (acc.1.getD C.output (Stat.const false)).Valid (n + acc.2.length) := by
    obtain ⟨y, _, _⟩ := hnc
    exact ((hinv y).2 C.output).1
  cases hst : acc.1.getD C.output (Stat.const false) with
  | const c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]; rfl
  | wire j =>
    have hlen : acc.2.length ≤ s := by
      by_cases hread : ∃ g ∈ gs, n ∈ g.inputs
      · have := elim_len_lt n n gs (initStats n b, []) hnok (by simp [initStats])
          ⟨b, getD_snoc_len _ _ _ _ (by simp)⟩ hread
        rw [← hacc] at this
        have hl : gs.length = C.gates.length := by simp [hgs]
        simp only [List.length_nil, zero_add] at this
        omega
      · exfalso
        push Not at hread
        have hout : C.output ≠ n := by
          intro e
          rw [e, hacc, elim_getD n n _ gs _ (by simp [initStats])] at hst
          have hb : (initStats n b).getD n (Stat.const false) = Stat.const b :=
            getD_snoc_len _ _ _ _ (by simp)
          rw [show ((initStats n b, ([] : List Gate))).1 = initStats n b from rfl, hb] at hst
          cases hst
        obtain ⟨x, hx⟩ := hdep
        apply hx
        have hns := supp_noread n gs (inputSupps (n + 1)) hread (inputSupps_noread n) C.output hout
        have hag := (agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
          (agree_inputs _ _)).2.2 C.output (by
            intro k hk
            have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
            simp [Function.update_of_ne this])
        rw [← hevg, ← hevg]
        exact hag
    refine ⟨⟨acc.2, j⟩, elim_ok n gs _ (by simp), hlen, ?_⟩
    intro y
    have := hval y
    rw [hst] at this
    exact this

end PEqualNP.Outside.V_meta_98893__k10


namespace PEqualNP.Outside.V_meta_98893__k10
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

open PEqualNP.CircuitLowerBounds

-- Two-gate elimination (koolkao, 29 Nov): if f reads its last input and both restrictions are nonconstant, a circuit
-- of size s + 2 for f yields a circuit of size s for one of the two restrictions.

def Drops (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : Prop :=
  (simplify g.op (n + acc.2.length) (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1 = none

theorem elim_append (n : ℕ) (A B : List Gate) (acc : List Stat × List Gate) :
    elim n (A ++ B) acc = elim n B (elim n A acc) := by
  simp [elim, List.foldl_append]

theorem elim_len1 (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).1.length = acc.1.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, ih]; simp [elimStep]; omega

theorem elim_split (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) (p : ℕ) (hp : p < gs.length) :
    elim n gs acc = elim n (gs.drop (p + 1)) (elimStep n (elim n (gs.take p) acc) gs[p]) := by
  conv_lhs => rw [← List.take_append_drop p gs, List.drop_eq_getElem_cons hp]
  rw [elim_append]; rfl

theorem elim_take_succ (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) (p : ℕ) (hp : p < gs.length) :
    elim n (gs.take (p + 1)) acc = elimStep n (elim n (gs.take p) acc) gs[p] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hp, elim_append]; rfl

theorem elimStep_len_drop (n : ℕ) (acc : List Stat × List Gate) (g : Gate) (h : Drops n acc g) :
    (elimStep n acc g).2.length = acc.2.length := by
  unfold Drops at h
  simp only [elimStep, List.length_append, h]; simp

theorem elim_len_one (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) (p : ℕ) (hp : p < gs.length)
    (hd : Drops n (elim n (gs.take p) acc) gs[p]) :
    (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  rw [elim_split n gs acc p hp]
  have h1 := elim_len n (gs.take p) acc
  have h2 := elimStep_len_drop n _ _ hd
  have h3 := elim_len n (gs.drop (p + 1)) (elimStep n (elim n (gs.take p) acc) gs[p])
  simp only [List.length_take, List.length_drop] at h1 h3
  omega

theorem elim_len_two (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) (p q : ℕ) (hpq : p < q)
    (hq : q < gs.length)
    (hdp : Drops n (elim n (gs.take p) acc) (gs[p]'(by omega)))
    (hdq : Drops n (elim n (gs.take q) acc) gs[q]) :
    (elim n gs acc).2.length + 2 ≤ acc.2.length + gs.length := by
  rw [elim_split n gs acc q hq]
  have h1 := elim_len_one n (gs.take q) acc p (by simp; omega)
    (by rw [List.take_take, Nat.min_eq_left (by omega), List.getElem_take]; exact hdp)
  have h2 := elimStep_len_drop n _ _ hdq
  have h3 := elim_len n (gs.drop (q + 1)) (elimStep n (elim n (gs.take q) acc) gs[q])
  simp only [List.length_take, List.length_drop] at h1 h3
  have : min q gs.length = q := Nat.min_eq_left (by omega)
  omega

def ctrl (op : GateOp) : Bool :=
  match op with
  | GateOp.or => true
  | _ => false

theorem simplify_const (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : Stat.const (ctrl op) ∈ ins) :
    ∃ c, (simplify op m ins).2 = Stat.const c := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpAnd, ctrl]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpOr, ctrl]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot, ctrl]

theorem supp_noread2 (n p : ℕ) (gs : List Gate) : ∀ L : List (Finset (Fin (n + 1))),
    (∀ q (g : Gate), gs[q]? = some g → (n ∈ g.inputs ∨ n + 1 + p ∈ g.inputs) → L.length + q = n + 1 + p) →
    (∀ j : ℕ, j ≠ n → j ≠ n + 1 + p → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, j ≠ n → j ≠ n + 1 + p → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g])
      (fun q g' hg' hr => by have := hno (q + 1) g' (by simpa using hg') hr; simp; omega)
    intro j hj1 hj2
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      have hn : a ≠ n := fun e => by
        have := hno 0 g rfl (Or.inl (e ▸ ha)); omega
      have hp : a ≠ n + 1 + p := fun e => by
        have := hno 0 g rfl (Or.inr (e ▸ ha)); omega
      exact h a hn hp hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj1 hj2

def Rd (gs : List Gate) (q a : ℕ) : Prop := ∃ g, gs[q]? = some g ∧ a ∈ g.inputs

theorem gate_elim2 (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc0 : ∃ y y' : Fin n → Bool, f (Fin.snoc y false) ≠ f (Fin.snoc y' false))
    (hnc1 : ∃ y y' : Fin n → Bool, f (Fin.snoc y true) ≠ f (Fin.snoc y' true))
    (h : HasCircuitSize (n + 1) f (s + 2)) :
    HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y false)) s ∨
      HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y true)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s + 2 := hsz
  set gs := C.gates.map normGate with hgs
  have hl : gs.length = C.gates.length := by simp [hgs]
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  have hnc : ∀ b : Bool, ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b) := by
    intro b; cases b
    · exact hnc0
    · exact hnc1
  have hval : ∀ (b : Bool) (y : Fin n → Bool),
      ((elim n gs (initStats n b, [])).1.getD C.output (Stat.const false)).val
        (wiresFrom (elim n gs (initStats n b, [])).2 (List.ofFn y)) = f (Fin.snoc y b) := by
    intro b y
    have hinv : Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool)))
        (elim n gs (initStats n b, [])) := by
      rw [ofFn_snoc]
      exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
    rw [((hinv).2 C.output).2, hevg]
  have outc : ∀ (b c : Bool), (elim n gs (initStats n b, [])).1.getD C.output (Stat.const false) ≠ Stat.const c := by
    intro b c hst
    obtain ⟨y, y', hne⟩ := hnc b
    apply hne
    rw [← hval b y, ← hval b y', hst]; rfl
  have fin : ∀ b : Bool, (elim n gs (initStats n b, [])).2.length ≤ s →
      HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s := by
    intro b hlen
    cases hst : (elim n gs (initStats n b, [])).1.getD C.output (Stat.const false) with
    | const c => exact absurd hst (outc b c)
    | wire j =>
      refine ⟨⟨(elim n gs (initStats n b, [])).2, j⟩, elim_ok n gs _ (by simp), hlen, ?_⟩
      intro y
      have := hval b y
      rw [hst] at this
      exact this
  have pick : ∀ b : Bool, (elim n gs (initStats n b, [])).2.length ≤ s →
      HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y false)) s ∨
        HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y true)) s := by
    intro b hb; cases b
    · exact Or.inl (fin false hb)
    · exact Or.inr (fin true hb)
  -- stat facts
  have len0 : ∀ b : Bool, (initStats n b).length = n + 1 := by intro b; simp [initStats]
  have statN : ∀ (b : Bool) (A : List Gate), (elim n A (initStats n b, [])).1.getD n (Stat.const false) = Stat.const b := by
    intro b A
    rw [elim_getD n n _ A _ (by simp [initStats])]
    exact getD_snoc_len _ _ _ _ (by simp)
  have dropN : ∀ (b : Bool) (q : ℕ) (hq : q < gs.length), n ∈ (gs[q]).inputs →
      Drops n (elim n (gs.take q) (initStats n b, [])) gs[q] := by
    intro b q hq hr
    have hk := hnok _ (List.getElem_mem hq)
    apply simplify_count _ _ _ hk.1.1 (by simpa using hk.1.2) (fun e => by simpa using hk.2 e)
    exact ⟨b, List.mem_map.2 ⟨n, hr, statN b _⟩⟩
  have rdE : ∀ q a, Rd gs q a → ∃ hq : q < gs.length, a ∈ (gs[q]).inputs := by
    intro q a ⟨g, hg, ha⟩
    obtain ⟨hq, he⟩ := List.getElem?_eq_some_iff.1 hg
    exact ⟨hq, he ▸ ha⟩
  have rdI : ∀ q a (hq : q < gs.length), a ∈ (gs[q]).inputs → Rd gs q a :=
    fun q a hq ha => ⟨gs[q], List.getElem?_eq_getElem hq, ha⟩
  have hfin : ∀ b : Bool, (elim n gs (initStats n b, [])).2.length + 2 ≤ gs.length →
      HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y false)) s ∨
        HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y true)) s :=
    fun b hb => pick b (by omega)
  by_cases two : ∃ p q, p < q ∧ Rd gs p n ∧ Rd gs q n
  · obtain ⟨p, q, hpq, hp, hq⟩ := two
    obtain ⟨hp', hpr⟩ := rdE p n hp
    obtain ⟨hq', hqr⟩ := rdE q n hq
    apply hfin false
    have := elim_len_two n gs (initStats n false, []) p q hpq hq' (dropN false p hp' hpr) (dropN false q hq' hqr)
    simpa using this
  by_cases one : ∃ p, Rd gs p n
  · obtain ⟨p, hp⟩ := one
    obtain ⟨hp', hpr⟩ := rdE p n hp
    have uniq : ∀ q, Rd gs q n → q = p := by
      intro q hq
      rcases Nat.lt_trichotomy p q with h1 | h1 | h1
      · exact absurd ⟨p, q, h1, hp, hq⟩ two
      · exact h1.symm
      · exact absurd ⟨q, p, h1, hq, hp⟩ two
    set b := ctrl (gs[p]).op with hb
    have hk := hnok _ (List.getElem_mem hp')
    -- the stat of gate p is constant
    have gconst : ∃ c, (elim n (gs.take (p + 1)) (initStats n b, [])).1.getD (n + 1 + p) (Stat.const false)
        = Stat.const c := by
      rw [elim_take_succ n gs _ p hp']
      have hlen1 := elim_len1 n (gs.take p) (initStats n b, [])
      rw [len0, List.length_take, Nat.min_eq_left (by omega)] at hlen1
      simp only [elimStep]
      rw [getD_snoc_len _ _ _ _ hlen1]
      apply simplify_const _ _ _ hk.1.1 (by simpa using hk.1.2) (fun e => by simpa using hk.2 e)
      exact List.mem_map.2 ⟨n, hpr, statN b _⟩
    obtain ⟨c0, hc0⟩ := gconst
    have finalG : (elim n gs (initStats n b, [])).1.getD (n + 1 + p) (Stat.const false) = Stat.const c0 := by
      have e : gs = gs.take (p + 1) ++ gs.drop (p + 1) := (List.take_append_drop _ _).symm
      rw [e, elim_append, elim_getD]
      · exact hc0
      · rw [elim_len1, len0, List.length_take, Nat.min_eq_left (by omega)]; omega
    by_cases r : ∃ q, q ≠ p ∧ Rd gs q (n + 1 + p)
    · obtain ⟨q, hqp, hq⟩ := r
      obtain ⟨hq', hqr⟩ := rdE q _ hq
      have dq : Drops n (elim n (gs.take q) (initStats n b, [])) gs[q] := by
        have hkq := hnok _ (List.getElem_mem hq')
        apply simplify_count _ _ _ hkq.1.1 (by simpa using hkq.1.2) (fun e => by simpa using hkq.2 e)
        rcases Nat.lt_or_gt_of_ne hqp with h1 | h1
        · refine ⟨false, List.mem_map.2 ⟨n + 1 + p, hqr, ?_⟩⟩
          apply List.getD_eq_default
          rw [elim_len1, len0, List.length_take, Nat.min_eq_left (by omega)]; omega
        · refine ⟨c0, List.mem_map.2 ⟨n + 1 + p, hqr, ?_⟩⟩
          have e : gs.take q = gs.take (p + 1) ++ (gs.take q).drop (p + 1) := by
            conv_lhs => rw [← List.take_append_drop (p + 1) (gs.take q)]
            rw [List.take_take, Nat.min_eq_left (by omega)]
          rw [e, elim_append, elim_getD]
          · exact hc0
          · rw [elim_len1, len0, List.length_take, Nat.min_eq_left (by omega)]; omega
      apply hfin b
      rcases Nat.lt_or_gt_of_ne hqp with h1 | h1
      · have := elim_len_two n gs (initStats n b, []) q p h1 hp' dq (dropN b p hp' hpr)
        simpa using this
      · have := elim_len_two n gs (initStats n b, []) p q h1 hq' (dropN b p hp' hpr) dq
        simpa using this
    · exfalso
      push Not at r
      have hout1 : C.output ≠ n + 1 + p := fun e => outc b c0 (e ▸ finalG)
      have hout2 : C.output ≠ n := fun e => outc b b (e ▸ statN b gs)
      obtain ⟨x, hx⟩ := hdep
      apply hx
      have hns := supp_noread2 n p gs (inputSupps (n + 1))
        (by
          intro q g hg hrd
          have hq : q = p := by
            rcases hrd with hrd | hrd
            · exact uniq q ⟨g, hg, hrd⟩
            · by_contra hne; exact r q hne ⟨g, hg, hrd⟩
          simp [inputSupps]; omega)
        (by
          intro j hj1 _
          exact inputSupps_noread n j hj1) C.output hout2 hout1
      have hag := (agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
        (agree_inputs _ _)).2.2 C.output (by
          intro k hk
          have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
          simp [Function.update_of_ne this])
      rw [← hevg, ← hevg]
      exact hag
  · exfalso
    push Not at one
    have hread : ∀ g ∈ gs, n ∉ g.inputs := by
      intro g hg hn
      obtain ⟨q, hq, he⟩ := List.getElem_of_mem hg
      exact one q (rdI q n hq (he ▸ hn))
    have hout : C.output ≠ n := fun e => outc false false (e ▸ statN false gs)
    obtain ⟨x, hx⟩ := hdep
    apply hx
    have hns := supp_noread n gs (inputSupps (n + 1)) hread (inputSupps_noread n) C.output hout
    have hag := (agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hevg, ← hevg]
    exact hag

end PEqualNP.Outside.V_meta_98893__k10

namespace PEqualNP.Outside.V_meta_98893__k10
open PEqualNP.MetaComplexity

theorem mono {m : ℕ} {f : (Fin m → Bool) → Bool} {t t' : ℕ} (h : HasCircuitSize m f t) (ht : t ≤ t') :
    HasCircuitSize m f t' := by
  obtain ⟨C, hf, hs, he⟩ := h
  exact ⟨C, hf, le_trans hs ht, he⟩

end PEqualNP.Outside.V_meta_98893__k10

namespace PEqualNP.Outside.V_meta_98893__k10.PermInputs
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wmap (n m : ℕ) (π : Fin n → Fin m) (w : ℕ) : ℕ :=
  if h : w < n then (π ⟨w, h⟩ : ℕ) else w - n + m

def relGate (n m : ℕ) (π : Fin n → Fin m) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (wmap n m π)⟩

def relabel (n m : ℕ) (π : Fin n → Fin m) (C : Circuit) : Circuit :=
  ⟨C.gates.map (relGate n m π), wmap n m π C.output⟩

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def Rel (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) : Prop :=
  n ≤ W.length ∧ W'.length + n = W.length + m ∧
    ∀ w : ℕ, W'.getD (wmap n m π w) false = W.getD w false

theorem rel_step (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) (g : Gate)
    (h : Rel n m π W W') : Rel n m π (step W g) (step W' (relGate n m π g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv : (relGate n m π g).op.eval
      ((relGate n m π g).inputs.map fun i => W'.getD i false)
      = g.op.eval (g.inputs.map fun i => W.getD i false) := by
    simp only [relGate, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    exact h3 a
  refine ⟨by simp [step]; omega, by simp [step]; omega, ?_⟩
  intro w
  simp only [step, hv]
  rcases Nat.lt_trichotomy w W.length with hw | hw | hw
  · have hlt : wmap n m π w < W'.length := by
      unfold wmap
      split
      · have := (π ⟨w, by assumption⟩).2; omega
      · omega
    rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ hw]
    exact h3 w
  · have he : wmap n m π w = W'.length := by
      unfold wmap
      split
      · omega
      · omega
    rw [he, hw, getD_snoc_eq, getD_snoc_eq]
  · have hge : W'.length + 1 ≤ wmap n m π w := by
      unfold wmap
      split
      · omega
      · omega
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

theorem rel_fold (n m : ℕ) (π : Fin n → Fin m) (gs : List Gate) :
    ∀ W W' : List Bool, Rel n m π W W' →
      Rel n m π (gs.foldl step W) ((gs.map (relGate n m π)).foldl step W') := by
  induction gs with
  | nil => intro W W' h; exact h
  | cons g gs ih =>
    intro W W' h
    exact ih _ _ (rel_step n m π W W' g h)

theorem rel_init (n m : ℕ) (π : Fin n → Fin m) (x : Fin m → Bool) :
    Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x) := by
  refine ⟨by simp, by simp; omega, ?_⟩
  intro w
  unfold wmap
  split
  · rename_i hw
    rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simpa using hw)]
    simp
  · rename_i hw
    rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp; omega)]

theorem relabel_size {n m : ℕ} (π : Fin n → Fin m) (h : (Fin n → Bool) → Bool) (s : ℕ)
    (hc : HasCircuitSize n h s) : HasCircuitSize m (fun x => h (x ∘ π)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := hc
  refine ⟨relabel n m π C, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact ⟨(ok g0 hg0).1, by simpa [relGate] using (ok g0 hg0).2⟩
  · simpa [relabel, Circuit.size] using hsz
  · intro x
    show _ = h (x ∘ π)
    rw [← hev (x ∘ π)]
    have := (rel_fold n m π C.gates _ _ (rel_init n m π x)).2.2 C.output
    exact this

end PEqualNP.Outside.V_meta_98893__k10.PermInputs

-- Pairs-BFS lower-bound engine (backward runs over row pairs, hashed state tables): adapted from sonuishaq67
-- (open-goat/pequalnp-proofs PR 78944), Apache License 2.0.
namespace PEqualNP.Outside.V_meta_98893__k10.PB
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

end PEqualNP.Outside.V_meta_98893__k10.PB

namespace PEqualNP.Outside.V_meta_98893__k10

open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def fw (c : List Nat) : Nat := List.foldl (fun a x => Nat.lor (Nat.shiftLeft a 64) x) 0 c

def g0 (x : Fin 6 → Bool) : Bool := (18446725308996435968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

namespace PB.Lf0
def fT : BFn 6 := fun x => (18446725308996435968 : ℕ).testBit (tableIndex x)
set_option maxRecDepth 1000000 in
def rowsT : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 14, 15, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 37, 38, 39, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 14, 15, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 37, 38, 39, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 14, 15, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 37, 38, 39, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 14, 15, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 37, 38, 39, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 14, 15, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 37, 38, 39, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 14, 15, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 37, 38, 39, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 14, 15, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 37, 38, 39, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 14, 15, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 37, 38, 39, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 14, 15, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 37, 38, 39, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 14, 15, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 37, 38, 39, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 14, 15, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 37, 38, 39, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 14, 15, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 37, 38, 39, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 14, 15, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 37, 38, 39, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 14, 15, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 37, 38, 39, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 14, 15, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 37, 38, 39, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 14, 15, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 37, 38, 39, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 14, 15, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 37, 38, 39, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 14, 15, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 37, 38, 39, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 14, 15, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 37, 38, 39, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 14, 15, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 37, 38, 39, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 14, 15, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 37, 38, 39, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 14, 15, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 37, 38, 39, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0xaaaab6daaaaaaa, 0xadb6aaaaaaab6daa, 0xaaaaaadb6aaaaaaa, 0xb6daaaaaaaadb6aa, 0xaaaaab6daaaaaaaa, 0xdb6aaaaaaab6daaa, 0xaaaaadb6aaaaaaab, 0x6daaaaaaaadb6aaa, 0xaaaab6daaaaaaaad, 0xb6aaaaaaab6daaaa, 0xaaaadb6aaaaaaab6, 0xdaaaaaaaadb6aaaa, 0xaaab6daaaaaaaadb, 0x6aaaaaaab6daaaaa, 0xaaadb6aaa0000000, 0x0, 0x0, 0xffffffffffc00, 0xffffffff, 0xffc0000000000fff, 0xfffffffc00000000, 0xffffffffffc000, 0xfffffffff, 0xfc0000000000ffff, 0xffffffc000000000, 0xffffffffffc0000, 0xffffffffff, 0xc0000000000fffff, 0xfffffc0000000000], fw [0xccccdb6cccf333, 0x36db333ccccdb6cc, 0xcf33336db333cccc, 0xdb6cccf33336db33, 0x3ccccdb6cccf3333, 0x6db333ccccdb6ccc, 0xf33336db333ccccd, 0xb6cccf33336db333, 0xccccdb6cccf33336, 0xdb333ccccdb6cccf, 0x33336db333ccccdb, 0x6cccf33336db333c, 0xcccdb6cccf33336d, 0xb333ccccdb6cccf3, 0x3336db3330000000, 0x0, 0x0, 0xfffffffffffff, 0xffffffff00000000, 0x0, 0x0, 0xffffffffffffff, 0xfffffff000000000, 0xffff, 0xffffffffffffffff, 0xf000000000000000, 0xffffffffff, 0xfffffffffff00000, 0x0], fw [0xf0f0e38f0ffc3c, 0x38e3c3ff0f0e38f0, 0xffc3c38e3c3ff0f0, 0xe38f0ffc3c38e3c3, 0xff0f0e38f0ffc3c3, 0x8e3c3ff0f0e38f0f, 0xfc3c38e3c3ff0f0e, 0x38f0ffc3c38e3c3f, 0xf0f0e38f0ffc3c38, 0xe3c3ff0f0e38f0ff, 0xc3c38e3c3ff0f0e3, 0x8f0ffc3c38e3c3ff, 0xf0e38f0ffc3c38e, 0x3c3ff0f0e38f0ffc, 0x3c38e3c3ffffffff, 0xfffc0000000000ff, 0xffffffffc0000000, 0x0, 0x0, 0xfff, 0xffffffffffffffff, 0xff00000000000000, 0x0, 0xffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffff0000000000, 0x0, 0x0], fw [0xff00fc0ff0ffc0, 0x3f03fc3ff00fc0ff, 0xffc03f03fc3ff00, 0xfc0ff0ffc03f03fc, 0x3ff00fc0ff0ffc03, 0xf03fc3ff00fc0ff0, 0xffc03f03fc3ff00f, 0xc0ff0ffc03f03fc3, 0xff00fc0ff0ffc03f, 0x3fc3ff00fc0ff0f, 0xfc03f03fc3ff00fc, 0xff0ffc03f03fc3f, 0xf00fc0ff0ffc03f0, 0x3fc3ff00fc0ff0ff, 0xc03f03fc3fffffff, 0xffffffffffffff00, 0x0, 0x0, 0x0, 0xfff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffff0000, 0x0, 0x0, 0x0, 0x0, 0x0], fw [0xffff000fff3fff, 0xc003ffcffff000ff, 0xf3fffc003ffcffff, 0xfff3fffc003ff, 0xcffff000fff3fffc, 0x3ffcffff000fff, 0x3fffc003ffcffff0, 0xfff3fffc003ffc, 0xffff000fff3fffc0, 0x3ffcffff000fff3, 0xfffc003ffcffff00, 0xfff3fffc003ffcf, 0xfff000fff3fffc00, 0x3ffcffff000fff3f, 0xffc003ffc0000000, 0x0, 0x0, 0xfffffffffffff, 0xffffffffffffffff, 0xfffffffffffff000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0], fw [0xfffffff0003fff, 0xfffc000fffffff00, 0x3ffffffc000ffff, 0xfff0003ffffffc00, 0xfffffff0003ffff, 0xffc000fffffff000, 0x3ffffffc000fffff, 0xff0003ffffffc000, 0xfffffff0003fffff, 0xfc000fffffff0003, 0xffffffc000ffffff, 0xf0003ffffffc000f, 0xffffff0003ffffff, 0xc000fffffff0003f, 0xfffffc000fffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfff0000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]]
def NN : ℕ → ℕ
  | 2 => 22
  | 3 => 118
  | 4 => 436
  | 5 => 1089
  | 6 => 811
  | 7 => 55
  | 8 => 1
  | _ => 0
def HTl2 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfae4cdd8f4a4777f, 0xdfdd049cdfa5ab8d, 0xcf4c59eabd97c91d, 0xb041667ca99784c7, 0xa65c92689f92fd35, 0x97d3c3a9900c4c5c, 0x7701ec0a5d7f9016, 0x5d0fb78158992b2f, 0x496b172642406dcb, 0x3cab6746222ff445, 0x1a07ee42138cecb3]]
def HTl3 : List ℕ := [fw [0x8c472b6589f08ee5, 0x86fd583f86b9cf6a, 0x8694188984bb6dfa, 0x7f7d63fa7f75803a, 0x7d5ae7b57c84d525, 0x768dbaea72c86f17, 0x7274085d64b80082, 0x5ebbaea45e944aa2, 0x5de59c145881d9a6, 0x55235cb353fe3426, 0x507883684ce7cb3d, 0x4b379c4947ec0e24, 0x4641a8bb43829224, 0x432cd0f742a679c9, 0x42041711403529da, 0x3f42a6d63bacdcb2, 0x3acc727f381d8399, 0x358b8b60347de563, 0x32042e2a31a85520, 0x3050e8a12fea2be4, 0x2bba064829e91b94, 0x257389ea2221a447, 0x1f4b3b041f2944b3, 0x17669b0c174b2c91, 0x1725668f1705908d, 0x13c0b81313a154ac, 0x12ea5c7d11b72a15, 0x110574a210e11785, 0x100ebeab0f859c48, 0xba9c9610b2131d4, 0x91743f50751eccf, 0x48eddc800d6eb40], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xf9575074f6e3b73e, 0xf5a1f535f06afa8c, 0xeffb21f7efe20f84, 0xebefde70e84fa015, 0xe842ab2ce76d4f87, 0xe25a8bf7e11e1c7a, 0xe08eb58edc56819c, 0xda9314aad9743771, 0xd696b329d2d5f7ee, 0xd25f212dcf60c1e3, 0xcdd42d14c9baec73, 0xc754e7e0c67ed550, 0xc47a0554c27601e6, 0xb6db59e9b698f65f, 0xb688f75ab606ac57, 0xb5b2e4cab14c2af1, 0xb0bae8c5ad947f44, 0xaadb8d44aa62923d, 0xa98c7fada59aa625, 0xa048b0539dfbbc32, 0x9b296a1d9ab34515, 0x9a8f2d459a28ef4c, 0x995585ba987f732a, 0x983c20d89814bcd6, 0x95fe69bf94c7f204, 0x92cc3dfd90c57923, 0x8dd038538d3dfa3e]]
def HTl4 : List ℕ := [fw [0x2576d02223a508bf, 0x238a6589237a49d9, 0x21f3e6e321f38e0c, 0x21a8e774211d7b7c, 0x207f25e6202964b9, 0x1fba1c7f1f381cb3, 0x1ecf45fd1e285f61, 0x1dae523a1d247f09, 0x1cdbf9601b2de5e5, 0x1ada34731ac75433, 0x19f7359419f170a9, 0x18a9707418822690, 0x186d6b1b17a94778, 0x16d334e815994d54, 0x1436217413a9facc, 0x13413f7112881f22, 0x12219f6611b72a15, 0x118ad825111a41ef, 0x10e117850f703fa0, 0xd9c0cd40d6af8ac, 0xd5a1e7d0b67bc8d, 0xa91a9fd0a70603a, 0x8f41dee08cfb8f6, 0x8316b8c080fb71c, 0x80cf93807d623ed, 0x739a48c05de5931, 0x5913f76057e2e45, 0x48960480465b24e, 0x35a8df30304c17f, 0x239c5f301b3b435, 0x10fbfad00f9028d, 0xeb533900505857], fw [0x4e57ba4c4d54dce6, 0x4cbb767c4c43c32d, 0x4c3ab8d64b379c49, 0x4b1cbaf64aa72e82, 0x4a90944e4a3f248e, 0x49d11bf249c6c464, 0x48f0b1d4489e4f45, 0x487a95644821623a, 0x465ba7f84641a8bb, 0x459dc8e744bac491, 0x4420df9f42cdeaa7, 0x4295d37241cbb3a0, 0x3fa9d72f3eef22d9, 0x3ee2f87d3c8acc81, 0x3c77ea283c0bca20, 0x39a235a9399a21ff, 0x38c40f6f381ceaba, 0x37739e5d3767f610, 0x36e88446361271b6, 0x34210b39339a5243, 0x334af8a932c8f682, 0x32bb7edf325e083e, 0x3232b73e32270ef1, 0x31f2e3f231ce1611, 0x312b64bb30c0d877, 0x308f72993057a849, 0x2e14d4982d7a97c0, 0x2c9db1cd2b6adda5, 0x2b278b532b002751, 0x2a5178c3299d9e54, 0x28b266a52834300b, 0x2813c1aa25b7a878], fw [0x751150987506cd42, 0x7403b35272b52c54, 0x72886cf7711c974b, 0x70fe97b87085eeb9, 0x704684bb6fb952b5, 0x6f8a2fd06ef8129b, 0x6ee748726e5a37df, 0x6e2fd60f6e22000b, 0x6d4785d86ca2874a, 0x6a786b966a4a70f5, 0x6a3fff6d69fa7dce, 0x69beae0769821da4, 0x691950c06905fa74, 0x68ac0b146651c867, 0x65fe711465c16269, 0x6571efaa654a8ba8, 0x64eb4fd964adcc07, 0x63d7b977633c74a2, 0x62c8fa335ecf8039, 0x5e1a63e85dfb8d83, 0x5c3df2635b96efe7, 0x5ac9e6ff5aa09163, 0x596a3fcb586c411c, 0x5844dd1a57f13c07, 0x57962e8c56cd939f, 0x568dcef255f7810f, 0x54902d7e5452f49f, 0x541788bf53a26400, 0x52e2ddc05184aa4c, 0x510b9f9c50788368, 0x4ff083cb4f7f0acd, 0x4f709c1f4ed6a1a0], fw [0x9c693b939c4c73ea, 0x9ba826f69ba7895a, 0x9b3a50e89ab7b7a2, 0x9a3d574599e2ab65, 0x99cde54899c22a33, 0x97c7fd47973cb4cb, 0x968b31e296673fd7, 0x9666a23b9612d1b8, 0x95810ffe94a7c2f7, 0x94a1c44693c255b6, 0x934effad9125642e, 0x90e4892390139d9a, 0x8fc86d328ef654b8, 0x8e56777a8cf95788, 0x8cbcf1008c3a425c, 0x8b6ca85f8b642fcc, 0x8ad2b67b8a911306, 0x893644e88915905b, 0x88f90f2987a6bc30, 0x86ec5a5c862aeef3, 0x860c637b85af84ad, 0x8594aee2841128bb, 0x829739e78265d511, 0x81b650a38152cb48, 0x7f13edee7de80d60, 0x7d2b9e427cc779a4, 0x7bbd46957a858f5f, 0x79f75e7479cd7b45, 0x778bc10776ea5729, 0x76db4f6e76a222e3, 0x75fdfd017547855f, 0x7538b49a7527ea71], fw [0xbdbbdeb5bd4e6cef, 0xbbe88e1dbbb499b4, 0xbab56d99ba7a5f40, 0xba4c0a67ba438256, 0xb913120cb8d7548a, 0xb85ef460b840234b, 0xb7cbb5c8b788e1d0, 0xb6ff025db6749ec9, 0xb66b8430b6067d9f, 0xb47fe9f1b2baf2d1, 0xb279cb50b1fbc655, 0xb16092eab125b3c5, 0xb0556464b0535aeb, 0xafe1aae4afd28bb0, 0xafcd7ec2afa5a908, 0xaf5bb4efaecf2cec, 0xaea69726ae6363ec, 0xad7a0bb2aae60bde, 0xaa91a491a965b007, 0xa94276f2a850fa59, 0xa84376f7a6ac2289, 0xa5a1f01ba3cc81fb, 0xa3028fd8a2fa2921, 0xa2819cfca1ed05a1, 0xa1aa22b2a1769916, 0xa06108fca05b2919, 0xa00bc6c09fb1aa15, 0x9f8ef05e9f0ecc67, 0x9e10242b9e0c9c4a, 0x9d6652d99d22867a, 0x9cc659549c838f5c, 0x9c7d9bea9c73ce79], fw [0xe10230dae0a1a76a, 0xde9b66e9de2306bf, 0xdd4cf42fdd2a4d18, 0xdccc0153dc656b57, 0xdbe3dfcddba773bb, 0xdad8d129da9314aa, 0xda1e128cd947fffc, 0xd8eb4378d8724b8e, 0xd8621fd9d82ed75e, 0xd80fa2fcd7fed2a3, 0xd7e965f9d6e83ddf, 0xd6e73f61d6d4ce07, 0xd6a2f8aed597ea0a, 0xd4a462e0d42b2ae0, 0xd4273072d35a67fb, 0xd3209450d2cebbdd, 0xd24a81c0d1e91f6f, 0xd1ad0520d05d360f, 0xd04745a1cef35b3b, 0xccf3124fcc8d742e, 0xcba32596cb5c912e, 0xcae54015ca5e01f1, 0xca0f2d85c86f1201, 0xc7e1b003c7694fd9, 0xc757cd95c6933d49, 0xc51d1ad2c4ec4846, 0xc4aeee8fc4387e73, 0xc4198610c3850b31, 0xc2664087c24bb608, 0xc1c06d9cc14cee24, 0xbfb851c0bfab6127, 0xbee23f30bdcf5e2e], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xff7a0beeff004ae4, 0xfed8e6e2fe2a3854, 0xfcef0a94fce3eed0, 0xfa8fedfcf9eb42d1, 0xf9572364f900944d, 0xf8ea0f48f8dc7094, 0xf8a7eb94f86bc6a8, 0xf7a307b1f695f636, 0xf5bb4809f4e95a8b, 0xf4e5e17df2bbe724, 0xf2a958b7f1e967cf, 0xf0d1068af0d026de, 0xf0cdd6b1f0aea24f, 0xf0551e96ede1bf0b, 0xed5705e4eca880b0, 0xec9db115eb6dbb30, 0xeb6d441ce996a16c, 0xe874f848e7bc3c31, 0xe7adc9abe79d4921, 0xe6db0c9be5bd8ce9, 0xe559b551e4f3f5b4, 0xe483a2c1e3dc4e08, 0xe3c4bd87e363edde, 0xe2e0fb79e28ddb4e, 0xe26ce28ce25c6202, 0xe1a65276e1a648d5]]
def HTl5 : List ℕ := [fw [0xf7c85250f2f4b00, 0xf23a2b30eff669c, 0xeef77b40ecb423e, 0xea435410ea1b838, 0xe6d5ab70e549aab, 0xdfac5310d974827, 0xd6af8ac0c435fed, 0xc1f17020bf484b0, 0xb7c24860b67bc8d, 0xb4a2f900b268ec8, 0xad31c6e0aa611f6, 0xa9e322b0a91a9fd, 0xa783d790a772b82, 0x9c6b9e90999599d, 0x95e40360923b1ad, 0x9162a8c09009182, 0x8f0a75908241f15, 0x81354ec07fcbb13, 0x7944099074e0c85, 0x6c0e43006738198, 0x5ecc42605e23e02, 0x54283c0042d5bf4, 0x408bb9503f18ebd, 0x38c782503787aa1, 0x374db710348ac56, 0x331ef3602f92ab5, 0x2f107d102edbb85, 0x2e26db901f7f72c, 0x1b3b435012271ab, 0x10d6a8600f63ac6, 0xd9e3cb00b0ef95, 0x615a7f0027d9a4], fw [0x20b2132820a8fa20, 0x1fb881a61f4be91c, 0x1f47a8d31ea73533, 0x1ea005af1e9454f3, 0x1e79f4911e4f9a47, 0x1e48abf71e26c8ba, 0x1df2d9ef1dd6de09, 0x1dc0de811dae523a, 0x1d9a90701d559b37, 0x1cec74ae1ca66af1, 0x1c8e64081c8655ac, 0x1c5e3ee41c4f2750, 0x1bcf3a7e1bb8ec60, 0x1ba15e001b8d891e, 0x1b424dde1b40f187, 0x1b2f87451a313425, 0x1a019e7719e064a1, 0x1987604319708cd4, 0x18d82fd318c6d8f7, 0x18b47dad186d6b1b, 0x18360f9b17bdaf71, 0x17638e5d16e79ce1, 0x169f1cbc164ca1ff, 0x1573d850135047ed, 0x1310a1ae12e069e8, 0x127a355d123a4928, 0x120059e211e96046, 0x116b514611643698, 0x115e359d112a4752, 0x10ecf0e010d59f39, 0x105408671028f4d3, 0xfc58a440fb769ca], fw [0x2d870f992d1b0987, 0x2d0205112cf188dc, 0x2be427af2bdac07f, 0x2baa567d2b77232a, 0x2b5e10a32b315c55, 0x2b2e1bc72b0ee765, 0x2aa258d92a5170a8, 0x2a00e92629e1e70e, 0x29b80a3e29520cb6, 0x294056ef28ff555c, 0x28f4c24128e12850, 0x28dbe30928c2fdbe, 0x28743580283a9161, 0x2834300b282aa957, 0x28065aca27c11df2, 0x27afbccb27446098, 0x272b3e56271b165c, 0x271b082d270ed69c, 0x26cbfc1c26ab1b60, 0x26759bdd266f8b38, 0x265990052611794b, 0x25ce00462552e0c7, 0x25188a5024fc2578, 0x24e2036224ce50fb, 0x24a4dadf2477231f, 0x242c7ab523bb0aa5, 0x2382169f23566825, 0x2331831023051d73, 0x22e7ba28229515a6, 0x228ce36f21da2f3d, 0x21cf4b2721b0e7b1, 0x219ca76e217b52fa], fw [0x3cec8fd63ca6fc7c, 0x3ca57bf43c91102f, 0x3c8354d93c30c54e, 0x3c0bca203b734dd7, 0x3b409f1d3b34f6d0, 0x3af821453ace8817, 0x3a5b74f33a3d86c8, 0x3a21436d39eb0104, 0x39da510439769381, 0x392278423866b366, 0x384de47d384c65b2, 0x3823007537dcd448, 0x3772ebf83706c1b8, 0x36f4df7236b7af15, 0x36887f9f36261da3, 0x35c6f37235b68729, 0x34f82dc834add35c, 0x3481c85234357332, 0x3424a90934221b38, 0x34210b39340e0f30, 0x335f60a2334af8a9, 0x3337fca032baecce, 0x32b1f4a632534594, 0x3200421d31ecc37f, 0x31e27e0a31787766, 0x31772f263156378b, 0x312a2f8d30c1e1e4, 0x307243743031b616, 0x301a2aa12f7bac13, 0x2f41d0452f37de65, 0x2ea599832e92f3d5, 0x2dfbd26c2da97619], fw [0x4c5190ad4c4abe39, 0x4c4158934c3ab8d6, 0x4c1fe9904ad7e0b1, 0x4ab9f7554a92d439, 0x4a44199a4a19efba, 0x4a0eff2e4a01ce21, 0x49c36ff24931d5ae, 0x48e367c748cbb5e6, 0x48b7bf0e488bcea4, 0x487a956447ecca2d, 0x4774ff58467859b4, 0x4659cc4846350701, 0x4615e482460ee9e3, 0x45f4c77045efa881, 0x45c688dd4598b460, 0x45930c0b451b2198, 0x44bac49144111e40, 0x438acec743773e65, 0x435462ff433ec566, 0x42c736da42bdf62b, 0x42baed234299fb75, 0x426e836c426abc4f, 0x42593a7c42471f6a, 0x4217dfbe41f43f6f, 0x41f1244a41e7e39b, 0x418027a34141cd2e, 0x40f41fe240aec162, 0x409a5d3340078e1c, 0x3fc958863f622a8c, 0x3dc2def83dac7ba7, 0x3d7d0f0c3d6722bf, 0x3d3f3ec03d359d14], fw [0x5ba073345af95394, 0x5ae714e05ad3b582, 0x5a810a4f594ab362, 0x5939dcc558b834c5, 0x58b399bb58931b98, 0x58921d1a5880a915, 0x586fdeec58594513, 0x57e6165d57d7b2c1, 0x57aa9685577eb5cb, 0x576f64c0575c67c7, 0x5662c4c556444c36, 0x562075d7561aaf1b, 0x560a748f55ccf311, 0x55c95e5b5551ab0c, 0x552ac60b5511719d, 0x53f8f5a653b396ef, 0x538e535e5372b29c, 0x53049e115296cba2, 0x525fcd51520813c8, 0x51cda9ab5186d037, 0x518346c751223ae2, 0x5100471450c98d70, 0x50ad34375088773c, 0x5011eb4b4fee4efd, 0x4fc185554f163b50, 0x4eef3ca34ed3f898, 0x4e83c0264e0c6e5d, 0x4dfde6084dc9f19f, 0x4db574244d9b539d, 0x4d9aac444d32efd2, 0x4d2f93964d2d6793, 0x4d2bc2504c976fa8], fw [0x68b8509968920dad, 0x689168d068375dbd, 0x67cf4a3d678fcd5b, 0x67439e6e67369edd, 0x67366bda6716955b, 0x666d8bde66663060, 0x664082cb6612241d, 0x65c971986571efaa, 0x653a942a652a25c3, 0x6501e6dc64c23400, 0x649610e86473b9f3, 0x6454b0cf6432e003, 0x642bb0d563ec2170, 0x63b7c385636547ce, 0x6351268e6332b01c, 0x62785cdf6267a144, 0x625c9d8c61ec7303, 0x610dbc7d60cbb545, 0x60b9ca01601fc53f, 0x6015263d5ff51839, 0x5fe4ee775fde7cca, 0x5fa80cab5f8bd500, 0x5f6268d35f23af06, 0x5f086a3a5ed1fa1b, 0x5e76df0c5e2ecbe1, 0x5da486325d809351, 0x5d604df95d588cf6, 0x5d57794b5d4e589c, 0x5cfa98005cac0bb5, 0x5c9d4ee65c7685c4, 0x5c3df2635bcfc6cd, 0x5bc892795ba8b9d0], fw [0x757945c9750adf59, 0x745cf91f7439488d, 0x73bf3e7773872a4d, 0x7386537573840bb1, 0x73643f357363d399, 0x736335fd7343775c, 0x72886cf7727b0497, 0x726119717227389f, 0x721d0edf721c6a10, 0x71b4ae22719e5808, 0x717953f17130ff44, 0x7120351b711b8e4d, 0x71099b4270b08929, 0x708783e37067a3db, 0x705aecb470385eaa, 0x700ffea26ff1d056, 0x6fda76996fcb610b, 0x6fb2d7be6f6a7b84, 0x6f4329476f42921f, 0x6f16f72f6ef54e7b, 0x6ed43f2d6ecf4a48, 0x6e7fd7896e587387, 0x6df937b86de11ce5, 0x6d4785d86d02f4f1, 0x6c7785fc6c336a77, 0x6bc9b6b06ba39d64, 0x6b8f2e416b2b4d49, 0x6a648ef869e3ea43, 0x69c6106a69c13a35, 0x69b984c2698e6329, 0x696c97f46953abdf, 0x6909868f68e45815], fw [0x8664195d866243c9, 0x85b34b2085929961, 0x857579c485224508, 0x851c29458476ea21, 0x8468b60384404e1c, 0x841128bb83a0d791, 0x838d042e8365a02c, 0x829440728238bbd4, 0x8217e53281f05f9f, 0x8174721c81292d98, 0x805fb2e57fff239a, 0x7fdb816b7ee99963, 0x7eb309007e8326ba, 0x7e4b30d77e14b521, 0x7df7cd837daa69aa, 0x7d5d9cbe7d119b31, 0x7d085a827ccc38ef, 0x7caf91ab7c984486, 0x7c8433457c624415, 0x7c3d8f3a7ba6b8dc, 0x7b91123f7aadfaa8, 0x7a62aed17a1ef708, 0x7a0f6a1c79f56c75, 0x799ce0ef798c9c41, 0x795102b479127194, 0x78e462ac7869828b, 0x783c5f04783c2b2f, 0x780edf6477d31ec0, 0x77c77363776f0d3c, 0x776d56b876efe04b, 0x76ca790a76556db7, 0x75dc1d4175c86b02], fw [0x97759aef97511cc4, 0x97489e2997401618, 0x971e744996d318f2, 0x96c0ea1b967b0a34, 0x96726e82966466ce, 0x95fd066295cad8df, 0x955b03f394bc2af0, 0x94a524c5943e12cd, 0x93e09e5a935e50d7, 0x9336b31c93070a6d, 0x92cb0d6c92bdf65b, 0x92a3a96a929d38ef, 0x925daa2e924d371e, 0x9228b7689223783a, 0x9222171891ca8fd0, 0x9115a2cf90e55a0a, 0x90da3ea49081d907, 0x8fd089f78f9e8004, 0x8f39a91f8edbb888, 0x8ece89e98d4575b4, 0x8d1f109a8ce7d049, 0x8ce12ff98c7a3c13, 0x8bec84c28bebfec8, 0x8ba472eb8b86345d, 0x8b15ec388af613e7, 0x8a910aa38a769f74, 0x8a3a21a389e28406, 0x89905b81891e5cef, 0x884dde7a884523ac, 0x87de5ba5873146be, 0x86f53fa286ef8593, 0x86cb4c10867b1810], fw [0xa32be4c3a2e24897, 0xa2dbcd27a2c8b8c8, 0xa25feb04a25956a5, 0xa2562f9ba219ae94, 0xa1e36e18a1923f65, 0xa18e02c5a186a747, 0xa180d031a160f9b2, 0xa15cd114a0eb93c2, 0xa0bc2cd5a0b81b7e, 0xa08e8bdca04a9caa, 0xa00bc6c09fd16b40, 0x9f7527b69f748a1a, 0x9f0c98579f0303d3, 0x9eea37969e7d732b, 0x9e4d191a9deafda4, 0x9dafac259d7d1473, 0x9cf0a44b9cb9040a, 0x9ca7f4e99c60046e, 0x9c1abfdf9bf3c132, 0x9be29a259b4da4bd, 0x9b0c87959b042e58, 0x9af142489ab6730e, 0x9aa0a39a9a9f30d3, 0x9a4dbe839a28e121, 0x9a250f0299f27102, 0x99c21cb4999e95b1, 0x9977abf3995d77c7, 0x994f42c8990c31fb, 0x98d655119889ad70, 0x986998bb97dc6540, 0x97c9561b97be7be4, 0x97b5013e9793862b], fw [0xb1fbc655b1cf7465, 0xb173b316b125b3c5, 0xb07f8efeb069cc5d, 0xb05166f8b03e81ef, 0xafcb4f9faf8c7d46, 0xaf7d7006af652af2, 0xaf22c4b1aef80a27, 0xaedfb55eaedcf3d6, 0xaeb9b842aeb38b56, 0xae992abbae8f1862, 0xae19505bad5b8644, 0xad321fc8acf99cc8, 0xac39689eac1077b7, 0xabbe8a27abab3d1d, 0xab7e8201ab7b639b, 0xab65f2a4ab53ff99, 0xaafaed80aaaec7bd, 0xaa9e0dc0aa6af743, 0xaa3c34adaa15c562, 0xa9eae9ffa9be9f5e, 0xa994e4b3a976c11e, 0xa96ef0dba958a31a, 0xa95672bea94276f2, 0xa919ae9fa894d017, 0xa81a9f25a7ed0a7f, 0xa79a3dc4a721add6, 0xa6f1cd12a5e47bbb, 0xa5d6d6f1a597a027, 0xa596a1a9a45b6d92, 0xa45135d5a409554d, 0xa3d8c780a3cc81fb, 0xa37eaad5a353eae6], fw [0xc359f246c3516a35, 0xc2d9f247c2c84fb5, 0xc2601e01c220f9eb, 0xc1fae208c1ee59ab, 0xc1d4d595c172be5a, 0xc1502e4ec107f559, 0xc0ae7db4c05f5663, 0xbf69764ebf58f5c4, 0xbf2bbd2ebeb293ae, 0xbea2dc97be3da6e5, 0xbdb27588bd9e3b2c, 0xbd3f1036bcee5a42, 0xbcd7e2ddbccef0e3, 0xbc83202bbc31d73b, 0xbc01d04dbb207f4b, 0xbb1f9a81bb1e6f44, 0xbb13d859ba86e2d1, 0xba4987f1ba0d2743, 0xb9f7fcfbb9c01b66, 0xb961ff19b95b2c28, 0xb955e10eb94f717a, 0xb8a4077db7fe2917, 0xb7efec9fb75234fa, 0xb7464c67b725ba79, 0xb687f391b5774e82, 0xb5629b17b4e5f9bb, 0xb49451eab43fd0cc, 0xb438f146b408e5f2, 0xb3bd4d9eb39f8c70, 0xb3603ab5b35cd5eb, 0xb350f9c9b2947dcc, 0xb27397e6b1ffd9be], fw [0xd07b7adad05d360f, 0xd05bad9ad053cdcf, 0xcffc6f88cfe7f01a, 0xcfb87ae6cf8a21b7, 0xcf5022c8cf462363, 0xcf068f47ceb496bb, 0xce95f60dce3dc94a, 0xce3c6cf3ce2b02b1, 0xce114ccecda1e413, 0xcd942c33cd64e482, 0xcd22220eccd01131, 0xcca18e20cc70e871, 0xcc353531cbb78d8f, 0xcbaf79e5ca98b421, 0xca5e01f1ca43f559, 0xca1f3587ca0f3ba9, 0xc9a51472c97592a8, 0xc973af9cc966c8a4, 0xc95d01e7c9308243, 0xc8fe47fac8fddc2c, 0xc86a4ef2c8534514, 0xc83d38d5c828356a, 0xc823fd63c81ad966, 0xc7772685c727030a, 0xc6b0f62ec6668b39, 0xc636631fc5e7361a, 0xc51d1ad2c51867d2, 0xc4de4e68c4cbf7f2, 0xc4b0d268c496e449, 0xc495d28dc4427e68, 0xc3e9a4ffc3e86c4c, 0xc3c05d99c3bfbffd], fw [0xe0e00aece0d45392, 0xe06d1232e0605500, 0xdfd75939df4c0b94, 0xdea5d1e9de4860c6, 0xde2306bfde07957f, 0xdd865d96dd4cf42f, 0xdd4cec14dd4628bc, 0xdd21f32bdccc0153, 0xdcbc8668dc70b3c8, 0xdc70162cdbdca3bc, 0xdbb7f2fedb35f819, 0xdad51b76dad32974, 0xdaab3837d9fc5fc5, 0xd8f6764ed8dfa273, 0xd8d48f75d896058c, 0xd7e10c0cd7bff2fc, 0xd7412ae0d6edfd14, 0xd6dfe2f6d6dc683a, 0xd6cefea6d6c8e95a, 0xd6450603d62cfe7c, 0xd5e6a30ad5ac9d01, 0xd53d56a7d536f594, 0xd49f9b73d49822da, 0xd480dde2d3e5f1c9, 0xd3aacb52d34ce3cb, 0xd2b3fd12d2971df0, 0xd24b9a9fd226c997, 0xd221fba9d20043c1, 0xd1ff6595d1e2753f, 0xd19b811bd1927c85, 0xd137c810d13715a6, 0xd122e901d103bab0], fw [0xeeced0dfee9cb0f7, 0xee80b19cee657e41, 0xed9fac99ed53be94, 0xed4f2139ed27bd37, 0xed1a1a75ed0a326b, 0xecfbcd14ecfa40fe, 0xec79ac45ec790ea9, 0xec40ee51ebc714ef, 0xeb84144feb7aca6b, 0xeb6a49e1eab430b4, 0xeab37bf0eaacf42d, 0xea819902ea4634f2, 0xea0964c3e9af8f49, 0xe983edd7e90c03c9, 0xe8e902aee8e2eb85, 0xe8ccd2efe826be42, 0xe7f67992e7b5258c, 0xe7a94ec8e730ee9e, 0xe72d65b0e6fc31d5, 0xe6cdc364e6906417, 0xe66c2fcee667aecc, 0xe65adc0ee6273f2e, 0xe6153ab1e5f70cb6, 0xe5735336e4fd662c, 0xe4b55b9ae42731e7, 0xe3c56eaae388e1a0, 0xe36b3103e363edde, 0xe35a21c7e3212749, 0xe2d791b0e2b69011, 0xe28ddb4ee204c2f4, 0xe1bb4ab6e185f405, 0xe14324c2e0f74dd8], fw [0xff8c4757ff65cf08, 0xff2c2f25fe5ceebc, 0xfe561c95fe443f31, 0xfdf3c95cfde55042, 0xfda2e7bafd8094e8, 0xfcaa187dfc1f39ec, 0xfbc9cf03fb910be3, 0xfb6808b3fac13fd0, 0xfa4a5fe2f9da44ad, 0xf988f712f945f45c, 0xf914fc46f904321d, 0xf8fa6df0f8ed9844, 0xf8cd63dcf8b2e23d, 0xf85ebdd8f813ecbd, 0xf7c69b01f7ad45ab, 0xf7224734f71a49f1, 0xf719553af6f3c951, 0xf6d9e10df6c323ed, 0xf6c24348f6a11270, 0xf67b45adf645722f, 0xf5b6688ff569fed8, 0xf551cc88f47ba30f, 0xf44d003ef4480ff3, 0xf3b2fe8ef3837fa3, 0xf3556b54f2a958b7, 0xf295e111f28300d1, 0xf2763894f2573252, 0xf1b1a4f6f14f27f8, 0xf0dd4c0ff0888f9b, 0xf07e1a01f03dd32e, 0xf010e569efe051b6, 0xef8ff28def1e3323], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffff92eb14]]
def HTl6 : List ℕ := [fw [0x1348fa2813437823, 0x132b155d12e069e8, 0x124e524f123f434e, 0x11783fbf1130dbb7, 0x112a47521106edf3, 0x108da1721018af9f, 0xfb7a36a0f7d2392, 0xf7244ea0ef24a3e, 0xef0192f0ee190da, 0xecb423e0ec23091, 0xead9c710e5cb90a, 0xe5b69190e2d7159, 0xe10958a0d974827, 0xd363cf90c7806bc, 0xb7c24860b767f0b, 0xae7c25e0aa611f6, 0xa3506030a1db3b7, 0x95e403609597ca5, 0x93e4c84091f4304, 0x8ee091b08e3663d, 0x87b4f73087a59ce, 0x873b6ec082df017, 0x7cda07f06fd7ce8, 0x6de7ad0064ea078, 0x50a769a04bdb1b4, 0x4327064035224ae, 0x348ac560332cfcd, 0x2ca940801dc383f, 0x1bea61501315b92, 0x127e33a01100743, 0xb0ef950099ce58, 0x7eaa61006dd89c], fw [0x27aded8e26ddc788, 0x261feb4f260edbfb, 0x25ef0697259c4be7, 0x25943d8b2549d8bf, 0x242c7ab523ee388c, 0x236164a023566825, 0x234b4c1622363624, 0x222c468521b1784c, 0x2190f0cc217b52fa, 0x21602394215a4f2a, 0x2134d26120876289, 0x20843c9a205b3961, 0x2021a81c1f8d10f8, 0x1f861c0f1f5a89de, 0x1eb6fe681eadf521, 0x1e65b1871e3669d6, 0x1e296b341df0b3a4, 0x1dae523a1dab5524, 0x1d6a03301d48fa87, 0x1c4f27501bbac062, 0x1bb669a61b8d891e, 0x1b639f431af0badb, 0x1a6efc441a6c1d7c, 0x19cad3471977457d, 0x18fc719c18ec5eba, 0x186d6b1b1809b7b7, 0x17a4f511171dd72f, 0x168c420c1605e37e, 0x15b94297159cd70f, 0x14be618d149ffdd1, 0x1489b95914310b45, 0x13e8ec991374e0cf], fw [0x3f4b076b3efbe232, 0x3ec832553eb7535f, 0x3e74f4db3e25cfa2, 0x3dfdcd943cb160bb, 0x3ca5f51c3b409f1d, 0x3b0a780539d462b5, 0x39bea71e39769381, 0x36e6c0053688f2e0, 0x36887f9f361a595f, 0x35fa226535e5956a, 0x35d80e9e358121cc, 0x35240fd5348c58e3, 0x3458fb89343f4434, 0x343573323424a909, 0x340e0f3033fd7bd5, 0x33a79750337e8f61, 0x335f60a2334c4fa3, 0x330ed10532efceed, 0x32ef345d325ff495, 0x321921cd3214aa16, 0x31ed4614313e9786, 0x30f5896830cf05d1, 0x306f465e2f935f64, 0x2f13188a2edbe825, 0x2e803be62df68fd2, 0x2dc621322d850afe, 0x2ccc561c2c8ffe7e, 0x2c82a0bc2b437326, 0x2ae8171c2a77f4c1, 0x29b63d1128e870dd, 0x2875f2be284769f7, 0x282afe0c2812b034], fw [0x5358002753271e08, 0x529555aa520813c8, 0x51ceb28d51a7953f, 0x517afe5d50db3461, 0x4fcf35df4f334cff, 0x4f0578824e35e021, 0x4e0490574d9aac44, 0x4d8417a54d5fba35, 0x4d34f26c4cc287de, 0x4c98b6a64c929fda, 0x4c4abe394ad7e0b1, 0x4ac62ed84a9a9896, 0x4a5724de4a44199a, 0x4a0207c149e781ca, 0x49df736e49c48606, 0x49bca94148e6804d, 0x48b7bf0e4886968d, 0x4837131b47f7e1e8, 0x47926819472d0613, 0x4696f5f2468af6eb, 0x4656f383462351dc, 0x45e4e4b545d0256e, 0x45c688dd45b4e45b, 0x4598b4604450c304, 0x443fb9eb4433329f, 0x44111e4043b8b6be, 0x43a5bfc14366cb12, 0x432f2b4c430fd47b, 0x426e836c41fe3905, 0x41e03a6d41284497, 0x40a291a5404dba50, 0x3f8c0e723f66d18c], fw [0x68ef67f268a106ad, 0x6885a03c67e3a32e, 0x67b200f567af8dac, 0x6770a20b66979e74, 0x66788e3c65ad5342, 0x650169066462149c, 0x62de095262ca5797, 0x62ac440d6297d7f9, 0x61985ae660fc969e, 0x606a4fa66032e181, 0x60037f445ecdf09e, 0x5e76df0c5e1f597c, 0x5d06dd855c809a7b, 0x5c6ea5d25c623ead, 0x5c5615f05bd4ed1a, 0x5bd2b11a5bab53d1, 0x5ba4b3815b312534, 0x5ad541415acea0f1, 0x5a8cd6215a3190a5, 0x59d7754f59c1fec1, 0x59b9ae1059b4029f, 0x59255e8a58b30d17, 0x588a7a17581c29ad, 0x57d30aa05767a98e, 0x575a06e8573b04d0, 0x5732266356ab2a78, 0x5662c4c5560524b9, 0x556b12bb5566164d, 0x5551ab0c55519597, 0x551a3bb454c40725, 0x54b65cbb54ab49a5, 0x5441fba953e04a2b], fw [0x7a83ea8e79c11e58, 0x79956bc27994830d, 0x7946468978eb0bc8, 0x784a387f77ec9bab, 0x77d23a1b77c77363, 0x7749270876fdcfd3, 0x76beb07676ba3330, 0x768e5cac76556db7, 0x7608c5bd7608101d, 0x75c2eb0e75b65cab, 0x75a1fa8c755b3a1d, 0x7554dc5c73600964, 0x72ea75a172be0391, 0x72a0d076729c4b08, 0x7227389f71c63878, 0x713ad046711cda2d, 0x70e3ec897046c79d, 0x704486bc702272f5, 0x700a5d176ffebc40, 0x6feb5aff6f5b80a7, 0x6e7fd7896e587387, 0x6e4d3da46e47e02c, 0x6e07df246dca91e3, 0x6d3998b46d1d1370, 0x6c73939e6c5f0e6d, 0x6c37aa6b6bd77437, 0x6b7e46b66b3abcac, 0x6aebda5d6aa79a34, 0x6a6b1d4f6a2a2d72, 0x6a11284569e4640b, 0x69ddc3bb69d9a751, 0x698b8a90693b15b5], fw [0x90aa445090949abc, 0x8f5bbcb28f00c112, 0x8eb408bb8dd6c008, 0x8d844e858ccac1f1, 0x8bfa2fe48bf49de9, 0x8bb5f6ec8b80fd30, 0x8b16b53b8b02bb07, 0x8a72305c89e1f2cc, 0x899442b88961547a, 0x891e5cef890be03c, 0x87fa2e9287cecf0f, 0x875b9914870253c7, 0x86fd93d386c1ac9f, 0x86b8355385eb9a0f, 0x857a8f1b85224508, 0x851732e784e4fced, 0x84b58589842671eb, 0x83dde1d0828da39e, 0x81776a6a8143c8c3, 0x812c154b80d55b42, 0x80cbd05e80880bd9, 0x801355947fefe964, 0x7f6479247f55ea67, 0x7f211c0d7e22ab32, 0x7dd38a607dd20514, 0x7dbb8daf7d40a29a, 0x7d119b317d085a82, 0x7ce57b1f7c8e1530, 0x7c675f907c624415, 0x7be06cb47b6a8da3, 0x7b594ad37b01e101, 0x7af0d2157ae79166], fw [0xa04a9caa9fedb4b9, 0x9fd686099f88f213, 0x9f7527b69f748a1a, 0x9f0c98579ebff310, 0x9e4bc64d9e4836dc, 0x9e0b33be9de9e080, 0x9de0a1a59dafac25, 0x9d917c6c9d7d1473, 0x9d65dbb89cebcf3b, 0x9c95a3b79bc97cb0, 0x9b1ec7879a369ea3, 0x9a28e12199f27102, 0x999d3b35997c268d, 0x992e6afd98d2bf31, 0x98c7b74298a03f93, 0x98373324981b0306, 0x97fcaca197dfefac, 0x97d1a7e697c4d0b9, 0x9761209497488a9a, 0x9716c89c97068c50, 0x96e780eb96d30161, 0x96c12dd096c0ea1b, 0x9640b60c961aa066, 0x9619009a96116e5b, 0x95f5b82895ef17d8, 0x9519b0c694fabcd9, 0x94d0c5b594b25aca, 0x94ae2b7a948fbc9f, 0x93a1d1f0935c5cfb, 0x92cbbf6092cb0d6c, 0x92807ced919d75cf, 0x9184ce9790c7633f], fw [0xb312c18bb252c023, 0xb2387b54b1288704, 0xb0739d5faf97d71a, 0xaefcd783aec1c48a, 0xae9814ddadf0032d, 0xad6ed435ad4e34d2, 0xad4012ceacf9034a, 0xace6af5facacd342, 0xac67a0c3ac1077b7, 0xac0d46ffab7b639b, 0xab673e84ab29dfc4, 0xaafc447daafaed80, 0xaa3524c6aa15c562, 0xa9851f0aa95a9a7f, 0xa926111ba919ae9f, 0xa90a6914a8da2464, 0xa8a93810a881d40e, 0xa7a84501a7915ab0, 0xa728cacba70bcf6b, 0xa6f8e583a6dbf9de, 0xa670435ea603e275, 0xa5c2a04da555e14a, 0xa54fd8d6a5209125, 0xa46c8c72a45b8c9c, 0xa44fa10ea4217f46, 0xa3d8c780a33e41ce, 0xa2dbcd27a2d00493, 0xa21a19daa219ae94, 0xa1fcf518a1dae22a, 0xa160f9b2a13e93bb, 0xa0e0d8cfa0c3c749, 0xa0753d05a05f04a3], fw [0xc9f22c2ec9e7ae79, 0xc9ca388bc9c56fea, 0xc94be4cbc8a6c27f, 0xc858aaf8c729f940, 0xc71b3a76c6d23d6b, 0xc699f051c64acb18, 0xc636631fc57ffea2, 0xc53fbf1ac4e1efe6, 0xc4a84dc7c463d975, 0xc42c5723c4159a03, 0xc29d02f7c10c10f6, 0xbfdd5cdebf4ba58f, 0xbed468f1bec8fb14, 0xbeb7de78be893e0b, 0xbe72f67cbdfe5661, 0xbdd0e754bda66807, 0xbd8dc34fbd490b4b, 0xbd3e939ebcce7222, 0xbbe5ae2abba4eaa2, 0xbb1f9a81ba4987f1, 0xba40ee0bba3e1d43, 0xba3a4dbbba245b70, 0xba0c793eb9c4e50e, 0xb9b10eaeb96392fc, 0xb94268aab8c0f335, 0xb805f206b7fb6ea8, 0xb77f76a0b7421759, 0xb690f7d4b687f391, 0xb641d29bb59fbe61, 0xb5611294b4dd9fce, 0xb40b82afb37d12cb, 0xb369f152b35cd5eb], fw [0xdf85017cdf4ba690, 0xdf3d9696dec35c8c, 0xdeb20d40dea5d1e9, 0xdd73702ddcdc72be, 0xdc5127e9dc4cd8f6, 0xdc0545a1dbdca3bc, 0xdb0e2ba0db0d23d6, 0xdaa968fad9c835a1, 0xd969dd4bd90a5767, 0xd90608a9d8843f23, 0xd856b892d7b61a9e, 0xd75df76ed73b9767, 0xd64d6e11d6433d16, 0xd62cfe7cd618512c, 0xd5af75ffd573bce7, 0xd4ff9baed49822da, 0xd4783404d4304dcd, 0xd3bd8e21d37ba3d0, 0xd31d2388d2f1443a, 0xd2eaa3ead2b3fd12, 0xd281977bd19b811b, 0xd1612cf3d156a1e1, 0xd144a3b5d131e542, 0xd07ae5e6cfb27467, 0xcf7c7aa5cf0f1849, 0xcef30f7cce7cd3e2, 0xce7beef9ce2b02b1, 0xcdf50f81cdec3647, 0xcdd9dfd1cd1e3b6c, 0xcd0d792bcbf27d04, 0xcbe7da26cb37d028, 0xcad689a3ca928b62], fw [0xf34935bcf2d3aca7, 0xf2cfa38af2459a22, 0xf2376c2af16f8792, 0xf169c323f160112b, 0xf1070ec1f09db2c0, 0xf081897bf0331009, 0xefd48922efc7a030, 0xef75a5dfee5ac95a, 0xee241316edfeb454, 0xed85d5a4ed52bf09, 0xeb51e78beb1e19b6, 0xeace8fabeac93295, 0xeab430b4ea7bd4fb, 0xe9e23b71e9bf8dd6, 0xe9af8f49e93d38e7, 0xe8936798e8778d06, 0xe862ca96e78ec62d, 0xe730ee9ee65adc0e, 0xe64de53ee5e776ce, 0xe5c5ae2fe5b0b6bc, 0xe55746d9e5102582, 0xe4b55b9ae4919f7b, 0xe43a12f2e3f0b63a, 0xe39eba78e3989ead, 0xe33eb07fe2fa3cb7, 0xe2f962ece2f39c67, 0xe294927ee27452f2, 0xe1a5573de1915fd6, 0xe15718aee0f74dd8, 0xe0eef3ebe0958c56, 0xe021b920dfe73a7c, 0xdfcb90a5df99c29e], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffff60448d, 0xff596183fef49edd, 0xfed6c2fafe2d0b93, 0xfe079d08fd7821ee, 0xfd55f7d2fd558d4a, 0xfc7ad62afb5e79cf, 0xfb213195f9f4dfd8, 0xf9eb33eef98af7c5, 0xf91ecd48f8c46ca9, 0xf8a56a91f86bc313, 0xf82bd8b7f8159039, 0xf7ee5a19f7cf5801, 0xf768596bf73f7da9, 0xf73a84eef7224734, 0xf6cccd5ef684a175, 0xf60eeda3f5d40b1c, 0xf5bed61ef5b6688f, 0xf5ae8ee5f5ac62d6, 0xf57d1b25f569fed8, 0xf547f8d9f5017e18, 0xf49183c9f47ba30f, 0xf45e162ef3bb7139]]
def HTl7 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffff91ecd48, 0xf569fed8e9e23b71, 0xe730ee9ee65adc0e, 0xdb0e2ba0daa968fa, 0xd90a5767d31d2388, 0xd281977bd1612cf3, 0xd131e542cdec3647, 0xcbe7da26c42c5723, 0xc10c10f6b805f206, 0xb40b82afb1288704, 0xace6af5fab673e84, 0xa45b8c9ca2d00493, 0x95f5b82895ef17d8, 0x8f00c11281776a6a, 0x80d55b4279956bc2, 0x79464689704486bc, 0x6e7fd7896d3998b4, 0x6c5f0e6d606a4fa6, 0x5e76df0c5c809a7b, 0x5ba4b38159d7754f, 0x4c98b6a64a0207c1, 0x49bca94145c688dd, 0x343f4434330ed105, 0x32efceed325ff495, 0x30cf05d12edbe825, 0x2c8ffe7e2ae8171c, 0x259c4be7217b52fa, 0x1f5a89de1a6c1d7c]]
def NB : ℕ → ℕ
  | 2 => 1
  | 3 => 2
  | 4 => 7
  | 5 => 18
  | 6 => 13
  | 7 => 1
  | _ => 0
def HB : ℕ → ℕ
  | 2 => 0x138cecb3
  | 3 => 0x8d3dfa3e00d6eb40
  | 4 => fw [0xe1a648d5, 0xbdcf5e2e9c73ce79, 0x7527ea714ed6a1a0, 0x25b7a87800505857]
  | 5 => fw [0xff92eb14ef1e3323, 0xe0f74dd8d103bab0, 0xc3bfbffdb1ffd9be, 0xa353eae69793862b, 0x867b181075c86b02, 0x68e458155ba8b9d0, 0x4c976fa83d359d14, 0x2da97619217b52fa, 0xfb769ca0027d9a4]
  | 6 => fw [0xf3bb7139, 0xdf99c29eca928b62, 0xb35cd5eba05f04a3, 0x90c7633f7ae79166, 0x693b15b553e04a2b, 0x3f66d18c2812b034, 0x1374e0cf006dd89c]
  | 7 => 0x1a6c1d7c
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
def PTl2 : List ℕ := [fw [0x210001, 0x3201003431300242, 0x230045210003f223, 0x25323002032300, 0x2c31200193100016, 0x3230014323000331, 0x30002210004d3200, 0x132020036213005, 0xa313002a312002a3, 0x1300022120000213]]
def PTl3 : List ℕ := [fw [0x102313002f32300, 0x3d20200293010014, 0x2140005214008720, 0x2001d324001a3230, 0x1a324009d203007, 0x42200009324000f2, 0x13009e202001ea02, 0x9d2020084a1000, 0x23221006eb020042, 0x3320174b10000830, 0x1001232300052100, 0x373410036331008, 0x73130033332000a3, 0x4000823130029331, 0x20341001ba0200, 0x203310008304008e, 0x3200147302011123, 0xac30301113310, 0x1a2040132314004, 0x1202006131400303, 0x21003031400ac340, 0x7621300dd22000, 0x1731300012020079, 0x224001e000010032, 0x1001b00001123240, 0xd12200158323000, 0x1203007322000013, 0x3100133120001334], fw [0x35323008, 0x1302000c31300363, 0x1004b320006eb03, 0x66321013122400, 0x22330011832300d6, 0x21300f3224008a31, 0x4001a203003f2210, 0x4d34100a5314009, 0xf32400a032400f02, 0x1201022240108312, 0x10331000d33100, 0xf7312003f2240073, 0x314006eb01001ea3, 0x200c6324003e2130, 0x41331000e340006, 0x731400d333000633, 0x31001ba3200d2332, 0x54324009e20300, 0x17212002a340004a, 0x31400ec313004832, 0x3004832400083140, 0x463140041334005, 0xe213004031301873, 0x42004b330001c214]]
def PTl4 : List ℕ := [fw [0x6222502c271401, 0x3cb0302402240226, 0x2310056203006333, 0x5420300413420, 0x1e22302fe32400a, 0xf34102e5350021b3, 0x3000a302012e312, 0x11a313006333402, 0xa33410106351008e, 0x3510091214001a22, 0x3016734000523100, 0x2e7230028723028, 0x8340022b32400042, 0x5015435000ad312, 0x22532402c231301, 0x59351013cb1402c2, 0x31402c2b0201ec30, 0x1002d301012db430, 0x2e0000028000011, 0xfb14011b30501dd3, 0x500233220001e314, 0x235a04005f23100, 0x1a3140183b0401be, 0x20401ae20403b4a0, 0x300a5b4001443400, 0x34231400f9a04000, 0x53020183a4100053, 0x13006331501a3224], fw [0xa5b3000b234200, 0x8e34100ad34000dc, 0x21000a5340030035, 0x2009821300e82240, 0x235a0202fca32023, 0x5b230235b2402c2a, 0x42002331301a1314, 0xb230200f920400, 0x67232004431000f0, 0x20500c7225021b30, 0x4005d330006c3500, 0x11b3120075350005, 0xd35002c2a3200c03, 0x302fa33002ffb02, 0x2fcb020007a0300, 0x3e350003d3430358, 0x334035833500d132, 0x3030e30400cb3230, 0x413500026330000, 0x5225003e340003d3, 0x53003b3500028a13, 0x31b304034bb1300, 0x19221001d330012d, 0xa400026350006322, 0x10159313001e3400, 0x1c350001a340005, 0x420200ce330003d3, 0x1201143140112301], fw [0x1c314006a30300, 0x9532401d23100137, 0x331000d334029720, 0x2013cb23000d3350, 0x12b3210069214000, 0x5314028c20301273, 0x4101582050005315, 0x9931201ee34001, 0x2b35100a92120055, 0x3040183b0200b332, 0x4002535000bb3300, 0x11fb23001f35001b, 0x433100de22501033, 0x4300793010112351, 0xfe34300d9b2300, 0xd6b2300f53420057, 0x21400b922000d6a1, 0x300f535200302230, 0x3a935000bb304032, 0xd3020007b2101743, 0x31002ea1300b4320, 0x16f33102ffa3200, 0x9931403432230051, 0x3140178320024420, 0x400b732102d2b040, 0xad350005620200a, 0x5330005d3020183b, 0x300a5a23022e204], fw [0x22e20500c431501, 0x3030400c231500bb, 0x350005721500f9b4, 0x101be20502033400, 0x4133040012314002, 0xea0201af225011d3, 0x240028a0201ac215, 0x2a5330001231201, 0xa322500f9b4200f4, 0x314024220501a723, 0x2011834301353210, 0x2502050106341004, 0x422401c535100763, 0x3402fe3130076335, 0x103353003721401, 0x3632400f135103c2, 0x3200193341006731, 0x4009835202fd3120, 0x7a0400a9204005, 0x8b02001822301933, 0x5101163240055305, 0x311215014021501, 0xc322001ac2210172, 0x21300f9a03018820, 0x5030021400263140, 0x12a350001f31401a, 0x6202001d31401a62, 0x21001a315001d315], fw [0x1b340033c34001, 0x49324014831402d2, 0x6130235a03009932, 0x4027c321006a3050, 0x183b010196304006, 0x2214013d31401913, 0x402d2b020093302, 0x8631401b522502, 0xeb31201303050044, 0x3130025210036632, 0x4001f21000d9a240, 0x11a324023f21400a, 0x573001af21400193, 0x5000d52240091223, 0x23e331019d35101, 0x1d325005b23200a5, 0x740023e351000521, 0x239313022a3400, 0x12db410221341001, 0xd320022a350011a3, 0x5101a4335011d323, 0x244205009421402, 0x2132102092300179, 0x3120205341000a35, 0x20335001ac2020, 0x5224007130400c, 0x431400cf21302d2b, 0x300c231400f2341], fw [0x141312032a34102, 0x2e2030058b130058, 0xb14030c34100a121, 0x25135101d33240, 0x1b8332030233102d, 0x221401ce32401ce3, 0x2501d1b0302cc215, 0x13823000b535200, 0xb43120071305030c, 0x35102c8224004431, 0x4011fb0301bf3250, 0x30235101ba31501b, 0x3324021831400f23, 0x510033b23001b330, 0x33b24018933000, 0xde224003c313019f, 0x3150018214019131, 0x502d431301143300, 0x2b5212018732400a, 0xf3010187325027b2, 0x150007a020007b23, 0x1b52210007b2400, 0x8e301017032400a1, 0x2140239324006c32, 0xcd23202612050, 0x33b3310337331008, 0x62020159324015c3, 0x2501593250227324], fw [0xef32401ea2, 0x3401e722301e3234, 0x150350009e24003, 0x36250006a30403b3, 0x32001ae31500f134, 0x102e723000b22310, 0xbe2200084250004, 0x531404323500183a, 0x3103693410324230, 0x130303035222100, 0x5303036f21200b5, 0x32400b4325011b33, 0x27f20502d26140, 0x33d22101a4320009, 0x5325001c32000b23, 0x1202d432401af215, 0x331321033033100, 0xaa32301e120300d9, 0xa03017831500d6a0, 0x3024420300ef2040, 0x253030437330001, 0xf303033135103242, 0x40026034101b0a24]]
def PTl5 : List ℕ := [fw [0x20db0300b6a5300, 0xe6b2401c4a0401c5, 0x214002d00000c221, 0x2005df3000dfb240, 0xd20502e3b23002, 0x2210029833000f02, 0x5012c2030007206, 0x23000002331302, 0x98b30026135201b6, 0x3200020000010a34, 0x2031300d1b140, 0xafa230077a12002, 0x7340001d00003212, 0x30013720501c8332, 0x74a1200a5a1400, 0xa4a2300a3a2302b4, 0xa03009fa14004e24, 0x2cf33201183040, 0xdf71002c6b53022, 0x7220008531400ea7, 0x2501e73260058330, 0x204351000521001, 0x58331007930502ba, 0xb53002da5000b6b5, 0xc9340005db400, 0x2926001f960500b, 0x6b5102a0b4000030, 0x7c30400fe362], fw [0x4f206028f34001, 0x93224029f306007b, 0x330020935000c7b3, 0xc936001d23040, 0x2d0340000e202000, 0x623002c6b4302533, 0x30004de040056301, 0xfb203005b32402, 0xe7b0300dfa23004d, 0x503004de10009fa0, 0x2005900001673600, 0x1183050021350005, 0x6000009fa2501f9a, 0x1402873600107b51, 0x2f4221016020200, 0xd1a120205b50014c, 0x36200fe325008824, 0x4d00000fca050, 0x2372400cd615002, 0x7240222101004d4, 0x2022120600f2b53, 0x6340003c00000, 0xf2b54009b21200eb, 0xb2400dfb03011220, 0x50099212020d1010, 0x37000030d20502b, 0xf216029e20500dd3, 0x401c721400eab24], fw [0x1b350001821400, 0xe3300105202004d, 0xe0300c1330005436, 0xa34102933600, 0x143600266330000, 0x9350018931200c7a, 0x2400123600011350, 0x18a741001033001, 0x7a5302057100280, 0x3150185362000bb4, 0x1340009e2040, 0xae203022e21302f, 0x520402b9204000e3, 0x60022ca0400e3305, 0x14f250005d50102, 0x36304032125002e9, 0x3400048304009535, 0x100cd71302ac3060, 0x15c3050009340020, 0xbb50001db030003b, 0x5202d9324001e251, 0x53206017675100, 0x7700001153400001, 0x3600074000017834, 0x2008c35103052060, 0x30ab4002d8231004, 0xd501005d502003f3, 0x300383040000201], fw [0x2892300176b2500, 0x77a020238240004d, 0x1000131330010b31, 0x302b230400b60000, 0xd2352025971401e, 0x9b05008531500482, 0x14004a3610101314, 0x185313002a22000, 0xad3120026a1301b9, 0x30500a9312001a30, 0x500ab33001b13610, 0x1f43120088250005, 0xde2000af00002a56, 0x4002232030187205, 0xe8204008620602, 0x80316009832300a4, 0xe220400a531, 0x3006c20400963230, 0x9f3130069225022, 0x6b20001822102d13, 0x400983140167305, 0x20a0400c420201, 0x4c32502412300096, 0x3140088230001434, 0x2b833000ab3060, 0xe82050012340028, 0xf36000e220500103, 0x400027306001db23], fw [0x7204007621000, 0x5422600a520202c4, 0x314006c203000635, 0x2231400e60000, 0x982020298730006, 0x9224018430402c43, 0x5100f2a50005de14, 0x2b20200a361500, 0x1d31303052050293, 0x34002e4205001db1, 0x30056b2102323120, 0xd632402ac304005, 0xc330000720100872, 0x400029230005d100, 0x9f202002421000, 0x6a33001b220300df, 0xa5100cd730018bb5, 0x4018ab23004e2210, 0x9620200c2323027, 0x3a0501cd30600922, 0x240186b5200d1720, 0x18bb51018ab2401, 0x853250186b53004d, 0xf12004d1040059b5, 0x302a431600f63020, 0x4a341010a330000, 0x3b320176b24023a2, 0x400296b03018e304], fw [0x1d4b51027936001, 0xe522000afb530279, 0x3040059b43009534, 0x1001a225005d5030, 0xfca0301c3304002, 0x3b3402ec3140023a, 0x4028d230005df12, 0x20b3400d620303, 0x2336000a7360001d, 0xb2101f5330008335, 0x242205005de120, 0x25d2030015351004, 0x630201dd330020da, 0x1004d400023b304, 0x163b05004d50402, 0x16362004df13003e, 0x314000730200cd75, 0xb532101ffa130, 0x20e3610009325004, 0xde1301faa13000a3, 0x6100083150107a21, 0x11836001c330502, 0x21204003333402cd, 0x314002f324002e33, 0x4000bb500003b530, 0xf4320002822000a, 0x120401f53400020a, 0x20186b4000c7b20], fw [0xd23620056b5102, 0x220600b12250208, 0xb24001db5000e820, 0x600ce33000a22040, 0x3322400e2206003, 0x7b50002e224004a3, 0x50004736000c7330, 0x1f9a05022e71500, 0x5320400a5b2400e7, 0x34001e0320003932, 0x6010d35000c43300, 0x9fb2402b4b05009, 0x822600c23400023b, 0x13030d2060073312, 0x20b13007b34000, 0x9530400e7360028e, 0x20402ea20400f434, 0x2b9205003cb130, 0x23a12009b25200b, 0x6b230217312026f3, 0x40020a120099252, 0x53100037b5300, 0x2434000093200058, 0x320006b20500b661, 0x400a371400cdb500, 0x1b930400a734001d, 0x4b5400fc205000f3, 0x4008622500c7612], fw [0x5d401008620400, 0x3a20400103150037, 0xb300068214032334, 0x2134002a56300, 0x6a325001031600c, 0xf30500e6331014c3, 0x2002a82500045220, 0x10bb03027f20400, 0x5de4000c22260252, 0x2030077b53002136, 0xab3040077a030, 0x3b32500f136000e, 0x6b310074b53004d4, 0x10228b030097304, 0x39325009b24202, 0xd921301bd33001c9, 0x30501a020400b6a0, 0x1009924201eb3600, 0xd83420004101011, 0xf20400d234200c42, 0x4200e6351005b205, 0xce340002436002, 0x6636202163250241, 0x26000f4230015c30, 0x600d1b5201a02050, 0x8314013e34000d, 0x8362005d5040059b, 0x540023a0201fe202], fw [0xa5a0201e525000, 0xae2040101215020c, 0x360000130201d236, 0x4931502663250, 0x7205004db02004, 0x9316005435000afa, 0x100d1b3200eab30, 0x3720004df0201, 0x2f2500054330005f, 0x352022ea13004533, 0x4006a32401f2b500, 0xc03130095361007, 0x9304030b2300056b, 0x31016f3600090304, 0x15221002e31500, 0xfcb51002b315010b, 0xa510013210003b32, 0x601e9b0401493140, 0x10bb230024324028, 0x6362003031402bb2, 0x50107b230024325, 0x8330401f830400, 0x5df20004df3201f4, 0x3250048350004d50, 0x46330000a2210, 0x273a13013e36001e, 0x2220020ba5300353, 0x20020bb0100f1330], fw [0x4df030259b5000, 0xc7740016f34000a5, 0x6020084335001f30, 0x20258b500163b230, 0x107b50008433601c, 0xa340001a30600eab, 0x5002e3b030163614, 0xd8352010132400, 0x6534002b03040060, 0x301013f2210156b5, 0x300d1b53002c3600, 0x107b430056b4100c, 0x9350005d402029d3, 0x600cdb52013e341, 0xb931500fca0401, 0x9d203009f602028f, 0x35002bc340002925, 0x8e34001273040, 0x4df42004d40300d, 0xb203008536100a5b, 0x13013e361004df04, 0x9fb13024124002, 0xbc350006a3260281, 0x30400e9314001a30, 0x40043301005b2030, 0x7c350015a203005, 0xdf4000b2b50010bb, 0x1300d52050054304], fw [0x56b01004033001, 0x25210003031500e3, 0x30401923400107b2, 0x4008c22101eb3500, 0xa131601a020600e, 0xbb500154204008b2, 0x1000fe32402bb204, 0x1a330032430400, 0x56a5100453010176, 0x33100db204004130, 0x1009a32600863010, 0x17334202f1203011, 0x1340016f3410176b, 0x31014e2050084301, 0x53205016723200, 0x6921400b931402bf, 0x305030d20402a5b1, 0x3017934002a5b140, 0x1c204000b713002, 0xc3500170b5100f2b, 0x2101b0325003ca20, 0x10334008910101, 0x7336200a4b0301ac, 0x324002671400d620, 0x5009522101283400, 0x1693120298b2400a, 0x5a0400c633000f43, 0x5000a3a130298b25], fw [0x7721200cd74001, 0x56a51007421201f9, 0x61300a5a25019925, 0x5d10400093120, 0x2230400f020401f, 0x83050048360004de, 0x3200ebb300008361, 0x4636001a021201, 0x4f24001f4326010b, 0xb52005d102020f36, 0x8620501303120, 0x6932302cf20501e, 0xb34000fb204004b3, 0x3015c304014d314, 0xed30400e222102, 0xea20300ad352014d, 0x30400aa210005de3, 0xfcb5200a93520, 0x1c3306020936001d, 0x235000a130601f92, 0x500153010045335, 0x4d10300b931600, 0x5df4301ee20600d0, 0x330024f33001a432, 0x501f9a0302bf3040, 0x1c73520156b41016, 0x7304000a30100cd3, 0x5001ca3600194203], fw [0x170b53020934000, 0x4df430163a030026, 0xb50007930601bf20, 0x5027935000a3b500, 0x18a1010029240002, 0xc304021f2200056a, 0x41029335001e5240, 0x7c360012f24000, 0xc7a2501c123000bc, 0x3120232325005de1, 0x3018e324018d3140, 0xa3b0301a2b30017, 0x61010074a43002db, 0x400092323004de42, 0x2b204018431400, 0x37a20014c3210232, 0x3200150240013e35, 0x30032603212600, 0x12221200ce342004, 0xde14001da51020f3, 0x50005f3620081330, 0xcf30201d4a5000, 0x1e33101cc325010b, 0xb50004f2050056a3, 0x100fc605027d2300, 0xd2315003a20600b, 0xd3010170b3102063, 0x520271250005f314], fw [0xcf30601f921400, 0x20b1500583400232, 0x34001f2b0301e523, 0x155203005d1010, 0x15f30401a2b50005, 0xde32022a304001db, 0x5401ee215008c301, 0x18bb0301e872002, 0x1333202123420149, 0x35100a4a4100e675, 0x1004830300243500, 0x2e7b50005de10005, 0xd500018a34100377, 0x250056a21004d101, 0x1fd24300b035000, 0x4de430186b410088, 0x260025a304000bb5, 0x3015822000093260, 0x20db210180351000, 0xbb5100e3303005df, 0x320086224020bb23, 0x267250003b1400, 0x9a31400833600176, 0x35101b9360004de1, 0x2009532400cf3040, 0x15b221002371300f, 0x621200ae22302212, 0x5015f3050020713], fw [0x16d314020db3100, 0x56b2400df714004c, 0x205025f20400d932, 0xb2a41004db130, 0x16731401f9a04004, 0xdb14001da5300777, 0x15018ab4101f2313, 0xcda3201af32500, 0x74715009036001f9, 0xb51004f20402d920, 0x5015f30601f2b130, 0x170a0100a4a51017, 0x42500036203003b3, 0x240176b510039324, 0x5df4201dd31300, 0x37b24005d404016c, 0x3500026b03013c30, 0x20087320004a3400, 0x241250005de42000, 0xba300003a12012b3, 0x1002db52001d713, 0x2db530026b2400, 0x9a203010ba1401e5, 0x26001a2b5300b2a3, 0x10239340021e2140, 0xe67310095301001, 0xdb0100c1340024e3, 0x30003a2050057304], fw [0x1e9613020c35000, 0xf020601d82240276, 0x350031720400a571, 0x300a37250074a020, 0x245204011531400c, 0x822101e7325009f7, 0x13004de0200ab305, 0x49204032335002, 0x712400157a04000f, 0x32400d9304010c31, 0x4001820402c22050, 0x5730200b0304007, 0x4b1400fa230000ba, 0x52014a3500158321, 0x1af321027634002, 0xb9206003110201c4, 0xa52018ab31032124, 0x3c70300e33060, 0x2bb2060003b10000, 0x23300024303005f2, 0x501ca3500115330, 0xa030102e933001, 0x8532401ad6130176, 0xb03005db1202cf20, 0x401f961400c02400, 0x6d312005db13005, 0x9b210176b410026a, 0x230056b230109301], fw [0x20c304017673100, 0xb2b23027126000b2, 0xb2401cb350001534, 0x1000ba41016b2030, 0xdfb50025f324015, 0x6b50027123002a0a, 0x5000afb24004c204, 0xf533100a4b2401, 0x80221018ba01009f, 0xb1500a4b2500eb71, 0xa3b2401ef2210, 0xa351013c212030, 0x1305023435001793, 0x2000192030226b12, 0x156b0300e674100, 0xbb4201f9b5201e9, 0xb0301b331402bf30, 0x600b036000162100, 0x1332005df13000, 0x83010240a500176a, 0x3101b335101af326, 0xe735001e930301, 0x6f350004a3600212, 0x36201b131401c020, 0x301b336101273140, 0x1e970302ac305005, 0x9a23004df1400802, 0x5022c60400c7750], 0x56b50]
def PTl6 : List ℕ := [fw [0x13e40001070400, 0x32100000f303000f, 0xb250032f05000fb2, 0x60015a510032a020, 0x29b510011603001, 0x3105000eb240013e, 0x32000db530010b60, 0xe605000eb2500, 0x263030021a400028, 0xb60002cb31002f10, 0x2bb310017e540, 0x32a03001ab50001, 0x3e50000cb530032e, 0x30013e51000cb54, 0x2b605000465000, 0x1520400117030022, 0x1000032e050013e2, 0x13f320014a400, 0x29a21001b730000, 0xba620007a20000aa, 0x610009a510008a23, 0x15a410007a6200, 0xcf0400171000013, 0xa31001b7600006a6, 0x30006b05000cf020, 0x151000013e31001, 0x631300042500003a, 0x300005a610018b50], fw [0x17401001340000, 0x117130017e130036, 0x1000002502002ba6, 0x14b640013b520, 0x36a030000a10001, 0x3b530000b200012b, 0x6400067030020b40, 0x1d104000131000, 0x12b610011b010017, 0xf03000fa230011b2, 0x50036a0400171050, 0x10b210017e43000, 0x10000010b25001d1, 0x20017f520017f12, 0x2fb21000ea2300, 0x35320000da51000c, 0xf540012b20001035, 0x33500001ca500, 0x35b200028b40001, 0x5a610013f4000000, 0x277030010a50, 0x87050017f4300, 0x353500013f420013, 0x4040035e400021b6, 0x13e4200086050, 0x2da510008725000, 0xa704000e7130003b, 0x20000f7050004a50], fw [0x1ab630019b0400, 0x2f7030000b51001a, 0xb640019b05000fb0, 0x3002b60300256100, 0x2f3500033e04003, 0x5100000a703002a3, 0x300157130027604, 0x2a3400013f5300, 0x18b640003b400033, 0xe050016a200018b6, 0x5001ab400014a610, 0x24030017b53002, 0xa3600033a030033f, 0x30006b600018730, 0x17b54000e70500, 0x2f3000021010016, 0xb640002f540016b6, 0x50015b640033e030, 0x15b650035f50000, 0x11000012a620011a, 0x230010b500002e43, 0xce040007a3000, 0x10a23001b750000e, 0x6030002e20002562, 0xf10000025050, 0x17f02002f760000, 0x8713000f60400087, 0x30003a200017f13], fw [0x1da500006b2300, 0xb50000c7020016, 0xb6000281000005b5, 0x5b5100341000, 0x4b620004640001, 0x7500002fb5000213, 0x3001aa610008706, 0x19a02001f60400, 0x2e54000cf500036, 0x2030033a02002770, 0x40033f0400066030, 0x357300001b60000, 0x3b52000ce500032f, 0x40002103001cb40, 0x36204002c10000, 0x86040020b300016, 0xb400011714003660, 0x4001bb24001cb640, 0x17f540004b50002, 0x27050002b40001bb, 0x2500042400007a50, 0x366060018a6100, 0x13a5000241040001, 0xb52002b100001ba5, 0x227150017a520, 0x8100002c604001, 0x6a62001d1050015a, 0x630012a500012b30], fw [0x67050035e3000, 0x20b640004b32000c, 0x5000020b620000b5, 0x20026a6100157050, 0x251050034a40001, 0x4100000db5000241, 0x5000e1000003b32, 0x4b20000ce0200, 0x2f200000b300028, 0x703000e703000130, 0x20008603001bb600, 0x25030031a05000, 0xb600001b0200287, 0x240007b20001fb64, 0x2f52000910300, 0x1fb62001eb640015, 0x6030003a400002e5, 0x2000f60500316030, 0xb100004a60000, 0xa30000bb520014b, 0x500007a400000b21, 0xab510009b4100, 0x12a600008b130017, 0xa030011100002770, 0x5001ca6300222050, 0xa400007b52001, 0xb610001db5200107, 0x500015a04001db53], fw [0x147030025b5300, 0x16020005b530002, 0x4050025b540021a6, 0x30004b630018a300, 0x357500028b03000, 0x4b40001ba510013f, 0x300018b40001b340, 0x35e500024b5300, 0x27b6000311000012, 0xb600005a30001160, 0x50012b500029a500, 0x28a610003b53002, 0x3b63002f3600023b, 0x64000bb320022b65, 0xce510022b6100, 0x2e400011606000a, 0xb310007b40000731, 0x20008b430002b410, 0x11204000cf52000, 0xe704000c1040007b, 0x1200025040003b30, 0x4b300001b5000, 0x116040006b430022, 0x6030003a60002fb0, 0x30012a40001aa400, 0x296210021b64001, 0xfa63001ea62001f6, 0x30005b310021b65], fw [0xcf120000a2000, 0xa5000021000028, 0x7130009610000660, 0x50013500001c6030, 0x26a630007620000, 0xa604002a7500000b, 0x400006b040028b64, 0xfb430005b4000, 0xe3130028b620025, 0xa51002e7100012b4, 0xa100000eb130, 0x27b25000db21002, 0x7b21000a60300112, 0x30024a510011705, 0x14b510005a4000, 0x16b3000267130001, 0xb30000bb53002710, 0x2e50000c5040, 0x27b05000ab53000, 0xcf530008b140022a, 0x630016a40000ce53, 0x7b51001560400, 0x1161400051000006, 0x30400357200026b6, 0x40016a50000cf030, 0x72200006b24002, 0x2604002c6030024b, 0x5000067040035f20], fw [0x83250031b6500, 0x29a630030b65000f, 0x30500083260017b0, 0x20011a61000f7030, 0x201000003a50002, 0xfb65001ab5100152, 0x5000c4050008313, 0x14b310015b0300, 0x32e020013f500005, 0xa500026703000ca5, 0x16230000fb140, 0x12b320035500000, 0x43140020b500011b, 0x430011a510028a63, 0x4315001db1000, 0x16a30001f100002d, 0xb62001c100002cb2, 0x4000eb61002bb640, 0x10b43000db42000, 0x6303002cb250026a, 0x40002c605002bb65, 0x1b40000240200, 0x86060027a23001c, 0xa600005a60000aa6, 0x18b21002ab240, 0x32e04002ab25000, 0xcb120015a600011b, 0x51000c5010029b62], fw [0x2b604002e64000, 0x872600021020015, 0x6050033f320031a6, 0x30032f320030a620, 0x14a500014b53001, 0x4a600018b31002fa, 0x6300001000021b50, 0x107030032b1400, 0x3b500013b410002, 0xf430029604002ab4, 0xf30400135040, 0x162200012b53001, 0x3f410007b30001b3, 0x300008704000f704, 0x11b640011a0400, 0x4a200017e020021, 0xb400004212001bb3, 0x10b64002da630, 0x6b21000cf32002, 0x6b03001bb21001bb, 0x61000e6040001a50, 0x16a600006b0300, 0x1b36000106040031, 0x2050002e30000f60, 0x300357400013e300, 0x2aa23000e203002, 0xfb04002d7040011b, 0x6100091010030b64], fw [0x2fb60000ea0300, 0x181000022605000f, 0x706000ce12000660, 0x4001db400020b510, 0x7a600015613001, 0x7405000831400091, 0x4001b100002a703, 0x1fa50001310000, 0x1a4000087140009, 0x1020002e53001ca4, 0x11a030033f140, 0x66140035f30002, 0x6b400013f2100324, 0x1bb31002d703, 0x26b600017e1200, 0x7b600020b600009, 0xb4000316040033a1, 0x20032a12000cf420, 0x16b13000c403000, 0x5b600004a400007b, 0x5000146030015b01, 0x4a300012a3000, 0x1a30000c1000013, 0xf20000d101001ab2, 0x1000f30600134050, 0x316050032f02003, 0x5f4000021040017f, 0x4002a100002f303], fw [0x17e500000b6400, 0x22a050000a600033, 0xf05002a350001570, 0x30012a20000ce320, 0xd1040017102000, 0x63600002f42002c6, 0x60002404000e606, 0xd1030002e4200, 0x217030006a60000c, 0x1010036603000ce0, 0x300101000034a500, 0x33e020004320000, 0xfb04001b740000c1, 0x3002d1000028303, 0x31a60001570400, 0x22a60001a1000002, 0x1050013f31001340, 0x200082030002e320, 0x35b500002f50001, 0xab300035e200002f, 0x400021b03000cf14, 0x34a600033f0200, 0x16b2000366050015, 0xb41001b350002110, 0x1a600017e520, 0x66150035f14003, 0x4a300002f320018b, 0x600017e03000fb05], fw [0x1a620005b3000, 0x2f7500005b62000c, 0xe520005b64002ab5, 0x15a2100131040, 0x4b14000ab60000, 0xcf430017e420004b, 0x150003b600000a61, 0x131020026b4200, 0x29100002ab600003, 0xb610016b50003250, 0x1bb400017a040, 0x3b640001702002, 0x8b50002f30400067, 0x600015a05000ce42, 0x13f43002f70400, 0x2b520002b530029, 0xa60002ab030026b5, 0x16630000ce540, 0x1b630018330000, 0x91050001b64001ab, 0x60000aa500008a03, 0x2db600015b5100, 0x2a74000174030018, 0xb300029603000fb0, 0x600331000013e410, 0x27305001bb50002, 0xa7600000b63000ab, 0x500020b310004720], fw [0x2db50000cf1, 0x3000c4010004a120, 0x171030013e53001, 0x7e04001aa60000ce, 0x130006100000d105, 0x26a52000bb6400, 0x174020003a620002, 0xf53000ab640009b5, 0x20017f140032f030, 0x8b25000ab62000, 0x9b53000c1050008b, 0x26002e6300013a21, 0xce430007b6300, 0x17f5000166200026, 0x10000292210007b6, 0x4002bb61000c4000, 0x2a500004b60001, 0x3e210006b6500063, 0x5001fa600006b61]]
def PTl7 : List ℕ := [fw [0xf530000a50000, 0xf100000b520000b, 0x530000f420000404, 0xe42000010500, 0xe320000f500000, 0xf400000e510000f3, 0x20000e310000e530, 0xe210000104000, 0x10200004000000f, 0x430000e410000e30, 0xf31000040200, 0x1000000f210000, 0xe500000e10000040, 0x50000e400000b410, 0x5040000f41000, 0xf200000b1000005, 0x30000f520000e52, 0xe540000f5100, 0x1030000b400000, 0x4030000f30000010, 0x10000f5400005010, 0xe430000e20000, 0x505000050200000, 0x4010000500]]
def PT (s b : ℕ) : ℕ :=
  match s with
  | 2 => PTl2.getD b 0
  | 3 => PTl3.getD b 0
  | 4 => PTl4.getD b 0
  | 5 => PTl5.getD b 0
  | 6 => PTl6.getD b 0
  | 7 => PTl7.getD b 0
  | _ => 0
def Z (s : ℕ) := bar 924 (Sgen 924 8 xsT PT) NN (idxGen NB HB HT) id poolT s
theorem z_0 : span (Z 0) 0 0 = true := rfl
theorem z_1 : span (Z 1) 0 0 = true := rfl
set_option maxRecDepth 1000000 in
theorem h_2_0_12 : span (Z 2) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_2_12_10 : span (Z 2) 10 12 = true := by decide +kernel
theorem j_2_0_22 : span (Z 2) 22 0 = true := @span_join (Z 2) 12 0 10 h_2_0_12 h_2_12_10
theorem z_2 : span (Z 2) 22 0 = true := j_2_0_22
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
theorem h_3_60_12 : span (Z 3) 12 60 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_72_12 : span (Z 3) 12 72 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_84_12 : span (Z 3) 12 84 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_96_12 : span (Z 3) 12 96 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_108_10 : span (Z 3) 10 108 = true := by decide +kernel
theorem j_3_0_24 : span (Z 3) 24 0 = true := @span_join (Z 3) 12 0 12 h_3_0_12 h_3_12_12
theorem j_3_24_24 : span (Z 3) 24 24 = true := @span_join (Z 3) 12 24 12 h_3_24_12 h_3_36_12
theorem j_3_48_24 : span (Z 3) 24 48 = true := @span_join (Z 3) 12 48 12 h_3_48_12 h_3_60_12
theorem j_3_72_24 : span (Z 3) 24 72 = true := @span_join (Z 3) 12 72 12 h_3_72_12 h_3_84_12
theorem j_3_96_22 : span (Z 3) 22 96 = true := @span_join (Z 3) 12 96 10 h_3_96_12 h_3_108_10
theorem j_3_0_48 : span (Z 3) 48 0 = true := @span_join (Z 3) 24 0 24 j_3_0_24 j_3_24_24
theorem j_3_48_48 : span (Z 3) 48 48 = true := @span_join (Z 3) 24 48 24 j_3_48_24 j_3_72_24
theorem j_3_0_96 : span (Z 3) 96 0 = true := @span_join (Z 3) 48 0 48 j_3_0_48 j_3_48_48
theorem j_3_0_118 : span (Z 3) 118 0 = true := @span_join (Z 3) 96 0 22 j_3_0_96 j_3_96_22
theorem z_3 : span (Z 3) 118 0 = true := j_3_0_118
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
theorem h_4_420_12 : span (Z 4) 12 420 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_432_4 : span (Z 4) 4 432 = true := by decide +kernel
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
theorem j_4_408_24 : span (Z 4) 24 408 = true := @span_join (Z 4) 12 408 12 h_4_408_12 h_4_420_12
theorem j_4_0_48 : span (Z 4) 48 0 = true := @span_join (Z 4) 24 0 24 j_4_0_24 j_4_24_24
theorem j_4_48_48 : span (Z 4) 48 48 = true := @span_join (Z 4) 24 48 24 j_4_48_24 j_4_72_24
theorem j_4_96_48 : span (Z 4) 48 96 = true := @span_join (Z 4) 24 96 24 j_4_96_24 j_4_120_24
theorem j_4_144_48 : span (Z 4) 48 144 = true := @span_join (Z 4) 24 144 24 j_4_144_24 j_4_168_24
theorem j_4_192_48 : span (Z 4) 48 192 = true := @span_join (Z 4) 24 192 24 j_4_192_24 j_4_216_24
theorem j_4_240_48 : span (Z 4) 48 240 = true := @span_join (Z 4) 24 240 24 j_4_240_24 j_4_264_24
theorem j_4_288_48 : span (Z 4) 48 288 = true := @span_join (Z 4) 24 288 24 j_4_288_24 j_4_312_24
theorem j_4_336_48 : span (Z 4) 48 336 = true := @span_join (Z 4) 24 336 24 j_4_336_24 j_4_360_24
theorem j_4_384_48 : span (Z 4) 48 384 = true := @span_join (Z 4) 24 384 24 j_4_384_24 j_4_408_24
theorem j_4_0_96 : span (Z 4) 96 0 = true := @span_join (Z 4) 48 0 48 j_4_0_48 j_4_48_48
theorem j_4_96_96 : span (Z 4) 96 96 = true := @span_join (Z 4) 48 96 48 j_4_96_48 j_4_144_48
theorem j_4_192_96 : span (Z 4) 96 192 = true := @span_join (Z 4) 48 192 48 j_4_192_48 j_4_240_48
theorem j_4_288_96 : span (Z 4) 96 288 = true := @span_join (Z 4) 48 288 48 j_4_288_48 j_4_336_48
theorem j_4_384_52 : span (Z 4) 52 384 = true := @span_join (Z 4) 48 384 4 j_4_384_48 h_4_432_4
theorem j_4_0_192 : span (Z 4) 192 0 = true := @span_join (Z 4) 96 0 96 j_4_0_96 j_4_96_96
theorem j_4_192_192 : span (Z 4) 192 192 = true := @span_join (Z 4) 96 192 96 j_4_192_96 j_4_288_96
theorem j_4_0_384 : span (Z 4) 384 0 = true := @span_join (Z 4) 192 0 192 j_4_0_192 j_4_192_192
theorem j_4_0_436 : span (Z 4) 436 0 = true := @span_join (Z 4) 384 0 52 j_4_0_384 j_4_384_52
theorem z_4 : span (Z 4) 436 0 = true := j_4_0_436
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
theorem h_5_1020_12 : span (Z 5) 12 1020 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1032_12 : span (Z 5) 12 1032 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1044_12 : span (Z 5) 12 1044 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1056_12 : span (Z 5) 12 1056 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1068_12 : span (Z 5) 12 1068 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1080_9 : span (Z 5) 9 1080 = true := by decide +kernel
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
theorem j_5_1008_24 : span (Z 5) 24 1008 = true := @span_join (Z 5) 12 1008 12 h_5_1008_12 h_5_1020_12
theorem j_5_1032_24 : span (Z 5) 24 1032 = true := @span_join (Z 5) 12 1032 12 h_5_1032_12 h_5_1044_12
theorem j_5_1056_24 : span (Z 5) 24 1056 = true := @span_join (Z 5) 12 1056 12 h_5_1056_12 h_5_1068_12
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
theorem j_5_1008_48 : span (Z 5) 48 1008 = true := @span_join (Z 5) 24 1008 24 j_5_1008_24 j_5_1032_24
theorem j_5_1056_33 : span (Z 5) 33 1056 = true := @span_join (Z 5) 24 1056 9 j_5_1056_24 h_5_1080_9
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
theorem j_5_960_96 : span (Z 5) 96 960 = true := @span_join (Z 5) 48 960 48 j_5_960_48 j_5_1008_48
theorem j_5_0_192 : span (Z 5) 192 0 = true := @span_join (Z 5) 96 0 96 j_5_0_96 j_5_96_96
theorem j_5_192_192 : span (Z 5) 192 192 = true := @span_join (Z 5) 96 192 96 j_5_192_96 j_5_288_96
theorem j_5_384_192 : span (Z 5) 192 384 = true := @span_join (Z 5) 96 384 96 j_5_384_96 j_5_480_96
theorem j_5_576_192 : span (Z 5) 192 576 = true := @span_join (Z 5) 96 576 96 j_5_576_96 j_5_672_96
theorem j_5_768_192 : span (Z 5) 192 768 = true := @span_join (Z 5) 96 768 96 j_5_768_96 j_5_864_96
theorem j_5_960_129 : span (Z 5) 129 960 = true := @span_join (Z 5) 96 960 33 j_5_960_96 j_5_1056_33
theorem j_5_0_384 : span (Z 5) 384 0 = true := @span_join (Z 5) 192 0 192 j_5_0_192 j_5_192_192
theorem j_5_384_384 : span (Z 5) 384 384 = true := @span_join (Z 5) 192 384 192 j_5_384_192 j_5_576_192
theorem j_5_768_321 : span (Z 5) 321 768 = true := @span_join (Z 5) 192 768 129 j_5_768_192 j_5_960_129
theorem j_5_0_768 : span (Z 5) 768 0 = true := @span_join (Z 5) 384 0 384 j_5_0_384 j_5_384_384
theorem j_5_0_1089 : span (Z 5) 1089 0 = true := @span_join (Z 5) 768 0 321 j_5_0_768 j_5_768_321
theorem z_5 : span (Z 5) 1089 0 = true := j_5_0_1089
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
theorem h_6_804_7 : span (Z 6) 7 804 = true := by decide +kernel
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
theorem j_6_792_19 : span (Z 6) 19 792 = true := @span_join (Z 6) 12 792 7 h_6_792_12 h_6_804_7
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
theorem j_6_768_43 : span (Z 6) 43 768 = true := @span_join (Z 6) 24 768 19 j_6_768_24 j_6_792_19
theorem j_6_0_96 : span (Z 6) 96 0 = true := @span_join (Z 6) 48 0 48 j_6_0_48 j_6_48_48
theorem j_6_96_96 : span (Z 6) 96 96 = true := @span_join (Z 6) 48 96 48 j_6_96_48 j_6_144_48
theorem j_6_192_96 : span (Z 6) 96 192 = true := @span_join (Z 6) 48 192 48 j_6_192_48 j_6_240_48
theorem j_6_288_96 : span (Z 6) 96 288 = true := @span_join (Z 6) 48 288 48 j_6_288_48 j_6_336_48
theorem j_6_384_96 : span (Z 6) 96 384 = true := @span_join (Z 6) 48 384 48 j_6_384_48 j_6_432_48
theorem j_6_480_96 : span (Z 6) 96 480 = true := @span_join (Z 6) 48 480 48 j_6_480_48 j_6_528_48
theorem j_6_576_96 : span (Z 6) 96 576 = true := @span_join (Z 6) 48 576 48 j_6_576_48 j_6_624_48
theorem j_6_672_96 : span (Z 6) 96 672 = true := @span_join (Z 6) 48 672 48 j_6_672_48 j_6_720_48
theorem j_6_0_192 : span (Z 6) 192 0 = true := @span_join (Z 6) 96 0 96 j_6_0_96 j_6_96_96
theorem j_6_192_192 : span (Z 6) 192 192 = true := @span_join (Z 6) 96 192 96 j_6_192_96 j_6_288_96
theorem j_6_384_192 : span (Z 6) 192 384 = true := @span_join (Z 6) 96 384 96 j_6_384_96 j_6_480_96
theorem j_6_576_192 : span (Z 6) 192 576 = true := @span_join (Z 6) 96 576 96 j_6_576_96 j_6_672_96
theorem j_6_0_384 : span (Z 6) 384 0 = true := @span_join (Z 6) 192 0 192 j_6_0_192 j_6_192_192
theorem j_6_384_384 : span (Z 6) 384 384 = true := @span_join (Z 6) 192 384 192 j_6_384_192 j_6_576_192
theorem j_6_0_768 : span (Z 6) 768 0 = true := @span_join (Z 6) 384 0 384 j_6_0_384 j_6_384_384
theorem j_6_0_811 : span (Z 6) 811 0 = true := @span_join (Z 6) 768 0 43 j_6_0_768 j_6_768_43
theorem z_6 : span (Z 6) 811 0 = true := j_6_0_811
set_option maxRecDepth 1000000 in
theorem h_7_0_12 : span (Z 7) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_12_12 : span (Z 7) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_24_12 : span (Z 7) 12 24 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_36_12 : span (Z 7) 12 36 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_48_7 : span (Z 7) 7 48 = true := by decide +kernel
theorem j_7_0_24 : span (Z 7) 24 0 = true := @span_join (Z 7) 12 0 12 h_7_0_12 h_7_12_12
theorem j_7_24_24 : span (Z 7) 24 24 = true := @span_join (Z 7) 12 24 12 h_7_24_12 h_7_36_12
theorem j_7_0_48 : span (Z 7) 48 0 = true := @span_join (Z 7) 24 0 24 j_7_0_24 j_7_24_24
theorem j_7_0_55 : span (Z 7) 55 0 = true := @span_join (Z 7) 48 0 7 j_7_0_48 h_7_48_7
theorem z_7 : span (Z 7) 55 0 = true := j_7_0_55
set_option maxRecDepth 1000000 in
theorem h_8_0_1 : span (Z 8) 1 0 = true := by decide +kernel
theorem z_8 : span (Z 8) 1 0 = true := h_8_0_1

set_option maxRecDepth 1000000 in
theorem lower : ∀ t : ℕ, HasCircuitSize 6 fT t → 9 ≤ t := by
  refine prove_base 6 924 8 fT rowsT xsT poolT NN NB HB HT PT
    ⟨fun i => (0 : ℕ).testBit i.val, fun i => (14 : ℕ).testBit i.val, by decide +kernel⟩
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

end PB.Lf0

theorem L0 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 g0 t → 9 ≤ t :=
  PEqualNP.Outside.V_meta_98893__k10.PB.Lf0.lower

def g1 (x : Fin 7 → Bool) : Bool := (bigNat_0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem L1 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 g1 t → 10 ≤ t := by
  intro t ht
  by_contra hlt
  have h0 : PEqualNP.MetaComplexity.HasCircuitSize 7 g1 9 := mono ht (by omega)
  have h1 := h0
  have h2 := gate_elim 6 g1 false 8 ⟨fun i => (0 : ℕ).testBit i.val, by decide⟩ ⟨fun i => (14 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide⟩ h1
  have e2 : (fun x => g1 (Fin.snoc x false)) = g0 := funext (by decide +kernel)
  rw [e2] at h2
  have := L0 8 h2
  omega

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (bigNat_0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  L1

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 15]⟩], 16⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (bigNat_0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_98893__k10

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_98893__k10 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463374588667055095808 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463374588667055095808 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_98893__k10.upper, PEqualNP.Outside.V_meta_98893__k10.lower⟩
