import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169589.Par

open PEqualNP.MetaComplexity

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

theorem final_gates (v : List Bool) (k o0 o1 : ℕ) (hk : k < v.length) (h0 : o0 < v.length)
    (h1 : o1 < v.length) :
    (wiresFrom [⟨GateOp.not, [k]⟩, ⟨GateOp.and, [v.length, o0]⟩, ⟨GateOp.and, [k, o1]⟩,
      ⟨GateOp.or, [v.length + 1, v.length + 2]⟩] v).getD (v.length + 3) false
      = ((!(v.getD k false) && v.getD o0 false) || (v.getD k false && v.getD o1 false)) := by
  have A : ∀ (t : List Bool) (i : ℕ), i < v.length → (v ++ t)[i]?.getD false = v[i]?.getD false := by
    intro t i h; rw [List.getElem?_append_left h]
  simp [wiresFrom, GateOp.eval, A _ _ hk, A _ _ h0, A _ _ h1]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem shannon (k : ℕ) : ∀ (f : (Fin k → Bool) → Bool) (m : ℕ), k ≤ m →
    ∃ (gs : List Gate) (out : ℕ), (∀ g ∈ gs, Ok g) ∧ gs.length + 4 ≤ 5 * 2 ^ k ∧
      out < m + gs.length ∧
      ∀ w : List Bool, w.length = m →
        (wiresFrom gs w).getD out false = f (fun i : Fin k => w.getD i false) := by
  induction k with
  | zero =>
    intro f m _
    refine ⟨[⟨if f (fun i => i.elim0) = true then GateOp.and else GateOp.or, []⟩], m, ?_, by simp,
      by simp, ?_⟩
    · intro g hg
      simp only [List.mem_singleton] at hg
      subst hg
      refine ⟨?_, by simp⟩
      by_cases h : f (fun i => i.elim0) = true <;> simp [h]
    · intro w hw
      have hf : (fun i : Fin 0 => w.getD i false) = (fun i => i.elim0) := Subsingleton.elim _ _
      rw [hf]
      by_cases h : f (fun i => i.elim0) = true <;>
        simp [wiresFrom, h, ← hw, GateOp.eval]
  | succ k ih =>
    intro f m hm
    obtain ⟨gs0, o0, ok0, len0, ho0, ev0⟩ :=
      ih (fun y => f (Fin.snoc y false)) m (by omega)
    obtain ⟨gs1, o1, ok1, len1, ho1, ev1⟩ :=
      ih (fun y => f (Fin.snoc y true)) (m + gs0.length) (by omega)
    let M := m + gs0.length + gs1.length
    refine ⟨gs0 ++ gs1 ++ [⟨GateOp.not, [k]⟩, ⟨GateOp.and, [M, o0]⟩, ⟨GateOp.and, [k, o1]⟩,
      ⟨GateOp.or, [M + 1, M + 2]⟩], M + 3, ?_, ?_, ?_, ?_⟩
    · intro g hg
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with (hg | hg) | hg | hg | hg | hg
      · exact ok0 g hg
      · exact ok1 g hg
      all_goals (subst hg; simp [Ok])
    · simp only [List.length_append, List.length_cons, List.length_nil]
      rw [pow_succ]; omega
    · simp only [List.length_append, List.length_cons, List.length_nil]; omega
    · intro w hw
      rw [wiresFrom_append, wiresFrom_append]
      set w1 := wiresFrom gs0 w with hw1
      set w2 := wiresFrom gs1 w1 with hw2
      have l1 : w1.length = m + gs0.length := by rw [hw1, length_wiresFrom, hw]
      have l2 : w2.length = M := by rw [hw2, length_wiresFrom, l1]
      have e0 : w2.getD o0 false = f (Fin.snoc (fun i : Fin k => w.getD i false) false) := by
        rw [hw2, getD_wiresFrom _ _ _ (by omega)]; exact ev0 w hw
      have e1 : w2.getD o1 false = f (Fin.snoc (fun i : Fin k => w.getD i false) true) := by
        rw [ev1 w1 l1]
        congr 2; funext i
        exact getD_wiresFrom _ _ _ (by have := i.isLt; omega)
      have ek : w2.getD k false = w.getD k false := by
        rw [hw2, getD_wiresFrom _ _ _ (by omega), hw1, getD_wiresFrom _ _ _ (by omega)]
      have hx : (fun i : Fin (k + 1) => w.getD i false)
          = Fin.snoc (fun i : Fin k => w.getD i false) (w.getD k false) := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      rw [hx]
      have hk2 : k < w2.length := by omega
      have h02 : o0 < w2.length := by omega
      have h12 : o1 < w2.length := by omega
      rw [show M = w2.length from l2.symm, final_gates w2 k o0 o1 hk2 h02 h12, ek, e0, e1]
      cases w.getD k false <;> simp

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

def Cnt (t : ℕ) (L : List (Finset (Fin n))) : Prop :=
  ∀ W : Finset ℕ, (W.biUnion fun j => L.getD j ∅).card ≤ t + W.card

theorem cnt_inputs : Cnt 0 (inputSupps n) := by
  intro W
  refine le_trans Finset.card_biUnion_le ?_
  rw [zero_add, Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro j _
  by_cases hjn : j < n
  · simp [inputSupps, hjn]
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem cnt_step (t : ℕ) (L : List (Finset (Fin n))) (g : Gate) (hg : g.inputs.length ≤ 2)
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

theorem cnt_suppsFrom (gs : List Gate) : ∀ (t : ℕ) (L : List (Finset (Fin n))),
    (∀ g ∈ gs, Ok g) → Cnt t L → Cnt (t + gs.length) (suppsFrom gs L) := by
  induction gs with
  | nil => intro t L _ h; exact h
  | cons g gs ih =>
    intro t L hok h
    have := ih (t + 1) (L ++ [gateSupp L g]) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
      (cnt_step t L g (hok g List.mem_cons_self).2 h)
    rw [List.length_cons, show t + (gs.length + 1) = t + 1 + gs.length by omega]
    exact this

theorem dep_lower (n : ℕ) (f : (Fin n → Bool) → Bool)
    (hdep : ∀ i : Fin n, ∃ x : Fin n → Bool, f (Function.update x i (!x i)) ≠ f x)
    (s : ℕ) (h : HasCircuitSize n f s) : n ≤ s + 1 := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set S := (suppsFrom C.gates (inputSupps n)).getD C.output ∅ with hS
  have hall : ∀ i : Fin n, i ∈ S := by
    intro i
    by_contra hi
    obtain ⟨x, hx⟩ := hdep i
    apply hx
    have hag := (agree_wiresFrom (Function.update x i (!x i)) x C.gates _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ i := fun e => hi (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hev, ← hev]
    exact hag
  have hcard : S.card = n := by
    rw [Finset.eq_univ_of_forall hall]; simp
  have hc := cnt_suppsFrom C.gates 0 (inputSupps n) ok cnt_inputs {C.output}
  simp only [Finset.singleton_biUnion, Finset.card_singleton, zero_add] at hc
  rw [← hS, hcard] at hc
  omega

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

open PEqualNP.CircuitLowerBounds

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

theorem initStats_last (n : ℕ) (b : Bool) :
    (initStats n b).getD n (Stat.const false) = Stat.const b :=
  getD_snoc_len _ _ _ _ (by simp)

theorem simplify_const (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (b : Bool)
    (hand : op = GateOp.and → b = false) (hor : op = GateOp.or → b = true)
    (hc : Stat.const b ∈ ins) : ∃ c, (simplify op m ins).2 = Stat.const c := by
  rcases hop with rfl | rfl | rfl
  · have := hand rfl
    subst this
    rcases ins with _ | ⟨a, _ | ⟨d, _ | ⟨e, l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
      simp_all [simplify, simpAnd]
  · have := hor rfl
    subst this
    rcases ins with _ | ⟨a, _ | ⟨d, _ | ⟨e, l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨d, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem elimStep_none (n : ℕ) (acc : List Stat × List Gate) (g : Gate) (hg : NOk g) (k : ℕ)
    (hk : k ∈ g.inputs) (c : Bool) (hc : acc.1.getD k (Stat.const false) = Stat.const c) :
    (elimStep n acc g).2.length = acc.2.length := by
  have hnone : (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1 = none := by
    apply simplify_count
    · exact hg.1.1
    · simpa using hg.1.2
    · intro h; simpa using hg.2 h
    · exact ⟨c, List.mem_map.2 ⟨k, hk, hc⟩⟩
  show (acc.2 ++ (simplify g.op (n + acc.2.length)
    (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList).length = _
  rw [hnone]; simp

def fixBit (g : Gate) : Bool :=
  match g.op with
  | GateOp.or => true
  | _ => false

theorem elimStep_const (n : ℕ) (acc : List Stat × List Gate) (g : Gate) (hg : NOk g) (k : ℕ)
    (hk : k ∈ g.inputs) (hc : acc.1.getD k (Stat.const false) = Stat.const (fixBit g)) :
    ∃ c, (elimStep n acc g).1.getD acc.1.length (Stat.const false) = Stat.const c := by
  have e : (elimStep n acc g).1.getD acc.1.length (Stat.const false)
      = (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Stat.const false))).2 := getD_snoc_eq _ _ _
  rw [e]
  apply simplify_const _ _ _ hg.1.1 (by simpa using hg.1.2) (fun h => by simpa using hg.2 h)
    (fixBit g)
  · intro h; simp [fixBit, h]
  · intro h; simp [fixBit, h]
  · exact List.mem_map.2 ⟨k, hk, hc⟩

theorem suppsFrom_append {n : ℕ} (pre post : List Gate) (L : List (Finset (Fin n))) :
    suppsFrom (pre ++ post) L = suppsFrom post (suppsFrom pre L) := by
  simp [suppsFrom, List.foldl_append]

theorem length_suppsFrom {n : ℕ} (gs : List Gate) : ∀ L : List (Finset (Fin n)),
    (suppsFrom gs L).length = L.length + gs.length := by
  induction gs with
  | nil => intro L; rfl
  | cons g gs ih =>
    intro L
    have h : suppsFrom (g :: gs) L = suppsFrom gs (L ++ [gateSupp L g]) := rfl
    rw [h, ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

theorem supp_noreadD (n : ℕ) (D : ℕ → Prop) (gs : List Gate) :
    ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, ∀ a ∈ g.inputs, ¬ D a) → (∀ j : ℕ, ¬ D j → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, ¬ D j → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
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
      exact h a (hno g List.mem_cons_self a ha) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem two_saved (n : ℕ) (gs : List Gate) (hnok : ∀ g ∈ gs, NOk g) (o : ℕ)
    (hdep : Fin.last n ∈ (suppsFrom gs (inputSupps (n + 1))).getD o ∅)
    (hout : ∀ b c, (elim n gs (initStats n b, [])).1.getD o (Stat.const false) ≠ Stat.const c) :
    ∃ b, (elim n gs (initStats n b, [])).2.length + 2 ≤ gs.length := by
  have hon : o ≠ n := by
    intro e
    apply hout false false
    rw [e, elim_getD n n _ gs _ (by simp [initStats])]
    exact initStats_last n false
  by_cases hread : ∃ g ∈ gs, n ∈ g.inputs
  swap
  · exfalso
    push Not at hread
    exact supp_noread n gs (inputSupps (n + 1)) hread (inputSupps_noread n) o hon hdep
  obtain ⟨g, hg, hng⟩ := hread
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hg
  have hgn : NOk g := hnok g hg
  have hpren : ∀ g' ∈ pre, NOk g' := fun g' h => hnok g' (List.mem_append_left _ h)
  have hpostn : ∀ g' ∈ post, NOk g' :=
    fun g' h => hnok g' (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  have hsplit : ∀ b, elim n (pre ++ g :: post) (initStats n b, [])
      = elim n post (elimStep n (elim n pre (initStats n b, [])) g) :=
    fun b => by rw [elim_append, elim_cons]
  have hAn : ∀ b, (elim n pre (initStats n b, [])).1.getD n (Stat.const false) = Stat.const b := by
    intro b
    rw [elim_getD n n _ pre _ (by simp [initStats])]
    exact initStats_last n b
  have hAl : ∀ b, (elim n pre (initStats n b, [])).1.length = n + 1 + pre.length := by
    intro b
    rw [elim_fst_len]
    simp [initStats]
  have hA2 : ∀ b, (elim n pre (initStats n b, [])).2.length ≤ 0 + pre.length :=
    fun b => elim_len n pre (initStats n b, [])
  have hB2 := fun b => elimStep_none n (elim n pre (initStats n b, [])) g hgn n hng b (hAn b)
  have hBl : ∀ b, (elimStep n (elim n pre (initStats n b, [])) g).1.length
      = n + 1 + pre.length + 1 := by
    intro b
    simp [elimStep, hAl b]
  have hBn : ∀ b, (elimStep n (elim n pre (initStats n b, [])) g).1.getD n (Stat.const false)
      = Stat.const b := by
    intro b
    show ((elim n pre (initStats n b, [])).1 ++ [_]).getD n _ = _
    rw [getD_snoc_ne _ _ _ _ (by rw [hAl b]; omega)]
    exact hAn b
  have hF := fun b => elim_len n post (elimStep n (elim n pre (initStats n b, [])) g)
  have hlen : (pre ++ g :: post).length = pre.length + post.length + 1 := by
    simp only [List.length_append, List.length_cons]; omega
  by_cases h1 : ∃ g' ∈ pre, n ∈ g'.inputs
  · refine ⟨false, ?_⟩
    have a1 : (elim n pre (initStats n false, [])).2.length + 1 ≤ 0 + pre.length :=
      elim_len_lt n n pre (initStats n false, []) hpren (by simp [initStats])
        ⟨false, initStats_last n false⟩ h1
    have := hF false
    have := hB2 false
    rw [hsplit, hlen]
    omega
  by_cases h2 : ∃ g' ∈ post, n ∈ g'.inputs
  · refine ⟨false, ?_⟩
    have a1 := elim_len_lt n n post (elimStep n (elim n pre (initStats n false, [])) g) hpostn
      (by rw [hBl]; omega) ⟨false, hBn false⟩ h2
    have := hA2 false
    have := hB2 false
    rw [hsplit, hlen]
    omega
  obtain ⟨c, hc⟩ := elimStep_const n (elim n pre (initStats n (fixBit g), [])) g hgn n hng
    (hAn (fixBit g))
  rw [hAl (fixBit g)] at hc
  refine ⟨fixBit g, ?_⟩
  by_cases h3 : ∃ g' ∈ post, (n + 1 + pre.length) ∈ g'.inputs
  · have a1 := elim_len_lt n (n + 1 + pre.length) post
      (elimStep n (elim n pre (initStats n (fixBit g), [])) g) hpostn
      (by rw [hBl]; omega) ⟨c, hc⟩ h3
    have := hA2 (fixBit g)
    have := hB2 (fixBit g)
    rw [hsplit, hlen]
    omega
  · exfalso
    have hom : o ≠ n + 1 + pre.length := by
      intro e
      apply hout (fixBit g) c
      rw [hsplit, e, elim_getD n _ _ post _ (by rw [hBl]; omega)]
      exact hc
    push Not at h1 h2 h3
    have hs : suppsFrom (pre ++ g :: post) (inputSupps (n + 1))
        = suppsFrom post (suppsFrom pre (inputSupps (n + 1))
          ++ [gateSupp (suppsFrom pre (inputSupps (n + 1))) g]) := by
      rw [suppsFrom_append]; rfl
    rw [hs] at hdep
    have hL := supp_noread n pre (inputSupps (n + 1)) h1 (inputSupps_noread n)
    have hLl : (suppsFrom pre (inputSupps (n + 1))).length = n + 1 + pre.length := by
      rw [length_suppsFrom]
      simp [inputSupps]
    refine supp_noreadD n (fun j => j = n ∨ j = n + 1 + pre.length) post _ ?_ ?_ o
      (by simp [hon, hom]) hdep
    · intro g' hg' a ha hD
      rcases hD with rfl | rfl
      · exact h2 g' hg' ha
      · exact h3 g' hg' ha
    · intro j hj
      have hj' : j ≠ n ∧ j ≠ n + 1 + pre.length := by
        constructor
        · exact fun e => hj (Or.inl e)
        · exact fun e => hj (Or.inr e)
      rw [getD_snoc_ne _ _ _ _ (by rw [hLl]; exact hj'.2)]
      exact hL j hj'.1

theorem gate_elim_two (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∀ b : Bool, ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f s) :
    ∃ (b : Bool) (s' : ℕ), s' + 2 ≤ s ∧
      HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s' := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set gs := C.gates.map normGate with hgs
  have hl : gs.length = C.gates.length := by simp [hgs]
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  have hinv : ∀ (b : Bool) (y : Fin n → Bool),
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool)))
        (elim n gs (initStats n b, [])) := by
    intro b y
    rw [ofFn_snoc]
    exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ (b : Bool) (y : Fin n → Bool),
      ((elim n gs (initStats n b, [])).1.getD C.output (Stat.const false)).val
        (wiresFrom (elim n gs (initStats n b, [])).2 (List.ofFn y)) = f (Fin.snoc y b) := by
    intro b y
    rw [((hinv b y).2 C.output).2, hevg]
  have hout : ∀ b c,
      (elim n gs (initStats n b, [])).1.getD C.output (Stat.const false) ≠ Stat.const c := by
    intro b c hst
    obtain ⟨y, y', hne⟩ := hnc b
    apply hne
    rw [← hval b y, ← hval b y', hst]; rfl
  have hsupp : Fin.last n ∈ (suppsFrom gs (inputSupps (n + 1))).getD C.output ∅ := by
    by_contra hns
    obtain ⟨x, hx⟩ := hdep
    apply hx
    have hag := (agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hevg, ← hevg]
    exact hag
  obtain ⟨b, hb⟩ := two_saved n gs hnok C.output hsupp hout
  cases hst : (elim n gs (initStats n b, [])).1.getD C.output (Stat.const false) with
  | const c => exact absurd hst (hout b c)
  | wire j =>
    refine ⟨b, (elim n gs (initStats n b, [])).2.length, by omega,
      ⟨(elim n gs (initStats n b, [])).2, j⟩, elim_ok n gs _ (by simp), le_refl _, ?_⟩
    intro y
    have := hval b y
    rw [hst] at this
    exact this

def par (n : ℕ) (x : Fin n → Bool) : Bool :=
  decide ((Finset.univ.filter fun i : Fin n => x i = true).card % 2 = 1)

theorem par_snoc (n : ℕ) (y : Fin n → Bool) (b : Bool) :
    par (n + 1) (Fin.snoc y b) = xor (par n y) b := by
  unfold par
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  generalize (∑ i : Fin n, if y i = true then 1 else 0) = S
  have h := Nat.mod_two_eq_zero_or_one S
  cases b <;> rcases h with h | h <;> simp [Nat.add_mod, h]

theorem par_lower : ∀ (n : ℕ) (c : Bool) (s : ℕ),
    HasCircuitSize (n + 1) (fun x : Fin (n + 1) → Bool => xor (par (n + 1) x) c) s →
      2 * n ≤ s := by
  intro n
  induction n with
  | zero => intro c s _; omega
  | succ n ih =>
    intro c s h
    have hdep : ∃ x : Fin (n + 1 + 1) → Bool,
        (fun x : Fin (n + 1 + 1) → Bool => xor (par (n + 1 + 1) x) c)
          (Function.update x (Fin.last (n + 1)) (!x (Fin.last (n + 1))))
        ≠ (fun x : Fin (n + 1 + 1) → Bool => xor (par (n + 1 + 1) x) c) x := by
      refine ⟨Fin.snoc (fun _ => false) false, ?_⟩
      simp only [Fin.snoc_last, Fin.update_snoc_last, par_snoc]
      simp
    have hnc : ∀ b : Bool, ∃ y y' : Fin (n + 1) → Bool,
        (fun x : Fin (n + 1 + 1) → Bool => xor (par (n + 1 + 1) x) c) (Fin.snoc y b)
        ≠ (fun x : Fin (n + 1 + 1) → Bool => xor (par (n + 1 + 1) x) c) (Fin.snoc y' b) := by
      intro b
      refine ⟨Fin.snoc (fun _ => false) false, Fin.snoc (fun _ => false) true, ?_⟩
      simp only [par_snoc]
      simp
    obtain ⟨b, s', hs, h'⟩ := gate_elim_two (n + 1) _ s hdep hnc h
    have e : (fun y : Fin (n + 1) → Bool =>
          (fun x : Fin (n + 1 + 1) → Bool => xor (par (n + 1 + 1) x) c) (Fin.snoc y b))
        = fun y : Fin (n + 1) → Bool => xor (par (n + 1) y) (xor b c) := by
      funext y
      show xor (par (n + 1 + 1) (Fin.snoc y b)) c = _
      rw [par_snoc]
      cases par (n + 1) y <;> cases b <;> cases c <;> rfl
    rw [e] at h'
    have := ih _ _ h'
    omega

theorem parity_lower : ∀ (n s : ℕ),
    HasCircuitSize n (fun x : Fin n → Bool =>
      decide ((Finset.univ.filter fun i : Fin n => x i = true).card % 2 = 1)) s →
    2 * (n - 1) ≤ s := by
  intro n s h
  cases n with
  | zero => omega
  | succ n =>
    have e : (fun x : Fin (n + 1) → Bool => xor (par (n + 1) x) false)
        = fun x : Fin (n + 1) → Bool =>
          decide ((Finset.univ.filter fun i : Fin (n + 1) => x i = true).card % 2 = 1) := by
      funext x
      simp [par]
    have h' : HasCircuitSize (n + 1)
        (fun x : Fin (n + 1) → Bool => xor (par (n + 1) x) false) s := by
      rw [e]; exact h
    have := par_lower n false s h'
    omega

open PEqualNP.CircuitLowerBounds

def CleanGate (m : ℕ) (g : Gate) : Prop :=
  (g.op = GateOp.not ∧ ∃ j, j < m ∧ g.inputs = [j]) ∨
  ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ ∃ j k, j < m ∧ k < m ∧ g.inputs = [j, k])

def CleanL (m : ℕ) (gs : List Gate) : Prop :=
  ∀ (p : ℕ) (g : Gate), gs[p]? = some g → CleanGate (m + p) g

theorem CleanGate.nok {m : ℕ} {g : Gate} (h : CleanGate m g) : NOk g := by
  rcases h with ⟨h1, j, _, h2⟩ | ⟨h1 | h1, j, k, _, _, h2⟩
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [h1]; exact Or.inr (Or.inr rfl)
    · rw [h2]; simp
    · intro _; rw [h2]; simp
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [h1]; exact Or.inl rfl
    · rw [h2]; simp
    · intro h; rw [h1] at h; cases h
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [h1]; exact Or.inr (Or.inl rfl)
    · rw [h2]; simp
    · intro h; rw [h1] at h; cases h

theorem CleanGate.lt {m : ℕ} {g : Gate} (h : CleanGate m g) : ∀ a ∈ g.inputs, a < m := by
  intro a ha
  rcases h with ⟨_, j, hj, h2⟩ | ⟨_, j, k, hj, hk, h2⟩
  · rw [h2] at ha
    simp at ha
    subst ha; exact hj
  · rw [h2] at ha
    simp at ha
    rcases ha with rfl | rfl
    · exact hj
    · exact hk

theorem clean_nok (m : ℕ) (gs : List Gate) (h : CleanL m gs) : ∀ g ∈ gs, NOk g := by
  intro g hg
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.1 hg
  exact (h p g hp).nok

theorem simplify_clean (op : GateOp) (m : ℕ) (ins : List Stat) (hv : ∀ s ∈ ins, s.Valid m) :
    ∀ g ∈ (simplify op m ins).1, CleanGate m g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg
    subst hg
    refine Or.inr ⟨Or.inl rfl, _, _, ?_, ?_, rfl⟩
    · exact hv _ List.mem_cons_self
    · exact hv _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg
    subst hg
    refine Or.inr ⟨Or.inr rfl, _, _, ?_, ?_, rfl⟩
    · exact hv _ List.mem_cons_self
    · exact hv _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;> simp [simpNot] at hg
    subst hg
    refine Or.inl ⟨rfl, _, ?_, rfl⟩
    exact hv _ List.mem_cons_self
  · simp at hg
  · simp at hg

theorem toList_getElem? {α : Type} (o : Option α) (k : ℕ) (a : α)
    (h : o.toList[k]? = some a) : k = 0 ∧ a ∈ o := by
  cases o with
  | none => simp at h
  | some b =>
    cases k with
    | zero => simp at h; simp [h]
    | succ k => simp at h

theorem clean_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      CleanL n acc.2 → CleanL n (elim n gs acc).2 := by
  induction gs with
  | nil => intro w acc _ _ h; exact h
  | cons g gs ih =>
    intro w acc hok hinv hcl
    have hinv' : Inv n y (wiresFrom [g] w) (elimStep n acc g) :=
      inv_elim n y hy [g] w acc (fun g' hg' => hok g' (by simp at hg'; simp [hg'])) hinv
    refine ih _ (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg')) hinv' ?_
    intro p g' hp
    have hp' : (acc.2 ++ (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList)[p]? = some g' := hp
    by_cases hlt : p < acc.2.length
    · rw [List.getElem?_append_left hlt] at hp'
      exact hcl p g' hp'
    · rw [List.getElem?_append_right (by omega)] at hp'
      obtain ⟨h0, hmem⟩ := toList_getElem? _ _ _ hp'
      have hpl : p = acc.2.length := by omega
      rw [hpl]
      exact simplify_clean _ _ _ (fun s hs => by
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        exact (hinv.2 a).1) g' hmem

def HasClean (n : ℕ) (f : (Fin n → Bool) → Bool) (s : ℕ) : Prop :=
  ∃ (gs : List Gate) (o : ℕ), CleanL n gs ∧ gs.length ≤ s ∧
    ∀ x : Fin n → Bool, (wiresFrom gs (List.ofFn x)).getD o false = f x

def idStats (n : ℕ) : List Stat := List.ofFn (fun i : Fin n => Stat.wire i)

theorem inv_id (n : ℕ) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y) (idStats n, []) := by
  refine ⟨by simp [idStats], ?_⟩
  intro i
  by_cases hlt : i < n
  · simp [idStats, hlt, Stat.Valid, Stat.val, wiresFrom]
  · rw [List.getD_eq_default _ _ (by simp [idStats]; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    exact ⟨trivial, rfl⟩

theorem clean_of (n : ℕ) (f : (Fin n → Bool) → Bool) (s : ℕ)
    (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (h : HasCircuitSize n f s) : HasClean n f s := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  have hok : ∀ g ∈ C.gates, Ok g := ok
  set acc := elim n C.gates (idStats n, []) with hacc
  have hinv : ∀ y : Fin n → Bool,
      Inv n (List.ofFn y) (wiresFrom C.gates (List.ofFn y)) acc :=
    fun y => inv_elim n _ (by simp) C.gates _ _ hok (inv_id n y)
  have hval : ∀ y : Fin n → Bool,
      (acc.1.getD C.output (Stat.const false)).val (wiresFrom acc.2 (List.ofFn y)) = f y := by
    intro y
    rw [((hinv y).2 C.output).2, ← hev y]; rfl
  cases hst : acc.1.getD C.output (Stat.const false) with
  | const c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]; rfl
  | wire j =>
    refine ⟨acc.2, j, ?_, ?_, ?_⟩
    · exact clean_elim n (List.ofFn fun _ : Fin n => false) (by simp) C.gates _ _ hok
        (inv_id n _) (by intro p g hp; simp at hp)
    · have := elim_len n C.gates (idStats n, [])
      rw [← hacc] at this
      simp only [List.length_nil, zero_add] at this
      omega
    · intro y
      have := hval y
      rw [hst] at this
      exact this

theorem getD_ofFn {α : Type} (m : ℕ) (F : Fin m → α) (d : α) (j : Fin m) :
    (List.ofFn F).getD j d = F j := by
  simp

def statAt (n : ℕ) (i : Fin (n + 1)) (b : Bool) : List Stat :=
  List.ofFn (Fin.insertNth i (Stat.const b) (fun k : Fin n => Stat.wire k) : Fin (n + 1) → Stat)

theorem statAt_length (n : ℕ) (i : Fin (n + 1)) (b : Bool) : (statAt n i b).length = n + 1 := by
  simp [statAt]

theorem statAt_at (n : ℕ) (i : Fin (n + 1)) (b : Bool) :
    (statAt n i b).getD i (Stat.const false) = Stat.const b := by
  rw [statAt, getD_ofFn, Fin.insertNth_apply_same]

theorem statAt_above (n : ℕ) (i : Fin (n + 1)) (b : Bool) (k : Fin n) :
    (statAt n i b).getD (i.succAbove k) (Stat.const false) = Stat.wire k := by
  rw [statAt, getD_ofFn, Fin.insertNth_apply_succAbove]

theorem inv_at (n : ℕ) (i : Fin (n + 1)) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn (Fin.insertNth i b y : Fin (n + 1) → Bool))
      (statAt n i b, []) := by
  refine ⟨by simp [statAt], ?_⟩
  have key : ∀ j : Fin (n + 1),
      ((statAt n i b).getD j (Stat.const false)).Valid (n + 0) ∧
      ((statAt n i b).getD j (Stat.const false)).val (List.ofFn y)
        = (List.ofFn (Fin.insertNth i b y : Fin (n + 1) → Bool)).getD j false := by
    intro j
    rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩
    · rw [statAt_at, getD_ofFn, Fin.insertNth_apply_same]
      exact ⟨trivial, rfl⟩
    · rw [statAt_above, getD_ofFn, Fin.insertNth_apply_succAbove]
      refine ⟨?_, ?_⟩
      · show (k : ℕ) < n + 0
        have := k.isLt
        omega
      · show (List.ofFn y).getD k false = y k
        exact getD_ofFn n y false k
  intro j
  by_cases hlt : j < n + 1
  · exact key ⟨j, hlt⟩
  · show ((statAt n i b).getD j (Stat.const false)).Valid (n + 0) ∧
      ((statAt n i b).getD j (Stat.const false)).val (List.ofFn y)
        = (List.ofFn (Fin.insertNth i b y : Fin (n + 1) → Bool)).getD j false
    rw [List.getD_eq_default _ _ (by rw [statAt_length]; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    exact ⟨trivial, rfl⟩

def stF (n : ℕ) (gs : List Gate) (i : Fin (n + 1)) (b : Bool) (a : ℕ) : Stat :=
  (elim n gs (statAt n i b, [])).1.getD a (Stat.const false)

theorem stF_self (n : ℕ) (gs : List Gate) (i : Fin (n + 1)) (b : Bool) :
    stF n gs i b i = Stat.const b := by
  show (elim n gs (statAt n i b, [])).1.getD i (Stat.const false) = _
  rw [elim_getD n i _ gs _ (by
    show (i : ℕ) < (statAt n i b).length
    rw [statAt_length]; exact i.isLt)]
  exact statAt_at n i b

theorem split_at {α : Type} : ∀ (l : List α) (p : ℕ) (g : α), l[p]? = some g →
    ∃ pre post, l = pre ++ g :: post ∧ pre.length = p := by
  intro l
  induction l with
  | nil => intro p g h; simp at h
  | cons x l ih =>
    intro p g h
    cases p with
    | zero =>
      simp at h
      subst h
      exact ⟨[], l, rfl, rfl⟩
    | succ p =>
      simp at h
      obtain ⟨pre, post, rfl, rfl⟩ := ih p g h
      exact ⟨x :: pre, post, rfl, rfl⟩

theorem elim_split_getD (n : ℕ) (pre : List Gate) (g : Gate) (post : List Gate)
    (acc : List Stat × List Gate) (a : ℕ) (d : Stat) (h : a ≤ acc.1.length + pre.length) :
    (elim n (pre ++ g :: post) acc).1.getD a d = (elimStep n (elim n pre acc) g).1.getD a d := by
  rw [elim_append, elim_cons, elim_getD n a d post _ (by
    show a < ((elim n pre acc).1 ++ [_]).length
    rw [List.length_append, elim_fst_len, List.length_singleton]; omega)]

theorem elim_split_getD_lt (n : ℕ) (pre : List Gate) (g : Gate) (post : List Gate)
    (acc : List Stat × List Gate) (a : ℕ) (d : Stat) (h : a < acc.1.length + pre.length) :
    (elim n (pre ++ g :: post) acc).1.getD a d = (elim n pre acc).1.getD a d := by
  rw [elim_split_getD n pre g post acc a d (le_of_lt h)]
  show ((elim n pre acc).1 ++ [_]).getD a d = _
  exact getD_snoc_ne _ _ _ _ (by rw [elim_fst_len]; omega)

theorem const_of_read (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) (p : ℕ) (g : Gate)
    (hp : gs[p]? = some g) (hg : NOk g) (a : ℕ) (ha : a ∈ g.inputs)
    (hlt : a < acc.1.length + p)
    (hc : (elim n gs acc).1.getD a (Stat.const false) = Stat.const (fixBit g)) :
    ∃ c, (elim n gs acc).1.getD (acc.1.length + p) (Stat.const false) = Stat.const c := by
  obtain ⟨pre, post, rfl, rfl⟩ := split_at gs p g hp
  rw [elim_split_getD_lt n pre g post acc a _ hlt] at hc
  obtain ⟨c, hc'⟩ := elimStep_const n (elim n pre acc) g hg a ha hc
  refine ⟨c, ?_⟩
  rw [elim_split_getD n pre g post acc _ _ (le_refl _)]
  rw [elim_fst_len] at hc'
  exact hc'

theorem elim_count (n : ℕ) (acc : List Stat × List Gate) : ∀ gs : List Gate,
    (∀ g ∈ gs, NOk g) → ∀ S : Finset ℕ,
    (∀ p ∈ S, ∃ g, gs[p]? = some g ∧ ∃ a ∈ g.inputs, a < acc.1.length + p ∧
        ∃ c, (elim n gs acc).1.getD a (Stat.const false) = Stat.const c) →
      (elim n gs acc).2.length + S.card ≤ acc.2.length + gs.length := by
  intro gs
  induction gs using List.reverseRecOn with
  | nil =>
    intro _ S hS
    have hE : S = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro p hp
      obtain ⟨g, hg, _⟩ := hS p hp
      simp at hg
    subst hE
    simp [elim]
  | append_singleton gs g ih =>
    intro hok S hS
    have hstep : elim n (gs ++ [g]) acc = elimStep n (elim n gs acc) g := by
      rw [elim_append]; rfl
    have hpre : ∀ (a : ℕ) (d : Stat), a < acc.1.length + gs.length →
        (elim n (gs ++ [g]) acc).1.getD a d = (elim n gs acc).1.getD a d :=
      fun a d h => elim_split_getD_lt n gs g [] acc a d h
    have hok' : ∀ g' ∈ gs, NOk g' := fun g' h => hok g' (List.mem_append_left _ h)
    have ih' := ih hok' (S.erase gs.length) (by
      intro p hp
      obtain ⟨hne, hpS⟩ := Finset.mem_erase.1 hp
      obtain ⟨g', hg', a, ha, hlt, c, hc⟩ := hS p hpS
      have hpl : p < gs.length := by
        obtain ⟨h1, _⟩ := List.getElem?_eq_some_iff.1 hg'
        rw [List.length_append, List.length_singleton] at h1
        omega
      rw [List.getElem?_append_left hpl] at hg'
      rw [hpre a _ (by omega)] at hc
      exact ⟨g', hg', a, ha, hlt, c, hc⟩)
    rw [hstep, List.length_append, List.length_singleton]
    by_cases hin : gs.length ∈ S
    · obtain ⟨g', hg', a, ha, hlt, c, hc⟩ := hS _ hin
      have hgg : g' = g := by
        rw [List.getElem?_concat_length] at hg'
        exact (Option.some.inj hg').symm
      subst hgg
      rw [hpre a _ hlt] at hc
      have h2 := elimStep_none n (elim n gs acc) g' (hok g' (by simp)) a ha c hc
      have hcard := Finset.card_erase_of_mem hin
      have hpos : 1 ≤ S.card := Finset.card_pos.2 ⟨_, hin⟩
      omega
    · have h2 : (elimStep n (elim n gs acc) g).2.length ≤ (elim n gs acc).2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + (elim n gs acc).2.length)
          (g.inputs.map fun i => (elim n gs acc).1.getD i (Stat.const false))).1
        omega
      rw [Finset.erase_eq_of_notMem hin] at ih'
      omega

theorem supp_B (m : ℕ) (i : Fin m) (B : ℕ → Prop) (hi : B i) : ∀ gs : List Gate,
    (∀ p g, gs[p]? = some g → ¬ B (m + p) → ∀ a ∈ g.inputs, ¬ B a) →
    ∀ j, ¬ B j → i ∉ (suppsFrom gs (inputSupps m)).getD j ∅ := by
  intro gs
  induction gs using List.reverseRecOn with
  | nil =>
    intro _ j hj
    show i ∉ (inputSupps m).getD j ∅
    by_cases hlt : j < m
    · rw [inputSupps_getD m j hlt, Finset.mem_singleton]
      intro e
      apply hj
      have e' : (i : ℕ) = j := congrArg Fin.val e
      rw [← e']; exact hi
    · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp
  | append_singleton gs g ih =>
    intro h j hj
    have ih' := ih (fun p g' hp => h p g' (by
      obtain ⟨hpl, _⟩ := List.getElem?_eq_some_iff.1 hp
      rw [List.getElem?_append_left hpl]; exact hp))
    have hs : suppsFrom (gs ++ [g]) (inputSupps m) = suppsFrom gs (inputSupps m)
        ++ [gateSupp (suppsFrom gs (inputSupps m)) g] := by
      rw [suppsFrom_append]; rfl
    have hl : (suppsFrom gs (inputSupps m)).length = m + gs.length := by
      rw [length_suppsFrom]; simp [inputSupps]
    rw [hs]
    by_cases hjl : j = m + gs.length
    · subst hjl
      rw [getD_snoc_len _ _ _ _ hl]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp _ g _).1 hmem
      exact ih' a (h gs.length g List.getElem?_concat_length hj a ha) hia
    · rw [getD_snoc_ne _ _ _ _ (by rw [hl]; exact hjl)]
      exact ih' j hj

theorem exists_reader (m : ℕ) (i : Fin m) (B : ℕ → Prop) (hi : B i) (gs : List Gate) (o : ℕ)
    (ho : ¬ B o) (hdep : i ∈ (suppsFrom gs (inputSupps m)).getD o ∅) :
    ∃ p g, gs[p]? = some g ∧ ¬ B (m + p) ∧ ∃ a ∈ g.inputs, B a := by
  by_contra hno
  exact supp_B m i B hi gs
    (fun p g hp hB a ha hBa => hno ⟨p, g, hp, hB, a, ha, hBa⟩) o ho hdep

theorem agree_except (k : ℕ) (gs : List Gate) : ∀ w w' : List Bool,
    (∀ g ∈ gs, k ∉ g.inputs) → w.length = w'.length →
    (∀ j, j ≠ k → w.getD j false = w'.getD j false) →
    ∀ j, j ≠ k → (wiresFrom gs w).getD j false = (wiresFrom gs w').getD j false := by
  induction gs with
  | nil => intro w w' _ _ h; exact h
  | cons g gs ih =>
    intro w w' hno hl h
    have hno' := hno g List.mem_cons_self
    have e : (g.inputs.map fun i => w.getD i false) = g.inputs.map fun i => w'.getD i false :=
      List.map_congr_left (fun a ha => h a (fun e => hno' (e ▸ ha)))
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
      (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg')) (by simp [hl])
    intro j hj
    by_cases hjl : j = w.length
    · rw [hjl, getD_snoc_eq, hl, getD_snoc_eq, e]
    · rw [getD_snoc_ne _ _ _ _ hjl, getD_snoc_ne _ _ _ _ (by omega)]
      exact h j hj

def RC (n : ℕ) (gs : List Gate) (i : Fin (n + 1)) (b : Bool) (p : ℕ) : Prop :=
  ∃ g, gs[p]? = some g ∧ ∃ a ∈ g.inputs, ∃ c, stF n gs i b a = Stat.const c

theorem three_count (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1))
    (b : Bool) (p1 p2 p3 : ℕ) (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3)
    (h1 : RC n gs i b p1) (h2 : RC n gs i b p2) (h3 : RC n gs i b p3) :
    (elim n gs (statAt n i b, [])).2.length + 3 ≤ gs.length := by
  have hL : (statAt n i b, ([] : List Gate)).1.length = n + 1 := statAt_length n i b
  have hcount := elim_count n (statAt n i b, []) gs (clean_nok _ gs hcl) {p1, p2, p3} (by
    intro p hp
    have hR : RC n gs i b p := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> assumption
    obtain ⟨g, hg, a, ha, c, hc⟩ := hR
    refine ⟨g, hg, a, ha, ?_, c, hc⟩
    rw [hL]
    exact (hcl p g hg).lt a ha)
  have hcard : ({p1, p2, p3} : Finset ℕ).card = 3 :=
    Finset.card_eq_three.2 ⟨p1, p2, p3, h12, h13, h23, rfl⟩
  rw [hcard] at hcount
  simpa using hcount

theorem three_core (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (o : ℕ)
    (hsupp : ∀ i : Fin (n + 1), i ∈ (suppsFrom gs (inputSupps (n + 1))).getD o ∅)
    (hout : ∀ (i : Fin (n + 1)) (b c : Bool), stF n gs i b o ≠ Stat.const c)
    (g0 : Gate) (h0 : gs[0]? = some g0) (i : Fin (n + 1)) (hi0 : (i : ℕ) ∈ g0.inputs)
    (halt : (∀ c, ∃ b, stF n gs i b (n + 1) = Stat.const c) ∨
      ∃ p' g', p' ≠ 0 ∧ gs[p']? = some g' ∧ (i : ℕ) ∈ g'.inputs) :
    ∃ b, (elim n gs (statAt n i b, [])).2.length + 3 ≤ gs.length := by
  have hnok := clean_nok _ gs hcl
  have hxi : ∀ b, stF n gs i b i = Stat.const b := stF_self n gs i
  have hrd : ∀ (b : Bool) (p : ℕ) (g : Gate) (a : ℕ), gs[p]? = some g → a ∈ g.inputs →
      stF n gs i b a = Stat.const (fixBit g) → ∃ c, stF n gs i b (n + 1 + p) = Stat.const c := by
    intro b p g a hp ha hc
    have hL : (statAt n i b, ([] : List Gate)).1.length = n + 1 := statAt_length n i b
    have := const_of_read n gs (statAt n i b, []) p g hp (hnok g (List.mem_of_getElem? hp)) a ha
      (by rw [hL]; exact (hcl p g hp).lt a ha) hc
    rw [hL] at this
    exact this
  have hg0c : ∃ c0, stF n gs i (fixBit g0) (n + 1) = Stat.const c0 :=
    hrd (fixBit g0) 0 g0 i h0 hi0 (hxi _)
  have hox : o ≠ i := fun e => hout i false false (by rw [e]; exact hxi false)
  have ho0 : o ≠ n + 1 := by
    intro e
    obtain ⟨c0, h⟩ := hg0c
    exact hout i (fixBit g0) c0 (by rw [e]; exact h)
  have R0 : ∀ b, RC n gs i b 0 := fun b => ⟨g0, h0, i, hi0, b, hxi b⟩
  obtain ⟨p, g2, hp, hBp, a, ha, hBa⟩ := exists_reader (n + 1) i
    (fun a => a = i ∨ a = n + 1) (Or.inl rfl) gs o
    (fun h => h.elim hox ho0) (hsupp i)
  have hp0 : p ≠ 0 := fun e => hBp (Or.inr (by omega))
  have ha2 : ∃ c, stF n gs i (fixBit g0) a = Stat.const c := by
    rcases hBa with h | h
    · exact ⟨fixBit g0, by rw [h]; exact hxi _⟩
    · rw [h]; exact hg0c

  have third : ∀ (b c2 : Bool), stF n gs i b (n + 1 + p) = Stat.const c2 →
      ∃ p3 g3, gs[p3]? = some g3 ∧ p3 ≠ 0 ∧ p3 ≠ p ∧
        ∃ a3 ∈ g3.inputs, a3 = (i : ℕ) ∨ a3 = n + 1 ∨ a3 = n + 1 + p := by
    intro b c2 hc2
    obtain ⟨p3, g3, hp3, hB3, a3, ha3, hBa3⟩ := exists_reader (n + 1) i
      (fun a => a = i ∨ a = n + 1 ∨ a = n + 1 + p) (Or.inl rfl) gs o
      (fun h => by
        rcases h with h | h | h
        · exact hox h
        · exact ho0 h
        · exact hout i b c2 (by rw [h]; exact hc2)) (hsupp i)
    exact ⟨p3, g3, hp3, fun e => hB3 (Or.inr (Or.inl (by omega))),
      fun e => hB3 (Or.inr (Or.inr (by omega))), a3, ha3, hBa3⟩
  by_cases hc2 : ∃ c, stF n gs i (fixBit g0) (n + 1 + p) = Stat.const c
  · obtain ⟨c2, hc2⟩ := hc2
    obtain ⟨p3, g3, hp3, h30, h3p, a3, ha3, hBa3⟩ := third (fixBit g0) c2 hc2
    refine ⟨fixBit g0, three_count n gs hcl i (fixBit g0) 0 p p3 (Ne.symm hp0) (Ne.symm h30)
      (Ne.symm h3p) (R0 _) ⟨g2, hp, a, ha, ha2⟩ ⟨g3, hp3, a3, ha3, ?_⟩⟩
    rcases hBa3 with h | h | h
    · exact ⟨fixBit g0, by rw [h]; exact hxi _⟩
    · rw [h]; exact hg0c
    · exact ⟨c2, by rw [h]; exact hc2⟩
  · by_cases hx : (i : ℕ) ∈ g2.inputs
    · obtain ⟨c2, hc2'⟩ := hrd (fixBit g2) p g2 i hp hx (hxi _)
      obtain ⟨p3, g3, hp3, h30, h3p, a3, ha3, hBa3⟩ := third (fixBit g2) c2 hc2'
      rcases hBa3 with h | h | h
      · exact ⟨fixBit g2, three_count n gs hcl i (fixBit g2) 0 p p3 (Ne.symm hp0) (Ne.symm h30)
          (Ne.symm h3p) (R0 _) ⟨g2, hp, i, hx, _, hxi _⟩
          ⟨g3, hp3, a3, ha3, fixBit g2, by rw [h]; exact hxi _⟩⟩
      · exact ⟨fixBit g0, three_count n gs hcl i (fixBit g0) 0 p p3 (Ne.symm hp0) (Ne.symm h30)
          (Ne.symm h3p) (R0 _) ⟨g2, hp, a, ha, ha2⟩
          ⟨g3, hp3, a3, ha3, by rw [h]; exact hg0c⟩⟩
      · exact ⟨fixBit g2, three_count n gs hcl i (fixBit g2) 0 p p3 (Ne.symm hp0) (Ne.symm h30)
          (Ne.symm h3p) (R0 _) ⟨g2, hp, i, hx, _, hxi _⟩
          ⟨g3, hp3, a3, ha3, c2, by rw [h]; exact hc2'⟩⟩
    · have ha' : a = n + 1 := by
        rcases hBa with h | h
        · exact absurd (h ▸ ha) hx
        · exact h
      rw [ha'] at ha
      rcases halt with hG | ⟨p', g', hp'0, hp', hx'⟩
      · obtain ⟨b, hb⟩ := hG (fixBit g2)
        obtain ⟨c2, hc2'⟩ := hrd b p g2 (n + 1) hp ha hb
        obtain ⟨p3, g3, hp3, h30, h3p, a3, ha3, hBa3⟩ := third b c2 hc2'
        refine ⟨b, three_count n gs hcl i b 0 p p3 (Ne.symm hp0) (Ne.symm h30)
          (Ne.symm h3p) (R0 _) ⟨g2, hp, n + 1, ha, _, hb⟩ ⟨g3, hp3, a3, ha3, ?_⟩⟩
        rcases hBa3 with h | h | h
        · exact ⟨b, by rw [h]; exact hxi _⟩
        · exact ⟨fixBit g2, by rw [h]; exact hb⟩
        · exact ⟨c2, by rw [h]; exact hc2'⟩
      · have hpp : p ≠ p' := by
          intro e
          rw [← e, hp] at hp'
          exact hx (Option.some.inj hp' ▸ hx')
        exact ⟨fixBit g0, three_count n gs hcl i (fixBit g0) 0 p p' (Ne.symm hp0)
          (Ne.symm hp'0) hpp (R0 _) ⟨g2, hp, n + 1, ha, hg0c⟩
          ⟨g', hp', i, hx', _, hxi _⟩⟩

theorem stat_first (n : ℕ) (gs : List Gate) (g0 : Gate) (h0 : gs[0]? = some g0)
    (i : Fin (n + 1)) (b : Bool) :
    stF n gs i b (n + 1) = (simplify g0.op n
      (g0.inputs.map fun a => (statAt n i b).getD a (Stat.const false))).2 := by
  obtain ⟨pre, post, rfl, hpre⟩ := split_at gs 0 g0 h0
  have hnil : pre = [] := List.eq_nil_of_length_eq_zero hpre
  subst hnil
  show (elim n ([] ++ g0 :: post) (statAt n i b, [])).1.getD (n + 1) (Stat.const false) = _
  rw [elim_split_getD n [] g0 post _ (n + 1) _ (by
    show n + 1 ≤ (statAt n i b).length + 0
    rw [statAt_length])]
  exact getD_snoc_len (statAt n i b) _ _ _ (statAt_length n i b)

theorem first_any (n : ℕ) (gs : List Gate) (g0 : Gate) (h0 : gs[0]? = some g0)
    (i : Fin (n + 1))
    (hshape : (g0.op = GateOp.not ∧ g0.inputs = [(i : ℕ)]) ∨
      ((g0.op = GateOp.and ∨ g0.op = GateOp.or) ∧ g0.inputs = [(i : ℕ), (i : ℕ)])) :
    ∀ c, ∃ b, stF n gs i b (n + 1) = Stat.const c := by
  intro c
  rcases hshape with ⟨hop, hin⟩ | ⟨hop | hop, hin⟩
  · refine ⟨!c, ?_⟩
    rw [stat_first n gs g0 h0, hop, hin]
    simp only [List.map_cons, List.map_nil, statAt_at]
    simp [simplify, simpNot]
  · refine ⟨c, ?_⟩
    rw [stat_first n gs g0 h0, hop, hin]
    simp only [List.map_cons, List.map_nil, statAt_at]
    simp [simplify, simpAnd]
  · refine ⟨c, ?_⟩
    rw [stat_first n gs g0 h0, hop, hin]
    simp only [List.map_cons, List.map_nil, statAt_at]
    simp [simplify, simpOr]

theorem single_reader (n : ℕ) (gs : List Gate) (o : ℕ) (g0 : Gate) (h0 : gs[0]? = some g0)
    (i k : Fin (n + 1)) (hik : k ≠ i) (hop : g0.op = GateOp.and ∨ g0.op = GateOp.or)
    (hin : g0.inputs = [(i : ℕ), (k : ℕ)]) (hoi : o ≠ i)
    (hno : ∀ p' g', gs[p']? = some g' → p' ≠ 0 → (i : ℕ) ∉ g'.inputs)
    (hdep : ∀ u : Fin (n + 1) → Bool,
      (wiresFrom gs (List.ofFn (Function.update u i (!u i)))).getD o false
        ≠ (wiresFrom gs (List.ofFn u)).getD o false) : False := by
  obtain ⟨pre, post, rfl, hpre⟩ := split_at gs 0 g0 h0
  have hnil : pre = [] := List.eq_nil_of_length_eq_zero hpre
  subst hnil
  have hno' : ∀ g ∈ post, (i : ℕ) ∉ g.inputs := by
    intro g hg
    obtain ⟨q, hq⟩ := List.mem_iff_getElem?.1 hg
    exact hno (q + 1) g (by simpa using hq) (by omega)
  let u : Fin (n + 1) → Bool := fun j => if j = k then fixBit g0 else false
  have huk : u k = fixBit g0 := by simp [u]
  have hu'k : Function.update u i (!u i) k = fixBit g0 := by
    rw [Function.update_of_ne hik]; exact huk
  apply hdep u
  show (wiresFrom post (List.ofFn (Function.update u i (!u i)) ++
      [g0.op.eval (g0.inputs.map fun a => (List.ofFn (Function.update u i (!u i))).getD a false)])).getD
        o false
    = (wiresFrom post (List.ofFn u ++
      [g0.op.eval (g0.inputs.map fun a => (List.ofFn u).getD a false)])).getD o false
  apply agree_except i post _ _ hno' (by simp) ?_ o hoi
  intro j hj
  by_cases hjl : j = n + 1
  · rw [hjl, getD_snoc_len _ _ _ _ (by simp), getD_snoc_len _ _ _ _ (by simp), hin]
    simp only [List.map_cons, List.map_nil, getD_ofFn, huk, hu'k]
    rcases hop with hop | hop
    · have hf : fixBit g0 = false := by simp [fixBit, hop]
      rw [hop, hf]; simp [GateOp.eval]
    · have hf : fixBit g0 = true := by simp [fixBit, hop]
      rw [hop, hf]; simp [GateOp.eval]
  · rw [getD_snoc_ne _ _ _ _ (by simpa using hjl), getD_snoc_ne _ _ _ _ (by simpa using hjl)]
    by_cases hlt : j < n + 1
    · have e1 : (List.ofFn (Function.update u i (!u i))).getD j false
          = Function.update u i (!u i) ⟨j, hlt⟩ := getD_ofFn (n + 1) _ false ⟨j, hlt⟩
      have e2 : (List.ofFn u).getD j false = u ⟨j, hlt⟩ := getD_ofFn (n + 1) _ false ⟨j, hlt⟩
      rw [e1, e2]
      exact Function.update_of_ne (fun e => hj (congrArg Fin.val e)) _ _
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

theorem three_saved (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (o : ℕ)
    (hdep : ∀ (i : Fin (n + 1)) (u : Fin (n + 1) → Bool),
      (wiresFrom gs (List.ofFn (Function.update u i (!u i)))).getD o false
        ≠ (wiresFrom gs (List.ofFn u)).getD o false)
    (hout : ∀ (i : Fin (n + 1)) (b c : Bool), stF n gs i b o ≠ Stat.const c) :
    ∃ (i : Fin (n + 1)) (b : Bool),
      (elim n gs (statAt n i b, [])).2.length + 3 ≤ gs.length := by
  have hsupp : ∀ i : Fin (n + 1), i ∈ (suppsFrom gs (inputSupps (n + 1))).getD o ∅ := by
    intro i
    by_contra hns
    refine hdep i (fun _ => false) ?_
    exact (agree_wiresFrom (Function.update (fun _ => false) i (!false)) (fun _ => false) gs _ _ _
      (agree_inputs _ _)).2.2 o (by
        intro k hk
        have : k ≠ i := fun e => hns (e ▸ hk)
        simp [Function.update_of_ne this])
  have hoi : ∀ i : Fin (n + 1), o ≠ i :=
    fun i e => hout i false false (by rw [e]; exact stF_self n gs i false)
  have hg0 : ∃ g0, gs[0]? = some g0 := by
    cases gs with
    | nil =>
      exfalso
      obtain ⟨p, g, hp, _⟩ := exists_reader (n + 1) 0 (fun a => a = ((0 : Fin (n + 1)) : ℕ)) rfl
        [] o (hoi 0) (hsupp 0)
      simp at hp
    | cons g _ => exact ⟨g, rfl⟩
  obtain ⟨g0, h0⟩ := hg0
  rcases hcl 0 g0 h0 with ⟨hop, j, hj, hin⟩ | ⟨hop, j, k, hj, hk, hin⟩
  · obtain ⟨b, hb⟩ := three_core n gs hcl o hsupp hout g0 h0 ⟨j, hj⟩
      (by rw [hin]; exact List.mem_cons_self)
      (Or.inl (first_any n gs g0 h0 ⟨j, hj⟩ (Or.inl ⟨hop, hin⟩)))
    exact ⟨⟨j, hj⟩, b, hb⟩
  · by_cases hjk : j = k
    · subst hjk
      obtain ⟨b, hb⟩ := three_core n gs hcl o hsupp hout g0 h0 ⟨j, hj⟩
        (by rw [hin]; exact List.mem_cons_self)
        (Or.inl (first_any n gs g0 h0 ⟨j, hj⟩ (Or.inr ⟨hop, hin⟩)))
      exact ⟨⟨j, hj⟩, b, hb⟩
    · by_cases hr : ∃ p' g', p' ≠ 0 ∧ gs[p']? = some g' ∧ j ∈ g'.inputs
      · obtain ⟨b, hb⟩ := three_core n gs hcl o hsupp hout g0 h0 ⟨j, hj⟩
          (by rw [hin]; exact List.mem_cons_self) (Or.inr hr)
        exact ⟨⟨j, hj⟩, b, hb⟩
      · exfalso
        exact single_reader n gs o g0 h0 ⟨j, hj⟩ ⟨k, hk⟩
          (fun e => hjk (congrArg Fin.val e).symm) hop hin (hoi ⟨j, hj⟩)
          (fun p' g' hp' hp0 hx => hr ⟨p', g', hp0, hp', hx⟩) (hdep ⟨j, hj⟩)

theorem par_insertNth (n : ℕ) (i : Fin (n + 1)) (y : Fin n → Bool) (b : Bool) :
    par (n + 1) (Fin.insertNth i b y : Fin (n + 1) → Bool) = xor (par n y) b := by
  unfold par
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  generalize (∑ k : Fin n, if y k = true then 1 else 0) = S
  have h := Nat.mod_two_eq_zero_or_one S
  cases b <;> rcases h with h | h <;> simp [Nat.add_mod, h]

theorem par_flip (n : ℕ) (i : Fin (n + 1)) (u : Fin (n + 1) → Bool) :
    par (n + 1) (Function.update u i (!u i)) = !par (n + 1) u := by
  have key : ∀ (x : Bool) (p : Fin n → Bool),
      par (n + 1) (Function.update (Fin.insertNth i x p : Fin (n + 1) → Bool) i (!x))
        = !par (n + 1) (Fin.insertNth i x p : Fin (n + 1) → Bool) := by
    intro x p
    rw [Fin.update_insertNth, par_insertNth, par_insertNth]
    cases par n p <;> cases x <;> rfl
  have := key (u i) (Fin.removeNth i u)
  rw [Fin.insertNth_self_removeNth] at this
  exact this

theorem clean_step (n : ℕ) (c : Bool) (s : ℕ)
    (h : HasClean (n + 1 + 1) (fun x : Fin (n + 1 + 1) → Bool => xor (par (n + 1 + 1) x) c) s) :
    ∃ (c' : Bool) (s' : ℕ), s' + 3 ≤ s ∧
      HasClean (n + 1) (fun y : Fin (n + 1) → Bool => xor (par (n + 1) y) c') s' := by
  obtain ⟨gs, o, hcl, hsz, hev⟩ := h
  have hev' : ∀ x : Fin (n + 1 + 1) → Bool,
      (wiresFrom gs (List.ofFn x)).getD o false = xor (par (n + 1 + 1) x) c := hev
  have hok : ∀ g ∈ gs, Ok g := fun g hg => (clean_nok _ gs hcl g hg).1
  have hinv : ∀ (i : Fin (n + 1 + 1)) (b : Bool) (y : Fin (n + 1) → Bool),
      Inv (n + 1) (List.ofFn y)
        (wiresFrom gs (List.ofFn (Fin.insertNth i b y : Fin (n + 1 + 1) → Bool)))
        (elim (n + 1) gs (statAt (n + 1) i b, [])) :=
    fun i b y => inv_elim (n + 1) _ (by simp) gs _ _ hok (inv_at (n + 1) i b y)
  have hval : ∀ (i : Fin (n + 1 + 1)) (b : Bool) (y : Fin (n + 1) → Bool),
      (stF (n + 1) gs i b o).val (wiresFrom (elim (n + 1) gs (statAt (n + 1) i b, [])).2
        (List.ofFn y)) = xor (par (n + 1) y) (xor b c) := by
    intro i b y
    have := ((hinv i b y).2 o).2
    rw [hev', par_insertNth, Bool.xor_assoc] at this
    exact this
  have hout : ∀ (i : Fin (n + 1 + 1)) (b c' : Bool), stF (n + 1) gs i b o ≠ Stat.const c' := by
    intro i b c' hst
    have h1 := hval i b (Fin.snoc (fun _ => false) false)
    have h2 := hval i b (Fin.snoc (fun _ => false) true)
    rw [hst] at h1 h2
    have e := h1.symm.trans h2
    rw [par_snoc, par_snoc] at e
    revert e
    cases par n (fun _ => false) <;> cases b <;> cases c <;> simp
  have hdep : ∀ (i : Fin (n + 1 + 1)) (u : Fin (n + 1 + 1) → Bool),
      (wiresFrom gs (List.ofFn (Function.update u i (!u i)))).getD o false
        ≠ (wiresFrom gs (List.ofFn u)).getD o false := by
    intro i u
    rw [hev', hev', par_flip]
    cases par (n + 1 + 1) u <;> cases c <;> simp
  obtain ⟨i, b, hb⟩ := three_saved (n + 1) gs hcl o hdep hout
  cases hst : stF (n + 1) gs i b o with
  | const c' => exact absurd hst (hout i b c')
  | wire j =>
    refine ⟨xor b c, (elim (n + 1) gs (statAt (n + 1) i b, [])).2.length, by omega,
      (elim (n + 1) gs (statAt (n + 1) i b, [])).2, j, ?_, le_refl _, ?_⟩
    · exact clean_elim (n + 1) (List.ofFn fun _ : Fin (n + 1) => false) (by simp) gs _ _ hok
        (inv_at (n + 1) i b _) (by intro p g hp; simp at hp)
    · intro y
      have := hval i b y
      rw [hst] at this
      exact this

theorem par_lower3 : ∀ (n : ℕ) (c : Bool) (s : ℕ),
    HasClean (n + 1) (fun x : Fin (n + 1) → Bool => xor (par (n + 1) x) c) s → 3 * n ≤ s := by
  intro n
  induction n with
  | zero => intro c s _; omega
  | succ n ih =>
    intro c s h
    obtain ⟨c', s', hs, h'⟩ := clean_step n c s h
    have := ih c' s' h'
    omega

theorem parity_lower3 : ∀ (n s : ℕ),
    HasCircuitSize n (fun x : Fin n → Bool =>
      decide ((Finset.univ.filter fun i : Fin n => x i = true).card % 2 = 1)) s →
    3 * (n - 1) ≤ s := by
  intro n s h
  cases n with
  | zero => omega
  | succ n =>
    have e : (fun x : Fin (n + 1) → Bool => xor (par (n + 1) x) false)
        = fun x : Fin (n + 1) → Bool =>
          decide ((Finset.univ.filter fun i : Fin (n + 1) => x i = true).card % 2 = 1) := by
      funext x
      simp [par]
    have h' : HasCircuitSize (n + 1)
        (fun x : Fin (n + 1) → Bool => xor (par (n + 1) x) false) s := by
      rw [e]; exact h
    have hnc : ∃ y y' : Fin (n + 1) → Bool,
        (fun x : Fin (n + 1) → Bool => xor (par (n + 1) x) false) y
          ≠ (fun x : Fin (n + 1) → Bool => xor (par (n + 1) x) false) y' := by
      refine ⟨Fin.snoc (fun _ => false) false, Fin.snoc (fun _ => false) true, ?_⟩
      simp only [par_snoc]
      simp
    have := par_lower3 n false s (clean_of (n + 1) _ s hnc h')
    omega

open PEqualNP.CircuitLowerBounds

def vl {k : ℕ} (gs : List Gate) (u : Fin k → Bool) (j : ℕ) : Bool :=
  (wiresFrom gs (List.ofFn u)).getD j false

theorem vl_input {k : ℕ} (gs : List Gate) (u : Fin k → Bool) (j : ℕ) (h : j < k) :
    vl gs u j = u ⟨j, h⟩ := by
  unfold vl
  rw [getD_wiresFrom gs _ j (by simpa using h)]
  exact getD_ofFn k u false ⟨j, h⟩

theorem vl_gate {k : ℕ} (gs : List Gate) (hcl : CleanL k gs) (u : Fin k → Bool) (p : ℕ)
    (g : Gate) (hp : gs[p]? = some g) :
    vl gs u (k + p) = g.op.eval (g.inputs.map (vl gs u)) := by
  have hlt := (hcl p g hp).lt
  obtain ⟨pre, post, rfl, rfl⟩ := split_at gs p g hp
  have hwl : (wiresFrom pre (List.ofFn u)).length = k + pre.length := by
    rw [length_wiresFrom]; simp
  have e : wiresFrom (pre ++ g :: post) (List.ofFn u)
      = wiresFrom post (wiresFrom pre (List.ofFn u) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn u)).getD i false)]) := by
    rw [wiresFrom_append]; rfl
  have full : ∀ j, j < k + pre.length →
      (wiresFrom (pre ++ g :: post) (List.ofFn u)).getD j false
        = (wiresFrom pre (List.ofFn u)).getD j false := by
    intro j hj
    rw [e, getD_wiresFrom _ _ j (by simp [hwl]; omega), getD_snoc_ne _ _ _ _ (by omega)]
  have top : (wiresFrom (pre ++ g :: post) (List.ofFn u)).getD (k + pre.length) false
      = g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn u)).getD i false) := by
    rw [e, getD_wiresFrom _ _ _ (by simp [hwl]), getD_snoc_len _ _ _ _ hwl]
  show (wiresFrom (pre ++ g :: post) (List.ofFn u)).getD (k + pre.length) false
    = g.op.eval (g.inputs.map fun j => (wiresFrom (pre ++ g :: post) (List.ofFn u)).getD j false)
  rw [top]
  congr 1
  apply List.map_congr_left
  intro a ha
  exact (full a (hlt a ha)).symm

theorem vl_congr {k : ℕ} (gs : List Gate) (hcl : CleanL k gs) (u u' : Fin k → Bool) (p : ℕ)
    (g : Gate) (hp : gs[p]? = some g) (h : ∀ a ∈ g.inputs, vl gs u a = vl gs u' a) :
    vl gs u (k + p) = vl gs u' (k + p) := by
  rw [vl_gate gs hcl u p g hp, vl_gate gs hcl u' p g hp]
  congr 1
  exact List.map_congr_left h

theorem vl_abs {k : ℕ} (gs : List Gate) (hcl : CleanL k gs) (u : Fin k → Bool) (p : ℕ) (g : Gate)
    (hp : gs[p]? = some g) (hop : g.op = GateOp.and ∨ g.op = GateOp.or) (w : ℕ)
    (hw : w ∈ g.inputs) (hv : vl gs u w = fixBit g) : vl gs u (k + p) = fixBit g := by
  rw [vl_gate gs hcl u p g hp]
  rcases hop with h | h
  · have hf : fixBit g = false := by simp [fixBit, h]
    rw [hf] at hv ⊢
    rw [h]
    show (g.inputs.map (vl gs u)).all id = false
    rw [List.all_eq_false]
    exact ⟨vl gs u w, List.mem_map.2 ⟨w, hw, rfl⟩, by simp [hv]⟩
  · have hf : fixBit g = true := by simp [fixBit, h]
    rw [hf] at hv ⊢
    rw [h]
    show (g.inputs.map (vl gs u)).any id = true
    rw [List.any_eq_true]
    exact ⟨vl gs u w, List.mem_map.2 ⟨w, hw, rfl⟩, by simp [hv]⟩

theorem agree_B {k : ℕ} (gs : List Gate) (hcl : CleanL k gs) (u u' : Fin k → Bool)
    (B : ℕ → Prop) (L : ℕ) (hin : ∀ j, j < k → ¬ B j → vl gs u j = vl gs u' j)
    (hstep : ∀ p g, gs[p]? = some g → k + p < L → ¬ B (k + p) → (∃ a ∈ g.inputs, B a) →
      (∀ j, j < k + p → ¬ B j → vl gs u j = vl gs u' j) → vl gs u (k + p) = vl gs u' (k + p)) :
    ∀ j, j < L → ¬ B j → vl gs u j = vl gs u' j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hjL hB
    by_cases hjk : j < k
    · exact hin j hjk hB
    · obtain ⟨p, rfl⟩ : ∃ p, j = k + p := ⟨j - k, by omega⟩
      cases hp : gs[p]? with
      | none =>
        have hlen : gs.length ≤ p := List.getElem?_eq_none_iff.1 hp
        have h1 : ∀ v : Fin k → Bool, vl gs v (k + p) = false := by
          intro v
          unfold vl
          exact List.getD_eq_default _ _ (by rw [length_wiresFrom]; simp; omega)
        rw [h1, h1]
      | some g =>
        by_cases hr : ∃ a ∈ g.inputs, B a
        · exact hstep p g hp hjL hB hr (fun j' hj' hB' => ih j' hj' (by omega) hB')
        · exact vl_congr gs hcl u u' p g hp (fun a ha =>
            ih a ((hcl p g hp).lt a ha) (by have := (hcl p g hp).lt a ha; omega)
              (fun hBa => hr ⟨a, ha, hBa⟩))

theorem takes {k : ℕ} (gs : List Gate)
    (hM1 : ∀ p g, gs[p]? = some g → ∀ c, ¬ ∀ u : Fin k → Bool, vl gs u (k + p) = c)
    (w : ℕ) (hw : w < k + gs.length) (c : Bool) : ∃ u : Fin k → Bool, vl gs u w = c := by
  by_cases hwk : w < k
  · exact ⟨fun _ => c, by rw [vl_input gs _ w hwk]⟩
  · obtain ⟨p, rfl⟩ : ∃ p, w = k + p := ⟨w - k, by omega⟩
    have hpl : p < gs.length := by omega
    by_contra hno
    apply hM1 p gs[p] (List.getElem?_eq_getElem hpl) (!c)
    intro u
    have h := fun h => hno ⟨u, h⟩
    revert h
    cases vl gs u (k + p) <;> cases c <;> simp

theorem gate_eq {gs : List Gate} {p q : ℕ} {g g' : Gate} (h : gs[p]? = some g)
    (h' : gs[q]? = some g') (e : p = q) : g = g' := by
  subst e
  rw [h] at h'
  exact Option.some.inj h'

theorem two_inputs {m : ℕ} {g : Gate} (hg : CleanGate m g) (a b w : ℕ) (ha : a ∈ g.inputs)
    (hb : b ∈ g.inputs) (hab : a ≠ b) (hw : w ∈ g.inputs) : w = a ∨ w = b := by
  rcases hg with ⟨_, j, _, hin⟩ | ⟨_, j, k, _, _, hin⟩ <;> rw [hin] at ha hb hw <;>
    simp at ha hb hw <;> omega

theorem drop_core (k : ℕ) (pre : List Gate) (g : Gate) (post : List Gate)
    (hcl : CleanL k (pre ++ g :: post)) (o : ℕ) (S : Stat)
    (hS : ∀ y : Fin k → Bool, S.Valid (k + (elim k pre (idStats k, [])).2.length) ∧
      S.val (wiresFrom (elim k pre (idStats k, [])).2 (List.ofFn y))
        = vl (pre ++ g :: post) y (k + pre.length))
    (hnc : ∃ y y' : Fin k → Bool, vl (pre ++ g :: post) y o ≠ vl (pre ++ g :: post) y' o) :
    ∃ gs' o', CleanL k gs' ∧ gs'.length + 1 ≤ (pre ++ g :: post).length ∧
      ∀ y : Fin k → Bool, vl gs' y o' = vl (pre ++ g :: post) y o := by
  have hok : ∀ g' ∈ pre ++ g :: post, Ok g' := fun g' hg' => (clean_nok _ _ hcl g' hg').1
  have hokpre : ∀ g' ∈ pre, Ok g' := fun g' h => hok g' (List.mem_append_left _ h)
  have hokpost : ∀ g' ∈ post, Ok g' :=
    fun g' h => hok g' (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  have inv1 : ∀ y : Fin k → Bool, Inv k (List.ofFn y) (wiresFrom pre (List.ofFn y))
      (elim k pre (idStats k, [])) :=
    fun y => inv_elim k _ (by simp) pre _ _ hokpre (inv_id k y)
  have hwl : ∀ y : Fin k → Bool, (wiresFrom pre (List.ofFn y)).length = k + pre.length := by
    intro y; rw [length_wiresFrom]; simp
  have hfull : ∀ y : Fin k → Bool, wiresFrom (pre ++ g :: post) (List.ofFn y)
      = wiresFrom post (wiresFrom pre (List.ofFn y) ++
        [g.op.eval (g.inputs.map fun a => (wiresFrom pre (List.ofFn y)).getD a false)]) := by
    intro y; rw [wiresFrom_append]; rfl
  have hgv : ∀ y : Fin k → Bool, vl (pre ++ g :: post) y (k + pre.length)
      = g.op.eval (g.inputs.map fun a => (wiresFrom pre (List.ofFn y)).getD a false) := by
    intro y
    show (wiresFrom (pre ++ g :: post) (List.ofFn y)).getD (k + pre.length) false = _
    rw [hfull, getD_wiresFrom _ _ _ (by simp [hwl y]), getD_snoc_len _ _ _ _ (hwl y)]
  have inv2 : ∀ y : Fin k → Bool, Inv k (List.ofFn y)
      (wiresFrom pre (List.ofFn y) ++
        [g.op.eval (g.inputs.map fun a => (wiresFrom pre (List.ofFn y)).getD a false)])
      ((elim k pre (idStats k, [])).1 ++ [S], (elim k pre (idStats k, [])).2) := by
    intro y
    obtain ⟨hl, hi⟩ := inv1 y
    refine ⟨by simp [hl], ?_⟩
    intro a
    show (((elim k pre (idStats k, [])).1 ++ [S]).getD a (Stat.const false)).Valid
        (k + (elim k pre (idStats k, [])).2.length) ∧
      (((elim k pre (idStats k, [])).1 ++ [S]).getD a (Stat.const false)).val
        (wiresFrom (elim k pre (idStats k, [])).2 (List.ofFn y)) = _
    by_cases hal : a = (elim k pre (idStats k, [])).1.length
    · rw [hal, getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨(hS y).1, by rw [(hS y).2, hgv]⟩
    · rw [getD_snoc_ne _ _ _ _ hal, getD_snoc_ne _ _ _ _ (by omega)]
      exact hi a
  have inv3 : ∀ y : Fin k → Bool, Inv k (List.ofFn y)
      (wiresFrom (pre ++ g :: post) (List.ofFn y))
      (elim k post ((elim k pre (idStats k, [])).1 ++ [S], (elim k pre (idStats k, [])).2)) := by
    intro y
    rw [hfull]
    exact inv_elim k _ (by simp) post _ _ hokpost (inv2 y)
  have hc1 : CleanL k (elim k pre (idStats k, [])).2 :=
    clean_elim k (List.ofFn fun _ : Fin k => false) (by simp) pre _ _ hokpre (inv_id k _)
      (by intro p g' hp; simp at hp)
  have hc3 : CleanL k
      (elim k post ((elim k pre (idStats k, [])).1 ++ [S], (elim k pre (idStats k, [])).2)).2 :=
    clean_elim k (List.ofFn fun _ : Fin k => false) (by simp) post _ _ hokpost (inv2 _) hc1
  have hlen : (elim k post ((elim k pre (idStats k, [])).1 ++ [S],
      (elim k pre (idStats k, [])).2)).2.length + 1 ≤ (pre ++ g :: post).length := by
    have h1 : (elim k post ((elim k pre (idStats k, [])).1 ++ [S],
        (elim k pre (idStats k, [])).2)).2.length
        ≤ (elim k pre (idStats k, [])).2.length + post.length := elim_len k post _
    have h2 : (elim k pre (idStats k, [])).2.length ≤ 0 + pre.length :=
      elim_len k pre (idStats k, [])
    simp only [List.length_append, List.length_cons]
    omega
  have hval : ∀ y : Fin k → Bool,
      ((elim k post ((elim k pre (idStats k, [])).1 ++ [S],
        (elim k pre (idStats k, [])).2)).1.getD o (Stat.const false)).val
        (wiresFrom (elim k post ((elim k pre (idStats k, [])).1 ++ [S],
          (elim k pre (idStats k, [])).2)).2 (List.ofFn y))
      = vl (pre ++ g :: post) y o := fun y => ((inv3 y).2 o).2
  cases hst : (elim k post ((elim k pre (idStats k, [])).1 ++ [S],
      (elim k pre (idStats k, [])).2)).1.getD o (Stat.const false) with
  | const c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]
    rfl
  | wire j =>
    refine ⟨_, j, hc3, hlen, ?_⟩
    intro y
    have h := hval y
    rw [hst] at h
    exact h

theorem drop_alias (k : ℕ) (gs : List Gate) (hcl : CleanL k gs) (o p j : ℕ) (hp : p < gs.length)
    (hj : j < k + p) (heq : ∀ y : Fin k → Bool, vl gs y (k + p) = vl gs y j)
    (hnc : ∃ y y' : Fin k → Bool, vl gs y o ≠ vl gs y' o) :
    ∃ gs' o', CleanL k gs' ∧ gs'.length + 1 ≤ gs.length ∧
      ∀ y : Fin k → Bool, vl gs' y o' = vl gs y o := by
  obtain ⟨g, hg⟩ : ∃ g, gs[p]? = some g := ⟨gs[p], List.getElem?_eq_getElem hp⟩
  obtain ⟨pre, post, rfl, rfl⟩ := split_at gs p g hg
  apply drop_core k pre g post hcl o ((elim k pre (idStats k, [])).1.getD j (Stat.const false))
    ?_ hnc
  intro y
  have hokpre : ∀ g' ∈ pre, Ok g' :=
    fun g' h => (clean_nok _ _ hcl g' (List.mem_append_left _ h)).1
  have inv1 := inv_elim k (List.ofFn y) (by simp) pre _ _ hokpre (inv_id k y)
  refine ⟨(inv1.2 j).1, ?_⟩
  rw [(inv1.2 j).2, heq y]
  show (wiresFrom pre (List.ofFn y)).getD j false
    = (wiresFrom (pre ++ g :: post) (List.ofFn y)).getD j false
  rw [wiresFrom_append, getD_wiresFrom (g :: post) (wiresFrom pre (List.ofFn y)) j
    (by rw [length_wiresFrom]; simp; omega)]

theorem drop_const (k : ℕ) (gs : List Gate) (hcl : CleanL k gs) (o p : ℕ) (c : Bool)
    (hp : p < gs.length) (heq : ∀ y : Fin k → Bool, vl gs y (k + p) = c)
    (hnc : ∃ y y' : Fin k → Bool, vl gs y o ≠ vl gs y' o) :
    ∃ gs' o', CleanL k gs' ∧ gs'.length + 1 ≤ gs.length ∧
      ∀ y : Fin k → Bool, vl gs' y o' = vl gs y o := by
  obtain ⟨g, hg⟩ : ∃ g, gs[p]? = some g := ⟨gs[p], List.getElem?_eq_getElem hp⟩
  obtain ⟨pre, post, rfl, rfl⟩ := split_at gs p g hg
  exact drop_core k pre g post hcl o (Stat.const c) (fun y => ⟨trivial, (heq y).symm⟩) hnc

abbrev ins {n : ℕ} (i : Fin (n + 1)) (b : Bool) (y : Fin n → Bool) : Fin (n + 1) → Bool :=
  Fin.insertNth i b y

def passG (n : ℕ) (gs : List Gate) (i : Fin (n + 1)) (b : Bool) : List Gate :=
  (elim n gs (statAt n i b, [])).2

def IsC (n : ℕ) (gs : List Gate) (i : Fin (n + 1)) (b : Bool) (a : ℕ) : Prop :=
  ∃ c, stF n gs i b a = Stat.const c

theorem inv_stF (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1)) (b : Bool)
    (y : Fin n → Bool) :
    Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (ins i b y))) (elim n gs (statAt n i b, [])) :=
  inv_elim n _ (by simp) gs _ _ (fun g hg => (clean_nok _ gs hcl g hg).1) (inv_at n i b y)

theorem st_val_const (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1))
    (b : Bool) (j : ℕ) (c : Bool) (h : stF n gs i b j = Stat.const c) (y : Fin n → Bool) :
    vl gs (ins i b y) j = c := by
  have h1 := ((inv_stF n gs hcl i b y).2 j).2
  rw [show (elim n gs (statAt n i b, [])).1.getD j (Stat.const false) = Stat.const c from h] at h1
  exact h1.symm

theorem st_val_wire (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1))
    (b : Bool) (j q : ℕ) (h : stF n gs i b j = Stat.wire q) (y : Fin n → Bool) :
    vl gs (ins i b y) j = vl (passG n gs i b) y q := by
  have h1 := ((inv_stF n gs hcl i b y).2 j).2
  rw [show (elim n gs (statAt n i b, [])).1.getD j (Stat.const false) = Stat.wire q from h] at h1
  exact h1.symm

theorem st_other (n : ℕ) (gs : List Gate) (i : Fin (n + 1)) (b : Bool) (X : Fin (n + 1))
    (h : X ≠ i) : ∃ k, k < n ∧ stF n gs i b X = Stat.wire k := by
  rcases Fin.eq_self_or_eq_succAbove i X with e | ⟨k, e⟩
  · exact absurd e h
  · refine ⟨k, k.isLt, ?_⟩
    rw [e]
    show (elim n gs (statAt n i b, [])).1.getD (i.succAbove k) (Stat.const false) = _
    rw [elim_getD n _ _ gs _ (by
      show ((i.succAbove k : Fin (n + 1)) : ℕ) < (statAt n i b).length
      rw [statAt_length]; exact (i.succAbove k).isLt)]
    exact statAt_above n i b k

theorem st_gate (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1)) (b : Bool)
    (p : ℕ) (g : Gate) (hp : gs[p]? = some g) :
    ∃ t, stF n gs i b (n + 1 + p)
      = (simplify g.op (n + t) (g.inputs.map (stF n gs i b))).2 := by
  have hlt := (hcl p g hp).lt
  obtain ⟨pre, post, rfl, rfl⟩ := split_at gs p g hp
  have hL : (statAt n i b, ([] : List Gate)).1.length = n + 1 := statAt_length n i b
  refine ⟨(elim n pre (statAt n i b, [])).2.length, ?_⟩
  have e1 : stF n (pre ++ g :: post) i b (n + 1 + pre.length)
      = (elimStep n (elim n pre (statAt n i b, [])) g).1.getD (n + 1 + pre.length)
        (Stat.const false) :=
    elim_split_getD n pre g post _ _ _ (by rw [hL])
  have e2 : (elimStep n (elim n pre (statAt n i b, [])) g).1.getD (n + 1 + pre.length)
        (Stat.const false)
      = (simplify g.op (n + (elim n pre (statAt n i b, [])).2.length)
          (g.inputs.map fun a => (elim n pre (statAt n i b, [])).1.getD a (Stat.const false))).2 :=
    getD_snoc_len _ _ _ _ (by rw [elim_fst_len, hL])
  have e3 : (g.inputs.map fun a => (elim n pre (statAt n i b, [])).1.getD a (Stat.const false))
      = g.inputs.map (stF n (pre ++ g :: post) i b) :=
    List.map_congr_left (fun a ha =>
      (elim_split_getD_lt n pre g post _ a _ (by rw [hL]; exact hlt a ha)).symm)
  rw [e1, e2, e3]

theorem simp_allconst (op : GateOp) (t : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (h : ∀ s ∈ ins, ∃ c, s = Stat.const c) : ∃ c, (simplify op t ins).2 = Stat.const c := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨d, _ | ⟨e, l⟩⟩⟩
    · exact ⟨_, rfl⟩
    · obtain ⟨c, rfl⟩ := h a (by simp)
      exact ⟨_, rfl⟩
    · obtain ⟨c, rfl⟩ := h a (by simp)
      obtain ⟨c', rfl⟩ := h d (by simp)
      exact ⟨_, rfl⟩
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨d, _ | ⟨e, l⟩⟩⟩
    · exact ⟨_, rfl⟩
    · obtain ⟨c, rfl⟩ := h a (by simp)
      exact ⟨_, rfl⟩
    · obtain ⟨c, rfl⟩ := h a (by simp)
      obtain ⟨c', rfl⟩ := h d (by simp)
      exact ⟨_, rfl⟩
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · exact ⟨_, rfl⟩
    · obtain ⟨c, rfl⟩ := h a (by simp)
      exact ⟨_, rfl⟩

theorem simp_fresh (g : Gate) (m : ℕ) (hg : CleanGate m g) (t : ℕ) (F : ℕ → Stat)
    (h : ∀ a ∈ g.inputs, ∀ c, F a ≠ Stat.const c) :
    (simplify g.op t (g.inputs.map F)).2 = Stat.wire t := by
  rcases hg with ⟨hop, j, _, hin⟩ | ⟨hop | hop, j, k, _, _, hin⟩
  · have h1 := h j (by rw [hin]; simp)
    rw [hop, hin]
    cases hF : F j with
    | const c => exact absurd hF (h1 c)
    | wire q => simp [simplify, simpNot, hF]
  · have h1 := h j (by rw [hin]; simp)
    have h2 := h k (by rw [hin]; simp)
    rw [hop, hin]
    cases hF : F j with
    | const c => exact absurd hF (h1 c)
    | wire q =>
      cases hF' : F k with
      | const c => exact absurd hF' (h2 c)
      | wire q' => simp [simplify, simpAnd, hF, hF']
  · have h1 := h j (by rw [hin]; simp)
    have h2 := h k (by rw [hin]; simp)
    rw [hop, hin]
    cases hF : F j with
    | const c => exact absurd hF (h1 c)
    | wire q =>
      cases hF' : F k with
      | const c => exact absurd hF' (h2 c)
      | wire q' => simp [simplify, simpOr, hF, hF']

theorem st_allconst (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1))
    (b : Bool) (p : ℕ) (g : Gate) (hp : gs[p]? = some g)
    (h : ∀ a ∈ g.inputs, IsC n gs i b a) : IsC n gs i b (n + 1 + p) := by
  obtain ⟨t, ht⟩ := st_gate n gs hcl i b p g hp
  have hn := (hcl p g hp).nok
  obtain ⟨c, hc⟩ := simp_allconst g.op (n + t) (g.inputs.map (stF n gs i b)) hn.1.1
    (by simpa using hn.1.2) (by
      intro s hs
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hs
      exact h a ha)
  exact ⟨c, by rw [ht]; exact hc⟩

theorem st_fresh (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1)) (b : Bool)
    (p : ℕ) (g : Gate) (hp : gs[p]? = some g)
    (h : ∀ a ∈ g.inputs, ∀ c, stF n gs i b a ≠ Stat.const c) :
    ∃ q, n ≤ q ∧ stF n gs i b (n + 1 + p) = Stat.wire q := by
  obtain ⟨t, ht⟩ := st_gate n gs hcl i b p g hp
  exact ⟨n + t, by omega, by rw [ht]; exact simp_fresh g _ (hcl p g hp) _ _ h⟩

theorem rc_of_const (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1))
    (b : Bool) (p : ℕ) (g : Gate) (hp : gs[p]? = some g) (hc : IsC n gs i b (n + 1 + p)) :
    RC n gs i b p := by
  by_contra hno
  obtain ⟨q, _, hq⟩ := st_fresh n gs hcl i b p g hp
    (fun a ha c' hc' => hno ⟨g, hp, a, ha, c', hc'⟩)
  obtain ⟨c, hc⟩ := hc
  rw [hq] at hc
  cases hc

theorem const_read (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1))
    (b : Bool) (p : ℕ) (g : Gate) (hp : gs[p]? = some g) (a : ℕ) (ha : a ∈ g.inputs)
    (hc : stF n gs i b a = Stat.const (fixBit g)) : IsC n gs i b (n + 1 + p) := by
  have hL : (statAt n i b, ([] : List Gate)).1.length = n + 1 := statAt_length n i b
  have h := const_of_read n gs (statAt n i b, []) p g hp ((hcl p g hp).nok) a ha
    (by rw [hL]; exact (hcl p g hp).lt a ha) hc
  rw [hL] at h
  exact h

theorem st_shape (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1)) (b : Bool)
    (p : ℕ) (g : Gate) (hp : gs[p]? = some g) (a : ℕ) (ha : a ∈ g.inputs) (c : Bool)
    (hc : stF n gs i b a = Stat.const c) (hn : ∀ c', stF n gs i b (n + 1 + p) ≠ Stat.const c') :
    (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ c ≠ fixBit g ∧
      ∃ w ∈ g.inputs, ∀ c', stF n gs i b w ≠ Stat.const c' := by
  have hw : ∃ w ∈ g.inputs, ∀ c', stF n gs i b w ≠ Stat.const c' := by
    by_contra hno
    obtain ⟨c', hc'⟩ := st_allconst n gs hcl i b p g hp (fun a' ha' => by
      by_contra h'
      exact hno ⟨a', ha', fun c' hc' => h' ⟨c', hc'⟩⟩)
    exact hn c' hc'
  refine ⟨?_, ?_, hw⟩
  · rcases hcl p g hp with ⟨_, j, _, hin⟩ | ⟨hop, _⟩
    · exfalso
      obtain ⟨w, hw1, hw2⟩ := hw
      have e1 : w = j := by rw [hin] at hw1; simpa using hw1
      have e2 : a = j := by rw [hin] at ha; simpa using ha
      exact hw2 c (by rw [e1, ← e2]; exact hc)
    · exact hop
  · intro e
    obtain ⟨c', hc'⟩ := const_read n gs hcl i b p g hp a ha (by rw [← e]; exact hc)
    exact hn c' hc'

theorem four_count (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1))
    (b : Bool) (p1 p2 p3 p4 : ℕ) (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h14 : p1 ≠ p4)
    (h23 : p2 ≠ p3) (h24 : p2 ≠ p4) (h34 : p3 ≠ p4)
    (h1 : RC n gs i b p1) (h2 : RC n gs i b p2) (h3 : RC n gs i b p3) (h4 : RC n gs i b p4) :
    (passG n gs i b).length + 4 ≤ gs.length := by
  have hL : (statAt n i b, ([] : List Gate)).1.length = n + 1 := statAt_length n i b
  have hcount := elim_count n (statAt n i b, []) gs (clean_nok _ gs hcl) {p1, p2, p3, p4} (by
    intro p hp
    have hR : RC n gs i b p := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> assumption
    obtain ⟨g, hg, a, ha, c, hc⟩ := hR
    refine ⟨g, hg, a, ha, ?_, c, hc⟩
    rw [hL]
    exact (hcl p g hg).lt a ha)
  have hcard : ({p1, p2, p3, p4} : Finset ℕ).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
      Finset.card_eq_three.2 ⟨p2, p3, p4, h23, h24, h34, rfl⟩]
  rw [hcard] at hcount
  simpa [passG] using hcount

def Red (n : ℕ) (gs : List Gate) (o : ℕ) : Prop :=
  ∃ (i : Fin (n + 1)) (b : Bool) (gs' : List Gate) (o' : ℕ), CleanL n gs' ∧
    gs'.length + 4 ≤ gs.length ∧ ∀ y : Fin n → Bool, vl gs' y o' = vl gs (ins i b y) o

structure Min (n : ℕ) (gs : List Gate) (o : ℕ) : Prop where
  hcl : CleanL (n + 1) gs
  hdep : ∀ (i : Fin (n + 1)) (u : Fin (n + 1) → Bool),
    vl gs (Function.update u i (!u i)) o ≠ vl gs u o
  hnc : ∀ (i : Fin (n + 1)) (b : Bool), ∃ y y' : Fin n → Bool,
    vl gs (ins i b y) o ≠ vl gs (ins i b y') o
  m1 : ∀ p g, gs[p]? = some g → ∀ c, ¬ ∀ u : Fin (n + 1) → Bool, vl gs u (n + 1 + p) = c
  m2 : ∀ p g, gs[p]? = some g → ∀ j, j < n + 1 + p →
    ¬ ∀ u : Fin (n + 1) → Bool, vl gs u (n + 1 + p) = vl gs u j
  nored : ¬ Red n gs o

section

variable {n : ℕ} {gs : List Gate} {o : ℕ}

theorem Min.out (M : Min n gs o) (i : Fin (n + 1)) (b c : Bool) :
    stF n gs i b o ≠ Stat.const c := by
  intro h
  obtain ⟨y, y', hne⟩ := M.hnc i b
  exact hne ((st_val_const n gs M.hcl i b o c h y).trans
    (st_val_const n gs M.hcl i b o c h y').symm)

theorem Min.pass (M : Min n gs o) (i : Fin (n + 1)) (b : Bool) :
    ∃ j, CleanL n (passG n gs i b) ∧
      ∀ y : Fin n → Bool, vl (passG n gs i b) y j = vl gs (ins i b y) o := by
  cases hst : stF n gs i b o with
  | const c => exact absurd hst (M.out i b c)
  | wire j =>
    refine ⟨j, ?_, fun y => (st_val_wire n gs M.hcl i b o j hst y).symm⟩
    exact clean_elim n (List.ofFn fun _ : Fin n => false) (by simp) gs _ _
      (fun g hg => (clean_nok _ gs M.hcl g hg).1) (inv_at n i b _) (by intro p g hp; simp at hp)

theorem Min.nf4 (M : Min n gs o) (i : Fin (n + 1)) (b : Bool) (p1 p2 p3 p4 : ℕ) (h12 : p1 ≠ p2)
    (h13 : p1 ≠ p3) (h14 : p1 ≠ p4) (h23 : p2 ≠ p3) (h24 : p2 ≠ p4) (h34 : p3 ≠ p4)
    (h1 : RC n gs i b p1) (h2 : RC n gs i b p2) (h3 : RC n gs i b p3) (h4 : RC n gs i b p4) :
    False := by
  obtain ⟨j, hc, he⟩ := M.pass i b
  exact M.nored ⟨i, b, _, j, hc,
    four_count n gs M.hcl i b p1 p2 p3 p4 h12 h13 h14 h23 h24 h34 h1 h2 h3 h4, he⟩

theorem Min.ndup (M : Min n gs o) (i : Fin (n + 1)) (b : Bool) (p1 p2 p3 : ℕ) (h12 : p1 ≠ p2)
    (h13 : p1 ≠ p3) (h23 : p2 ≠ p3) (h1 : RC n gs i b p1) (h2 : RC n gs i b p2)
    (h3 : RC n gs i b p3) (p j q k : ℕ) (hq : stF n gs i b p = Stat.wire q) (hnq : n ≤ q)
    (hk : stF n gs i b j = Stat.wire k) (hkq : k < q)
    (heq : ∀ y : Fin n → Bool, vl gs (ins i b y) p = vl gs (ins i b y) j) : False := by
  obtain ⟨jo, hc, he⟩ := M.pass i b
  have h3c : (passG n gs i b).length + 3 ≤ gs.length :=
    three_count n gs M.hcl i b p1 p2 p3 h12 h13 h23 h1 h2 h3
  have hqv : q < n + (passG n gs i b).length := by
    have h := ((inv_stF n gs M.hcl i b (fun _ => false)).2 p).1
    rw [show (elim n gs (statAt n i b, [])).1.getD p (Stat.const false) = Stat.wire q from hq]
      at h
    exact h
  have heq1 : ∀ y : Fin n → Bool,
      vl (passG n gs i b) y (n + (q - n)) = vl (passG n gs i b) y k := by
    intro y
    rw [show n + (q - n) = q by omega, ← st_val_wire n gs M.hcl i b p q hq y,
      ← st_val_wire n gs M.hcl i b j k hk y]
    exact heq y
  obtain ⟨y, y', hne⟩ := M.hnc i b
  obtain ⟨gs2, o2, hc2, hl2, he2⟩ := drop_alias n (passG n gs i b) hc jo (q - n) k (by omega)
    (by omega) heq1 ⟨y, y', by rw [he y, he y']; exact hne⟩
  exact M.nored ⟨i, b, gs2, o2, hc2, by omega, fun y => by rw [he2 y, he y]⟩

theorem Min.reader (M : Min n gs o) (i : Fin (n + 1)) (B : ℕ → Prop) (hi : B i) (ho : ¬ B o) :
    ∃ p g, gs[p]? = some g ∧ ¬ B (n + 1 + p) ∧ ∃ a ∈ g.inputs, B a := by
  apply exists_reader (n + 1) i B hi gs o ho
  by_contra hns
  refine M.hdep i (fun _ => false) ?_
  exact (agree_wiresFrom (Function.update (fun _ => false) i (!false)) (fun _ => false) gs _ _ _
    (agree_inputs _ _)).2.2 o (by
      intro k hk
      have : k ≠ i := fun e => hns (e ▸ hk)
      simp [Function.update_of_ne this])

theorem Min.cb (M : Min n gs o) (i : Fin (n + 1)) (b : Bool) (B : ℕ → Prop) (hi : B i)
    (hB : ∀ a, B a → IsC n gs i b a) :
    ∃ h1 h2, h1 ≠ h2 ∧ ¬ B (n + 1 + h1) ∧ ¬ B (n + 1 + h2) ∧ RC n gs i b h1 ∧ RC n gs i b h2 := by
  have ho : ¬ B o := fun h => by
    obtain ⟨c, hc⟩ := hB o h
    exact M.out i b c hc
  obtain ⟨h1, g1, hg1, hB1, a1, ha1, hBa1⟩ := M.reader i B hi ho
  have r1 : RC n gs i b h1 := ⟨g1, hg1, a1, ha1, hB a1 hBa1⟩
  by_cases hex : ∃ h2 g2, h2 ≠ h1 ∧ gs[h2]? = some g2 ∧ ¬ B (n + 1 + h2) ∧ ∃ a ∈ g2.inputs, B a
  · obtain ⟨h2, g2, hne, hg2, hB2, a2, ha2, hBa2⟩ := hex
    exact ⟨h1, h2, Ne.symm hne, hB1, hB2, r1, ⟨g2, hg2, a2, ha2, hB a2 hBa2⟩⟩
  by_cases hc1 : IsC n gs i b (n + 1 + h1)
  · obtain ⟨h2, g2, hg2, hB2, a2, ha2, hBa2⟩ := M.reader i (fun a => B a ∨ a = n + 1 + h1)
      (Or.inl hi) (fun h => h.elim ho (fun e => by
        obtain ⟨c, hc⟩ := hc1
        exact M.out i b c (by rw [e]; exact hc)))
    have hB2' : ¬ (B (n + 1 + h2) ∨ n + 1 + h2 = n + 1 + h1) := hB2
    have hBa2' : B a2 ∨ a2 = n + 1 + h1 := hBa2
    refine ⟨h1, h2, fun e => hB2' (Or.inr (by rw [e])), hB1, fun h => hB2' (Or.inl h), r1,
      g2, hg2, a2, ha2, ?_⟩
    rcases hBa2' with h | h
    · exact hB a2 h
    · rw [h]; exact hc1
  · exfalso
    obtain ⟨c1, hc1'⟩ := hB a1 hBa1
    obtain ⟨hop, _, w, hw, hwn⟩ := st_shape n gs M.hcl i b h1 g1 hg1 a1 ha1 c1 hc1'
      (fun c' h => hc1 ⟨c', h⟩)
    have hBw : ¬ B w := fun h => by
      obtain ⟨c, hc⟩ := hB w h
      exact hwn c hc
    have hwlt : w < n + 1 + h1 := (M.hcl h1 g1 hg1).lt w hw
    have hl1 : h1 < gs.length := (List.getElem?_eq_some_iff.1 hg1).1
    obtain ⟨u, hu⟩ := takes gs M.m1 w (by omega) (fixBit g1)
    apply M.hdep i u
    refine agree_B gs M.hcl _ _ B (o + 1) ?_ ?_ o (by omega) ho
    · intro j hj hBj
      rw [vl_input gs _ j hj, vl_input gs _ j hj]
      exact Function.update_of_ne
        (fun e => hBj (by rw [show j = (i : ℕ) from congrArg Fin.val e]; exact hi)) _ _
    · intro p g hp _ hBp hr hear
      obtain ⟨a, ha, hBa⟩ := hr
      have hp1 : p = h1 := by
        by_contra hne
        exact hex ⟨p, g, hne, hp, hBp, a, ha, hBa⟩
      rw [hp1] at hear ⊢
      rw [vl_abs gs M.hcl _ h1 g1 hg1 hop w hw (by rw [hear w hwlt hBw]; exact hu),
        vl_abs gs M.hcl u h1 g1 hg1 hop w hw hu]

theorem Min.one_const (M : Min n gs o) (i : Fin (n + 1)) (b : Bool) (p q : ℕ) (hpq : p ≠ q)
    (gp gq : Gate) (hp : gs[p]? = some gp) (hq : gs[q]? = some gq)
    (cp : IsC n gs i b (n + 1 + p)) (cq : IsC n gs i b (n + 1 + q)) : False := by
  obtain ⟨h1, h2, h12, hB1, hB2, r1, r2⟩ := M.cb i b
    (fun a => a = (i : ℕ) ∨ a = n + 1 + p ∨ a = n + 1 + q) (Or.inl rfl) (by
      intro a ha
      rcases ha with e | e | e
      · rw [e]; exact ⟨b, stF_self n gs i b⟩
      · rw [e]; exact cp
      · rw [e]; exact cq)
  have hB1' : ¬ (n + 1 + h1 = (i : ℕ) ∨ n + 1 + h1 = n + 1 + p ∨ n + 1 + h1 = n + 1 + q) := hB1
  have hB2' : ¬ (n + 1 + h2 = (i : ℕ) ∨ n + 1 + h2 = n + 1 + p ∨ n + 1 + h2 = n + 1 + q) := hB2
  exact M.nf4 i b p q h1 h2 hpq (fun e => hB1' (Or.inr (Or.inl (by rw [e]))))
    (fun e => hB2' (Or.inr (Or.inl (by rw [e])))) (fun e => hB1' (Or.inr (Or.inr (by rw [e]))))
    (fun e => hB2' (Or.inr (Or.inr (by rw [e])))) h12
    (rc_of_const n gs M.hcl i b p gp hp cp) (rc_of_const n gs M.hcl i b q gq hq cq) r1 r2

theorem Min.reader_const (M : Min n gs o) (i : Fin (n + 1)) (p : ℕ) (g : Gate)
    (hp : gs[p]? = some g) (hr : (i : ℕ) ∈ g.inputs) : IsC n gs i (fixBit g) (n + 1 + p) :=
  const_read n gs M.hcl i _ p g hp i hr (stF_self n gs i _)

theorem Min.no_not (M : Min n gs o) (i : Fin (n + 1)) (p : ℕ) (g : Gate) (hp : gs[p]? = some g)
    (hop : g.op = GateOp.not) (hr : (i : ℕ) ∈ g.inputs) : False := by
  have hin : g.inputs = [(i : ℕ)] := by
    rcases M.hcl p g hp with ⟨_, j, _, hin⟩ | ⟨h, _⟩
    · rw [hin] at hr
      have e : (i : ℕ) = j := by simpa using hr
      rw [hin, e]
    · rcases h with h | h <;> rw [hop] at h <;> cases h
  have hN : ∀ b, IsC n gs i b (n + 1 + p) := fun b =>
    st_allconst n gs M.hcl i b p g hp (fun a ha => by
      rw [hin] at ha
      have e : a = (i : ℕ) := by simpa using ha
      rw [e]; exact ⟨b, stF_self n gs i b⟩)
  have hNv : ∀ b, stF n gs i b (n + 1 + p) = Stat.const (!b) := by
    intro b
    obtain ⟨c, hc⟩ := hN b
    have h1 := st_val_const n gs M.hcl i b (n + 1 + p) c hc (fun _ => false)
    have h2 : vl gs (ins i b fun _ => false) (i : ℕ) = b := by
      rw [vl_input gs _ i i.isLt]; simp [ins]
    have h3 : c = !b := by
      rw [← h1, vl_gate gs M.hcl _ p g hp, hop, hin]
      simp [GateOp.eval, h2]
    rw [hc, h3]
  have ho : ¬ (o = (i : ℕ) ∨ o = n + 1 + p) := by
    intro h
    rcases h with e | e
    · exact M.out i false false (by rw [e]; exact stF_self n gs i false)
    · exact M.out i false _ (by rw [e]; exact hNv false)
  obtain ⟨q, gq, hq, hBq, a, ha, hBa⟩ :=
    M.reader i (fun a => a = (i : ℕ) ∨ a = n + 1 + p) (Or.inl rfl) ho
  have hBq' : ¬ (n + 1 + q = (i : ℕ) ∨ n + 1 + q = n + 1 + p) := hBq
  have hBa' : a = (i : ℕ) ∨ a = n + 1 + p := hBa
  have hpq : p ≠ q := fun e => hBq' (Or.inr (by rw [e]))
  have hcq : ∃ b, IsC n gs i b (n + 1 + q) := by
    rcases hBa' with e | e
    · exact ⟨fixBit gq, M.reader_const i q gq hq (e ▸ ha)⟩
    · refine ⟨!fixBit gq, const_read n gs M.hcl i _ q gq hq (n + 1 + p) (e ▸ ha) ?_⟩
      rw [hNv]; simp
  obtain ⟨b0, hb0⟩ := hcq
  exact M.one_const i b0 p q hpq g gq hp hq (hN b0) hb0

theorem Min.forced (M : Min n gs o) (X : Fin (n + 1)) (p q : ℕ) (gp : Gate)
    (hp : gs[p]? = some gp) (hXp : (X : ℕ) ∈ gp.inputs)
    (hR : ∀ p' g', gs[p']? = some g' → (X : ℕ) ∈ g'.inputs → p' = p ∨ p' = q)
    (hqo : o ≠ n + 1 + q) (u : Fin (n + 1) → Bool)
    (hq : vl gs (Function.update u X (!u X)) (n + 1 + q) = vl gs u (n + 1 + q) ∨
      ∀ (p' : ℕ) (g' : Gate), gs[p']? = some g' → (n + 1 + q) ∉ g'.inputs) :
    vl gs u (n + 1 + p) = u X := by
  by_contra hne
  have hX : vl gs u X = u X := vl_input gs u X X.isLt
  have hX' : vl gs (Function.update u X (!u X)) X = !u X := by
    rw [vl_input gs _ X X.isLt]; simp
  have key : vl gs (Function.update u X (!u X)) (n + 1 + p) = vl gs u (n + 1 + p) := by
    rcases M.hcl p gp hp with ⟨hopn, _⟩ | ⟨hop, j, k, _, _, hin⟩
    · exact (M.no_not X p gp hp hopn hXp).elim
    · have e1 : ∀ v : Fin (n + 1) → Bool,
          vl gs v (n + 1 + p) = gp.op.eval [vl gs v j, vl gs v k] := by
        intro v
        rw [vl_gate gs M.hcl v p gp hp, hin]
        rfl
      rw [e1 u] at hne
      rw [e1 u, e1 (Function.update u X (!u X))]
      have hjk : (X : ℕ) = j ∨ (X : ℕ) = k := by rw [hin] at hXp; simpa using hXp
      rcases hjk with e | e
      · rw [← e, hX] at hne
        rw [← e, hX', hX]
        revert hne
        generalize vl gs (Function.update u X (!u X)) k = w'
        generalize vl gs u k = w
        generalize u X = x
        rcases hop with hop | hop <;> rw [hop] <;> cases x <;> cases w <;> cases w' <;>
          simp [GateOp.eval]
      · rw [← e, hX] at hne
        rw [← e, hX', hX]
        revert hne
        generalize vl gs (Function.update u X (!u X)) j = w'
        generalize vl gs u j = w
        generalize u X = x
        rcases hop with hop | hop <;> rw [hop] <;> cases x <;> cases w <;> cases w' <;>
          simp [GateOp.eval]
  apply M.hdep X u
  refine agree_B gs M.hcl _ _ (fun a => a = (X : ℕ) ∨ a = n + 1 + q) (o + 1) ?_ ?_ o (by omega) ?_
  · intro j hj hBj
    have hBj' : ¬ (j = (X : ℕ) ∨ j = n + 1 + q) := hBj
    rw [vl_input gs _ j hj, vl_input gs _ j hj]
    exact Function.update_of_ne (fun e => hBj' (Or.inl (congrArg Fin.val e))) _ _
  · intro p' g' hp' _ hB' hr hear
    have hB'' : ¬ (n + 1 + p' = (X : ℕ) ∨ n + 1 + p' = n + 1 + q) := hB'
    obtain ⟨a, ha, hBa⟩ := hr
    have hBa' : a = (X : ℕ) ∨ a = n + 1 + q := hBa
    by_cases hx : (X : ℕ) ∈ g'.inputs
    · rcases hR p' g' hp' hx with e | e
      · rw [e]; exact key
      · exact absurd (Or.inr (by rw [e])) hB''
    · rcases hq with hq | hq
      · apply vl_congr gs M.hcl _ _ p' g' hp'
        intro a' ha'
        by_cases e1 : a' = n + 1 + q
        · rw [e1]; exact hq
        · exact hear a' ((M.hcl p' g' hp').lt a' ha')
            (fun hb => (hb : a' = (X : ℕ) ∨ a' = n + 1 + q).elim (fun e => hx (e ▸ ha')) e1)
      · rcases hBa' with e | e
        · exact absurd (e ▸ ha) hx
        · exact absurd (e ▸ ha) (hq p' g' hp')
  · exact fun (h : o = (X : ℕ) ∨ o = n + 1 + q) => h.elim
      (fun e => M.out X false false (by rw [e]; exact stF_self n gs X false)) hqo

theorem Min.block2 (M : Min n gs o) (Z : Fin (n + 1)) (B : ℕ → Prop) (hZ : B Z) (ho : ¬ B o)
    (u : Fin (n + 1) → Bool) (ha hb : ℕ) (ga gb : Gate) (hga : gs[ha]? = some ga)
    (hgb : gs[hb]? = some gb)
    (hout : ∀ p' g', gs[p']? = some g' → ¬ B (n + 1 + p') → (∃ a ∈ g'.inputs, B a) →
      p' = ha ∨ p' = hb)
    (hopa : ga.op = GateOp.and ∨ ga.op = GateOp.or) (w : ℕ) (hw : w ∈ ga.inputs) (hBw : ¬ B w)
    (hv : vl gs u w = fixBit ga)
    (hagree : ∀ a ∈ gb.inputs, B a → vl gs (Function.update u Z (!u Z)) a = vl gs u a) :
    False := by
  apply M.hdep Z u
  refine agree_B gs M.hcl _ _ B (o + 1) ?_ ?_ o (by omega) ho
  · intro j hj hBj
    rw [vl_input gs _ j hj, vl_input gs _ j hj]
    exact Function.update_of_ne
      (fun e => hBj (by rw [show j = (Z : ℕ) from congrArg Fin.val e]; exact hZ)) _ _
  · intro p' g' hp' _ hB' hr hear
    rcases hout p' g' hp' hB' hr with e | e
    · rw [e] at hear ⊢
      have hwlt : w < n + 1 + ha := (M.hcl ha ga hga).lt w hw
      rw [vl_abs gs M.hcl _ ha ga hga hopa w hw (by rw [hear w hwlt hBw]; exact hv),
        vl_abs gs M.hcl u ha ga hga hopa w hw hv]
    · rw [e] at hear ⊢
      apply vl_congr gs M.hcl _ _ hb gb hgb
      intro a haa
      by_cases hBa : B a
      · exact hagree a haa hBa
      · exact hear a ((M.hcl hb gb hgb).lt a haa) hBa

theorem Min.before (M : Min n gs o) (Z : Fin (n + 1)) (B : ℕ → Prop) (hZ : B Z)
    (u : Fin (n + 1) → Bool) (w : ℕ) (hBw : ¬ B w)
    (hne : vl gs (Function.update u Z (!u Z)) w ≠ vl gs u w) :
    ∃ p' g', gs[p']? = some g' ∧ n + 1 + p' ≤ w ∧ ¬ B (n + 1 + p') ∧ ∃ a ∈ g'.inputs, B a := by
  by_contra hno
  apply hne
  refine agree_B gs M.hcl _ _ B (w + 1) ?_ ?_ w (by omega) hBw
  · intro j hj hBj
    rw [vl_input gs _ j hj, vl_input gs _ j hj]
    exact Function.update_of_ne
      (fun e => hBj (by rw [show j = (Z : ℕ) from congrArg Fin.val e]; exact hZ)) _ _
  · intro p' g' hp' hlt hB' hr _
    exact (hno ⟨p', g', hp', by omega, hB', hr⟩).elim

theorem Min.second (M : Min n gs o) (X Y : Fin (n + 1)) (hXY : X ≠ Y) (pG : ℕ) (gG : Gate)
    (hG : gs[pG]? = some gG) (hop : gG.op = GateOp.and ∨ gG.op = GateOp.or)
    (hY : (Y : ℕ) ∈ gG.inputs) :
    ∃ r gr, r ≠ pG ∧ gs[r]? = some gr ∧ (X : ℕ) ∈ gr.inputs := by
  by_contra hno
  have hu : ∀ v : Fin (n + 1) → Bool, v Y = fixBit gG → vl gs v (n + 1 + pG) = fixBit gG :=
    fun v hv => vl_abs gs M.hcl v pG gG hG hop Y hY (by rw [vl_input gs v Y Y.isLt]; exact hv)
  apply M.hdep X (fun _ => fixBit gG)
  refine agree_B gs M.hcl _ _ (fun a => a = (X : ℕ)) (o + 1) ?_ ?_ o (by omega) ?_
  · intro j hj hBj
    have hBj' : ¬ (j = (X : ℕ)) := hBj
    rw [vl_input gs _ j hj, vl_input gs _ j hj]
    exact Function.update_of_ne (fun e => hBj' (congrArg Fin.val e)) _ _
  · intro p g hp _ _ hr _
    obtain ⟨a, ha, hBa⟩ := hr
    have hBa' : a = (X : ℕ) := hBa
    have hpG : p = pG := by
      by_contra hne
      exact hno ⟨p, g, hne, hp, hBa' ▸ ha⟩
    rw [hpG]
    rw [hu _ (by rw [Function.update_of_ne hXY.symm]), hu _ rfl]
  · exact fun (e : o = (X : ℕ)) => M.out X false false (by rw [e]; exact stF_self n gs X false)

theorem Min.side (M : Min n gs o) (X Y : Fin (n + 1)) (hXY : X ≠ Y) (pG : ℕ) (gG : Gate)
    (hG : gs[pG]? = some gG) (hop : gG.op = GateOp.and ∨ gG.op = GateOp.or)
    (hX : (X : ℕ) ∈ gG.inputs) (hY : (Y : ℕ) ∈ gG.inputs) :
    ∃ r gr, r ≠ pG ∧ gs[r]? = some gr ∧ (X : ℕ) ∈ gr.inputs ∧
      (∀ p' g', gs[p']? = some g' → (X : ℕ) ∈ g'.inputs → p' = r ∨ p' = pG) ∧
      IsC n gs X (!fixBit gG) (n + 1 + r) ∧ fixBit gr = !fixBit gG ∧
      (gr.op = GateOp.and ∨ gr.op = GateOp.or) ∧ (n + 1 + pG) ∉ gr.inputs := by
  have cG : IsC n gs X (fixBit gG) (n + 1 + pG) := M.reader_const X pG gG hG hX
  obtain ⟨r, gr, hrG, hr, hXr⟩ := M.second X Y hXY pG gG hG hop hY
  have ncr : ¬ IsC n gs X (fixBit gG) (n + 1 + r) :=
    fun h => M.one_const X _ pG r (Ne.symm hrG) gG gr hG hr cG h
  have cr := M.reader_const X r gr hr hXr
  have hfr : fixBit gr = !fixBit gG := by
    by_contra hne
    apply ncr
    have e : fixBit gr = fixBit gG := by
      revert hne
      cases fixBit gr <;> cases fixBit gG <;> simp
    rw [← e]; exact cr
  have cr' : IsC n gs X (!fixBit gG) (n + 1 + r) := by rw [← hfr]; exact cr
  refine ⟨r, gr, hrG, hr, hXr, ?_, cr', hfr, ?_, ?_⟩
  · intro p' g' hp' hx
    by_contra hne
    have h1 : p' ≠ r := fun e => hne (Or.inl e)
    have h2 : p' ≠ pG := fun e => hne (Or.inr e)
    have cp := M.reader_const X p' g' hp' hx
    by_cases e : fixBit g' = fixBit gG
    · rw [e] at cp
      exact M.one_const X _ pG p' (Ne.symm h2) gG g' hG hp' cG cp
    · have e' : fixBit g' = !fixBit gG := by
        revert e
        cases fixBit g' <;> cases fixBit gG <;> simp
      rw [e'] at cp
      exact M.one_const X _ r p' (Ne.symm h1) gr g' hr hp' cr' cp
  · rcases M.hcl r gr hr with ⟨hopn, _⟩ | ⟨h, _⟩
    · exact (M.no_not X r gr hr hopn hXr).elim
    · exact h
  · intro hGr
    obtain ⟨c0, hc0⟩ := cG
    obtain ⟨_, _, w, hw, hwn⟩ := st_shape n gs M.hcl X (fixBit gG) r gr hr (n + 1 + pG) hGr c0 hc0
      (fun c' h => ncr ⟨c', h⟩)
    rcases two_inputs (M.hcl r gr hr) (X : ℕ) (n + 1 + pG) w hXr hGr
      (by have := X.isLt; omega) hw with e | e
    · exact hwn _ (by rw [e]; exact stF_self n gs X _)
    · exact hwn c0 (by rw [e]; exact hc0)

theorem Min.pair_false (M : Min n gs o) (X Y : Fin (n + 1)) (hXY : X ≠ Y) (pG : ℕ) (gG : Gate)
    (hG : gs[pG]? = some gG) (hop : gG.op = GateOp.and ∨ gG.op = GateOp.or)
    (hX : (X : ℕ) ∈ gG.inputs) (hY : (Y : ℕ) ∈ gG.inputs) : False := by
  have hXYn : (X : ℕ) ≠ (Y : ℕ) := fun e => hXY (Fin.ext e)
  obtain ⟨r, gr, hrG, hr, hXr, hRX, crX, hfr, hopr, hGr⟩ := M.side X Y hXY pG gG hG hop hX hY
  obtain ⟨r', gr', hr'G, hr', hYr', hRY, _, _, _, hGr'⟩ :=
    M.side Y X hXY.symm pG gG hG hop hY hX
  have cGX : IsC n gs X (fixBit gG) (n + 1 + pG) := M.reader_const X pG gG hG hX
  have cGY : IsC n gs Y (fixBit gG) (n + 1 + pG) := M.reader_const Y pG gG hG hY
  have hoX : o ≠ (X : ℕ) := fun e => M.out X false false (by rw [e]; exact stF_self n gs X false)
  have hoY : o ≠ (Y : ℕ) := fun e => M.out Y false false (by rw [e]; exact stF_self n gs Y false)
  have hoG : o ≠ n + 1 + pG := fun e => by
    have ⟨c, hc⟩ := cGX
    exact M.out X _ c (by rw [e]; exact hc)
  have hor : o ≠ n + 1 + r := fun e => by
    have ⟨c, hc⟩ := crX
    exact M.out X _ c (by rw [e]; exact hc)
  have hGv : ∀ (Z : Fin (n + 1)) (v : Fin (n + 1) → Bool), (Z : ℕ) ∈ gG.inputs →
      v Z = fixBit gG → vl gs v (n + 1 + pG) = fixBit gG :=
    fun Z v hZ hv => vl_abs gs M.hcl v pG gG hG hop Z hZ (by rw [vl_input gs v Z Z.isLt]; exact hv)
  have hrX : ∀ v : Fin (n + 1) → Bool, v X = fixBit gr → vl gs v (n + 1 + r) = fixBit gr :=
    fun v hv => vl_abs gs M.hcl v r gr hr hopr X hXr (by rw [vl_input gs v X X.isLt]; exact hv)
  have hGin : ∀ w ∈ gG.inputs, w = (X : ℕ) ∨ w = (Y : ℕ) :=
    fun w hw => two_inputs (M.hcl pG gG hG) X Y w hX hY hXYn hw
  have fX : ∀ u : Fin (n + 1) → Bool, u Y = fixBit gG → vl gs u (n + 1 + r) = u X := fun u hu =>
    M.forced X r pG gr hr hXr hRX hoG u (Or.inl (by
      rw [hGv Y _ hY (by rw [Function.update_of_ne hXY.symm]; exact hu), hGv Y u hY hu]))
  have hex1 : ∃ (h1 : ℕ) (g1 : Gate), gs[h1]? = some g1 ∧ (n + 1 + pG) ∈ g1.inputs := by
    by_contra hno
    refine M.m2 r gr hr X (by have := X.isLt; omega) (fun u => ?_)
    rw [vl_input gs u X X.isLt]
    exact M.forced X r pG gr hr hXr hRX hoG u
      (Or.inr (fun p' g' hp' hin => hno ⟨p', g', hp', hin⟩))
  obtain ⟨h1, g1, hg1, hGh1⟩ := hex1
  have h1G : h1 ≠ pG := fun e => by
    have := (M.hcl h1 g1 hg1).lt _ hGh1
    omega
  have h1r : h1 ≠ r := fun e => hGr (gate_eq hg1 hr e ▸ hGh1)
  have h1r' : h1 ≠ r' := fun e => hGr' (gate_eq hg1 hr' e ▸ hGh1)
  by_cases hrr : r = r'
  swap
  · by_cases hrc : RC n gs Y (fixBit gG) r
    · exact M.nf4 Y (fixBit gG) pG r' h1 r (Ne.symm hr'G) (Ne.symm h1G) (Ne.symm hrG)
        (Ne.symm h1r') (Ne.symm hrr) h1r ⟨gG, hG, Y, hY, _, stF_self n gs Y _⟩
        ⟨gr', hr', Y, hYr', _, stF_self n gs Y _⟩ ⟨g1, hg1, _, hGh1, cGY⟩ hrc
    · obtain ⟨q, hnq, hq⟩ := st_fresh n gs M.hcl Y (fixBit gG) r gr hr
        (fun a ha c hc => hrc ⟨gr, hr, a, ha, c, hc⟩)
      obtain ⟨k, hk, hkX⟩ := st_other n gs Y (fixBit gG) X hXY
      refine M.ndup Y (fixBit gG) pG r' h1 (Ne.symm hr'G) (Ne.symm h1G) (Ne.symm h1r')
        ⟨gG, hG, Y, hY, _, stF_self n gs Y _⟩ ⟨gr', hr', Y, hYr', _, stF_self n gs Y _⟩
        ⟨g1, hg1, _, hGh1, cGY⟩ (n + 1 + r) X q k hq hnq hkX (by omega) (fun y => ?_)
      rw [vl_input gs _ X X.isLt]
      exact fX _ (by simp [ins])
  · have hRY' : ∀ p' g', gs[p']? = some g' → (Y : ℕ) ∈ g'.inputs → p' = r ∨ p' = pG := by
      intro p' g' hp' hy
      rw [hrr]; exact hRY p' g' hp' hy
    have hex2 : ∃ (h2 : ℕ) (g2 : Gate), gs[h2]? = some g2 ∧ (n + 1 + r) ∈ g2.inputs := by
      by_contra hno
      refine M.m2 pG gG hG X (by have := X.isLt; omega) (fun u => ?_)
      rw [vl_input gs u X X.isLt]
      exact M.forced X pG r gG hG hX (fun p' g' hp' hx => (hRX p' g' hp' hx).symm) hor u
        (Or.inr (fun p' g' hp' hin => hno ⟨p', g', hp', hin⟩))
    obtain ⟨h2, g2, hg2, hrh2⟩ := hex2
    have hrG' : (n + 1 + r) ∉ gG.inputs := fun h => by
      rcases hGin _ h with e | e
      · have := X.isLt; omega
      · have := Y.isLt; omega
    have h2r : h2 ≠ r := fun e => by
      have := (M.hcl h2 g2 hg2).lt _ hrh2
      omega
    have h2G : h2 ≠ pG := fun e => hrG' (gate_eq hg2 hG e ▸ hrh2)
    have h1u : ∀ p' g', gs[p']? = some g' → (n + 1 + pG) ∈ g'.inputs → p' = h1 := by
      intro p' g' hp' hin
      by_contra hne
      have e1 : p' ≠ pG := fun e => by
        have := (M.hcl p' g' hp').lt _ hin
        omega
      have e2 : p' ≠ r := fun e => hGr (gate_eq hp' hr e ▸ hin)
      exact M.nf4 X (fixBit gG) pG r h1 p' (Ne.symm hrG) (Ne.symm h1G) (Ne.symm e1)
        (Ne.symm h1r) (Ne.symm e2) (Ne.symm hne) ⟨gG, hG, X, hX, _, stF_self n gs X _⟩
        ⟨gr, hr, X, hXr, _, stF_self n gs X _⟩ ⟨g1, hg1, _, hGh1, cGX⟩ ⟨g', hp', _, hin, cGX⟩
    have h2u : ∀ p' g', gs[p']? = some g' → (n + 1 + r) ∈ g'.inputs → p' = h2 := by
      intro p' g' hp' hin
      by_contra hne
      have e1 : p' ≠ pG := fun e => hrG' (gate_eq hp' hG e ▸ hin)
      have e2 : p' ≠ r := fun e => by
        have := (M.hcl p' g' hp').lt _ hin
        omega
      exact M.nf4 X (!fixBit gG) pG r h2 p' (Ne.symm hrG) (Ne.symm h2G) (Ne.symm e1)
        (Ne.symm h2r) (Ne.symm e2) (Ne.symm hne) ⟨gG, hG, X, hX, _, stF_self n gs X _⟩
        ⟨gr, hr, X, hXr, _, stF_self n gs X _⟩ ⟨g2, hg2, _, hrh2, crX⟩ ⟨g', hp', _, hin, crX⟩
    have n1X : ¬ IsC n gs X (fixBit gG) (n + 1 + h1) :=
      fun h => M.one_const X _ pG h1 (Ne.symm h1G) gG g1 hG hg1 cGX h
    have n2X : ¬ IsC n gs X (!fixBit gG) (n + 1 + h2) :=
      fun h => M.one_const X _ r h2 (Ne.symm h2r) gr g2 hr hg2 crX h
    have ⟨cg, hcg⟩ := cGX
    have ⟨cr, hcr⟩ := crX
    obtain ⟨hop1, hf1, w1, hw1, hw1n⟩ := st_shape n gs M.hcl X (fixBit gG) h1 g1 hg1 _ hGh1 cg hcg
      (fun c' h => n1X ⟨c', h⟩)
    obtain ⟨hop2, hf2, w2, hw2, hw2n⟩ := st_shape n gs M.hcl X (!fixBit gG) h2 g2 hg2 _ hrh2 cr
      hcr (fun c' h => n2X ⟨c', h⟩)
    have hcgv : cg = fixBit gG := by
      have h := st_val_const n gs M.hcl X (fixBit gG) (n + 1 + pG) cg hcg (fun _ => false)
      rw [hGv X _ hX (by simp [ins])] at h
      exact h.symm
    have hcrv : cr = fixBit gr := by
      have h := st_val_const n gs M.hcl X (!fixBit gG) (n + 1 + r) cr hcr (fun _ => false)
      rw [hrX _ (by simp [ins, hfr])] at h
      exact h.symm
    have f1 : fixBit g1 = !fixBit gG := by
      rw [hcgv] at hf1
      revert hf1
      cases fixBit g1 <;> cases fixBit gG <;> simp
    have f2 : fixBit g2 = fixBit gG := by
      rw [hcrv, hfr] at hf2
      revert hf2
      cases fixBit g2 <;> cases fixBit gG <;> simp
    have h12 : h1 ≠ h2 := fun e => by
      have e' : g1 = g2 := gate_eq hg1 hg2 e
      rw [e', f2] at f1
      revert f1
      cases fixBit gG <;> simp
    have hr1 : (n + 1 + r) ∉ g1.inputs := fun h => h12 (h2u h1 g1 hg1 h)
    have hG2 : (n + 1 + pG) ∉ g2.inputs := fun h => h12 (h1u h2 g2 hg2 h).symm
    have hX1 : (X : ℕ) ∉ g1.inputs := fun h => (hRX h1 g1 hg1 h).elim h1r h1G
    have hY1 : (Y : ℕ) ∉ g1.inputs := fun h => (hRY' h1 g1 hg1 h).elim h1r h1G
    have hX2 : (X : ℕ) ∉ g2.inputs := fun h => (hRX h2 g2 hg2 h).elim h2r h2G
    have hY2 : (Y : ℕ) ∉ g2.inputs := fun h => (hRY' h2 g2 hg2 h).elim h2r h2G
    have hBw1X : ¬ (w1 = (X : ℕ) ∨ w1 = n + 1 + pG ∨ w1 = n + 1 + r) := by
      intro h
      rcases h with e | e | e
      · exact hX1 (e ▸ hw1)
      · exact hw1n cg (by rw [e]; exact hcg)
      · exact hr1 (e ▸ hw1)
    have hBw1Y : ¬ (w1 = (Y : ℕ) ∨ w1 = n + 1 + pG ∨ w1 = n + 1 + r) := by
      intro h
      rcases h with e | e | e
      · exact hY1 (e ▸ hw1)
      · exact hw1n cg (by rw [e]; exact hcg)
      · exact hr1 (e ▸ hw1)
    have hBw2X : ¬ (w2 = (X : ℕ) ∨ w2 = n + 1 + pG ∨ w2 = n + 1 + r) := by
      intro h
      rcases h with e | e | e
      · exact hX2 (e ▸ hw2)
      · exact hG2 (e ▸ hw2)
      · exact hw2n cr (by rw [e]; exact hcr)
    have hBw2Y : ¬ (w2 = (Y : ℕ) ∨ w2 = n + 1 + pG ∨ w2 = n + 1 + r) := by
      intro h
      rcases h with e | e | e
      · exact hY2 (e ▸ hw2)
      · exact hG2 (e ▸ hw2)
      · exact hw2n cr (by rw [e]; exact hcr)
    have hout : ∀ (Z : Fin (n + 1)),
        (∀ p' g', gs[p']? = some g' → (Z : ℕ) ∈ g'.inputs → p' = r ∨ p' = pG) →
        ∀ p' g', gs[p']? = some g' →
          ¬ (n + 1 + p' = (Z : ℕ) ∨ n + 1 + p' = n + 1 + pG ∨ n + 1 + p' = n + 1 + r) →
          (∃ a ∈ g'.inputs, a = (Z : ℕ) ∨ a = n + 1 + pG ∨ a = n + 1 + r) →
          p' = h1 ∨ p' = h2 := by
      intro Z hRZ p' g' hp' hB hr
      obtain ⟨a, ha, hBa⟩ := hr
      rcases hBa with e | e | e
      · exfalso
        rcases hRZ p' g' hp' (e ▸ ha) with e' | e'
        · exact hB (Or.inr (Or.inr (by rw [e'])))
        · exact hB (Or.inr (Or.inl (by rw [e'])))
      · exact Or.inl (h1u p' g' hp' (e ▸ ha))
      · exact Or.inr (h2u p' g' hp' (e ▸ ha))
    have hoBY : ¬ (o = (Y : ℕ) ∨ o = n + 1 + pG ∨ o = n + 1 + r) := by
      intro h
      rcases h with e | e | e
      · exact hoY e
      · exact hoG e
      · exact hor e
    have A2 : ∀ u : Fin (n + 1) → Bool, vl gs u w2 = fixBit gG → u X = fixBit gG → False := by
      intro u hv hx
      refine M.block2 Y (fun a => a = (Y : ℕ) ∨ a = n + 1 + pG ∨ a = n + 1 + r) (Or.inl rfl)
        hoBY u h2 h1 g2 g1 hg2 hg1 (fun p' g' hp' hB hr => (hout Y hRY' p' g' hp' hB hr).symm)
        hop2 w2 hw2 hBw2Y (by rw [f2]; exact hv) ?_
      intro a ha hBa
      rcases (hBa : a = (Y : ℕ) ∨ a = n + 1 + pG ∨ a = n + 1 + r) with e | e | e
      · exact absurd (e ▸ ha) hY1
      · rw [e, hGv X _ hX (by rw [Function.update_of_ne hXY]; exact hx), hGv X u hX hx]
      · exact absurd (e ▸ ha) hr1
    have A4 : ∀ u : Fin (n + 1) → Bool, vl gs u w1 = !fixBit gG → u X = !fixBit gG → False := by
      intro u hv hx
      refine M.block2 Y (fun a => a = (Y : ℕ) ∨ a = n + 1 + pG ∨ a = n + 1 + r) (Or.inl rfl)
        hoBY u h1 h2 g1 g2 hg1 hg2 (hout Y hRY') hop1 w1 hw1 hBw1Y (by rw [f1]; exact hv) ?_
      intro a ha hBa
      rcases (hBa : a = (Y : ℕ) ∨ a = n + 1 + pG ∨ a = n + 1 + r) with e | e | e
      · exact absurd (e ▸ ha) hY2
      · exact absurd (e ▸ ha) hG2
      · rw [e, hrX _ (by rw [Function.update_of_ne hXY, hfr]; exact hx),
          hrX u (by rw [hfr]; exact hx)]
    have hl1 : h1 < gs.length := (List.getElem?_eq_some_iff.1 hg1).1
    have hl2 : h2 < gs.length := (List.getElem?_eq_some_iff.1 hg2).1
    have hw1lt := (M.hcl h1 g1 hg1).lt w1 hw1
    have hw2lt := (M.hcl h2 g2 hg2).lt w2 hw2
    have lt12 : h1 < h2 := by
      obtain ⟨u, hu⟩ := takes gs M.m1 w2 (by omega) (fixBit gG)
      have hx : u X = !fixBit gG := by
        have h := A2 u hu
        revert h
        cases u X <;> cases fixBit gG <;> simp
      have hne : vl gs (Function.update u X (!u X)) w2 ≠ vl gs u w2 := fun e =>
        A2 _ (by rw [e]; exact hu) (by simp [hx])
      obtain ⟨p', g', hp', hle, hB', hr'⟩ := M.before X
        (fun a => a = (X : ℕ) ∨ a = n + 1 + pG ∨ a = n + 1 + r) (Or.inl rfl) u w2 hBw2X hne
      rcases hout X hRX p' g' hp' hB' hr' with e | e
      · rw [e] at hle; omega
      · rw [e] at hle; omega
    have lt21 : h2 < h1 := by
      obtain ⟨u, hu⟩ := takes gs M.m1 w1 (by omega) (!fixBit gG)
      have hx : u X = fixBit gG := by
        have h := A4 u hu
        revert h
        cases u X <;> cases fixBit gG <;> simp
      have hne : vl gs (Function.update u X (!u X)) w1 ≠ vl gs u w1 := fun e =>
        A4 _ (by rw [e]; exact hu) (by simp [hx])
      obtain ⟨p', g', hp', hle, hB', hr'⟩ := M.before X
        (fun a => a = (X : ℕ) ∨ a = n + 1 + pG ∨ a = n + 1 + r) (Or.inl rfl) u w1 hBw1X hne
      rcases hout X hRX p' g' hp' hB' hr' with e | e
      · rw [e] at hle; omega
      · rw [e] at hle; omega
    omega

theorem Min.contra (M : Min n gs o) : False := by
  have hg0 : ∃ g0, gs[0]? = some g0 := by
    cases hgs : gs with
    | nil =>
      exfalso
      obtain ⟨p, g, hp, _⟩ := M.reader 0 (fun a => a = ((0 : Fin (n + 1)) : ℕ)) rfl
        (fun (e : o = ((0 : Fin (n + 1)) : ℕ)) =>
          M.out 0 false false (by rw [e]; exact stF_self n gs 0 false))
      rw [hgs] at hp
      simp at hp
    | cons g _ => exact ⟨g, rfl⟩
  obtain ⟨g0, h0⟩ := hg0
  rcases M.hcl 0 g0 h0 with ⟨hop, j, hj, hin⟩ | ⟨hop, j, k, hj, hk, hin⟩
  · exact M.no_not ⟨j, by omega⟩ 0 g0 h0 hop (by rw [hin]; simp)
  · by_cases hjk : j = k
    · refine M.m2 0 g0 h0 j (by omega) (fun u => ?_)
      rw [vl_gate gs M.hcl u 0 g0 h0, hin, hjk]
      rcases hop with h | h <;> rw [h] <;> simp [GateOp.eval]
    · exact M.pair_false ⟨j, by omega⟩ ⟨k, by omega⟩ (fun e => hjk (congrArg Fin.val e)) 0 g0 h0
        hop (by rw [hin]; simp) (by rw [hin]; simp)

end

theorem par_lower4 : ∀ (n : ℕ) (c : Bool) (s : ℕ),
    HasClean (n + 1) (fun x : Fin (n + 1) → Bool => xor (par (n + 1) x) c) s → 4 * n ≤ s := by
  intro n
  induction n with
  | zero => intro c s _; omega
  | succ n ih =>
    intro c s h
    classical
    have hex : ∃ t, HasClean (n + 1 + 1)
        (fun x : Fin (n + 1 + 1) → Bool => xor (par (n + 1 + 1) x) c) t := ⟨s, h⟩
    obtain ⟨gs, o, hcl, hsz, hev⟩ := Nat.find_spec hex
    have hfs : Nat.find hex ≤ s := Nat.find_min' hex h
    have hev' : ∀ x : Fin (n + 1 + 1) → Bool, vl gs x o = xor (par (n + 1 + 1) x) c := hev
    have hmin : ∀ (gs' : List Gate) (o' : ℕ), CleanL (n + 1 + 1) gs' →
        (∀ x : Fin (n + 1 + 1) → Bool, vl gs' x o' = xor (par (n + 1 + 1) x) c) →
        gs.length ≤ gs'.length := by
      intro gs' o' hc' he'
      by_contra hlt
      exact Nat.find_min hex (m := gs'.length) (by omega) ⟨gs', o', hc', le_refl _, he'⟩
    suffices 4 * (n + 1) ≤ gs.length by omega
    by_contra hsmall
    have hncf : ∃ y y' : Fin (n + 1 + 1) → Bool, vl gs y o ≠ vl gs y' o := by
      refine ⟨Fin.snoc (fun _ => false) false, Fin.snoc (fun _ => false) true, ?_⟩
      rw [hev', hev', par_snoc, par_snoc]
      cases par (n + 1) (fun _ => false) <;> cases c <;> simp
    have M : Min (n + 1) gs o :=
      { hcl := hcl
        hdep := by
          intro i u
          rw [hev', hev', par_flip]
          cases par (n + 1 + 1) u <;> cases c <;> simp
        hnc := by
          intro i b
          refine ⟨Fin.snoc (fun _ => false) false, Fin.snoc (fun _ => false) true, ?_⟩
          rw [hev', hev', par_insertNth, par_insertNth, par_snoc, par_snoc]
          cases par n (fun _ => false) <;> cases b <;> cases c <;> simp
        m1 := by
          intro p g hp c' hall
          have hpl : p < gs.length := (List.getElem?_eq_some_iff.1 hp).1
          obtain ⟨gs', o', hc', hl', he'⟩ := drop_const (n + 1 + 1) gs hcl o p c' hpl hall hncf
          have := hmin gs' o' hc' (fun x => by rw [he' x]; exact hev' x)
          omega
        m2 := by
          intro p g hp j hj hall
          have hpl : p < gs.length := (List.getElem?_eq_some_iff.1 hp).1
          obtain ⟨gs', o', hc', hl', he'⟩ :=
            drop_alias (n + 1 + 1) gs hcl o p j hpl hj hall hncf
          have := hmin gs' o' hc' (fun x => by rw [he' x]; exact hev' x)
          omega
        nored := by
          rintro ⟨i, b, gs', o', hc', hl', he'⟩
          have h' : HasClean (n + 1)
              (fun y : Fin (n + 1) → Bool => xor (par (n + 1) y) (xor b c)) gs'.length :=
            ⟨gs', o', hc', le_refl _, fun y => by
              show vl gs' y o' = _
              rw [he' y, hev', par_insertNth, Bool.xor_assoc]⟩
          have := ih _ _ h'
          omega }
    exact M.contra

theorem parity_lower4 : ∀ (n s : ℕ),
    HasCircuitSize n (fun x : Fin n → Bool =>
      decide ((Finset.univ.filter fun i : Fin n => x i = true).card % 2 = 1)) s →
    4 * (n - 1) ≤ s := by
  intro n s h
  cases n with
  | zero => omega
  | succ n =>
    have e : (fun x : Fin (n + 1) → Bool => xor (par (n + 1) x) false)
        = fun x : Fin (n + 1) → Bool =>
          decide ((Finset.univ.filter fun i : Fin (n + 1) => x i = true).card % 2 = 1) := by
      funext x
      simp [par]
    have h' : HasCircuitSize (n + 1)
        (fun x : Fin (n + 1) → Bool => xor (par (n + 1) x) false) s := by
      rw [e]; exact h
    have hnc : ∃ y y' : Fin (n + 1) → Bool,
        (fun x : Fin (n + 1) → Bool => xor (par (n + 1) x) false) y
          ≠ (fun x : Fin (n + 1) → Bool => xor (par (n + 1) x) false) y' := by
      refine ⟨Fin.snoc (fun _ => false) false, Fin.snoc (fun _ => false) true, ?_⟩
      simp only [par_snoc]
      simp
    have := par_lower4 n false s (clean_of (n + 1) _ s hnc h')
    omega

open PEqualNP.CircuitLowerBounds

theorem par_succ_getD_alt (k : ℕ) (w : List Bool) :
    par (k + 2) (fun i : Fin (k + 2) => w.getD i false)
      = xor (par (k + 1) (fun i : Fin (k + 1) => w.getD i false)) (w.getD (k + 1) false) := by
  have h := par_snoc (k + 1) (fun i : Fin (k + 1) => w.getD i false) (w.getD (k + 1) false)
  have e : (Fin.snoc (fun i : Fin (k + 1) => w.getD i false) (w.getD (k + 1) false)
      : Fin (k + 2) → Bool) = fun i : Fin (k + 2) => w.getD i false := by
    have := Fin.snoc_init_self (fun i : Fin (k + 2) => w.getD i false)
    exact this
  rw [e] at h
  exact h

theorem par_one_alt (x : Fin 1 → Bool) : par 1 x = x 0 := by
  unfold par
  rw [Finset.card_filter, Fin.sum_univ_one]
  cases x 0 <;> simp

theorem xorStepAlt (v : List Bool) (i j : ℕ) (hi : i < v.length) (hj : j < v.length) :
    (wiresFrom [⟨GateOp.or, [i, j]⟩, ⟨GateOp.and, [i, j]⟩, ⟨GateOp.not, [v.length + 1]⟩,
      ⟨GateOp.and, [v.length, v.length + 2]⟩] v).getD (v.length + 3) false
      = xor (v.getD i false) (v.getD j false) := by
  have A : ∀ (t : List Bool) (i : ℕ), i < v.length → (v ++ t)[i]?.getD false = v[i]?.getD false := by
    intro t i h; rw [List.getElem?_append_left h]
  simp [wiresFrom, GateOp.eval, A _ _ hi, A _ _ hj]
  cases v[i]?.getD false <;> cases v[j]?.getD false <;> rfl

theorem xorChainAlt (k : ℕ) : ∀ m : ℕ, k + 1 ≤ m →
    ∃ (gs : List Gate) (out : ℕ), (∀ g ∈ gs, Ok g) ∧ gs.length = 4 * k ∧
      out < m + gs.length ∧
      ∀ w : List Bool, w.length = m →
        (wiresFrom gs w).getD out false = par (k + 1) (fun i : Fin (k + 1) => w.getD i false) := by
  induction k with
  | zero =>
    intro m hm
    refine ⟨[], 0, by simp, rfl, by simp; omega, ?_⟩
    intro w _
    rw [par_one_alt]
    rfl
  | succ k ih =>
    intro m hm
    obtain ⟨gs, out, ok, len, hout, ev⟩ := ih m (by omega)
    refine ⟨gs ++ [⟨GateOp.or, [out, k + 1]⟩, ⟨GateOp.and, [out, k + 1]⟩,
      ⟨GateOp.not, [m + gs.length + 1]⟩, ⟨GateOp.and, [m + gs.length, m + gs.length + 2]⟩],
      m + gs.length + 3, ?_, by simp [len]; omega, by simp; omega, ?_⟩
    · intro g hg
      rcases List.mem_append.1 hg with hg | hg
      · exact ok g hg
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl <;> simp [Ok]
    · intro w hw
      rw [wiresFrom_append]
      have lv : (wiresFrom gs w).length = m + gs.length := by rw [length_wiresFrom, hw]
      have e1 : (wiresFrom gs w).getD (k + 1) false = w.getD (k + 1) false :=
        getD_wiresFrom _ _ _ (by omega)
      rw [par_succ_getD_alt, ← ev w hw, ← e1, ← lv]
      exact xorStepAlt _ _ _ (by omega) (by omega)

theorem parity_upper_alt : ∀ n : ℕ,
    HasCircuitSize n (fun x : Fin n → Bool =>
      decide ((Finset.univ.filter fun i : Fin n => x i = true).card % 2 = 1)) (4 * (n - 1)) := by
  intro n
  cases n with
  | zero =>
    refine ⟨⟨[], 0⟩, by intro g hg; simp at hg, by simp [Circuit.size], ?_⟩
    intro x
    simp [Circuit.eval, Circuit.wires]
  | succ k =>
    obtain ⟨gs, out, ok, len, _, ev⟩ :=
      xorChainAlt k (k + 1) le_rfl
    refine ⟨⟨gs, out⟩, ok, by simp only [Circuit.size]; omega, ?_⟩
    intro x
    have h := ev (List.ofFn x) (by simp)
    simp only [Circuit.eval,
      wires_eq, h, getD_ofFn]
    rfl

end PEqualNP.Outside.L_meta_169589.Par

namespace PEqualNP.Outside.L_meta_169589

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity
def W (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = W C.gates x := rfl

theorem W_concat (gs : List Gate) (g : Gate) (x : List Bool) :
    W (gs ++ [g]) x = W gs x ++ [g.op.eval (g.inputs.map fun i => (W gs x).getD i false)] := by
  simp [W, List.foldl_append]

theorem W_length (gs : List Gate) (x : List Bool) : (W gs x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [W]
  | append_singleton gs g ih => rw [W_concat]; simp [ih]; omega

theorem W_prefix (A B : List Gate) (x : List Bool) : ∃ T, W (A ++ B) x = W A x ++ T := by
  induction B using List.reverseRecOn with
  | nil => exact ⟨[], by simp⟩
  | append_singleton B g ih =>
    obtain ⟨T, hT⟩ := ih
    refine ⟨T ++ [g.op.eval (g.inputs.map fun i => (W (A ++ B) x).getD i false)], ?_⟩
    rw [← List.append_assoc, W_concat, hT, List.append_assoc]

theorem W_getD_prefix (A B : List Gate) (x : List Bool) (i : Nat) (hi : i < x.length + A.length) :
    (W (A ++ B) x).getD i false = (W A x).getD i false := by
  obtain ⟨T, hT⟩ := W_prefix A B x
  have h : i < (W A x).length := by rw [W_length]; exact hi
  rw [hT, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem W_input (A : List Gate) (x : List Bool) (i : Nat) (hi : i < x.length) :
    (W A x).getD i false = x.getD i false := by
  have := W_getD_prefix [] A x i (by simpa using hi)
  simpa [W] using this

theorem W_last (A : List Gate) (g : Gate) (x : List Bool) :
    (W (A ++ [g]) x).getD (x.length + A.length) false =
      g.op.eval (g.inputs.map fun i => (W A x).getD i false) := by
  rw [W_concat, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [W_length]), W_length]
  simp

theorem W_beyond (A : List Gate) (x : List Bool) (i : Nat) (hi : x.length + A.length ≤ i) :
    (W A x).getD i false = false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [W_length]; exact hi)]
  rfl

theorem ofFn_getD {n : Nat} (x : Fin n → Bool) (j : Nat) :
    (List.ofFn x).getD j false = if h : j < n then x ⟨j, h⟩ else false := by
  by_cases h : j < n
  · simp [h, List.getD_eq_getElem?_getD]
  · simp [h, List.getD_eq_getElem?_getD]


abbrev X (n : ℕ) := Fin n → Bool
abbrev F (n : ℕ) := X n → Bool

def Base {n : ℕ} (f : F n) : Prop := (∃ b, f = fun _ => b) ∨ ∃ i : Fin n, f = fun x => x i

def legal (op : GateOp) := op = .and ∨ op = .or ∨ op = .not

def applyGate {n : ℕ} (op : GateOp) (l : List (F n)) : F n := fun x => op.eval (l.map fun f => f x)

def Can {n : ℕ} (A : F n → Prop) (f : F n) : ℕ → Prop
  | 0 => A f
  | s+1 => A f ∨ ∃ op l, legal op ∧ (l.length ≤ 2 ∧ (op = .not → l.length ≤ 1)) ∧ (∀ v ∈ l, A v) ∧
      Can (fun v => A v ∨ v = applyGate op l) f s

theorem fromWires {n : ℕ} (gs : List Gate) (A : F n → Prop) (w : X n → List Bool)
    (hc : ∀ g ∈ gs, legal g.op ∧ g.inputs.length ≤ 2)
    (hA : ∀ i, A (fun x => (w x).getD i false)) (hw : ∃ m, ∀ x, (w x).length = m) (o : ℕ) :
    Can A (fun x => (W gs (w x)).getD o false) gs.length := by
  classical
  induction gs generalizing w A with
  | nil => exact hA o
  | cons g gs ih =>
    obtain ⟨m,hm⟩ := hw
    let ins := if g.op = .not then g.inputs.take 1 else g.inputs
    let l := ins.map fun i (x : X n) => (w x).getD i false
    let w' := fun x => w x ++ [applyGate g.op l x]
    have h (x) : W (g :: gs) (w x) = W gs (w' x) := by
      by_cases ho : g.op = .not
      · cases e : g.inputs <;> simp [W,w',l,ins,applyGate,ho,GateOp.eval,e]
      · simp [W,w',l,ins,applyGate,Function.comp_def,ho]
    simp only [h,List.length_cons]
    apply Or.inr
    refine ⟨g.op,l,(hc g (by simp)).1,by have hh := (hc g (by simp)).2; by_cases ho : g.op = .not <;> simp [l,ins,ho,hh],?_,?_⟩
    · intro v hv
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
      exact hA i
    · apply ih (A := fun v => A v ∨ v = applyGate g.op l) (w := w') (fun t ht => hc t (by simp [ht])) _ ⟨m+1,by simp [w',hm]⟩
      intro i
      by_cases hi : i = m
      · right
        subst i
        funext x
        simp [w',List.getD_eq_getElem?_getD,hm]
      · left
        convert hA i using 1
        funext x
        by_cases lt : i < m
        · simp [w',List.getD_eq_getElem?_getD,List.getElem?_append_left (by rw [hm]; exact lt : i < (w x).length)]
        · have h₁ : (w' x).length ≤ i := by simp [w',hm]; omega
          have h₂ : (w x).length ≤ i := by rw [hm]; omega
          simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_none h₁,List.getElem?_eq_none h₂]

theorem fromCircuit {n : ℕ} (C : Circuit) (h : FanInTwo C) :
    Can Base (fun x : X n => C.eval (List.ofFn x)) C.size := by
  apply fromWires C.gates Base List.ofFn (fun g hg => ⟨(h g hg).1,(h g hg).2⟩) _ ⟨n,by simp⟩
  intro i
  by_cases hi : i < n
  · exact Or.inr ⟨⟨i,hi⟩,funext (fun x => by simp [hi])⟩
  · exact Or.inl ⟨false,funext (fun x => by simp [hi])⟩

def Available {n : ℕ} (gs : List Gate) (f : F n) := (∃ b, f = fun _ => b) ∨
  ∃ i, i < n+gs.length ∧ ∀ x, (W gs (List.ofFn x)).getD i false = f x

theorem collapse {n : ℕ} (A : F n → Prop) (hC : ∀ b, A (fun _ => b))
    (op : GateOp) (ho : legal op) (l : List (F n)) (hl : l.length ≤ 2 ∧ (op = .not → l.length ≤ 1))
    (hA : ∀ f ∈ l, A f) (he : ∃ b, (fun _ => b) ∈ l) : A (applyGate op l) := by
  obtain ⟨b,hb⟩ := he
  match l with
  | [] => simp at hb
  | [u] =>
    simp only [List.mem_singleton] at hb
    subst u
    exact hC (op.eval [b])
  | [u,v] =>
    have hu := hA u (by simp)
    have hv := hA v (by simp)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    have hn : op ≠ .not := by intro h; have := hl.2 h; simp at this
    rcases hb with e | e <;> first | subst u | subst v
    all_goals rcases ho with rfl | rfl | rfl <;> cases b
    all_goals first | contradiction | (unfold applyGate; simp [GateOp.eval]; first | exact hC _ | assumption)
  | _::_::_::_ => simp at hl

theorem realize {n : ℕ} (gs : List Gate) (op : GateOp) (l : List (F n))
    (hgs : FanInTwo ⟨gs,0⟩) (ho : legal op) (hl : l.length ≤ 2 ∧ (op = .not → l.length ≤ 1))
    (hw : ∀ v ∈ l, Available gs v) : ∃ gs' : List Gate, gs'.length ≤ gs.length+1 ∧ FanInTwo ⟨gs',0⟩ ∧
      (∀ v : F n, Available gs v → Available gs' v) ∧ Available gs' (applyGate op l) := by
  classical
  by_cases he : ∃ b, (fun _ => b) ∈ l
  · exact ⟨gs,by omega,hgs,fun _ h => h,collapse _ (fun b => Or.inl ⟨b,rfl⟩) op ho l hl hw he⟩
  · have wire (v : {v // v ∈ l}) : ∃ i, i < n+gs.length ∧ ∀ x, (W gs (List.ofFn x)).getD i false = v.val x := by
      rcases hw v.val v.property with ⟨b,h⟩ | h
      · exact False.elim (he ⟨b,h ▸ v.property⟩)
      · exact h
    let g := Gate.mk op (l.attach.map fun v => (wire v).choose)
    refine ⟨gs++[g],by simp,?_,?_,?_⟩
    · intro u hu
      change u ∈ gs++[g] at hu
      rcases List.mem_append.mp hu with hu | hu
      · exact hgs u hu
      · obtain rfl := List.mem_singleton.mp hu
        exact ⟨ho,by simpa [g] using hl.1⟩
    · rintro v (h | ⟨i,hi,h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨i,by simp; omega,fun x => (W_getD_prefix gs [g] (List.ofFn x) i (by simpa using hi)).trans (h x)⟩
    · refine Or.inr ⟨n+gs.length,by simp,?_⟩
      intro x
      have h := W_last gs g (List.ofFn x)
      simp only [List.length_ofFn] at h
      rw [h]
      unfold applyGate
      congr 1
      change (l.attach.map _).map _ = _
      rw [List.map_map, ← List.attach_map_val (l := l) (f := fun v : F n => v x)]
      apply List.map_congr_left
      intro v _
      exact (wire v).choose_spec.2 x

theorem compileCan {n : ℕ} (s : ℕ) (A : F n → Prop) (f : F n) (gs : List Gate)
    (h : Can A f s) (hgs : FanInTwo ⟨gs,0⟩) (hA : ∀ v, A v → Available gs v) :
    ∃ T : List Gate, T.length ≤ gs.length+s ∧ FanInTwo ⟨T,0⟩ ∧ Available T f := by
  induction s generalizing gs A with
  | zero => exact ⟨gs,by omega,hgs,hA _ h⟩
  | succ s ih =>
    rcases h with hf | ⟨op,l,ho,hl,hm,hr⟩
    · exact ⟨gs,by omega,hgs,hA _ hf⟩
    · obtain ⟨B,lb,hb,pres,hv⟩ := realize gs op l hgs ho hl (fun v h => hA v (hm v h))
      obtain ⟨T,lt,ht,hout⟩ := ih _ B hr hb (fun v h => h.elim (fun e => pres v (hA v e)) (fun e => e ▸ hv))
      exact ⟨T,by omega,ht,hout⟩

theorem equivCan {n : ℕ} (f : F n) (s : ℕ) (nc : ∃ x y, f x ≠ f y) :
    Can Base f s → HasCircuitSize n f s := by
  intro h
  have base : ∀ v : F n, Base v → Available [] v := by
    rintro v (h | ⟨i,rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i.val,by simp,fun x => by simp [W]⟩
  obtain ⟨T,lt,hT,(⟨b,hb⟩ | ⟨i,_,ev⟩)⟩ := compileCan s _ f [] h (by simp [FanInTwo]) base
  · obtain ⟨x,y,he⟩ := nc
    simp [hb] at he
  · exact ⟨⟨T,i⟩,hT,by simpa [Circuit.size] using lt,ev⟩

theorem fixed {n : ℕ} {g : F n} {p : Fin n}
    (h : ∀ x, g (Function.update x p (!(x p))) = g x) (x : X n) (b : Bool) :
    g (Function.update x p b) = g x := by
  by_cases eq : b = x p
  · simp [eq]
  · have he : b = !(x p) := by cases b <;> cases hv : x p <;> simp_all
    exact he ▸ h x

theorem bits {n : ℕ} {g : F n} (h : ∃ x y, g x ≠ g y) :
    (∃ x, g x = true) ∧ ∃ y, g y = false := by
  obtain ⟨x,y,d⟩ := h
  cases hx : g x <;> cases hy : g y <;> simp_all <;> grind

abbrev Fn (α : Type) := α → Bool

def bin (p : Bool) {α : Type} (a b : Fn α) : Fn α :=
  fun x => if p then a x && b x else a x || b x

def Op {α : Type} (S : Set (Fn α)) (v : Fn α) : Prop :=
  (∃ a ∈ S, v = fun x => !(a x)) ∨ ∃ p a, a ∈ S ∧ ∃ b ∈ S, v = bin p a b

theorem op_mono {α : Type} {S T : Set (Fn α)} (h : S ⊆ T) {v} (hv : Op S v) : Op T v := by
  rcases hv with ⟨a,ha,rfl⟩ | ⟨p,a,ha,b,hb,rfl⟩
  · exact Or.inl ⟨a,h ha,rfl⟩
  · exact Or.inr ⟨p,a,h ha,b,h hb,rfl⟩

def Der {α : Type} (S : Set (Fn α)) (f : Fn α) : Nat → Prop
  | 0 => f ∈ S
  | k+1 => f ∈ S ∨ ∃ v, Op S v ∧ Der (insert v S) f k

theorem direct {α} {S : Set (Fn α)} {v} (h : v ∈ S) (k) : Der S v k := by
  cases k
  exact h
  exact Or.inl h

theorem extendD {α} {S T : Set (Fn α)} {f k l} (h : Der S f k) (st : S ⊆ T) (kl : k ≤ l) : Der T f l := by
  induction k generalizing S T l with
  | zero => exact direct (st h) _
  | succ k ih =>
    rcases h with hf | ⟨v,op,tail⟩
    · exact direct (st hf) _
    · cases l with
      | zero => omega
      | succ l => exact Or.inr ⟨v,op_mono st op,ih tail (Set.insert_subset_insert st) (by omega)⟩


theorem transport {α β : Type} (R : α → β → Prop) {S : Set (Fn α)} {T : Set (Fn β)} {f k}
    (h : Der S f k) (m : ∀ v ∈ S, ∃ w ∈ T, ∀ x y, R x y → v x = w y) :
    ∃ g, Der T g k ∧ ∀ x y, R x y → f x = g y := by
  induction k generalizing S T with
  | zero =>
    obtain ⟨g,hg,e⟩ := m f h
    exact ⟨g,hg,e⟩
  | succ k ih =>
    rcases h with hf | ⟨v,op,tail⟩
    · obtain ⟨g,hg,e⟩ := m f hf
      exact ⟨g,Or.inl hg,e⟩
    · have step : ∃ w, Op T w ∧ ∀ x y, R x y → v x = w y := by
        rcases op with ⟨a,ha,rfl⟩ | ⟨p,a,ha,b,hb,rfl⟩
        · obtain ⟨a',ha',ea⟩ := m _ ha
          exact ⟨_,Or.inl ⟨_,ha',rfl⟩,fun x y h => congrArg Bool.not (ea x y h)⟩
        · obtain ⟨a',ha',ea⟩ := m _ ha
          obtain ⟨b',hb',eb⟩ := m _ hb
          exact ⟨_,Or.inr ⟨p,_,ha',_,hb',rfl⟩,fun x y h => by simp [bin,ea x y h,eb x y h]⟩
      obtain ⟨w,hw,ew⟩ := step
      obtain ⟨g,hg,e⟩ := ih tail (T := insert w T) (by
        rintro t (rfl | ht)
        · exact ⟨_,Set.mem_insert ..,ew⟩
        · obtain ⟨u,hu,e⟩ := m _ ht
          exact ⟨_,Set.mem_insert_of_mem _ hu,e⟩)
      exact ⟨g,Or.inr ⟨_,hw,hg⟩,e⟩

theorem appendOp {α} {S : Set (Fn α)} {f k} (h : Der S f k) (op : Bool) {a} (ha : a ∈ S) :
    Der S (bin op a f) (k+1) := by
  induction k generalizing S with
  | zero => exact Or.inr ⟨_,Or.inr ⟨op,a,ha,f,h,rfl⟩,Set.mem_insert ..⟩
  | succ k ih =>
    rcases h with hf | ⟨v,hv,ht⟩
    · exact Or.inr ⟨_,Or.inr ⟨op,a,ha,f,hf,rfl⟩,Or.inl (Set.mem_insert ..)⟩
    · exact Or.inr ⟨v,hv,ih ht (Set.mem_insert_of_mem _ ha)⟩


def atWire {α : Type} (w : α → List Bool) (i : ℕ) : Fn α :=
  fun x => (w x).getD i false

theorem gate_step {α : Type} (w : α → List Bool) (S : Set (Fn α))
    (hc : ∀ b : Bool, (fun _ => b) ∈ S) (hw : ∀ i, atWire w i ∈ S) (g : Gate)
    (hop : g.op ∈ ({GateOp.and, .or, .not} : Set GateOp)) (hlen : g.inputs.length ≤ 2) :
    Op S (fun x => g.op.eval (g.inputs.map (fun i => (w x).getD i false))) := by
  obtain ⟨op,ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  change op = _ ∨ op = _ ∨ op = _ at hop
  change ins.length ≤ 2 at hlen
  have same (a : Fn α) (ha : a ∈ S) : Op S a :=
    Or.inr ⟨true,a,ha,a,ha,by funext x; simp [bin]⟩
  rcases ins with _ | ⟨i,_ | ⟨j,_ | ⟨t,l⟩⟩⟩
  · rcases hop with rfl | rfl | rfl <;> apply same <;> exact hc _
  · rcases hop with rfl | rfl | rfl
    · apply same; convert hw i using 1; funext x; simp [GateOp.eval, atWire]
    · apply same; convert hw i using 1; funext x; simp [GateOp.eval, atWire]
    · exact Or.inl ⟨_,hw i,rfl⟩
  · rcases hop with rfl | rfl | rfl
    · exact Or.inr ⟨true,_,hw i,_,hw j,by funext x; simp [bin, GateOp.eval, atWire]⟩
    · exact Or.inr ⟨false,_,hw i,_,hw j,by funext x; simp [bin, GateOp.eval, atWire]⟩
    · exact Or.inl ⟨_,hw i,rfl⟩
  · simp at hlen

def execute (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun v g => v ++ [g.op.eval (g.inputs.map fun i => v.getD i false)]) w

theorem simulate {α : Type} (gs : List Gate) (hgs : FanInTwo ⟨gs,0⟩)
    (w : α → List Bool) (d : ℕ) (hl : ∀ x, (w x).length = d)
    (S : Set (Fn α)) (f : Fn α) (hc : ∀ b : Bool, (fun _ => b) ∈ S)
    (hw : ∀ i, atWire w i ∈ S)
    (ho : f ∈ Set.range (atWire (fun x => execute gs (w x)))) :
    Der S f gs.length := by
  induction gs generalizing w d S with
  | nil =>
    obtain ⟨i,rfl⟩ := ho
    exact hw i
  | cons g gs ih =>
    let v : Fn α := fun x => g.op.eval (g.inputs.map fun i => (w x).getD i false)
    let w' := fun x => w x ++ [v x]
    have h := hgs g (by simp)
    refine Or.inr ⟨v,gate_step w S hc hw g h.1 h.2,ih (fun t ht => hgs t (List.mem_cons_of_mem _ ht))
      w' (d+1) (fun x => by simp [w',hl]) _ (fun b => Set.mem_insert_of_mem _ (hc b)) ?_ ho⟩
    intro i
    by_cases he : i = d
    · subst i
      left
      funext x
      simp [atWire,w',List.getD_eq_getElem?_getD,hl]
    · right
      convert hw i using 1
      funext x
      by_cases hi : i < d
      · simp [atWire,w',List.getD_eq_getElem?_getD,List.getElem?_append,hl,hi]
      · have hi' : d < i := by omega
        simp [atWire,w',List.getD_eq_getElem?_getD,List.getElem?_eq_none (by simp [w',hl]; omega : (w' x).length ≤ i),hl,hi]

def initial (n : Nat) : Set (Fn (X n)) := {v | Base v}

theorem origDer {n s} {f : F n} (h : HasCircuitSize n f s) : Der (initial n) f s := by
  obtain ⟨C,hf,hl,ev⟩ := h
  apply extendD (k := C.size) (S := initial n) _ (fun _ e => e) hl
  apply simulate C.gates hf List.ofFn n (by simp) (initial n) f (fun b => Or.inl ⟨b,rfl⟩)
  · intro i
    by_cases hi : i < n
    · exact Or.inr ⟨⟨i,hi⟩,funext (fun x => by simp [atWire,hi])⟩
    · exact Or.inl ⟨false,funext (fun x => by simp [atWire,hi])⟩
  · exact ⟨C.output,funext ev⟩

theorem toCan {n} {S : Set (F n)} {f k} (h : Der S f k) : Can (fun v => v ∈ S) f k := by
  induction k generalizing S with
  | zero => exact h
  | succ k ih =>
    rcases h with hf | ⟨v,hv,ht⟩
    · exact Or.inl hf
    · have step (op l) (hop : legal op) (hl : l.length ≤ 2 ∧ (op = .not → l.length ≤ 1))
          (hm : ∀ w ∈ l, w ∈ S) (eq : applyGate op l = v) : Can (fun v => v ∈ S) f (k+1) := by
        refine Or.inr ⟨op,l,hop,hl,hm,ih (S := {w | w ∈ S ∨ w = applyGate op l}) (extendD ht ?_ (by rfl))⟩
        rintro w (rfl | hw)
        exact Or.inr eq.symm
        exact Or.inl hw
      rcases hv with ⟨a,ha,rfl⟩ | ⟨p,a,ha,b,hb,rfl⟩
      · exact step .not [a] (Or.inr (Or.inr rfl)) (by simp) (by simpa) rfl
      · cases p
        · exact step .or [a,b] (Or.inr (Or.inl rfl)) (by simp) (by simp [ha,hb])
            (by funext x; simp [applyGate,GateOp.eval,bin])
        · exact step .and [a,b] (Or.inl rfl) (by simp) (by simp [ha,hb])
            (by funext x; simp [applyGate,GateOp.eval,bin])


def Rch {α : Type} (S : Set (Fn α)) (P : Set (Fn α) → Prop) : Nat → Prop
  | 0 => P S
  | k+1 => P S ∨ ∃ v, Op S v ∧ Rch (insert v S) P k


def active (g : Gate) : List Nat :=
  GateOp.casesOn (motive := fun _ => List Nat) g.op g.inputs g.inputs (g.inputs.take 1)
    (fun _ => g.inputs) g.inputs

def val (g : Gate) (w : List Bool) := g.op.eval (g.inputs.map fun i => w.getD i false)

theorem val_congr (g : Gate) (x z : List Bool)
    (h : ∀ i ∈ active g, x.getD i false = z.getD i false) : val g x = val g z := by
  rcases g with ⟨op, l⟩
  cases op <;> unfold val <;> try (congr 1; apply List.map_congr_left; exact h)
  cases l with
  | nil => rfl
  | cons i l =>
    have hi := h i (by simp [active])
    simpa [val, GateOp.eval] using congrArg Bool.not hi

theorem upd {n : Nat} (x : Fin n → Bool) (y : Fin n) (b : Bool) (i : Nat) (hi : i ≠ y.val) :
    (List.ofFn (Function.update x y b)).getD i false = (List.ofFn x).getD i false := by
  by_cases h : i < n
  · simp [List.getD_eq_getElem?_getD, h, Function.update_of_ne, Fin.ext_iff, hi]
  · simp [List.getD_eq_getElem?_getD, h]

theorem gate_split {gs : List Gate} {j : Nat} {g : Gate} (h : gs[j]? = some g) :
    ∃ A B, gs = A ++ g :: B ∧ A.length = j := by
  induction gs generalizing j with
  | nil => simp at h
  | cons a gs ih =>
    cases j with
    | zero =>
      simp at h
      exact ⟨[], gs, by simp [h], rfl⟩
    | succ j =>
      obtain ⟨A, B, he, hl⟩ := ih (by simpa using h : gs[j]? = some g)
      exact ⟨a :: A, B, by simp [he], by simp [hl]⟩

theorem idx_gate {gs A B : List Gate} {g : Gate} (he : gs = A ++ g :: B) :
    gs[A.length]? = some g := by
  simp [he]

theorem W_cons (g : Gate) (gs : List Gate) (x : List Bool) :
    W (g :: gs) x = W gs (x ++ [val g x]) := rfl

theorem W_append (A B : List Gate) (x : List Bool) : W (A ++ B) x = W B (W A x) := by
  simp [W, List.foldl_append]

theorem getD_snoc (x : List Bool) (v : Bool) (i : Nat) :
    (x ++ [v]).getD i false = if i < x.length then x.getD i false else if i = x.length then v else false := by
  by_cases h1 : i < x.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h1, h1]
  · by_cases h2 : i = x.length
    · subst h2
      simp [List.getD_eq_getElem?_getD]
    · have h3 : x.length < i := by omega
      have e : (x ++ [v])[i]? = none := List.getElem?_eq_none (by simp; omega)
      simp [List.getD_eq_getElem?_getD, e, h1, h2]

theorem indK (κ : Nat → Prop) (gs : List Gate) (x z : List Bool) (hlen : x.length = z.length)
    (hκ : ∀ i, κ i → i < x.length)
    (hin : ∀ i, ¬ κ i → x.getD i false = z.getD i false)
    (hg : ∀ g ∈ gs, ∀ i ∈ active g, ¬ κ i) :
    ∀ i, ¬ κ i → (W gs x).getD i false = (W gs z).getD i false := by
  induction gs generalizing x z with
  | nil => exact hin
  | cons g gs ih =>
    have hv : val g x = val g z :=
      val_congr g x z (fun i hi => hin i (hg g (by simp) i hi))
    rw [W_cons, W_cons]
    apply ih
    · simp [hlen]
    · intro i hi
      have := hκ i hi
      simp
      omega
    · intro i hi
      rw [getD_snoc, getD_snoc, hv, hlen, hin i hi]
    · exact fun t ht => hg t (List.mem_cons_of_mem _ ht)

theorem red {α : Type} (w : α → List Bool) (S : Set (Fn α))
    (hc : ∀ b : Bool, (fun _ => b) ∈ S) (hw : ∀ i, atWire w i ∈ S) (g : Gate)
    (hop : g.op ∈ ({GateOp.and, .or, .not} : Set GateOp)) (hlen : g.inputs.length ≤ 2)
    (i : Nat) (hi : i ∈ active g) (b : Bool) (hb : atWire w i = fun _ => b) :
    (fun x => val g (w x)) ∈ S := by
  obtain ⟨op,ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  change op = _ ∨ op = _ ∨ op = _ at hop
  change ins.length ≤ 2 at hlen
  have hbx : ∀ x, (w x)[i]?.getD false = b := fun x => by
    simpa [atWire, List.getD_eq_getElem?_getD] using congrFun hb x
  rcases ins with _ | ⟨a,_ | ⟨c,_ | ⟨t,l⟩⟩⟩
  · rcases hop with rfl | rfl | rfl <;> simp [active] at hi
  · rcases hop with rfl | rfl | rfl
    · convert hw a using 1; funext x; simp [val, GateOp.eval, atWire]
    · convert hw a using 1; funext x; simp [val, GateOp.eval, atWire]
    · have e : i = a := by simpa [active] using hi
      subst e
      convert hc (!b) using 1
      funext x
      simp [val, GateOp.eval, hbx x]
  · rcases hop with rfl | rfl | rfl
    · have e : i = a ∨ i = c := by simpa [active] using hi
      rcases e with rfl | rfl
      · cases b
        · convert hc false using 1; funext x; simp [val, GateOp.eval, hbx x]
        · convert hw c using 1; funext x; simp [val, GateOp.eval, hbx x, atWire]
      · cases b
        · convert hc false using 1; funext x; simp [val, GateOp.eval, hbx x]
        · convert hw a using 1; funext x; simp [val, GateOp.eval, hbx x, atWire]
    · have e : i = a ∨ i = c := by simpa [active] using hi
      rcases e with rfl | rfl
      · cases b
        · convert hw c using 1; funext x; simp [val, GateOp.eval, hbx x, atWire]
        · convert hc true using 1; funext x; simp [val, GateOp.eval, hbx x]
      · cases b
        · convert hw a using 1; funext x; simp [val, GateOp.eval, hbx x, atWire]
        · convert hc true using 1; funext x; simp [val, GateOp.eval, hbx x]
    · have e : i = a := by simpa [active] using hi
      subst e
      convert hc (!b) using 1
      funext x
      simp [val, GateOp.eval, hbx x]
  · simp at hlen

theorem leR {α : Type} {S : Set (Fn α)} {P : Set (Fn α) → Prop} {k l}
    (h : Rch S P k) (kl : k ≤ l) : Rch S P l := by
  induction k generalizing S l with
  | zero =>
    cases l with
    | zero => exact h
    | succ l => exact Or.inl h
  | succ k ih =>
    cases l with
    | zero => omega
    | succ l =>
      rcases h with hP | ⟨v,op,tail⟩
      · exact Or.inl hP
      · exact Or.inr ⟨v,op,ih tail (by omega)⟩

theorem compR {α : Type} {S : Set (Fn α)} {P : Set (Fn α) → Prop} {k1 k2}
    (h : Rch S (fun U => Rch U P k2) k1) : Rch S P (k1 + k2) := by
  induction k1 generalizing S with
  | zero => exact leR h (by omega)
  | succ k ih =>
    rcases h with hP | ⟨v,op,tail⟩
    · exact leR hP (by omega)
    · have e : k + 1 + k2 = (k + k2) + 1 := by omega
      rw [e]
      exact Or.inr ⟨v,op,ih tail⟩

theorem derR {α : Type} {S : Set (Fn α)} {f : Fn α} {k} (h : Rch S (fun U => f ∈ U) k) :
    Der S f k := by
  induction k generalizing S with
  | zero => exact h
  | succ k ih =>
    rcases h with hP | ⟨v,op,tail⟩
    · exact Or.inl hP
    · exact Or.inr ⟨v,op,ih tail⟩

theorem simK {α : Type} (κ : Nat → Prop) (q : Gate → Bool)
    (hq : ∀ g, q g = true → ∃ i ∈ active g, κ i)
    (gs : List Gate) (hgs : FanInTwo ⟨gs,0⟩)
    (w : α → List Bool) (d : ℕ) (hl : ∀ x, (w x).length = d)
    (S : Set (Fn α)) (P : Set (Fn α) → Prop) (hc : ∀ b : Bool, (fun _ => b) ∈ S)
    (hw : ∀ i, atWire w i ∈ S)
    (hκ : ∀ i, κ i → i < d ∧ ∃ b : Bool, atWire w i = fun _ => b)
    (hP : ∀ U : Set (Fn α), S ⊆ U → (∀ i, atWire (fun x => W gs (w x)) i ∈ U) → P U) :
    Rch S P (gs.length - gs.countP q) := by
  induction gs generalizing w d S with
  | nil => exact hP S (fun _ e => e) hw
  | cons g gs ih =>
    let v : Fn α := fun x => val g (w x)
    let w' := fun x => w x ++ [v x]
    have h := hgs g (by simp)
    have hgs' : FanInTwo ⟨gs,0⟩ := fun t ht => hgs t (List.mem_cons_of_mem _ ht)
    have hl' : ∀ x, (w' x).length = d + 1 := fun x => by simp [w',hl]
    have hκ' : ∀ i, κ i → i < d + 1 ∧ ∃ b : Bool, atWire w' i = fun _ => b := by
      intro i hi
      obtain ⟨hid,b,hb⟩ := hκ i hi
      refine ⟨by omega,b,funext fun x => ?_⟩
      have := congrFun hb x
      simp only [atWire] at this
      simp only [atWire, w', getD_snoc, hl x, hid, ite_true, this]
    have hle := List.countP_le_length (p := q) (l := gs)
    have wires : ∀ T : Set (Fn α), v ∈ T → (∀ i, atWire w i ∈ T) → (∀ b : Bool, (fun _ => b) ∈ T) →
        ∀ i, atWire w' i ∈ T := by
      intro T hv hT hcT i
      by_cases h1 : i < d
      · convert hT i using 1
        funext x
        simp only [atWire, w', getD_snoc, hl x, h1, ite_true]
      · by_cases h2 : i = d
        · subst h2
          convert hv using 1
          funext x
          simp [atWire, w', hl x]
        · convert hcT false using 1
          funext x
          simp only [atWire, w', getD_snoc, hl x, h1, h2, ite_false]
    by_cases hqg : q g = true
    · obtain ⟨i,hi,hki⟩ := hq g hqg
      obtain ⟨_,b,hb⟩ := hκ i hki
      have hv : v ∈ S := red w S hc hw g h.1 h.2 i hi b hb
      have e : (g :: gs).length - (g :: gs).countP q = gs.length - gs.countP q := by
        simp [hqg]
      rw [e]
      exact ih hgs' w' (d+1) hl' S hc (wires S hv hw hc) hκ' hP
    · have e : (g :: gs).length - (g :: gs).countP q = (gs.length - gs.countP q) + 1 := by
        simp [hqg]
        omega
      rw [e]
      refine Or.inr ⟨v,gate_step w S hc hw g h.1 h.2,
        ih hgs' w' (d+1) hl' (insert v S) (fun b => Set.mem_insert_of_mem _ (hc b))
          (wires _ (Set.mem_insert ..) (fun i => Set.mem_insert_of_mem _ (hw i))
            (fun b => Set.mem_insert_of_mem _ (hc b))) hκ'
          (fun U hU hwU => hP U (fun _ e => hU (Set.mem_insert_of_mem _ e)) hwU)⟩

theorem zcLow (p : Nat → Bool) (q : Gate → Bool) (A : List Gate) (k : Nat)
    (h : ∀ i, k ≤ i → i < k + A.length → p i = false) :
    (A.zipIdx k).countP (fun t => p t.2 && q t.1) = 0 := by
  induction A generalizing k with
  | nil => simp
  | cons a A ih =>
    rw [List.zipIdx_cons, List.countP_cons, ih (k+1) (fun i h1 h2 => h i (by omega) (by simp; omega))]
    simp [h k (le_refl k) (by simp)]

theorem zcHigh (p : Nat → Bool) (q : Gate → Bool) (A : List Gate) (k : Nat)
    (h : ∀ i, k ≤ i → p i = true) :
    (A.zipIdx k).countP (fun t => p t.2 && q t.1) = A.countP q := by
  induction A generalizing k with
  | nil => simp
  | cons a A ih =>
    rw [List.zipIdx_cons, List.countP_cons, List.countP_cons, ih (k+1) (fun i h1 => h i (by omega))]
    simp [h k (le_refl k)]

theorem split1 (q : Gate → Bool) (T : List Gate) (h : T.countP q = 1) :
    ∃ T1 gk T2, T = T1 ++ gk :: T2 ∧ q gk = true ∧ T1.countP q = 0 ∧ T2.countP q = 0 := by
  induction T with
  | nil => simp at h
  | cons g T ih =>
    by_cases hg : q g = true
    · refine ⟨[],g,T,rfl,hg,by simp,?_⟩
      simpa [List.countP_cons, hg] using h
    · have h' : T.countP q = 1 := by simpa [List.countP_cons, hg] using h
      obtain ⟨T1,gk,T2,e,hk,c1,c2⟩ := ih h'
      exact ⟨g :: T1,gk,T2,by simp [e],hk,by simp [hg, c1],c2⟩


theorem W_snoc (A : List Gate) (g : Gate) (x : List Bool) :
    W (A ++ [g]) x = W A x ++ [val g (W A x)] := W_concat A g x

theorem W_mid (A : List Gate) (g : Gate) (B : List Gate) (x : List Bool) :
    W (A ++ g :: B) x = W B (W A x ++ [val g (W A x)]) := by
  rw [W_append, W_cons]

theorem stageK {α : Type} (κ : Nat → Prop) (q : Gate → Bool)
    (hq : ∀ g, q g = true → ∃ i ∈ active g, κ i)
    (gs : List Gate) (hgs : FanInTwo ⟨gs,0⟩)
    (w : α → List Bool) (d : ℕ) (hl : ∀ x, (w x).length = d) (c : Bool)
    (S : Set (Fn α)) (P : Set (Fn α) → Prop) (hc : ∀ b : Bool, (fun _ => b) ∈ S)
    (hw : ∀ i, atWire w i ∈ S)
    (hκ : ∀ i, κ i → i = d ∨ (i < d ∧ ∃ b : Bool, atWire w i = fun _ => b))
    (hP : ∀ U : Set (Fn α), S ⊆ U → (∀ i, atWire (fun x => W gs (w x ++ [c])) i ∈ U) → P U) :
    Rch S P (gs.length - gs.countP q) := by
  apply simK κ q hq gs hgs (fun x => w x ++ [c]) (d+1) (fun x => by simp [hl]) S P hc _ _ hP
  · intro i
    by_cases h1 : i < d
    · convert hw i using 1
      funext x
      simp only [atWire, getD_snoc, hl x, h1, ite_true]
    · by_cases h2 : i = d
      · subst h2
        convert hc c using 1
        funext x
        simp [atWire, hl x]
      · convert hc false using 1
        funext x
        simp only [atWire, getD_snoc, hl x, h1, h2, ite_false]
  · intro i hi
    rcases hκ i hi with rfl | ⟨hid,b,hb⟩
    · exact ⟨by omega,c,funext fun x => by simp [atWire, hl x]⟩
    · refine ⟨by omega,b,funext fun x => ?_⟩
      have := congrFun hb x
      simp only [atWire] at this
      simp only [atWire, getD_snoc, hl x, hid, ite_true, this]

theorem countSplit (p : Nat → Bool) (q : Gate → Bool) (A T : List Gate)
    (h1 : ∀ i, i < A.length → p i = false) (h2 : ∀ i, A.length ≤ i → p i = true) :
    ((A ++ T).zipIdx).countP (fun t => p t.2 && q t.1) = T.countP q := by
  rw [List.zipIdx_append, List.countP_append,
    zcLow p q A 0 (by intro i _ hi; exact h1 i (by omega)),
    zcHigh p q T _ (by intro i hi; exact h2 i (by omega))]
  simp

theorem noRead (T : List Gate) (i0 : Nat) (h : T.countP (fun t => (active t).contains i0) = 0) :
    ∀ t ∈ T, ∀ i ∈ active t, i ≠ i0 := by
  intro t ht i hi e
  subst e
  have := List.countP_eq_zero.1 h t ht
  simp at this
  exact this hi

theorem constRead (g : Gate) (hop : g.op ∈ ({GateOp.and, .or, .not} : Set GateOp))
    (hlen : g.inputs.length ≤ 2) (i : Nat) (hi : i ∈ active g)
    (ngood : ¬ ∃ v, g = ⟨GateOp.and,[i,v]⟩ ∨ g = ⟨GateOp.and,[v,i]⟩) :
    ∃ c : Bool, ∀ wl : List Bool, wl.getD i false = true → val g wl = c := by
  obtain ⟨op,ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  change op = _ ∨ op = _ ∨ op = _ at hop
  change ins.length ≤ 2 at hlen
  have key : ∀ wl : List Bool, wl.getD i false = true → wl[i]?.getD false = true := fun wl h => by
    simpa [List.getD_eq_getElem?_getD] using h
  rcases ins with _ | ⟨a,_ | ⟨c,_ | ⟨t,l⟩⟩⟩
  · rcases hop with rfl | rfl | rfl <;> simp [active] at hi
  · rcases hop with rfl | rfl | rfl
    · have e : i = a := by simpa [active] using hi
      subst e
      exact ⟨true,fun wl h => by simp [val, GateOp.eval, key wl h]⟩
    · have e : i = a := by simpa [active] using hi
      subst e
      exact ⟨true,fun wl h => by simp [val, GateOp.eval, key wl h]⟩
    · have e : i = a := by simpa [active] using hi
      subst e
      exact ⟨false,fun wl h => by simp [val, GateOp.eval, key wl h]⟩
  · rcases hop with rfl | rfl | rfl
    · have e : i = a ∨ i = c := by simpa [active] using hi
      rcases e with rfl | rfl
      · exact (ngood ⟨c,Or.inl rfl⟩).elim
      · exact (ngood ⟨a,Or.inr rfl⟩).elim
    · have e : i = a ∨ i = c := by simpa [active] using hi
      rcases e with rfl | rfl
      · exact ⟨true,fun wl h => by simp [val, GateOp.eval, key wl h]⟩
      · exact ⟨true,fun wl h => by simp [val, GateOp.eval, key wl h]⟩
    · have e : i = a := by simpa [active] using hi
      subst e
      exact ⟨false,fun wl h => by simp [val, GateOp.eval, key wl h]⟩
  · simp at hlen


theorem indY {n : ℕ} (y : Fin n) (gs : List Gate) (x : X n) (b : Bool)
    (h0 : gs.countP (fun t => (active t).contains y.val) = 0) (i : ℕ) (hi : i ≠ y.val) :
    (W gs (List.ofFn (Function.update x y b))).getD i false = (W gs (List.ofFn x)).getD i false :=
  indK (fun i => i = y.val) gs _ _ (by simp) (by rintro i rfl; simp)
    (fun i hi => upd x y b i hi) (fun t ht i hi => noRead gs y.val h0 t ht i hi) i hi

theorem oneCore {n : ℕ} (y : Fin n) (g : F n) (s : ℕ) (pb : Bool) (nc : ∃ x x', g x ≠ g x')
    (hy : ∀ x, g (Function.update x y (!(x y))) = g x) :
    HasCircuitSize n (bin pb (fun x : X n => x y) g) (s + 1) ↔ HasCircuitSize n g s := by
  have ncf : ∃ x x', bin pb (fun x : X n => x y) g x ≠ bin pb (fun x : X n => x y) g x' := by
    obtain ⟨x1,x2,h⟩ := nc
    refine ⟨Function.update x1 y pb,Function.update x2 y pb,?_⟩
    cases pb <;> simpa [bin, fixed hy] using h
  constructor
  · rintro ⟨C,hC,hsz,hev⟩
    apply equivCan g s nc
    apply toCan (S := initial n)
    have hev' : ∀ x : X n, (W C.gates (List.ofFn x)).getD C.output false =
        bin pb (fun x : X n => x y) g x := hev
    have key : ∀ x, g x = (W C.gates (List.ofFn (Function.update x y pb))).getD C.output false := by
      intro x
      rw [hev']
      cases pb <;> simp [bin, fixed hy]
    by_cases h0 : C.gates.countP (fun t => (active t).contains y.val) = 0
    · exfalso
      obtain ⟨x1,x2,h⟩ := nc
      apply h
      by_cases ho : C.output = y.val
      · have e : ∀ x, g x = pb := fun x => by
          rw [key x, ho, W_input _ _ _ (by simp), ofFn_getD]
          simp
        rw [e x1, e x2]
      · have e : ∀ x, g x = !pb := fun x => by
          have h1 := key (Function.update x y (!pb))
          rw [fixed hy, indY y C.gates _ pb h0 C.output ho, hev'] at h1
          rw [h1]
          cases pb <;> simp [bin]
        rw [e x1, e x2]
    · have hle := List.countP_le_length (p := fun t => (active t).contains y.val) (l := C.gates)
      have hR := simK (α := X n) (fun i => i = y.val) (fun t => (active t).contains y.val)
        (fun t ht => ⟨y.val,by simpa using ht,rfl⟩) C.gates hC
        (fun x => List.ofFn (Function.update x y pb)) n (by simp) (initial n) (fun U => g ∈ U)
        (fun b => Or.inl ⟨b,rfl⟩)
        (by
          intro i
          by_cases hi : i < n
          · by_cases hiy : (⟨i,hi⟩ : Fin n) = y
            · exact Or.inl ⟨pb,funext fun x => by simp [atWire, hi, hiy]⟩
            · exact Or.inr ⟨⟨i,hi⟩,funext fun x => by simp [atWire, hi, Function.update_of_ne hiy]⟩
          · exact Or.inl ⟨false,funext fun x => by simp [atWire, hi]⟩)
        (by
          rintro i rfl
          exact ⟨y.2,pb,funext fun x => by simp [atWire]⟩)
        (fun U _ hU => by
          convert hU C.output using 1
          funext x
          exact key x)
      simp only [Circuit.size] at hsz
      exact extendD (derR hR) (fun _ e => e) (by omega)
  · intro h
    have d := appendOp (origDer h) pb (a := fun x : X n => x y) (Or.inr ⟨y,rfl⟩)
    exact equivCan _ (s + 1) ncf (toCan d)

theorem hcsMono {n : ℕ} {f : F n} {s t : ℕ} (h : HasCircuitSize n f s) (st : s ≤ t) :
    HasCircuitSize n f t := by
  obtain ⟨C,hC,hs,he⟩ := h
  exact ⟨C,hC,by omega,he⟩

theorem small {n : ℕ} (f : F n) (C : Circuit) (ncf : ∃ x x', f x ≠ f x')
    (hmin : IsMinimalCircuit n C) (hfun : circuitFun n C = f) (k : ℕ) (hk : k < C.gates.length)
    (d : Der (initial n) f k) : False := by
  obtain ⟨D,hD,hsz,hevD⟩ := equivCan f _ ncf (toCan d)
  have hle := hmin.2 D hD (by rw [hfun]; exact funext hevD)
  simp only [Circuit.size] at hle hsz
  omega

theorem inWires (n : ℕ) : ∀ i, atWire (fun x : X n => List.ofFn x) i ∈ initial n := by
  intro i
  by_cases hi : i < n
  · exact Or.inr ⟨⟨i,hi⟩,funext (fun x => by simp [atWire,hi])⟩
  · exact Or.inl ⟨false,funext (fun x => by simp [atWire,hi])⟩

theorem snocWires {α : Type} (w : α → List Bool) (d : ℕ) (hl : ∀ x, (w x).length = d) (v : Fn α)
    (T : Set (Fn α)) (hv : v ∈ T) (hT : ∀ i, atWire w i ∈ T) (hcT : (fun _ => false) ∈ T) :
    ∀ i, atWire (fun x => w x ++ [v x]) i ∈ T := by
  intro i
  by_cases h1 : i < d
  · convert hT i using 1
    funext x
    simp only [atWire, getD_snoc, hl x, h1, ite_true]
  · by_cases h2 : i = d
    · subst h2
      convert hv using 1
      funext x
      simp [atWire, hl x]
    · convert hcT using 1
      funext x
      simp only [atWire, getD_snoc, hl x, h1, h2, ite_false]

theorem runR {α : Type} (gs : List Gate) (hgs : FanInTwo ⟨gs,0⟩)
    (w : α → List Bool) (d : ℕ) (hl : ∀ x, (w x).length = d)
    (S : Set (Fn α)) (P : Set (Fn α) → Prop) (hc : ∀ b : Bool, (fun _ => b) ∈ S)
    (hw : ∀ i, atWire w i ∈ S)
    (hP : ∀ U : Set (Fn α), S ⊆ U → (∀ i, atWire (fun x => W gs (w x)) i ∈ U) → P U) :
    Rch S P gs.length := by
  have h := simK (fun _ => False) (fun _ => false) (by simp) gs hgs w d hl S P hc hw (by simp) hP
  simpa using h

theorem noFree {n : ℕ} (f : F n) (C : Circuit) (ncf : ∃ x x', f x ≠ f x')
    (hmin : IsMinimalCircuit n C) (hfun : circuitFun n C = f) (A : List Gate) (g : Gate)
    (B : List Gate) (hs : C.gates = A ++ g :: B)
    (hfree : ∀ U : Set (Fn (X n)), (∀ b : Bool, (fun _ => b) ∈ U) →
      (∀ i, atWire (fun x : X n => W A (List.ofFn x)) i ∈ U) →
      (fun x : X n => val g (W A (List.ofFn x))) ∈ U) : False := by
  have hFT : ∀ t ∈ C.gates, t.op ∈ ({GateOp.and, .or, .not} : Set GateOp) ∧ t.inputs.length ≤ 2 :=
    fun t ht => hmin.1 t ht
  have FA : FanInTwo ⟨A,0⟩ := fun t ht => hFT t (by rw [hs]; simp; tauto)
  have FB : FanInTwo ⟨B,0⟩ := fun t ht => hFT t (by rw [hs]; simp; tauto)
  have hev : ∀ x : X n, (W C.gates (List.ofFn x)).getD C.output false = f x :=
    fun x => congrFun hfun x
  have consts : ∀ b : Bool, (fun _ : X n => b) ∈ initial n := fun b => Or.inl ⟨b,rfl⟩
  have r : Rch (initial n) (fun U => Rch U (fun U' => f ∈ U') B.length) A.length :=
    runR A FA (fun x : X n => List.ofFn x) n (by simp) (initial n) _ consts (inWires n)
      (fun U hU hwU =>
        runR B FB (fun x : X n => W A (List.ofFn x) ++ [val g (W A (List.ofFn x))]) (n + A.length + 1)
          (fun x => by simp [W_length]) U _ (fun b => hU (consts b))
          (snocWires (fun x : X n => W A (List.ofFn x)) (n + A.length) (fun x => by simp [W_length])
            (fun x => val g (W A (List.ofFn x))) U (hfree U (fun b => hU (consts b)) hwU) hwU
            (hU (consts false)))
          (fun U' _ hwU' => by
            convert hwU' C.output using 1
            funext x
            simp only [atWire]
            rw [← hev x, hs, W_mid]))
  have d := derR (compR r)
  exact small f C ncf hmin hfun _ (by rw [hs]; simp) d



theorem cntRange (p : Nat → Bool) (d m : ℕ) (Z : Finset ℕ)
    (hZ : ∀ i ∈ Z, d ≤ i ∧ i < d + m ∧ p i = true) :
    Z.card ≤ (List.range' d m).countP p := by
  have hsub : Z ⊆ ((List.range' d m).filter p).toFinset := by
    intro i hi
    obtain ⟨h1,h2,h3⟩ := hZ i hi
    simp [List.mem_range', h3]
    exact ⟨i - d, by omega, by omega⟩
  have h := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup ((List.nodup_range' (step := 1) (by omega)).filter _)] at h
  rw [List.countP_eq_length_filter]
  exact h

theorem simFree {α : Type} (p : Nat → Bool)
    (gs : List Gate) (hgs : FanInTwo ⟨gs,0⟩)
    (w : α → List Bool) (d : ℕ) (hl : ∀ x, (w x).length = d)
    (S : Set (Fn α)) (P : Set (Fn α) → Prop) (hc : ∀ b : Bool, (fun _ => b) ∈ S)
    (hw : ∀ i, atWire w i ∈ S)
    (hp : ∀ i, d ≤ i → i < d + gs.length → p i = true → ∀ U : Set (Fn α),
      (∀ b : Bool, (fun _ => b) ∈ U) → (∀ i', i' < i → atWire (fun x => W gs (w x)) i' ∈ U) →
      atWire (fun x => W gs (w x)) i ∈ U)
    (hP : ∀ U : Set (Fn α), S ⊆ U → (∀ i, atWire (fun x => W gs (w x)) i ∈ U) → P U) :
    Rch S P (gs.length - (List.range' d gs.length).countP p) := by
  induction gs generalizing w d S with
  | nil => exact hP S (fun _ e => e) hw
  | cons g gs ih =>
    let v : Fn α := fun x => val g (w x)
    let w' := fun x => w x ++ [v x]
    have h := hgs g (by simp)
    have hgs' : FanInTwo ⟨gs,0⟩ := fun t ht => hgs t (List.mem_cons_of_mem _ ht)
    have hl' : ∀ x, (w' x).length = d + 1 := fun x => by simp [w',hl]
    have hle : (List.range' (d+1) gs.length).countP p ≤ gs.length := by
      have := List.countP_le_length (p := p) (l := List.range' (d+1) gs.length)
      simpa using this
    have hp' : ∀ i, d + 1 ≤ i → i < d + 1 + gs.length → p i = true → ∀ U : Set (Fn α),
        (∀ b : Bool, (fun _ => b) ∈ U) → (∀ i', i' < i → atWire (fun x => W gs (w' x)) i' ∈ U) →
        atWire (fun x => W gs (w' x)) i ∈ U := by
      intro i h1 h2 h3 U hU hi'
      exact hp i (by omega) (by simp; omega) h3 U hU hi'
    have wires : ∀ T : Set (Fn α), v ∈ T → (∀ i, atWire w i ∈ T) → (∀ b : Bool, (fun _ => b) ∈ T) →
        ∀ i, atWire w' i ∈ T := fun T hv hT hcT =>
      snocWires w d hl v T hv hT (hcT false)
    by_cases hqg : p d = true
    · have hv : v ∈ S := by
        have := hp d (le_refl d) (by simp) hqg S hc (by
          intro i' hi'
          convert hw i' using 1
          funext x
          simp only [atWire]
          rw [W_input _ _ _ (by rw [hl x]; exact hi')])
        convert this using 1
        funext x
        simp only [atWire]
        rw [W_cons, W_input _ _ _ (by simp [hl x]), getD_snoc]
        simp [hl x, v]
      have e : (g :: gs).length - (List.range' d (g :: gs).length).countP p =
          gs.length - (List.range' (d+1) gs.length).countP p := by
        simp [List.range'_succ, hqg]
      rw [e]
      exact ih hgs' w' (d+1) hl' S hc (wires S hv hw hc) hp' hP
    · have e : (g :: gs).length - (List.range' d (g :: gs).length).countP p =
          (gs.length - (List.range' (d+1) gs.length).countP p) + 1 := by
        simp [List.range'_succ, hqg]
        omega
      rw [e]
      refine Or.inr ⟨v,gate_step w S hc hw g h.1 h.2,
        ih hgs' w' (d+1) hl' (insert v S) (fun b => Set.mem_insert_of_mem _ (hc b))
          (wires _ (Set.mem_insert ..) (fun i => Set.mem_insert_of_mem _ (hw i))
            (fun b => Set.mem_insert_of_mem _ (hc b))) hp'
          (fun U hU hwU => hP U (fun _ e => hU (Set.mem_insert_of_mem _ e)) hwU)⟩

theorem indQ (Q : Nat → Prop) (gs : List Gate) (x z : List Bool) (hlen : x.length = z.length)
    (hin : ∀ i, ¬ Q i → x.getD i false = z.getD i false)
    (hg : ∀ A t B, gs = A ++ t :: B → ¬ Q (x.length + A.length) →
      (∀ i, ¬ Q i → (W A x).getD i false = (W A z).getD i false) →
      val t (W A x) = val t (W A z)) :
    ∀ i, ¬ Q i → (W gs x).getD i false = (W gs z).getD i false := by
  induction gs using List.reverseRecOn with
  | nil => exact hin
  | append_singleton A t ih =>
    have ihA := ih (fun A1 t1 B1 e => hg A1 t1 (B1 ++ [t]) (by simp [e]))
    intro i hi
    rw [W_snoc, W_snoc, getD_snoc, getD_snoc, W_length, W_length, hlen]
    by_cases h1 : i < z.length + A.length
    · simp only [h1, ite_true]
      exact ihA i hi
    · by_cases h2 : i = z.length + A.length
      · simp only [h2, lt_irrefl, ite_false, ite_true]
        exact hg A t [] (by simp) (by rw [hlen, ← h2]; exact hi) ihA
      · simp [h1, h2]

def bn (p : Bool) (u v : Bool) : Bool := if p then u && v else u || v

theorem shape (t : Gate) (hop : t.op ∈ ({GateOp.and, .or, .not} : Set GateOp))
    (hlen : t.inputs.length ≤ 2) (i0 : Nat) (hi : i0 ∈ active t) :
    ((∀ i ∈ active t, i = i0) ∧ ∀ wl : List Bool, val t wl = wl.getD i0 false) ∨
    ((∀ i ∈ active t, i = i0) ∧ ∀ wl : List Bool, val t wl = !wl.getD i0 false) ∨
    ∃ p a, a ≠ i0 ∧ a ∈ active t ∧ (∀ i ∈ active t, i = i0 ∨ i = a) ∧
      ∀ wl : List Bool, val t wl = bn p (wl.getD i0 false) (wl.getD a false) := by
  obtain ⟨op,ins⟩ := t
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  change op = _ ∨ op = _ ∨ op = _ at hop
  change ins.length ≤ 2 at hlen
  rcases ins with _ | ⟨a,_ | ⟨c,_ | ⟨t,l⟩⟩⟩
  · rcases hop with rfl | rfl | rfl <;> simp [active] at hi
  · have e : i0 = a := by rcases hop with rfl | rfl | rfl <;> simpa [active] using hi
    subst e
    rcases hop with rfl | rfl | rfl
    · exact Or.inl ⟨by simp [active], fun wl => by simp [val, GateOp.eval, List.getD_eq_getElem?_getD]⟩
    · exact Or.inl ⟨by simp [active], fun wl => by simp [val, GateOp.eval, List.getD_eq_getElem?_getD]⟩
    · exact Or.inr (Or.inl ⟨by simp [active], fun wl => by simp [val, GateOp.eval, List.getD_eq_getElem?_getD]⟩)
  · rcases hop with rfl | rfl | rfl
    · by_cases hac : a = c
      · subst hac
        have e : i0 = a := by simpa [active] using hi
        subst e
        exact Or.inl ⟨by simp [active], fun wl => by simp [val, GateOp.eval, List.getD_eq_getElem?_getD]⟩
      · have e : i0 = a ∨ i0 = c := by simpa [active] using hi
        rcases e with rfl | rfl
        · exact Or.inr (Or.inr ⟨true,c,fun h => hac h.symm,by simp [active],by simp [active],
            fun wl => by simp [val, GateOp.eval, bn, List.getD_eq_getElem?_getD]⟩)
        · exact Or.inr (Or.inr ⟨true,a,hac,by simp [active],by simp [active],
            fun wl => by simp [val, GateOp.eval, bn, List.getD_eq_getElem?_getD, Bool.and_comm]⟩)
    · by_cases hac : a = c
      · subst hac
        have e : i0 = a := by simpa [active] using hi
        subst e
        exact Or.inl ⟨by simp [active], fun wl => by simp [val, GateOp.eval, List.getD_eq_getElem?_getD]⟩
      · have e : i0 = a ∨ i0 = c := by simpa [active] using hi
        rcases e with rfl | rfl
        · exact Or.inr (Or.inr ⟨false,c,fun h => hac h.symm,by simp [active],by simp [active],
            fun wl => by simp [val, GateOp.eval, bn, List.getD_eq_getElem?_getD]⟩)
        · exact Or.inr (Or.inr ⟨false,a,hac,by simp [active],by simp [active],
            fun wl => by simp [val, GateOp.eval, bn, List.getD_eq_getElem?_getD, Bool.or_comm]⟩)
    · have e : i0 = a := by simpa [active] using hi
      subst e
      exact Or.inr (Or.inl ⟨by simp [active], fun wl => by simp [val, GateOp.eval, List.getD_eq_getElem?_getD]⟩)
  · simp at hlen

def om (gs : List Gate) (n : ℕ) (i : ℕ) : F n := fun x => (W gs (List.ofFn x)).getD i false

def flp {n : ℕ} (y : Fin n) (x : X n) : X n := Function.update x y (!(x y))

def Ctx (n : ℕ) (y : Fin n) (g : F n) (gs : List Gate) (o : ℕ) : Prop :=
  FanInTwo ⟨gs,0⟩ ∧
  (∀ A t B, gs = A ++ t :: B → ∀ i, (fun x : X n => val t (W A (List.ofFn x))) ≠
      atWire (fun x : X n => W A (List.ofFn x)) i) ∧
  (∀ A t B, gs = A ++ t :: B → ∀ c : Bool, (fun x : X n => val t (W A (List.ofFn x))) ≠ fun _ => c) ∧
  (∀ x, om gs n o x = xor (x y) (g x)) ∧ (∀ x, g (flp y x) = g x) ∧ ∃ x x', g x ≠ g x'

theorem omWire {n : ℕ} {gs A B : List Gate} {t : Gate} (hd : gs = A ++ t :: B) (x : X n) :
    om gs n (n + A.length) x = val t (W A (List.ofFn x)) := by
  unfold om
  rw [hd, W_mid, W_input _ _ _ (by simp [W_length]), getD_snoc]
  simp [W_length]

theorem omPre {n : ℕ} {gs A B : List Gate} {t : Gate} (hd : gs = A ++ t :: B) (x : X n) (i : ℕ)
    (hi : i < n + A.length) : (W A (List.ofFn x)).getD i false = om gs n i x := by
  unfold om
  rw [hd, W_getD_prefix A (t :: B) _ i (by simpa using hi)]

theorem omIn {n : ℕ} (gs : List Gate) (y : Fin n) (x : X n) : om gs n y.val x = x y := by
  unfold om
  rw [W_input _ _ _ (by simp), ofFn_getD]
  simp

theorem gateAt {n : ℕ} (gs : List Gate) (i : ℕ) (h1 : n ≤ i) (h2 : i < n + gs.length) :
    ∃ A t B, gs = A ++ t :: B ∧ i = n + A.length := by
  have hj : i - n < gs.length := by omega
  obtain ⟨A,B,he,hl⟩ := gate_split (gs := gs) (j := i - n) (g := gs[i - n]) (by simp [hj])
  exact ⟨A,_,B,he,by omega⟩

theorem sameGate {gs A B A' B' : List Gate} {t t' : Gate} (h : gs = A ++ t :: B)
    (h' : gs = A' ++ t' :: B') (hl : A.length = A'.length) : A = A' ∧ t = t' := by
  have e : A ++ t :: B = A' ++ t' :: B' := h ▸ h'
  obtain ⟨h1,h2⟩ := List.append_inj e hl
  exact ⟨h1,by injection h2⟩

theorem decLen {gs A B : List Gate} {t : Gate} (h : gs = A ++ t :: B) : A.length < gs.length := by
  rw [h]; simp

def rdw (gs : List Gate) (n : ℕ) (i0 i : ℕ) : Prop :=
  ∃ A t B, gs = A ++ t :: B ∧ i = n + A.length ∧ i0 ∈ active t

def FreeAt (gs : List Gate) (n : ℕ) (y : Fin n) (b : Bool) (i : ℕ) : Prop :=
  ∀ U : Set (F n), (∀ c : Bool, (fun _ => c) ∈ U) →
    (∀ i', i' < i → (fun x => om gs n i' (Function.update x y b)) ∈ U) →
    (fun x => om gs n i (Function.update x y b)) ∈ U

theorem freeRead {n : ℕ} {gs A B : List Gate} {t : Gate} (y : Fin n) (b : Bool)
    (hgs : FanInTwo ⟨gs,0⟩) (hd : gs = A ++ t :: B) (a : ℕ) (ha : a ∈ active t) (c : Bool)
    (hc : ∀ x : X n, om gs n a (Function.update x y b) = c) : FreeAt gs n y b (n + A.length) := by
  intro U hU hpre
  have ht := hgs t (by rw [hd]; simp)
  have e : (fun x : X n => om gs n (n + A.length) (Function.update x y b)) =
      fun x => val t (W A (List.ofFn (Function.update x y b))) := funext fun x => omWire hd _
  rw [e]
  have hw : ∀ i, atWire (fun x : X n => W A (List.ofFn (Function.update x y b))) i ∈ U := by
    intro i
    by_cases hi : i < n + A.length
    · convert hpre i hi using 1
      funext x
      exact omPre hd _ i hi
    · convert hU false using 1
      funext x
      exact W_beyond _ _ _ (by simp; omega)
  by_cases hi : a < n + A.length
  · exact red _ U hU hw t ht.1 ht.2 a ha c (funext fun x => by
      simp only [atWire]
      rw [omPre hd _ a hi]
      exact hc x)
  · exact red _ U hU hw t ht.1 ht.2 a ha false (funext fun x => W_beyond _ _ _ (by simp; omega))

theorem side {n : ℕ} (gs : List Gate) (y : Fin n) (b : Bool) (hgs : FanInTwo ⟨gs,0⟩)
    (Z : Finset ℕ) (hZ : ∀ i ∈ Z, n ≤ i ∧ i < n + gs.length ∧ FreeAt gs n y b i) (o : ℕ) :
    Der (initial n) (fun x => om gs n o (Function.update x y b)) (gs.length - Z.card) ∧
      Z.card ≤ gs.length := by
  classical
  have hcnt := cntRange (fun i => decide (i ∈ Z)) n gs.length Z
    (fun i hi => ⟨(hZ i hi).1,(hZ i hi).2.1,by simpa using hi⟩)
  have hle : (List.range' n gs.length).countP (fun i => decide (i ∈ Z)) ≤ gs.length := by
    have := List.countP_le_length (p := fun i => decide (i ∈ Z)) (l := List.range' n gs.length)
    simpa using this
  refine ⟨?_,by omega⟩
  have hR := simFree (α := X n) (fun i => decide (i ∈ Z)) gs hgs
    (fun x => List.ofFn (Function.update x y b)) n (by simp) (initial n)
    (fun U => (fun x => om gs n o (Function.update x y b)) ∈ U)
    (fun c => Or.inl ⟨c,rfl⟩)
    (by
      intro i
      by_cases hi : i < n
      · by_cases hiy : (⟨i,hi⟩ : Fin n) = y
        · exact Or.inl ⟨b,funext fun x => by simp [atWire, hi, hiy]⟩
        · exact Or.inr ⟨⟨i,hi⟩,funext fun x => by simp [atWire, hi, Function.update_of_ne hiy]⟩
      · exact Or.inl ⟨false,funext fun x => by simp [atWire, hi]⟩)
    (by
      intro i _ _ hp U hU hpre
      exact (hZ i (by simpa using hp)).2.2 U hU hpre)
    (fun U _ hU => hU o)
  exact extendD (derR hR) (fun _ e => e) (by omega)

theorem sens {n : ℕ} (gs : List Gate) (y : Fin n) (Q : ℕ → Prop) (x : X n) (hQy : Q y.val)
    (hg : ∀ A t B, gs = A ++ t :: B → ¬ Q (n + A.length) →
      (∀ i, ¬ Q i → (W A (List.ofFn x)).getD i false = (W A (List.ofFn (flp y x))).getD i false) →
      val t (W A (List.ofFn x)) = val t (W A (List.ofFn (flp y x)))) :
    ∀ i, ¬ Q i → om gs n i x = om gs n i (flp y x) := by
  intro i hi
  unfold om
  refine indQ Q gs _ _ (by simp) ?_ ?_ i hi
  · intro j hj
    exact (upd x y _ j (fun e => hj (e ▸ hQy))).symm
  · intro A t B hd hq hpre
    exact hg A t B hd (by simpa using hq) hpre

theorem cNC {n : ℕ} {y : Fin n} {g : F n} {gs : List Gate} {o : ℕ} (h : Ctx n y g gs o)
    {A B : List Gate} {t : Gate} (hd : gs = A ++ t :: B) (c : Bool) :
    ∃ x, om gs n (n + A.length) x ≠ c := by
  by_contra hc
  push Not at hc
  exact h.2.2.1 A t B hd c (funext fun x => by rw [← omWire hd]; exact hc x)

theorem cInj {n : ℕ} {y : Fin n} {g : F n} {gs : List Gate} {o : ℕ} (h : Ctx n y g gs o)
    {A B : List Gate} {t : Gate} (hd : gs = A ++ t :: B) (i : ℕ) (hi : i < n + A.length) :
    ∃ x, om gs n (n + A.length) x ≠ om gs n i x := by
  by_contra hc
  push Not at hc
  exact h.2.1 A t B hd i (funext fun x => by
    simp only [atWire]
    rw [← omWire hd, omPre hd x i hi]; exact hc x)

theorem hit {n : ℕ} {y : Fin n} {g : F n} {gs : List Gate} {o : ℕ} (h : Ctx n y g gs o)
    (i : ℕ) (hi : i < n + gs.length) (c : Bool) : ∃ x, om gs n i x = c := by
  by_cases h1 : i < n
  · refine ⟨fun _ => c,?_⟩
    have := omIn gs (⟨i,h1⟩ : Fin n) (fun _ => c)
    simpa using this
  · obtain ⟨A,t,B,hd,rfl⟩ := gateAt gs i (by omega) hi
    obtain ⟨x,hx⟩ := cNC h hd (!c)
    exact ⟨x,by cases c <;> simpa using hx⟩

theorem copyNo {n : ℕ} {y : Fin n} {g : F n} {gs : List Gate} {o : ℕ} (h : Ctx n y g gs o)
    {A B : List Gate} {t : Gate} (hd : gs = A ++ t :: B) (i0 : ℕ)
    (hv : ∀ wl : List Bool, val t wl = wl.getD i0 false) : False :=
  h.2.1 A t B hd i0 (funext fun x => by simp only [atWire]; exact hv _)

theorem negV {n : ℕ} {y : Fin n} {g : F n} {gs : List Gate} {o : ℕ} (h : Ctx n y g gs o)
    {A B : List Gate} {t : Gate} (hd : gs = A ++ t :: B) (i0 : ℕ)
    (hv : ∀ wl : List Bool, val t wl = !wl.getD i0 false) :
    i0 < n + A.length ∧ ∀ x, om gs n (n + A.length) x = !om gs n i0 x := by
  have h1 : i0 < n + A.length := by
    by_contra hc
    exact h.2.2.1 A t B hd true (funext fun x => by
      rw [hv, W_beyond _ _ _ (by simp; omega)]; rfl)
  exact ⟨h1,fun x => by rw [omWire hd, hv, omPre hd x i0 h1]⟩

theorem binV {n : ℕ} {y : Fin n} {g : F n} {gs : List Gate} {o : ℕ} (h : Ctx n y g gs o)
    {A B : List Gate} {t : Gate} (hd : gs = A ++ t :: B) (p : Bool) (i0 a : ℕ)
    (hv : ∀ wl : List Bool, val t wl = bn p (wl.getD i0 false) (wl.getD a false)) :
    i0 < n + A.length ∧ a < n + A.length ∧
      ∀ x, om gs n (n + A.length) x = bn p (om gs n i0 x) (om gs n a x) := by
  have key : ∀ i1 i2 : ℕ, (∀ wl : List Bool, val t wl = bn p (wl.getD i1 false) (wl.getD i2 false)) →
      i1 < n + A.length := by
    intro i1 i2 hv'
    by_contra hc
    cases p
    · exact h.2.1 A t B hd i2 (funext fun x => by
        simp only [atWire]
        rw [hv', W_beyond _ _ _ (by simp; omega)]; simp [bn])
    · exact h.2.2.1 A t B hd false (funext fun x => by
        rw [hv', W_beyond _ _ _ (by simp; omega)]; simp [bn])
  have h1 := key i0 a hv
  have h2 := key a i0 (fun wl => by rw [hv]; cases p <;> simp [bn, Bool.and_comm, Bool.or_comm])
  exact ⟨h1,h2,fun x => by rw [omWire hd, hv, omPre hd x i0 h1, omPre hd x a h2]⟩

theorem outEq {n : ℕ} {y : Fin n} {g : F n} {gs : List Gate} {o : ℕ} (h : Ctx n y g gs o)
    (b : Bool) (x : X n) : om gs n o (Function.update x y b) = xor b (g x) := by
  rw [h.2.2.2.1]
  have hy := h.2.2.2.2.1
  have : g (Function.update x y b) = g x := fixed (fun x => hy x) x b
  simp [this]

theorem outNC {n : ℕ} {y : Fin n} {g : F n} {gs : List Gate} {o : ℕ} (h : Ctx n y g gs o)
    (b c : Bool) (hc : ∀ x : X n, om gs n o (Function.update x y b) = c) : False := by
  obtain ⟨x1,x2,hne⟩ := h.2.2.2.2.2
  have h1 := hc x1
  have h2 := hc x2
  rw [outEq h] at h1 h2
  apply hne
  cases b <;> cases hg1 : g x1 <;> cases hg2 : g x2 <;> simp_all

theorem contra {n : ℕ} {y : Fin n} {g : F n} {gs : List Gate} {o : ℕ} (h : Ctx n y g gs o)
    (Q : ℕ → Prop) (x : X n) (hQy : Q y.val) (hQo : ¬ Q o)
    (hg : ∀ A t B, gs = A ++ t :: B → ¬ Q (n + A.length) →
      (∀ i, ¬ Q i → (W A (List.ofFn x)).getD i false = (W A (List.ofFn (flp y x))).getD i false) →
      val t (W A (List.ofFn x)) = val t (W A (List.ofFn (flp y x)))) : False := by
  have e := sens gs y Q x hQy hg o hQo
  rw [h.2.2.2.1, h.2.2.2.1, h.2.2.2.2.1] at e
  simp [flp] at e

def Good (gs : List Gate) (n : ℕ) (y : Fin n) (b : Bool) (i : ℕ) : Prop :=
  n ≤ i ∧ i < n + gs.length ∧ FreeAt gs n y b i

theorem freeY {n : ℕ} {y : Fin n} {g : F n} {gs : List Gate} {o : ℕ} (h : Ctx n y g gs o)
    (b : Bool) (i : ℕ) (hr : rdw gs n y.val i) : Good gs n y b i := by
  obtain ⟨A,t,B,hd,rfl,ha⟩ := hr
  have := decLen hd
  exact ⟨by omega,by omega,freeRead y b h.1 hd y.val ha b (fun x => by rw [omIn]; simp)⟩

theorem freeC {n : ℕ} {y : Fin n} {g : F n} {gs : List Gate} {o : ℕ} (h : Ctx n y g gs o)
    (b : Bool) (i a : ℕ) (hr : rdw gs n a i) (c : Bool)
    (hc : ∀ x : X n, om gs n a (Function.update x y b) = c) : Good gs n y b i := by
  obtain ⟨A,t,B,hd,rfl,ha⟩ := hr
  have := decLen hd
  exact ⟨by omega,by omega,freeRead y b h.1 hd a ha c hc⟩

theorem rdFin (gs : List Gate) (n a : ℕ) : ∃ R : Finset ℕ, ∀ i, i ∈ R ↔ rdw gs n a i := by
  classical
  refine ⟨(Finset.range (n + gs.length)).filter (fun i => rdw gs n a i),fun i => ?_⟩
  simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  rintro ⟨A,t,B,hd,rfl,_⟩
  have := decLen hd
  omega

theorem oNe {n : ℕ} {y : Fin n} {g : F n} {gs : List Gate} {o : ℕ} (h : Ctx n y g gs o)
    (a : ℕ) (b c : Bool) (hc : ∀ x : X n, om gs n a (Function.update x y b) = c) : o ≠ a := by
  rintro rfl
  exact outNC h b c hc

theorem oNeY {n : ℕ} {y : Fin n} {g : F n} {gs : List Gate} {o : ℕ} (h : Ctx n y g gs o) :
    o ≠ y.val :=
  oNe h y.val true true (fun x => by rw [omIn]; simp)

theorem third {n : ℕ} {y : Fin n} {g : F n} {gs : List Gate} {o : ℕ} (h : Ctx n y g gs o)
    (r0 : ℕ) {AB BB : List Gate} {tB : Gate} (hdB : gs = AB ++ tB :: BB)
    (hR : ∀ i, rdw gs n y.val i → i = r0 ∨ i = n + AB.length)
    (b0 c0 : Bool) (hc0 : ∀ x : X n, om gs n r0 (Function.update x y b0) = c0)
    (hself : ¬ rdw gs n r0 r0) (hnB : ¬ rdw gs n r0 (n + AB.length))
    (p : Bool) (a : ℕ) (hay : a ≠ y.val) (haB : a ∈ active tB)
    (hvB : ∀ wl : List Bool, val tB wl = bn p (wl.getD y.val false) (wl.getD a false)) :
    ∃ q, rdw gs n r0 q ∧ q ≠ r0 ∧ q ≠ n + AB.length := by
  by_contra hno
  push Not at hno
  obtain ⟨_,ha',_⟩ := binV h hdB p y.val a hvB
  have noRead : ∀ q, ¬ rdw gs n r0 q := by
    intro q hq
    by_cases e : q = r0
    · exact hself (e ▸ hq)
    · exact hnB (hno q hq e ▸ hq)
  have har : a ≠ r0 := by
    rintro rfl
    exact hnB ⟨AB,tB,BB,hdB,rfl,haB⟩
  obtain ⟨x,hx⟩ := hit h a (by have := decLen hdB; omega) (!p)
  refine contra h (fun i => i = y.val ∨ i = r0) x (Or.inl rfl) ?_ ?_
  · rintro (e | e)
    · exact oNeY h e
    · exact oNe h r0 b0 c0 hc0 e
  · intro A' t' B' hd' hq hpre
    by_cases e : A'.length = AB.length
    · obtain ⟨rfl,rfl⟩ := sameGate hd' hdB e
      have e1 := omPre hdB x a ha'
      have e2 := hpre a (by rintro (e | e); exact hay e; exact har e)
      rw [hvB, hvB, ← e2, e1, hx]
      cases p <;> simp [bn]
    · apply val_congr
      intro i hi
      apply hpre
      rintro (rfl | rfl)
      · rcases hR _ ⟨A',t',B',hd',rfl,hi⟩ with e' | e'
        · exact hq (Or.inr e')
        · exact e (by omega)
      · exact noRead _ ⟨A',t',B',hd',rfl,hi⟩

theorem three (a b c : ℕ) (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) :
    3 ≤ ({a,b,c} : Finset ℕ).card := by
  rw [Finset.card_eq_three.2 ⟨a,b,c,h1,h2,h3,rfl⟩]

theorem mixedSide {n : ℕ} {y : Fin n} {g : F n} {gs : List Gate} {o : ℕ} (h : Ctx n y g gs o)
    {A0 B0 AB BB : List Gate} {t0 tB : Gate} (hd0 : gs = A0 ++ t0 :: B0) (hdB : gs = AB ++ tB :: BB)
    (hR : ∀ i, rdw gs n y.val i → i = n + A0.length ∨ i = n + AB.length)
    (hne : n + A0.length ≠ n + AB.length)
    (hy0 : y.val ∈ active t0) (hyB : y.val ∈ active tB)
    (p : Bool) (a0 a : ℕ) (hact0 : ∀ i ∈ active t0, i = y.val ∨ i = a0)
    (hv0 : ∀ wl : List Bool, val t0 wl = bn p (wl.getD y.val false) (wl.getD a0 false))
    (hay : a ≠ y.val) (haB : a ∈ active tB) (hactB : ∀ i ∈ active tB, i = y.val ∨ i = a)
    (hvB : ∀ wl : List Bool, val tB wl = bn (!p) (wl.getD y.val false) (wl.getD a false)) :
    ∃ Z : Finset ℕ, 3 ≤ Z.card ∧ ∀ i ∈ Z, Good gs n y (!p) i := by
  obtain ⟨_,ha0,hom0⟩ := binV h hd0 p y.val a0 hv0
  obtain ⟨hyB',haB',homB⟩ := binV h hdB (!p) y.val a hvB
  have hy := y.2
  have hc0 : ∀ x : X n, om gs n (n + A0.length) (Function.update x y (!p)) = !p := by
    intro x
    rw [hom0, omIn]
    cases p <;> simp [bn]
  have hself : ¬ rdw gs n (n + A0.length) (n + A0.length) := by
    rintro ⟨A',t',B',hd',e,ha''⟩
    obtain ⟨rfl,rfl⟩ := sameGate hd' hd0 (by omega)
    rcases hact0 _ ha'' with e' | e' <;> omega
  have hnB : ¬ rdw gs n (n + A0.length) (n + AB.length) := by
    rintro ⟨A',t',B',hd',e,ha''⟩
    obtain ⟨rfl,rfl⟩ := sameGate hd' hdB (by omega)
    rcases hactB _ ha'' with e' | e'
    · omega
    · obtain ⟨x,hx⟩ := cInj h hdB y.val (by omega)
      apply hx
      rw [homB, ← e', hom0, omIn]
      cases p <;> cases x y <;> cases om gs n a0 x <;> simp [bn]
  obtain ⟨q,hq,hq0,hqB⟩ := third h (n + A0.length) hdB hR (!p) (!p) hc0 hself hnB (!p) a hay haB hvB
  refine ⟨{n + A0.length, n + AB.length, q},three _ _ _ hne (Ne.symm hq0) (Ne.symm hqB),?_⟩
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · exact freeY h _ _ ⟨A0,t0,B0,hd0,rfl,hy0⟩
  · exact freeY h _ _ ⟨AB,tB,BB,hdB,rfl,hyB⟩
  · exact freeC h _ _ _ hq (!p) hc0

theorem caseNB {n : ℕ} {y : Fin n} {g : F n} {gs : List Gate} {o : ℕ} (h : Ctx n y g gs o)
    {AN BN AB BB : List Gate} {tN tB : Gate} (hdN : gs = AN ++ tN :: BN) (hdB : gs = AB ++ tB :: BB)
    (hR : ∀ i, rdw gs n y.val i → i = n + AN.length ∨ i = n + AB.length)
    (hne : n + AN.length ≠ n + AB.length)
    (hyN : y.val ∈ active tN) (hyB : y.val ∈ active tB)
    (hactN : ∀ i ∈ active tN, i = y.val)
    (hvN : ∀ wl : List Bool, val tN wl = !wl.getD y.val false)
    (p : Bool) (a : ℕ) (hay : a ≠ y.val) (haB : a ∈ active tB)
    (hactB : ∀ i ∈ active tB, i = y.val ∨ i = a)
    (hvB : ∀ wl : List Bool, val tB wl = bn p (wl.getD y.val false) (wl.getD a false)) (b : Bool) :
    ∃ Z : Finset ℕ, 3 ≤ Z.card ∧ ∀ i ∈ Z, Good gs n y b i := by
  obtain ⟨_,homN⟩ := negV h hdN y.val hvN
  obtain ⟨_,haB',homB⟩ := binV h hdB p y.val a hvB
  have hy := y.2
  have hcN : ∀ x : X n, om gs n (n + AN.length) (Function.update x y b) = !b := by
    intro x
    rw [homN, omIn]
    simp
  have hself : ¬ rdw gs n (n + AN.length) (n + AN.length) := by
    rintro ⟨A',t',B',hd',e,ha''⟩
    obtain ⟨rfl,rfl⟩ := sameGate hd' hdN (by omega)
    have := hactN _ ha''
    omega
  have hnB : ¬ rdw gs n (n + AN.length) (n + AB.length) := by
    rintro ⟨A',t',B',hd',e,ha''⟩
    obtain ⟨rfl,rfl⟩ := sameGate hd' hdB (by omega)
    rcases hactB _ ha'' with e' | e'
    · omega
    · obtain ⟨x,hx⟩ := cNC h hdB (!p)
      apply hx
      rw [homB, ← e', homN, omIn]
      cases p <;> cases x y <;> simp [bn]
  obtain ⟨q,hq,hq0,hqB⟩ := third h (n + AN.length) hdB hR b (!b) hcN hself hnB p a hay haB hvB
  refine ⟨{n + AN.length, n + AB.length, q},three _ _ _ hne (Ne.symm hq0) (Ne.symm hqB),?_⟩
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · exact freeY h _ _ ⟨AN,tN,BN,hdN,rfl,hyN⟩
  · exact freeY h _ _ ⟨AB,tB,BB,hdB,rfl,hyB⟩
  · exact freeC h _ _ _ hq (!b) hcN

theorem bflip (u p : Bool) (h : ¬ u = !p) : (!u) = !p := by
  cases u <;> cases p <;> simp_all

theorem bfin (u p v : Bool) (h : ¬ u = !p) (h2 : v ≠ !p) : v = u := by
  cases u <;> cases p <;> cases v <;> simp_all

theorem four (a b c d : ℕ) (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) (h4 : b ≠ c) (h5 : b ≠ d)
    (h6 : c ≠ d) : 4 ≤ ({a,b,c,d} : Finset ℕ).card := by
  rw [Finset.card_insert_of_notMem (by simp [h1, h2, h3]),
    Finset.card_eq_three.2 ⟨b,c,d,h4,h5,h6,rfl⟩]

theorem caseSame {n : ℕ} {y : Fin n} {g : F n} {gs : List Gate} {o : ℕ} (h : Ctx n y g gs o)
    {A1 B1 A2 B2 : List Gate} {t1 t2 : Gate} (hd1 : gs = A1 ++ t1 :: B1) (hd2 : gs = A2 ++ t2 :: B2)
    (hR : ∀ i, rdw gs n y.val i → i = n + A1.length ∨ i = n + A2.length)
    (hne : n + A1.length ≠ n + A2.length)
    (hy1 : y.val ∈ active t1) (hy2 : y.val ∈ active t2)
    (p : Bool) (a1 a2 : ℕ) (hay1 : a1 ≠ y.val) (ha1 : a1 ∈ active t1)
    (hact1 : ∀ i ∈ active t1, i = y.val ∨ i = a1)
    (hv1 : ∀ wl : List Bool, val t1 wl = bn p (wl.getD y.val false) (wl.getD a1 false))
    (hay2 : a2 ≠ y.val) (ha2 : a2 ∈ active t2)
    (hact2 : ∀ i ∈ active t2, i = y.val ∨ i = a2)
    (hv2 : ∀ wl : List Bool, val t2 wl = bn p (wl.getD y.val false) (wl.getD a2 false)) :
    ∃ Z : Finset ℕ, 4 ≤ Z.card ∧ ∀ i ∈ Z, Good gs n y (!p) i := by
  obtain ⟨_,ha1',hom1⟩ := binV h hd1 p y.val a1 hv1
  obtain ⟨_,ha2',hom2⟩ := binV h hd2 p y.val a2 hv2
  have hy := y.2
  have hc1 : ∀ x : X n, om gs n (n + A1.length) (Function.update x y (!p)) = !p := by
    intro x
    rw [hom1, omIn]
    cases p <;> simp [bn]
  have hc2 : ∀ x : X n, om gs n (n + A2.length) (Function.update x y (!p)) = !p := by
    intro x
    rw [hom2, omIn]
    cases p <;> simp [bn]
  have hself1 : ¬ rdw gs n (n + A1.length) (n + A1.length) := by
    rintro ⟨A',t',B',hd',e,ha''⟩
    obtain ⟨rfl,rfl⟩ := sameGate hd' hd1 (by omega)
    rcases hact1 _ ha'' with e' | e' <;> omega
  have hself2 : ¬ rdw gs n (n + A2.length) (n + A2.length) := by
    rintro ⟨A',t',B',hd',e,ha''⟩
    obtain ⟨rfl,rfl⟩ := sameGate hd' hd2 (by omega)
    rcases hact2 _ ha'' with e' | e' <;> omega
  have h12 : ¬ rdw gs n (n + A1.length) (n + A2.length) := by
    rintro ⟨A',t',B',hd',e,ha''⟩
    obtain ⟨rfl,rfl⟩ := sameGate hd' hd2 (by omega)
    rcases hact2 _ ha'' with e' | e'
    · omega
    · obtain ⟨x,hx⟩ := cInj h hd2 (n + A1.length) (by omega)
      apply hx
      rw [hom2, ← e', hom1, omIn]
      cases p <;> cases x y <;> cases om gs n a1 x <;> simp [bn]
  have h21 : ¬ rdw gs n (n + A2.length) (n + A1.length) := by
    rintro ⟨A',t',B',hd',e,ha''⟩
    obtain ⟨rfl,rfl⟩ := sameGate hd' hd1 (by omega)
    rcases hact1 _ ha'' with e' | e'
    · omega
    · obtain ⟨x,hx⟩ := cInj h hd1 (n + A2.length) (by omega)
      apply hx
      rw [hom1, ← e', hom2, omIn]
      cases p <;> cases x y <;> cases om gs n a2 x <;> simp [bn]
  have build : ∀ q1 q2 : ℕ, q1 ≠ q2 → q1 ≠ n + A1.length → q1 ≠ n + A2.length →
      q2 ≠ n + A1.length → q2 ≠ n + A2.length →
      (rdw gs n (n + A1.length) q1 ∨ rdw gs n (n + A2.length) q1) →
      (rdw gs n (n + A1.length) q2 ∨ rdw gs n (n + A2.length) q2) →
      ∃ Z : Finset ℕ, 4 ≤ Z.card ∧ ∀ i ∈ Z, Good gs n y (!p) i := by
    intro q1 q2 n12 n11 n1' n21 n2' r1 r2
    refine ⟨{n + A1.length, n + A2.length, q1, q2},
      four _ _ _ _ hne (Ne.symm n11) (Ne.symm n21) (Ne.symm n1') (Ne.symm n2') n12,?_⟩
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact freeY h _ _ ⟨A1,t1,B1,hd1,rfl,hy1⟩
    · exact freeY h _ _ ⟨A2,t2,B2,hd2,rfl,hy2⟩
    · rcases r1 with r | r
      · exact freeC h _ _ _ r (!p) hc1
      · exact freeC h _ _ _ r (!p) hc2
    · rcases r2 with r | r
      · exact freeC h _ _ _ r (!p) hc1
      · exact freeC h _ _ _ r (!p) hc2
  obtain ⟨q,hq,hq1,hq2⟩ := third h (n + A1.length) hd2 hR (!p) (!p) hc1 hself1 h12 p a2 hay2 ha2 hv2
  obtain ⟨q',hq',hq2',hq1'⟩ := third h (n + A2.length) hd1 (fun i hi => (hR i hi).symm) (!p) (!p) hc2
    hself2 h21 p a1 hay1 ha1 hv1
  by_cases hqq : q = q'
  swap
  · exact build q q' hqq hq1 hq2 hq1' hq2' (Or.inl hq) (Or.inr hq')
  subst hqq
  by_cases hx : ∃ q'', (rdw gs n (n + A1.length) q'' ∨ rdw gs n (n + A2.length) q'') ∧
      q'' ≠ n + A1.length ∧ q'' ≠ n + A2.length ∧ q'' ≠ q
  · obtain ⟨q'',hr,h1,h2,h3⟩ := hx
    exact build q q'' (Ne.symm h3) hq1 hq2 h1 h2 (Or.inl hq) hr
  exfalso
  push Not at hx
  obtain ⟨Aq,tq,Bq,hdq,rfl,hr1q⟩ := hq
  obtain ⟨A',t',B',hd',e,hr2q⟩ := hq'
  obtain ⟨rfl,rfl⟩ := sameGate hd' hdq (by omega)
  have htq := h.1 t' (by rw [hdq]; simp)
  rcases shape t' htq.1 htq.2 _ hr1q with ⟨hact,_⟩ | ⟨hact,_⟩ | ⟨p',e',hne',he,hact,hv⟩
  · exact hne (hact _ hr2q).symm
  · exact hne (hact _ hr2q).symm
  · have ee : n + A2.length = e' := by
      rcases hact _ hr2q with e2 | e2
      · exact (hne e2.symm).elim
      · exact e2
    subst ee
    obtain ⟨_,_,homq⟩ := binV h hdq p' _ _ hv
    have htog : ∀ x, om gs n (n + A'.length) x ≠ om gs n (n + A'.length) (flp y x) := by
      intro x heq
      refine contra h (fun i => i = y.val ∨ i = n + A1.length ∨ i = n + A2.length) x (Or.inl rfl) ?_ ?_
      · rintro (e | e | e)
        · exact oNeY h e
        · exact oNe h _ (!p) (!p) hc1 e
        · exact oNe h _ (!p) (!p) hc2 e
      · intro A'' t'' B'' hd'' hq hpre
        by_cases e : A''.length = A'.length
        · obtain ⟨rfl,rfl⟩ := sameGate hd'' hdq e
          rw [← omWire hdq, ← omWire hdq]
          exact heq
        · apply val_congr
          intro i hi
          apply hpre
          rintro (rfl | rfl | rfl)
          · rcases hR _ ⟨A'',t'',B'',hd'',rfl,hi⟩ with e' | e'
            · exact hq (Or.inr (Or.inl e'))
            · exact hq (Or.inr (Or.inr e'))
          · have := hx _ (Or.inl ⟨A'',t'',B'',hd'',rfl,hi⟩) (fun e' => hq (Or.inr (Or.inl e')))
              (fun e' => hq (Or.inr (Or.inr e')))
            exact e (by omega)
          · have := hx _ (Or.inr ⟨A'',t'',B'',hd'',rfl,hi⟩) (fun e' => hq (Or.inr (Or.inl e')))
              (fun e' => hq (Or.inr (Or.inr e')))
            exact e (by omega)
    have hval : ∀ x : X n, x y = !p → om gs n (n + A'.length) x = !p := by
      intro x hxy
      rw [homq, hom1, hom2, omIn, hxy]
      cases p <;> cases p' <;> simp [bn]
    obtain ⟨x,hxne⟩ := cInj h hdq y.val (by omega)
    apply hxne
    rw [omIn]
    by_cases hxy : x y = !p
    · rw [hval x hxy, hxy]
    · have h1 := hval (flp y x) (by
        simp only [flp, Function.update_self]
        exact bflip _ _ hxy)
      have h2 := htog x
      rw [h1] at h2
      exact bfin _ _ _ hxy h2

theorem caseOne {n : ℕ} {y : Fin n} {g : F n} {gs : List Gate} {o : ℕ} (h : Ctx n y g gs o)
    {A B : List Gate} {t : Gate} (hd : gs = A ++ t :: B)
    (hR : ∀ i, rdw gs n y.val i → i = n + A.length) (hy : y.val ∈ active t) (b : Bool) :
    ∃ Z : Finset ℕ, 3 ≤ Z.card ∧ ∀ i ∈ Z, Good gs n y b i := by
  have ht := h.1 t (by rw [hd]; simp)
  have hyn := y.2
  rcases shape t ht.1 ht.2 y.val hy with ⟨_,hv⟩ | ⟨hact,hv⟩ | ⟨p,a,hay,ha,hact,hv⟩
  · exact (copyNo h hd y.val hv).elim
  · obtain ⟨_,hom⟩ := negV h hd y.val hv
    have hc : ∀ (b : Bool) (x : X n), om gs n (n + A.length) (Function.update x y b) = !b := by
      intro b x
      rw [hom, omIn]
      simp
    have hself : ¬ rdw gs n (n + A.length) (n + A.length) := by
      rintro ⟨A',t',B',hd',e,ha''⟩
      obtain ⟨rfl,rfl⟩ := sameGate hd' hd (by omega)
      have := hact _ ha''
      omega
    have hQo : ¬ (o = y.val ∨ o = n + A.length) := by
      rintro (e | e)
      · exact oNeY h e
      · exact oNe h _ true _ (hc true) e
    obtain ⟨E,hE⟩ := rdFin gs n (n + A.length)
    by_cases hE2 : 2 ≤ E.card
    · refine ⟨insert (n + A.length) E,?_,?_⟩
      · rw [Finset.card_insert_of_notMem (fun hm => hself ((hE _).1 hm))]
        omega
      · intro i hi
        rcases Finset.mem_insert.1 hi with rfl | hi
        · exact freeY h _ _ ⟨A,t,B,hd,rfl,hy⟩
        · exact freeC h _ _ _ ((hE i).1 hi) (!b) (hc b)
    · exfalso
      by_cases hE0 : ∃ q, rdw gs n (n + A.length) q
      · obtain ⟨q,hq⟩ := hE0
        have uniq : ∀ q', rdw gs n (n + A.length) q' → q' = q := by
          intro q' hq'
          by_contra hne
          apply hE2
          have hsub : ({q', q} : Finset ℕ) ⊆ E := by
            intro i hi
            simp only [Finset.mem_insert, Finset.mem_singleton] at hi
            rcases hi with rfl | rfl
            · exact (hE _).2 hq'
            · exact (hE _).2 hq
          have := Finset.card_le_card hsub
          rw [Finset.card_pair hne] at this
          exact this
        obtain ⟨Aq,tq,Bq,hdq,rfl,hrq⟩ := hq
        have hqr : Aq.length ≠ A.length := fun e => hself ⟨Aq,tq,Bq,hdq,by omega,hrq⟩
        have hyq : y.val ∉ active tq := fun hm => hqr (by
          have := hR _ ⟨Aq,tq,Bq,hdq,rfl,hm⟩
          omega)
        have htq := h.1 tq (by rw [hdq]; simp)
        rcases shape tq htq.1 htq.2 _ hrq with ⟨_,hv'⟩ | ⟨_,hv'⟩ | ⟨p,e,hne',he,hact',hv'⟩
        · exact copyNo h hdq _ hv'
        · obtain ⟨_,homq⟩ := negV h hdq _ hv'
          obtain ⟨x,hx⟩ := cInj h hdq y.val (by omega)
          apply hx
          rw [homq, hom, omIn]
          simp
        · obtain ⟨_,he',homq⟩ := binV h hdq p _ e hv'
          have hey : e ≠ y.val := fun e' => hyq (e' ▸ he)
          obtain ⟨x,hx⟩ := hit h e (by have := decLen hdq; omega) (!p)
          refine contra h (fun i => i = y.val ∨ i = n + A.length) x (Or.inl rfl) hQo ?_
          intro A' t' B' hd' hq hpre
          by_cases e0 : A'.length = Aq.length
          · obtain ⟨rfl,rfl⟩ := sameGate hd' hdq e0
            have e1 := omPre hdq x e he'
            have e2 := hpre e (by rintro (e3 | e3); exact hey e3; exact hne' e3)
            rw [hv', hv', ← e2, e1, hx]
            cases p <;> simp [bn]
          · apply val_congr
            intro i hi
            apply hpre
            rintro (rfl | rfl)
            · exact hq (Or.inr (hR _ ⟨A',t',B',hd',rfl,hi⟩))
            · have := uniq _ ⟨A',t',B',hd',rfl,hi⟩
              exact e0 (by omega)
      · push Not at hE0
        refine contra h (fun i => i = y.val ∨ i = n + A.length) (fun _ => false) (Or.inl rfl) hQo ?_
        intro A' t' B' hd' hq hpre
        apply val_congr
        intro i hi
        apply hpre
        rintro (rfl | rfl)
        · exact hq (Or.inr (hR _ ⟨A',t',B',hd',rfl,hi⟩))
        · exact hE0 _ ⟨A',t',B',hd',rfl,hi⟩
  · exfalso
    obtain ⟨_,ha',hom⟩ := binV h hd p y.val a hv
    obtain ⟨x,hx⟩ := hit h a (by have := decLen hd; omega) (!p)
    refine contra h (fun i => i = y.val) x rfl (oNeY h) ?_
    intro A' t' B' hd' hq hpre
    by_cases e0 : A'.length = A.length
    · obtain ⟨rfl,rfl⟩ := sameGate hd' hd e0
      have e1 := omPre hd x a ha'
      have e2 := hpre a hay
      rw [hv, hv, ← e2, e1, hx]
      cases p <;> simp [bn]
    · apply val_congr
      intro i hi
      apply hpre
      rintro rfl
      have := hR _ ⟨A',t',B',hd',rfl,hi⟩
      exact e0 (by omega)

theorem xorFree {n : ℕ} {y : Fin n} {g : F n} {gs : List Gate} {o : ℕ} (h : Ctx n y g gs o) :
    (∀ b : Bool, ∃ Z : Finset ℕ, 3 ≤ Z.card ∧ ∀ i ∈ Z, Good gs n y b i) ∨
    ∃ (b : Bool) (Z : Finset ℕ), 4 ≤ Z.card ∧ ∀ i ∈ Z, Good gs n y b i := by
  obtain ⟨R,hR⟩ := rdFin gs n y.val
  by_cases h3 : 3 ≤ R.card
  · exact Or.inl fun b => ⟨R,h3,fun i hi => freeY h b i ((hR i).1 hi)⟩
  have hc : R.card = 0 ∨ R.card = 1 ∨ R.card = 2 := by omega
  rcases hc with h0 | h1 | h2
  · exfalso
    have hR0 := Finset.card_eq_zero.1 h0
    refine contra h (fun i => i = y.val) (fun _ => false) rfl (oNeY h) ?_
    intro A' t' B' hd' hq hpre
    apply val_congr
    intro i hi
    apply hpre
    rintro rfl
    have := (hR _).2 ⟨A',t',B',hd',rfl,hi⟩
    simp [hR0] at this
  · obtain ⟨r,hr⟩ := Finset.card_eq_one.1 h1
    obtain ⟨A,t,B,hd,rfl,hy⟩ := (hR r).1 (by simp [hr])
    exact Or.inl fun b => caseOne h hd (fun i hi => by simpa [hr] using (hR i).2 hi) hy b
  · obtain ⟨r1,r2,hne,hr⟩ := Finset.card_eq_two.1 h2
    obtain ⟨A1,t1,B1,hd1,rfl,hy1⟩ := (hR r1).1 (by simp [hr])
    obtain ⟨A2,t2,B2,hd2,rfl,hy2⟩ := (hR r2).1 (by simp [hr])
    have hR' : ∀ i, rdw gs n y.val i → i = n + A1.length ∨ i = n + A2.length :=
      fun i hi => by simpa [hr] using (hR i).2 hi
    have hR'' : ∀ i, rdw gs n y.val i → i = n + A2.length ∨ i = n + A1.length :=
      fun i hi => (hR' i hi).symm
    have ht1 := h.1 t1 (by rw [hd1]; simp)
    have ht2 := h.1 t2 (by rw [hd2]; simp)
    rcases shape t1 ht1.1 ht1.2 y.val hy1 with ⟨_,hv1⟩ | ⟨hact1,hv1⟩ | ⟨p1,a1,hay1,ha1,hact1,hv1⟩
    · exact (copyNo h hd1 y.val hv1).elim
    · rcases shape t2 ht2.1 ht2.2 y.val hy2 with ⟨_,hv2⟩ | ⟨hact2,hv2⟩ | ⟨p2,a2,hay2,ha2,hact2,hv2⟩
      · exact (copyNo h hd2 y.val hv2).elim
      · exfalso
        obtain ⟨_,hom1⟩ := negV h hd1 y.val hv1
        obtain ⟨_,hom2⟩ := negV h hd2 y.val hv2
        rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
        · obtain ⟨x,hx⟩ := cInj h hd2 (n + A1.length) hlt
          exact hx (by rw [hom1, hom2])
        · obtain ⟨x,hx⟩ := cInj h hd1 (n + A2.length) hlt
          exact hx (by rw [hom1, hom2])
      · exact Or.inl fun b => caseNB h hd1 hd2 hR' hne hy1 hy2 hact1 hv1 p2 a2 hay2 ha2 hact2 hv2 b
    · rcases shape t2 ht2.1 ht2.2 y.val hy2 with ⟨_,hv2⟩ | ⟨hact2,hv2⟩ | ⟨p2,a2,hay2,ha2,hact2,hv2⟩
      · exact (copyNo h hd2 y.val hv2).elim
      · exact Or.inl fun b =>
          caseNB h hd2 hd1 hR'' hne.symm hy2 hy1 hact2 hv2 p1 a1 hay1 ha1 hact1 hv1 b
      · by_cases hp : p1 = p2
        · subst hp
          exact Or.inr ⟨!p1,caseSame h hd1 hd2 hR' hne hy1 hy2 p1 a1 a2 hay1 ha1 hact1 hv1
            hay2 ha2 hact2 hv2⟩
        · have e : p2 = !p1 := by cases p1 <;> cases p2 <;> simp_all
          subst e
          have s1 := mixedSide h hd1 hd2 hR' hne hy1 hy2 p1 a1 a2 hact1 hv1 hay2 ha2 hact2 hv2
          have s2 := mixedSide h hd2 hd1 hR'' hne.symm hy2 hy1 (!p1) a2 a1 hact2 hv2 hay1 ha1 hact1
            (by simpa using hv1)
          refine Or.inl fun b => ?_
          by_cases hb : b = !p1
          · subst hb
            exact s1
          · have e : b = !(!p1) := by cases b <;> cases p1 <;> simp_all
            rw [e]
            exact s2

theorem xorDer {n : ℕ} {y : Fin n} {g : F n} {gs : List Gate} {o : ℕ} (h : Ctx n y g gs o) :
    (3 ≤ gs.length ∧ Der (initial n) g (gs.length - 3) ∧
      Der (initial n) (fun x => !g x) (gs.length - 3)) ∨
    (4 ≤ gs.length ∧ Der (initial n) g (gs.length - 4)) ∨
    (4 ≤ gs.length ∧ Der (initial n) (fun x => !g x) (gs.length - 4)) := by
  have e0 : (fun x : X n => om gs n o (Function.update x y false)) = g :=
    funext fun x => by rw [outEq h]; simp
  have e1 : (fun x : X n => om gs n o (Function.update x y true)) = fun x => !g x :=
    funext fun x => by rw [outEq h]; simp
  rcases xorFree h with h3 | ⟨b,Z,hZ,hg⟩
  · obtain ⟨Z0,hZ0,hg0⟩ := h3 false
    obtain ⟨Z1,hZ1,hg1⟩ := h3 true
    obtain ⟨d0,l0⟩ := side gs y false h.1 Z0 hg0 o
    obtain ⟨d1,l1⟩ := side gs y true h.1 Z1 hg1 o
    rw [e0] at d0
    rw [e1] at d1
    exact Or.inl ⟨by omega,extendD d0 (fun _ e => e) (by omega),extendD d1 (fun _ e => e) (by omega)⟩
  · obtain ⟨d,l⟩ := side gs y b h.1 Z hg o
    cases b
    · rw [e0] at d
      exact Or.inr (Or.inl ⟨by omega,extendD d (fun _ e => e) (by omega)⟩)
    · rw [e1] at d
      exact Or.inr (Or.inr ⟨by omega,extendD d (fun _ e => e) (by omega)⟩)

theorem derThen {α : Type} {S : Set (Fn α)} {f f' : Fn α} {k m : ℕ} (h : Der S f k)
    (hn : ∀ U : Set (Fn α), S ⊆ U → f ∈ U → Der U f' m) : Der S f' (k + m) := by
  induction k generalizing S with
  | zero => simpa using hn S (fun _ e => e) h
  | succ k ih =>
    rcases h with hf | ⟨v,hv,ht⟩
    · exact extendD (hn S (fun _ e => e) hf) (fun _ e => e) (by omega)
    · rw [show k + 1 + m = (k + m) + 1 by omega]
      exact Or.inr ⟨v,hv,ih ht (fun U hU hf => hn U (fun _ e => hU (Set.mem_insert_of_mem _ e)) hf)⟩

theorem derNot {α : Type} {S : Set (Fn α)} {f : Fn α} {k : ℕ} (h : Der S f k) :
    Der S (fun x => !f x) (k + 1) :=
  derThen h (fun _ _ hf => Or.inr ⟨fun x => !f x,Or.inl ⟨f,hf,rfl⟩,Set.mem_insert ..⟩)

theorem derUp {n k : ℕ} {f : F n} (h : Der (initial n) f k) :
    Der (initial (n + 1)) (fun x : X (n + 1) => f (fun i : Fin n => x i.castSucc)) k := by
  obtain ⟨g',hd,he⟩ := transport (fun (z : X n) (x : X (n + 1)) => z = fun i : Fin n => x i.castSucc)
    (T := initial (n + 1)) h (by
      rintro v (⟨b,rfl⟩ | ⟨i,rfl⟩)
      · exact ⟨fun _ => b,Or.inl ⟨b,rfl⟩,fun _ _ _ => rfl⟩
      · exact ⟨fun x => x i.castSucc,Or.inr ⟨i.castSucc,rfl⟩,fun z x e => by rw [e]⟩)
  have e : g' = fun x : X (n + 1) => f (fun i : Fin n => x i.castSucc) :=
    funext fun x => (he _ x rfl).symm
  rw [← e]
  exact hd

theorem derDown {n k : ℕ} {f : F n}
    (h : Der (initial (n + 1)) (fun x : X (n + 1) => f (fun i : Fin n => x i.castSucc)) k) :
    Der (initial n) f k := by
  obtain ⟨g',hd,he⟩ := transport (fun (x : X (n + 1)) (z : X n) =>
      x = fun i : Fin (n + 1) => if hi : i.val < n then z ⟨i.val,hi⟩ else false)
    (T := initial n) h (by
      rintro v (⟨b,rfl⟩ | ⟨i,rfl⟩)
      · exact ⟨fun _ => b,Or.inl ⟨b,rfl⟩,fun _ _ _ => rfl⟩
      · by_cases hi : i.val < n
        · exact ⟨fun z => z ⟨i.val,hi⟩,Or.inr ⟨⟨i.val,hi⟩,rfl⟩,fun x z e => by rw [e]; simp [hi]⟩
        · exact ⟨fun _ => false,Or.inl ⟨false,rfl⟩,fun x z e => by rw [e]; simp [hi]⟩)
  have e : g' = f := funext fun z => by
    rw [← he _ z rfl]
    congr 1
    funext i
    simp
  rw [← e]
  exact hd

theorem lowDer {n : ℕ} (y : Fin n) (g : F n) (nc : ∃ x x', g x ≠ g x')
    (hy : ∀ x, g (flp y x) = g x) (r : ℕ)
    (hH : HasCircuitSize n (fun x : X n => xor (x y) (g x)) r) :
    (3 ≤ r ∧ Der (initial n) g (r - 3) ∧ Der (initial n) (fun x => !g x) (r - 3)) ∨
    (4 ≤ r ∧ Der (initial n) g (r - 4)) ∨
    (4 ≤ r ∧ Der (initial n) (fun x => !g x) (r - 4)) := by
  classical
  have hex : ∃ k, HasCircuitSize n (fun x : X n => xor (x y) (g x)) k := ⟨r,hH⟩
  obtain ⟨C,hC,hsz,hev⟩ := Nat.find_spec hex
  have hmr : Nat.find hex ≤ r := Nat.find_min' hex hH
  have hfun : circuitFun n C = fun x : X n => xor (x y) (g x) := funext hev
  have hmin : IsMinimalCircuit n C := by
    refine ⟨hC,fun D hD hDf => ?_⟩
    have hD' : HasCircuitSize n (fun x : X n => xor (x y) (g x)) D.size :=
      ⟨D,hD,le_refl _,fun x => by
        have := congrFun hDf x
        rw [hfun] at this
        exact this⟩
    have := Nat.find_min' hex hD'
    omega
  have ncf : ∃ x x', (fun x : X n => xor (x y) (g x)) x ≠ (fun x : X n => xor (x y) (g x)) x' := by
    obtain ⟨x,_⟩ := nc
    refine ⟨x,flp y x,?_⟩
    show xor (x y) (g x) ≠ xor (flp y x y) (g (flp y x))
    rw [hy x]
    simp [flp]
  have ctx : Ctx n y g C.gates C.output := by
    refine ⟨fun t ht => hC t ht,?_,?_,hev,hy,nc⟩
    · intro A t B hd i e
      exact noFree _ C ncf hmin hfun A t B hd (fun _ _ hw => by rw [e]; exact hw i)
    · intro A t B hd c e
      exact noFree _ C ncf hmin hfun A t B hd (fun _ hc _ => by rw [e]; exact hc c)
  simp only [Circuit.size] at hsz
  rcases xorDer ctx with ⟨h3,d0,d1⟩ | ⟨h4,d⟩ | ⟨h4,d⟩
  · exact Or.inl ⟨by omega,extendD d0 (fun _ e => e) (by omega),extendD d1 (fun _ e => e) (by omega)⟩
  · exact Or.inr (Or.inl ⟨by omega,extendD d (fun _ e => e) (by omega)⟩)
  · exact Or.inr (Or.inr ⟨by omega,extendD d (fun _ e => e) (by omega)⟩)

theorem lowBoth {n : ℕ} (y : Fin n) (g : F n) (nc : ∃ x x', g x ≠ g x')
    (hy : ∀ x, g (flp y x) = g x) (s : ℕ)
    (hH : HasCircuitSize n (fun x : X n => xor (x y) (g x)) (s + 3)) :
    Der (initial n) g s ∧ Der (initial n) (fun x => !g x) s := by
  rcases lowDer y g nc hy (s + 3) hH with ⟨_,d0,d1⟩ | ⟨h4,d⟩ | ⟨h4,d⟩
  · exact ⟨by simpa using d0,by simpa using d1⟩
  · have e : s + 3 - 4 + 1 = s := by omega
    exact ⟨extendD d (fun _ e => e) (by omega),e ▸ derNot d⟩
  · have e : s + 3 - 4 + 1 = s := by omega
    have d' := derNot d
    rw [e] at d'
    have e2 : (fun x : X n => !!g x) = g := funext fun x => by simp
    exact ⟨e2 ▸ d',extendD d (fun _ e => e) (by omega)⟩

theorem xorLow (n s : ℕ) (g : F n) (nc : ∃ y y' : X n, g y ≠ g y')
    (hH : HasCircuitSize (n + 1)
      (fun x : X (n + 1) => xor (x (Fin.last n)) (g (fun i : Fin n => x i.castSucc))) (s + 3)) :
    HasCircuitSize n g s ∧ HasCircuitSize n (fun y : X n => !(g y)) s := by
  have nc' : ∃ x x' : X (n + 1), (fun x : X (n + 1) => g (fun i : Fin n => x i.castSucc)) x ≠
      (fun x : X (n + 1) => g (fun i : Fin n => x i.castSucc)) x' := by
    obtain ⟨z1,z2,hne⟩ := nc
    refine ⟨fun i => if hi : i.val < n then z1 ⟨i.val,hi⟩ else false,
      fun i => if hi : i.val < n then z2 ⟨i.val,hi⟩ else false,?_⟩
    simpa using hne
  have hy' : ∀ x : X (n + 1), (fun x : X (n + 1) => g (fun i : Fin n => x i.castSucc))
      (flp (Fin.last n) x) = (fun x : X (n + 1) => g (fun i : Fin n => x i.castSucc)) x := by
    intro x
    simp [flp, Function.update_of_ne, Fin.castSucc_ne_last]
  obtain ⟨d0,d1⟩ := lowBoth (Fin.last n) _ nc' hy' s hH
  have nc2 : ∃ y y' : X n, (fun y : X n => !(g y)) y ≠ (fun y : X n => !(g y)) y' := by
    obtain ⟨z1,z2,hne⟩ := nc
    exact ⟨z1,z2,by simpa using hne⟩
  exact ⟨equivCan g s nc (toCan (S := initial n) (derDown d0)),
    equivCan _ s nc2 (toCan (S := initial n) (derDown (f := fun y : X n => !(g y)) d1))⟩

theorem xorUp1 {n k : ℕ} (y : Fin n) {g : F n} (h : Der (initial n) g k) :
    Der (initial n) (fun x : X n => xor (x y) (g x)) (k + 4) := by
  refine derThen h (fun U hU hg => ?_)
  have hy : (fun x : X n => x y) ∈ U := hU (Or.inr ⟨y,rfl⟩)
  refine Or.inr ⟨bin false (fun x : X n => x y) g,Or.inr ⟨false,_,hy,g,hg,rfl⟩,
    Or.inr ⟨bin true (fun x : X n => x y) g,Or.inr ⟨true,_,Or.inr hy,g,Or.inr hg,rfl⟩,
    Or.inr ⟨fun x => !(bin true (fun x : X n => x y) g x),Or.inl ⟨_,Or.inl rfl,rfl⟩,
    Or.inr ⟨bin true (bin false (fun x : X n => x y) g) (fun x => !(bin true (fun x : X n => x y) g x)),
      Or.inr ⟨true,_,Or.inr (Or.inr (Or.inl rfl)),_,Or.inl rfl,rfl⟩,Or.inl ?_⟩⟩⟩⟩
  funext x
  cases hx : x y <;> cases hgx : g x <;> simp [bin, hx, hgx]

theorem xorUp2 {n k : ℕ} (y : Fin n) {g : F n} (h : Der (initial n) (fun x => !g x) k) :
    Der (initial n) (fun x : X n => xor (x y) (g x)) (k + 4) := by
  refine derThen h (fun U hU hg => ?_)
  have hy : (fun x : X n => x y) ∈ U := hU (Or.inr ⟨y,rfl⟩)
  refine Or.inr ⟨bin true (fun x : X n => x y) (fun x => !g x),Or.inr ⟨true,_,hy,_,hg,rfl⟩,
    Or.inr ⟨bin false (fun x : X n => x y) (fun x => !g x),Or.inr ⟨false,_,Or.inr hy,_,Or.inr hg,rfl⟩,
    Or.inr ⟨fun x => !(bin false (fun x : X n => x y) (fun x => !g x) x),Or.inl ⟨_,Or.inl rfl,rfl⟩,
    Or.inr ⟨bin false (bin true (fun x : X n => x y) (fun x => !g x))
        (fun x => !(bin false (fun x : X n => x y) (fun x => !g x) x)),
      Or.inr ⟨false,_,Or.inr (Or.inr (Or.inl rfl)),_,Or.inl rfl,rfl⟩,Or.inl ?_⟩⟩⟩⟩
  funext x
  cases hx : x y <;> cases hgx : g x <;> simp [bin, hx, hgx]

theorem xorExact (n s t : ℕ) (g : F n) (nc : ∃ y y' : X n, g y ≠ g y')
    (hs : ∀ r : ℕ, HasCircuitSize n g r ↔ s ≤ r)
    (ht : ∀ r : ℕ, HasCircuitSize n (fun y : X n => !(g y)) r ↔ t ≤ r) (hst : s ≠ t) (r : ℕ) :
    HasCircuitSize (n + 1)
      (fun x : X (n + 1) => xor (x (Fin.last n)) (g (fun i : Fin n => x i.castSucc))) r ↔
      min s t + 4 ≤ r := by
  constructor
  · intro hH
    by_cases h3 : r < 3
    · obtain ⟨h0,h1⟩ := xorLow n 0 g nc (hcsMono hH (by omega))
      have := (hs 0).1 h0
      have := (ht 0).1 h1
      omega
    · obtain ⟨h0,h1⟩ := xorLow n (r - 3) g nc (hcsMono hH (by omega))
      have := (hs _).1 h0
      have := (ht _).1 h1
      omega
  · intro hr
    have ncf : ∃ x x' : X (n + 1),
        (fun x : X (n + 1) => xor (x (Fin.last n)) (g (fun i : Fin n => x i.castSucc))) x ≠
        (fun x : X (n + 1) => xor (x (Fin.last n)) (g (fun i : Fin n => x i.castSucc))) x' := by
      refine ⟨fun _ => false,Function.update (fun _ => false) (Fin.last n) true,?_⟩
      simp [Function.update_of_ne, Fin.castSucc_ne_last]
    rcases le_total s t with hle | hle
    · have d := xorUp1 (Fin.last n) (derUp (origDer ((hs s).2 (le_refl s))))
      exact hcsMono (equivCan _ _ ncf (toCan (S := initial (n + 1)) d)) (by omega)
    · have d := xorUp2 (Fin.last n) (g := fun x : X (n + 1) => g (fun i : Fin n => x i.castSucc))
        (derUp (f := fun y : X n => !(g y)) (origDer ((ht t).2 (le_refl t))))
      exact hcsMono (equivCan _ _ ncf (toCan (S := initial (n + 1)) d)) (by omega)

def Mn (n : ℕ) (f : F n) (gs : List Gate) (o : ℕ) : Prop :=
  FanInTwo ⟨gs,0⟩ ∧
  (∀ A t B, gs = A ++ t :: B → ∀ i, (fun x : X n => val t (W A (List.ofFn x))) ≠
      atWire (fun x : X n => W A (List.ofFn x)) i) ∧
  (∀ A t B, gs = A ++ t :: B → ∀ c : Bool, (fun x : X n => val t (W A (List.ofFn x))) ≠ fun _ => c) ∧
  (∀ x, om gs n o x = f x)

theorem mnOf {n : ℕ} (f : F n) (ncf : ∃ x x', f x ≠ f x') (r : ℕ) (hH : HasCircuitSize n f r) :
    ∃ gs o, Mn n f gs o ∧ gs.length ≤ r := by
  classical
  have hex : ∃ k, HasCircuitSize n f k := ⟨r,hH⟩
  obtain ⟨C,hC,hsz,hev⟩ := Nat.find_spec hex
  have hmr : Nat.find hex ≤ r := Nat.find_min' hex hH
  have hfun : circuitFun n C = f := funext hev
  have hmin : IsMinimalCircuit n C := by
    refine ⟨hC,fun D hD hDf => ?_⟩
    have hD' : HasCircuitSize n f D.size :=
      ⟨D,hD,le_refl _,fun x => by
        have := congrFun hDf x
        rw [hfun] at this
        exact this⟩
    have := Nat.find_min' hex hD'
    omega
  simp only [Circuit.size] at hsz
  refine ⟨C.gates,C.output,⟨fun t ht => hC t ht,?_,?_,hev⟩,by omega⟩
  · intro A t B hd i e
    exact noFree _ C ncf hmin hfun A t B hd (fun _ _ hw => by rw [e]; exact hw i)
  · intro A t B hd c e
    exact noFree _ C ncf hmin hfun A t B hd (fun _ hc _ => by rw [e]; exact hc c)

theorem mNC {n : ℕ} {f : F n} {gs : List Gate} {o : ℕ} (h : Mn n f gs o)
    {A B : List Gate} {t : Gate} (hd : gs = A ++ t :: B) (c : Bool) :
    ∃ x, om gs n (n + A.length) x ≠ c := by
  by_contra hc
  push Not at hc
  exact h.2.2.1 A t B hd c (funext fun x => by rw [← omWire hd]; exact hc x)

theorem mHit {n : ℕ} {f : F n} {gs : List Gate} {o : ℕ} (h : Mn n f gs o)
    (i : ℕ) (hi : i < n + gs.length) (c : Bool) : ∃ x, om gs n i x = c := by
  by_cases h1 : i < n
  · refine ⟨fun _ => c,?_⟩
    have := omIn gs (⟨i,h1⟩ : Fin n) (fun _ => c)
    simpa using this
  · obtain ⟨A,t,B,hd,rfl⟩ := gateAt gs i (by omega) hi
    obtain ⟨x,hx⟩ := mNC h hd (!c)
    exact ⟨x,by cases c <;> simpa using hx⟩

theorem mCopyNo {n : ℕ} {f : F n} {gs : List Gate} {o : ℕ} (h : Mn n f gs o)
    {A B : List Gate} {t : Gate} (hd : gs = A ++ t :: B) (i0 : ℕ)
    (hv : ∀ wl : List Bool, val t wl = wl.getD i0 false) : False :=
  h.2.1 A t B hd i0 (funext fun x => by simp only [atWire]; exact hv _)

theorem mNegV {n : ℕ} {f : F n} {gs : List Gate} {o : ℕ} (h : Mn n f gs o)
    {A B : List Gate} {t : Gate} (hd : gs = A ++ t :: B) (i0 : ℕ)
    (hv : ∀ wl : List Bool, val t wl = !wl.getD i0 false) :
    i0 < n + A.length ∧ ∀ x, om gs n (n + A.length) x = !om gs n i0 x := by
  have h1 : i0 < n + A.length := by
    by_contra hc
    exact h.2.2.1 A t B hd true (funext fun x => by
      rw [hv, W_beyond _ _ _ (by simp; omega)]; rfl)
  exact ⟨h1,fun x => by rw [omWire hd, hv, omPre hd x i0 h1]⟩

theorem mBinV {n : ℕ} {f : F n} {gs : List Gate} {o : ℕ} (h : Mn n f gs o)
    {A B : List Gate} {t : Gate} (hd : gs = A ++ t :: B) (p : Bool) (i0 a : ℕ)
    (hv : ∀ wl : List Bool, val t wl = bn p (wl.getD i0 false) (wl.getD a false)) :
    i0 < n + A.length ∧ a < n + A.length ∧
      ∀ x, om gs n (n + A.length) x = bn p (om gs n i0 x) (om gs n a x) := by
  have key : ∀ i1 i2 : ℕ, (∀ wl : List Bool, val t wl = bn p (wl.getD i1 false) (wl.getD i2 false)) →
      i1 < n + A.length := by
    intro i1 i2 hv'
    by_contra hc
    cases p
    · exact h.2.1 A t B hd i2 (funext fun x => by
        simp only [atWire]
        rw [hv', W_beyond _ _ _ (by simp; omega)]; simp [bn])
    · exact h.2.2.1 A t B hd false (funext fun x => by
        rw [hv', W_beyond _ _ _ (by simp; omega)]; simp [bn])
  have h1 := key i0 a hv
  have h2 := key a i0 (fun wl => by rw [hv]; cases p <;> simp [bn, Bool.and_comm, Bool.or_comm])
  exact ⟨h1,h2,fun x => by rw [omWire hd, hv, omPre hd x i0 h1, omPre hd x a h2]⟩

theorem freeIn {n : ℕ} (gs : List Gate) (hgs : FanInTwo ⟨gs,0⟩) (z : Fin n) (b : Bool) (i : ℕ)
    (hr : rdw gs n z.val i) : Good gs n z b i := by
  obtain ⟨A,t,B,hd,rfl,ha⟩ := hr
  have := decLen hd
  exact ⟨by omega,by omega,freeRead z b hgs hd z.val ha b (fun x => by rw [omIn]; simp)⟩

theorem soleQ {n : ℕ} (gs : List Gate) (z : Fin n) (Q : ℕ → Prop) (hQz : Q z.val)
    (hQ : ∀ A t B, gs = A ++ t :: B → ¬ Q (n + A.length) → ∀ i ∈ active t, Q i → n + A.length ≤ i)
    (v : X n) : ∀ i, ¬ Q i → om gs n i v = om gs n i (flp z v) := by
  refine sens gs z Q v hQz (fun A t B hd hq hpre => ?_)
  refine val_congr t _ _ (fun i hi => ?_)
  by_cases hqi : Q i
  · have := hQ A t B hd hq i hi hqi
    rw [W_beyond _ _ _ (by simp; omega), W_beyond _ _ _ (by simp; omega)]
  · exact hpre i hqi

theorem selfUpd {n : ℕ} (v : X n) (z : Fin n) (b : Bool) (h : v z = b) : Function.update v z b = v := by
  rw [← h]
  exact Function.update_eq_self z v

theorem elim1 {n : ℕ} (f : F n) (z : Fin n) (b : Bool) (r : ℕ)
    (dep : ∃ v, f (flp z v) ≠ f v) (ncb : ∃ v v', v z = b ∧ v' z = b ∧ f v ≠ f v')
    (hH : HasCircuitSize n f r) :
    1 ≤ r ∧ Der (initial n) (fun v => f (Function.update v z b)) (r - 1) := by
  classical
  obtain ⟨C,hC,hsz,hev⟩ := hH
  have hgs : FanInTwo ⟨C.gates,0⟩ := fun t ht => hC t ht
  have hom : ∀ x, om C.gates n C.output x = f x := hev
  obtain ⟨R,hR⟩ := rdFin C.gates n z.val
  simp only [Circuit.size] at hsz
  by_cases hne : R.Nonempty
  · obtain ⟨i,hi⟩ := hne
    have hg := freeIn C.gates hgs z b i ((hR i).1 hi)
    have hsd := side C.gates z b hgs {i} (fun j hj => by
      rw [Finset.mem_singleton] at hj; subst hj; exact hg) C.output
    simp only [Finset.card_singleton] at hsd
    refine ⟨by omega,?_⟩
    have e : (fun x => om C.gates n C.output (Function.update x z b)) =
        fun v => f (Function.update v z b) := funext fun x => hom _
    rw [← e]
    exact extendD hsd.1 (fun _ e => e) (by omega)
  · exfalso
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have key : ∀ v i, i ≠ z.val → om C.gates n i v = om C.gates n i (flp z v) := fun v =>
      soleQ C.gates z (fun i => i = z.val) rfl (fun A t B hd _ i hi hq => by
        exfalso
        have : n + A.length ∈ R := (hR _).2 ⟨A,t,B,hd,rfl,hq ▸ hi⟩
        rw [hne] at this
        simp at this) v
    by_cases ho : C.output = z.val
    · obtain ⟨v,v',h1,h2,hv⟩ := ncb
      apply hv
      rw [← hom, ← hom, ho, omIn, omIn, h1, h2]
    · obtain ⟨v,hv⟩ := dep
      apply hv
      rw [← hom, ← hom]
      exact (key v _ ho).symm

theorem elim2 {n : ℕ} {f : F n} {gs : List Gate} {o : ℕ} (h : Mn n f gs o) (z : Fin n) (b : Bool)
    (dep : ∃ v, f (flp z v) ≠ f v) (ncb : ∃ v v', v z = b ∧ v' z = b ∧ f v ≠ f v') :
    (∃ Z : Finset ℕ, 2 ≤ Z.card ∧ ∀ i ∈ Z, Good gs n z b i) ∨
    ∃ A t B a, gs = A ++ t :: B ∧ (∀ i, rdw gs n z.val i → i = n + A.length) ∧ a ≠ z.val ∧
      a < n + A.length ∧ a ∈ active t ∧
      ∀ v, om gs n (n + A.length) v = bn b (v z) (om gs n a v) := by
  classical
  obtain ⟨R,hR⟩ := rdFin gs n z.val
  have hfree : ∀ i ∈ R, Good gs n z b i := fun i hi => freeIn gs h.1 z b i ((hR i).1 hi)
  have indep : ∀ (Q : ℕ → Prop), Q z.val → ¬ Q o →
      (∀ A t B, gs = A ++ t :: B → ¬ Q (n + A.length) → ∀ i ∈ active t, Q i → n + A.length ≤ i) →
      False := by
    intro Q hQz hQo hQ
    obtain ⟨v,hv⟩ := dep
    apply hv
    rw [← h.2.2.2, ← h.2.2.2]
    exact (soleQ gs z Q hQz hQ v o hQo).symm
  obtain ⟨w,w',hw1,hw2,hw⟩ := ncb
  have oz : o ≠ z.val := by
    intro ho
    apply hw
    rw [← h.2.2.2, ← h.2.2.2, ho, omIn, omIn, hw1, hw2]
  rcases Nat.lt_or_ge R.card 2 with hc | hc
  swap
  · exact Or.inl ⟨R,hc,hfree⟩
  have hc1 : R.card = 0 ∨ R.card = 1 := by omega
  rcases hc1 with hc0 | hc1
  · exfalso
    rw [Finset.card_eq_zero] at hc0
    refine indep (fun i => i = z.val) rfl oz (fun A t B hd _ i hi hq => ?_)
    exfalso
    have : n + A.length ∈ R := (hR _).2 ⟨A,t,B,hd,rfl,hq ▸ hi⟩
    rw [hc0] at this
    simp at this
  obtain ⟨i0,hi0⟩ := Finset.card_eq_one.1 hc1
  have hsole : ∀ i, rdw gs n z.val i → i = i0 := fun i hi => by
    have := (hR i).2 hi
    rw [hi0] at this
    simpa using this
  obtain ⟨A,t,B,hd,rfl,hza⟩ := (hR i0).1 (by rw [hi0]; simp)
  have hmem : t ∈ gs := by rw [hd]; simp
  have constCase : ∀ c : Bool, (∀ v, om gs n (n + A.length) (Function.update v z b) = c) →
      ∃ Z : Finset ℕ, 2 ≤ Z.card ∧ ∀ i ∈ Z, Good gs n z b i := by
    intro c hcst
    by_cases hq : ∃ q, rdw gs n (n + A.length) q ∧ q ≠ n + A.length
    · obtain ⟨q,hq,hne⟩ := hq
      refine ⟨{n + A.length, q},by rw [Finset.card_pair hne.symm],fun i hi => ?_⟩
      rw [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact hfree _ (by rw [hi0]; simp)
      · obtain ⟨A',t',B',hd',rfl,ha'⟩ := hq
        have := decLen hd'
        exact ⟨by omega,by omega,freeRead z b h.1 hd' _ ha' c hcst⟩
    · exfalso
      push Not at hq
      by_cases ho : o = n + A.length
      · apply hw
        rw [← h.2.2.2, ← h.2.2.2, ho, ← selfUpd w z b hw1, ← selfUpd w' z b hw2, hcst, hcst]
      · refine indep (fun i => i = z.val ∨ i = n + A.length) (Or.inl rfl)
          (fun e => e.elim oz ho) (fun A' t' B' hd' hQ' i hi hq' => ?_)
        rcases hq' with rfl | rfl
        · exact absurd (hsole _ ⟨A',t',B',hd',rfl,hi⟩) (fun e => hQ' (Or.inr e))
        · exact absurd (hq _ ⟨A',t',B',hd',rfl,hi⟩) (fun e => hQ' (Or.inr e))
  rcases shape t (h.1 t hmem).1 (h.1 t hmem).2 z.val hza with ⟨_,hv⟩ | ⟨_,hv⟩ | ⟨p,a,haz,haa,hact,hv⟩
  · exact (mCopyNo h hd z.val hv).elim
  · obtain ⟨_,he⟩ := mNegV h hd z.val hv
    exact Or.inl (constCase (!b) (fun v => by rw [he, omIn]; simp))
  · obtain ⟨_,ha,he⟩ := mBinV h hd p z.val a hv
    by_cases hpb : p = b
    · subst hpb
      exact Or.inr ⟨A,t,B,a,hd,hsole,haz,ha,haa,fun v => by rw [he, omIn]⟩
    · exact Or.inl (constCase b (fun v => by
        rw [he, omIn]
        cases p <;> cases b <;> simp_all [bn]))

theorem derH {n k : ℕ} {f : F n} (nc : ∃ x y, f x ≠ f y) (d : Der (initial n) f k) :
    HasCircuitSize n f k :=
  equivCan f k nc (toCan d)

theorem before {n : ℕ} (gs : List Gate) (x : Fin n) (L : ℕ)
    (hs : ∀ i, rdw gs n x.val i → i = n + L) (v : X n) (i : ℕ) (hi : i ≠ x.val) (hl : i < n + L) :
    om gs n i v = om gs n i (flp x v) := by
  refine soleQ gs x (fun j => j = x.val ∨ n + L ≤ j) (Or.inl rfl)
    (fun A t B hd hq j hj hqj => ?_) v i (fun e => e.elim hi (by omega))
  rcases hqj with rfl | hqj
  · exact absurd (hs _ ⟨A,t,B,hd,rfl,hj⟩) (fun e => hq (Or.inr (by omega)))
  · have : ¬ (n + L ≤ n + A.length) := fun e => hq (Or.inr e)
    omega

theorem absorb {n : ℕ} {f : F n} {gs : List Gate} {o : ℕ} (h : Mn n f gs o) (z : Fin n) (b : Bool)
    {A B : List Gate} {t : Gate} (a : ℕ) (hd : gs = A ++ t :: B)
    (hs : ∀ i, rdw gs n z.val i → i = n + A.length) (haz : a ≠ z.val) (ha : a < n + A.length)
    (he : ∀ v, om gs n (n + A.length) v = bn b (v z) (om gs n a v)) (oz : o ≠ z.val)
    (v : X n) (hv : om gs n a v = !b) : f (flp z v) = f v := by
  rw [← h.2.2.2, ← h.2.2.2]
  symm
  refine sens gs z (fun i => i = z.val) v rfl (fun A' t' B' hd' _ hpre => ?_) o oz
  by_cases hr : z.val ∈ active t'
  · have hl : n + A'.length = n + A.length := hs _ ⟨A',t',B',hd',rfl,hr⟩
    obtain ⟨rfl,rfl⟩ := sameGate hd' hd (by omega)
    rw [← omWire hd, ← omWire hd, he, he]
    have e2 : om gs n a (flp z v) = om gs n a v := by
      rw [← omPre hd _ a ha, ← omPre hd _ a ha]
      exact (hpre a haz).symm
    rw [e2, hv]
    cases b <;> simp [bn]
  · exact val_congr t' _ _ (fun i hi => hpre i (fun e => hr (e ▸ hi)))

theorem clash {n : ℕ} {f : F n} {gs : List Gate} {o : ℕ} (h : Mn n f gs o) (x z : Fin n)
    (hxz : x ≠ z)
    (sz : ∀ v, v x = true → f (flp z v) ≠ f v) (sx : ∀ v, v z = false → f (flp x v) ≠ f v)
    (oz : o ≠ z.val) (ox : o ≠ x.val)
    {Az Bz : List Gate} {tz : Gate} (az : ℕ) (hdz : gs = Az ++ tz :: Bz)
    (hsz : ∀ i, rdw gs n z.val i → i = n + Az.length) (hazz : az ≠ z.val)
    (haz : az < n + Az.length) (hmz : az ∈ active tz)
    (hez : ∀ v, om gs n (n + Az.length) v = bn false (v z) (om gs n az v))
    {Ax Bx : List Gate} {tx : Gate} (ax : ℕ) (hdx : gs = Ax ++ tx :: Bx)
    (hsx : ∀ i, rdw gs n x.val i → i = n + Ax.length) (haxx : ax ≠ x.val)
    (hax : ax < n + Ax.length) (hmx : ax ∈ active tx)
    (hex : ∀ v, om gs n (n + Ax.length) v = bn true (v x) (om gs n ax v)) : False := by
  have Sz : ∀ v, v x = true → om gs n az v = false := fun v hv => by
    by_contra hc
    exact sz v hv (absorb h z false az hdz hsz hazz haz hez oz v (by simpa using hc))
  have Sx : ∀ v, v z = false → om gs n ax v = true := fun v hv => by
    by_contra hc
    exact sx v hv (absorb h x true ax hdx hsx haxx hax hex ox v (by simpa using hc))
  have lz := decLen hdz
  have lx := decLen hdx
  rcases Nat.lt_trichotomy Az.length Ax.length with hlt | heq | hgt
  · have hne : az ≠ x.val := by
      rintro rfl
      have := hsx _ ⟨Az,tz,Bz,hdz,rfl,hmz⟩
      omega
    obtain ⟨v,hv⟩ := mHit h az (by omega) true
    have e := before gs x Ax.length hsx v az hne (by omega)
    by_cases hvx : v x = true
    · have := Sz v hvx
      rw [hv] at this
      exact Bool.noConfusion this
    · have := Sz (flp x v) (by simpa [flp] using hvx)
      rw [← e, hv] at this
      exact Bool.noConfusion this
  · obtain ⟨rfl,rfl⟩ := sameGate hdz hdx heq
    have e1 := hez (fun i => decide (i = z))
    have e2 := hex (fun i => decide (i = z))
    rw [e2] at e1
    simp [bn, hxz] at e1
  · have hne : ax ≠ z.val := by
      rintro rfl
      have := hsz _ ⟨Ax,tx,Bx,hdx,rfl,hmx⟩
      omega
    obtain ⟨v,hv⟩ := mHit h ax (by omega) false
    have e := before gs z Az.length hsz v ax hne (by omega)
    by_cases hvz : v z = false
    · have := Sx v hvz
      rw [hv] at this
      exact Bool.noConfusion this
    · have := Sx (flp z v) (by simpa [flp] using hvz)
      rw [← e, hv] at this
      exact Bool.noConfusion this

def pf {n : ℕ} (g : F n) (x z : Fin n) : F n := fun v => xor (g v) (v x && !(v z))

theorem pairLow {n : ℕ} (g : F n) (x z : Fin n) (hxz : x ≠ z) (nc : ∃ v v', g v ≠ g v')
    (hgx : ∀ v, g (flp x v) = g v) (hgz : ∀ v, g (flp z v) = g v) (s : ℕ)
    (hH : HasCircuitSize n (pf g x z) (s + 5)) :
    Der (initial n) g s ∧ Der (initial n) (fun v => !g v) s := by
  have fz : ∀ v, pf g x z (flp z v) = xor (g v) (v x && v z) := fun v => by
    unfold pf
    rw [hgz]
    simp [flp, Function.update_of_ne hxz]
  have fx : ∀ v, pf g x z (flp x v) = xor (g v) (!(v x) && !(v z)) := fun v => by
    unfold pf
    rw [hgx]
    simp [flp, Function.update_of_ne hxz.symm]
  have sz : ∀ v, v x = true → pf g x z (flp z v) ≠ pf g x z v := fun v hv => by
    rw [fz]
    unfold pf
    rw [hv]
    cases g v <;> cases v z <;> simp
  have sx : ∀ v, v z = false → pf g x z (flp x v) ≠ pf g x z v := fun v hv => by
    rw [fx]
    unfold pf
    rw [hv]
    cases g v <;> cases v x <;> simp
  have gx : ∀ v b, g (Function.update v x b) = g v := fun v b => fixed (fun w => hgx w) v b
  have gz : ∀ v b, g (Function.update v z b) = g v := fun v b => fixed (fun w => hgz w) v b
  obtain ⟨u1,u2,hu⟩ := nc
  have ncf : ∃ v v', pf g x z v ≠ pf g x z v' :=
    ⟨Function.update u1 x false,Function.update u2 x false,by simpa [pf, gx] using hu⟩
  obtain ⟨gs,o,hM,hlen⟩ := mnOf (pf g x z) ncf (s + 5) hH
  have depz : ∃ v, pf g x z (flp z v) ≠ pf g x z v := ⟨fun _ => true,sz _ rfl⟩
  have depx : ∃ v, pf g x z (flp x v) ≠ pf g x z v := ⟨fun _ => false,sx _ rfl⟩
  have ncz : ∃ v v', v z = false ∧ v' z = false ∧ pf g x z v ≠ pf g x z v' :=
    ⟨fun _ => false,flp x (fun _ => false),rfl,by simp [flp, Function.update_of_ne hxz.symm],
      (sx _ rfl).symm⟩
  have ncx : ∃ v v', v x = true ∧ v' x = true ∧ pf g x z v ≠ pf g x z v' :=
    ⟨fun _ => true,flp z (fun _ => true),rfl,by simp [flp, Function.update_of_ne hxz],
      (sz _ rfl).symm⟩
  have ez : (fun v => om gs n o (Function.update v z false)) = fun v => xor (v x) (g v) :=
    funext fun v => by
      rw [hM.2.2.2]
      simp [pf, gz, Function.update_of_ne hxz, Bool.xor_comm]
  have ex : (fun v => om gs n o (Function.update v x true)) =
      fun v => xor (v z) ((fun w => !g w) v) :=
    funext fun v => by
      rw [hM.2.2.2]
      simp [pf, gx, Function.update_of_ne hxz.symm, Bool.xor_comm]
  have nc1 : ∃ v v', (fun v : X n => xor (v x) (g v)) v ≠ (fun v : X n => xor (v x) (g v)) v' :=
    ⟨Function.update u1 x false,Function.update u2 x false,by simpa [gx] using hu⟩
  have nc2 : ∃ v v', (fun v : X n => xor (v z) ((fun w => !g w) v)) v ≠
      (fun v : X n => xor (v z) ((fun w => !g w) v)) v' :=
    ⟨Function.update u1 z false,Function.update u2 z false,by simpa [gz] using hu⟩
  rcases elim2 hM z false depz ncz with ⟨Z,hZ2,hZ⟩ | ⟨Az,tz,Bz,az,hdz,hsz,hazz,haz,hmz,hez⟩
  · have hsd := side gs z false hM.1 Z hZ o
    rw [ez] at hsd
    have hh := derH nc1 (extendD hsd.1 (fun _ e => e) (by omega : gs.length - Z.card ≤ s + 3))
    exact lowBoth x g ⟨u1,u2,hu⟩ hgx s hh
  rcases elim2 hM x true depx ncx with ⟨Z,hZ2,hZ⟩ | ⟨Ax,tx,Bx,ax,hdx,hsx,haxx,hax,hmx,hex⟩
  · have hsd := side gs x true hM.1 Z hZ o
    rw [ex] at hsd
    have hh := derH nc2 (extendD hsd.1 (fun _ e => e) (by omega : gs.length - Z.card ≤ s + 3))
    have hb := lowBoth z (fun w => !g w) ⟨u1,u2,by simpa using hu⟩ (fun v => by simp [hgz]) s hh
    have e : (fun v => !(fun w => !g w) v) = g := funext fun v => by simp
    rw [e] at hb
    exact ⟨hb.2,hb.1⟩
  · exfalso
    have oz : o ≠ z.val := by
      intro ho
      obtain ⟨v,v',h1,h2,hv⟩ := ncz
      apply hv
      rw [← hM.2.2.2, ← hM.2.2.2, ho, omIn, omIn, h1, h2]
    have ox : o ≠ x.val := by
      intro ho
      obtain ⟨v,v',h1,h2,hv⟩ := ncx
      apply hv
      rw [← hM.2.2.2, ← hM.2.2.2, ho, omIn, omIn, h1, h2]
    exact clash hM x z hxz sz sx oz ox az hdz hsz hazz haz hmz hez ax hdx hsx haxx hax hmx hex

def tm {n : ℕ} (P N : Finset (Fin n)) : F n :=
  fun v => decide (∀ j ∈ P, v j = true) && decide (∀ j ∈ N, v j = false)

theorem andSet {n : ℕ} (S : Set (F n)) (hS : ∀ i : Fin n, (fun v : X n => v i) ∈ S)
    (P : Finset (Fin n)) (hP : P.Nonempty) :
    Der S (fun v : X n => decide (∀ j ∈ P, v j = true)) (P.card - 1) := by
  classical
  induction hP using Finset.Nonempty.cons_induction with
  | singleton a =>
    have e : (fun v : X n => decide (∀ j ∈ ({a} : Finset (Fin n)), v j = true)) = fun v => v a :=
      funext fun v => by simp
    rw [e]
    exact direct (hS a) _
  | cons a P ha hP ih =>
    have hc : (Finset.cons a P ha).card - 1 = (P.card - 1) + 1 := by
      rw [Finset.card_cons]
      have := hP.card_pos
      omega
    rw [hc]
    refine derThen ih (fun U hU hA => Or.inr ⟨bin true (fun v : X n => v a)
      (fun v : X n => decide (∀ j ∈ P, v j = true)),Or.inr ⟨true,_,hU (hS a),_,hA,rfl⟩,Or.inl ?_⟩)
    funext v
    simp [bin]

theorem orSet {n : ℕ} (S : Set (F n)) (hS : ∀ i : Fin n, (fun v : X n => v i) ∈ S)
    (P : Finset (Fin n)) (hP : P.Nonempty) :
    Der S (fun v : X n => decide (∃ j ∈ P, v j = true)) (P.card - 1) := by
  classical
  induction hP using Finset.Nonempty.cons_induction with
  | singleton a =>
    have e : (fun v : X n => decide (∃ j ∈ ({a} : Finset (Fin n)), v j = true)) = fun v => v a :=
      funext fun v => by simp
    rw [e]
    exact direct (hS a) _
  | cons a P ha hP ih =>
    have hc : (Finset.cons a P ha).card - 1 = (P.card - 1) + 1 := by
      rw [Finset.card_cons]
      have := hP.card_pos
      omega
    rw [hc]
    refine derThen ih (fun U hU hA => Or.inr ⟨bin false (fun v : X n => v a)
      (fun v : X n => decide (∃ j ∈ P, v j = true)),Or.inr ⟨false,_,hU (hS a),_,hA,rfl⟩,Or.inl ?_⟩)
    funext v
    simp [bin]

theorem norEq {n : ℕ} (N : Finset (Fin n)) (v : X n) :
    decide (∀ j ∈ N, v j = false) = !decide (∃ j ∈ N, v j = true) := by
  by_cases h : ∃ j ∈ N, v j = true
  · have h' : ¬ ∀ j ∈ N, v j = false := fun a => by
      obtain ⟨j,hj,e⟩ := h
      rw [a j hj] at e
      exact Bool.noConfusion e
    simp only [decide_eq_true h, decide_eq_false h', Bool.not_true]
  · have h' : ∀ j ∈ N, v j = false := fun j hj => by
      cases e : v j
      · rfl
      · exact (h ⟨j,hj,e⟩).elim
    simp only [decide_eq_false h, decide_eq_true h', Bool.not_false]

theorem termDer {n : ℕ} (S : Set (F n)) (hS : ∀ i : Fin n, (fun v : X n => v i) ∈ S)
    (P N : Finset (Fin n)) (hP : P.Nonempty) (hN : N.Nonempty) :
    Der S (tm P N) (P.card + N.card) ∧ Der S (fun v => !tm P N v) (P.card + N.card) := by
  have h1 := hP.card_pos
  have h2 := hN.card_pos
  constructor
  · have d : Der S (tm P N) ((P.card - 1) + ((N.card - 1) + 2)) := by
      refine derThen (andSet S hS P hP) (fun U hU hA => derThen
        (orSet U (fun i => hU (hS i)) N hN) (fun U' hU' hO => ?_))
      refine Or.inr ⟨fun v => !decide (∃ j ∈ N, v j = true),Or.inl ⟨_,hO,rfl⟩,
        Or.inr ⟨bin true (fun v : X n => decide (∀ j ∈ P, v j = true))
          (fun v => !decide (∃ j ∈ N, v j = true)),
          Or.inr ⟨true,_,Or.inr (hU' hA),_,Or.inl rfl,rfl⟩,Or.inl ?_⟩⟩
      funext v
      simp [tm, bin, norEq]
    exact extendD d (fun _ e => e) (by omega)
  · have d : Der S (fun v => !tm P N v) ((P.card - 1) + ((N.card - 1) + 2)) := by
      refine derThen (andSet S hS P hP) (fun U hU hA => derThen
        (orSet U (fun i => hU (hS i)) N hN) (fun U' hU' hO => ?_))
      refine Or.inr ⟨fun v => !decide (∀ j ∈ P, v j = true),Or.inl ⟨_,hU' hA,rfl⟩,
        Or.inr ⟨bin false (fun v : X n => !decide (∀ j ∈ P, v j = true))
          (fun v => decide (∃ j ∈ N, v j = true)),
          Or.inr ⟨false,_,Or.inl rfl,_,Or.inr hO,rfl⟩,Or.inl ?_⟩⟩
      funext v
      simp [tm, bin, norEq]
    exact extendD d (fun _ e => e) (by omega)

theorem xor4 {α : Type} {U : Set (Fn α)} {f h : Fn α} (hf : f ∈ U) (hh : h ∈ U) :
    Der U (fun v => xor (f v) (h v)) 4 := by
  refine Or.inr ⟨bin false f h,Or.inr ⟨false,_,hf,h,hh,rfl⟩,
    Or.inr ⟨bin true f h,Or.inr ⟨true,_,Or.inr hf,h,Or.inr hh,rfl⟩,
    Or.inr ⟨fun x => !(bin true f h x),Or.inl ⟨_,Or.inl rfl,rfl⟩,
    Or.inr ⟨bin true (bin false f h) (fun x => !(bin true f h x)),
      Or.inr ⟨true,_,Or.inr (Or.inr (Or.inl rfl)),_,Or.inl rfl,rfl⟩,Or.inl ?_⟩⟩⟩⟩
  funext x
  cases hx : f x <;> cases hgx : h x <;> simp [bin, hx, hgx]

theorem termUp1 {n k : ℕ} {g : F n} (P N : Finset (Fin n)) (hP : P.Nonempty) (hN : N.Nonempty)
    (h : Der (initial n) g k) :
    Der (initial n) (fun v : X n => xor (g v) (tm P N v)) (k + (P.card + N.card + 4)) :=
  derThen h (fun U hU hg => derThen
    (termDer U (fun i => hU (Or.inr ⟨i,rfl⟩)) P N hP hN).1 (fun _ hU' hT => xor4 (hU' hg) hT))

theorem termUp2 {n k : ℕ} {g : F n} (P N : Finset (Fin n)) (hP : P.Nonempty) (hN : N.Nonempty)
    (h : Der (initial n) (fun v => !g v) k) :
    Der (initial n) (fun v : X n => xor (g v) (tm P N v)) (k + (P.card + N.card + 4)) := by
  have d := derThen h (fun U hU hg => derThen
    (termDer U (fun i => hU (Or.inr ⟨i,rfl⟩)) P N hP hN).2 (fun _ hU' hT => xor4 (hU' hg) hT))
  have e : (fun v : X n => xor ((fun v => !g v) v) ((fun v => !tm P N v) v)) =
      fun v : X n => xor (g v) (tm P N v) := funext fun v => by
    cases hg : g v <;> cases ht : tm P N v <;> simp [hg, ht]
  rw [e] at d
  exact d

theorem fillPt {n : ℕ} (g : F n) (P N : Finset (Fin n)) (hP : P.Nonempty) (hN : N.Nonempty)
    (iP : ∀ v v' : X n, (∀ i, i ∉ P → v i = v' i) → g v = g v')
    (iN : ∀ v v' : X n, (∀ i, i ∉ N → v i = v' i) → g v = g v') (c : Bool) (u : X n) :
    ∃ v : X n, (∀ i ∈ P, v i = c) ∧ (∀ i ∈ N, v i = c) ∧ g v = g u ∧ tm P N v = false := by
  classical
  refine ⟨fun i => if i ∈ P ∨ i ∈ N then c else u i,fun i hi => by simp [hi],
    fun i hi => by simp [hi],?_,?_⟩
  · have e1 : g (fun i => if i ∈ P then c else u i) = g u :=
      iP _ _ (fun i hi => by simp [hi])
    rw [← e1]
    exact iN _ _ (fun i hi => by simp [hi])
  · cases c
    · obtain ⟨j,hj⟩ := hP
      have : ¬ ∀ j ∈ P, (fun i => if i ∈ P ∨ i ∈ N then false else u i) j = true :=
        fun h => by simpa [hj] using h j hj
      simp only [tm, decide_eq_false this, Bool.false_and]
    · obtain ⟨j,hj⟩ := hN
      have : ¬ ∀ j ∈ N, (fun i => if i ∈ P ∨ i ∈ N then true else u i) j = false :=
        fun h => by simpa [hj] using h j hj
      simp only [tm, decide_eq_false this, Bool.and_false]

theorem termNC {n : ℕ} (g : F n) (P N : Finset (Fin n)) (hP : P.Nonempty) (hN : N.Nonempty)
    (nc : ∃ v v', g v ≠ g v')
    (iP : ∀ v v' : X n, (∀ i, i ∉ P → v i = v' i) → g v = g v')
    (iN : ∀ v v' : X n, (∀ i, i ∉ N → v i = v' i) → g v = g v') (c : Bool) :
    ∃ v v' : X n, ((∀ i ∈ P, v i = c) ∧ ∀ i ∈ N, v i = c) ∧ ((∀ i ∈ P, v' i = c) ∧ ∀ i ∈ N, v' i = c) ∧
      xor (g v) (tm P N v) ≠ xor (g v') (tm P N v') := by
  obtain ⟨u1,u2,hu⟩ := nc
  obtain ⟨v,a1,a2,a3,a4⟩ := fillPt g P N hP hN iP iN c u1
  obtain ⟨v',b1,b2,b3,b4⟩ := fillPt g P N hP hN iP iN c u2
  exact ⟨v,v',⟨a1,a2⟩,⟨b1,b2⟩,by rw [a3, a4, b3, b4]; simpa using hu⟩

theorem termLow {n : ℕ} (g : F n) (nc : ∃ v v', g v ≠ g v') (k : ℕ) :
    ∀ (P N : Finset (Fin n)), P.card + N.card = k + 2 → P.Nonempty → N.Nonempty → Disjoint P N →
    (∀ v v' : X n, (∀ i, i ∉ P → v i = v' i) → g v = g v') →
    (∀ v v' : X n, (∀ i, i ∉ N → v i = v' i) → g v = g v') →
    ∀ s : ℕ, HasCircuitSize n (fun v : X n => xor (g v) (tm P N v)) (s + k + 5) →
    Der (initial n) g s ∧ Der (initial n) (fun v => !g v) s := by
  classical
  induction k with
  | zero =>
    intro P N hc hP hN hd iP iN s hH
    have h1 := hP.card_pos
    have h2 := hN.card_pos
    obtain ⟨x,rfl⟩ := Finset.card_eq_one.1 (by omega : P.card = 1)
    obtain ⟨z,rfl⟩ := Finset.card_eq_one.1 (by omega : N.card = 1)
    have hxz : x ≠ z := by
      rintro rfl
      simp at hd
    have e : (fun v : X n => xor (g v) (tm {x} {z} v)) = pf g x z := funext fun v => by
      simp only [tm, pf]
      cases hx : v x <;> cases hz : v z <;> simp [hx, hz]
    rw [e] at hH
    exact pairLow g x z hxz nc
      (fun v => iP _ _ (fun i hi => by
        have : i ≠ x := by simpa using hi
        simp [flp, Function.update_of_ne this]))
      (fun v => iN _ _ (fun i hi => by
        have : i ≠ z := by simpa using hi
        simp [flp, Function.update_of_ne this])) s hH
  | succ k ih =>
    intro P N hc hP hN hd iP iN s hH
    have dj : ∀ i, i ∈ P → i ∈ N → False := fun i h1 h2 => Finset.disjoint_left.1 hd h1 h2
    by_cases hN2 : 2 ≤ N.card
    · obtain ⟨z,hz⟩ := hN
      have hzP : z ∉ P := fun h => dj z h hz
      have hN' : (N.erase z).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hz]
        omega
      have iN' : ∀ v v' : X n, (∀ i, i ∉ N.erase z → v i = v' i) → g v = g v' := fun v v' hv =>
        iN v v' (fun i hi => hv i (fun h => hi (Finset.mem_of_mem_erase h)))
      have dep : ∃ v, (fun v : X n => xor (g v) (tm P N v)) (flp z v) ≠
          (fun v : X n => xor (g v) (tm P N v)) v := by
        refine ⟨fun i => decide (i ∈ P),?_⟩
        have eg : g (flp z (fun i => decide (i ∈ P))) = g (fun i => decide (i ∈ P)) :=
          iN _ _ (fun i hi => by
            have : i ≠ z := fun e => hi (e ▸ hz)
            simp [flp, Function.update_of_ne this])
        have t1 : tm P N (fun i => decide (i ∈ P)) = true := by
          simp only [tm, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨fun j hj => by simpa using hj,fun j hj => by simpa using fun h => dj j h hj⟩
        have t2 : tm P N (flp z (fun i => decide (i ∈ P))) = false := by
          have : ¬ ∀ j ∈ N, flp z (fun i => decide (i ∈ P)) j = false :=
            fun h => by simpa [flp, hzP] using h z hz
          simp only [tm, decide_eq_false this, Bool.and_false]
        show xor _ _ ≠ xor _ _
        rw [eg, t1, t2]
        cases g (fun i => decide (i ∈ P)) <;> simp
      obtain ⟨w,w',hw1,hw2,hw⟩ := termNC g P N hP ⟨z,hz⟩ nc iP iN false
      have hr := elim1 (fun v : X n => xor (g v) (tm P N v)) z false (s + (k + 1) + 5) dep
        ⟨w,w',hw1.2 z hz,hw2.2 z hz,hw⟩ hH
      have e : (fun v => (fun v : X n => xor (g v) (tm P N v)) (Function.update v z false)) =
          fun v : X n => xor (g v) (tm P (N.erase z) v) := funext fun v => by
        have eg : g (Function.update v z false) = g v :=
          iN _ _ (fun i hi => by
            have : i ≠ z := fun e => hi (e ▸ hz)
            simp [Function.update_of_ne this])
        have e1 : (∀ j ∈ P, Function.update v z false j = true) ↔ ∀ j ∈ P, v j = true :=
          forall₂_congr fun j hj => by
            have : j ≠ z := fun e => hzP (e ▸ hj)
            rw [Function.update_of_ne this]
        have e2 : (∀ j ∈ N, Function.update v z false j = false) ↔
            ∀ j ∈ N.erase z, v j = false := by
          constructor
          · intro h j hj
            have := h j (Finset.mem_of_mem_erase hj)
            rwa [Function.update_of_ne (Finset.ne_of_mem_erase hj)] at this
          · intro h j hj
            by_cases hjz : j = z
            · subst hjz
              simp
            · rw [Function.update_of_ne hjz]
              exact h j (Finset.mem_erase.2 ⟨hjz,hj⟩)
        show xor _ _ = xor _ _
        rw [eg]
        simp only [tm, e1, e2]
      rw [e] at hr
      obtain ⟨u,u',_,_,hu⟩ := termNC g P (N.erase z) hP hN' nc iP iN' false
      have hh := derH ⟨u,u',hu⟩ hr.2
      refine ih P (N.erase z) (by rw [Finset.card_erase_of_mem hz]; omega) hP hN'
        (Finset.disjoint_left.2 fun i h1 h2 => dj i h1 (Finset.mem_of_mem_erase h2)) iP iN' s ?_
      exact hcsMono hh (by omega)
    · have hP2 : 2 ≤ P.card := by
        have := hN.card_pos
        omega
      obtain ⟨x,hx⟩ := hP
      have hxN : x ∉ N := fun h => dj x hx h
      have hP' : (P.erase x).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hx]
        omega
      have iP' : ∀ v v' : X n, (∀ i, i ∉ P.erase x → v i = v' i) → g v = g v' := fun v v' hv =>
        iP v v' (fun i hi => hv i (fun h => hi (Finset.mem_of_mem_erase h)))
      have dep : ∃ v, (fun v : X n => xor (g v) (tm P N v)) (flp x v) ≠
          (fun v : X n => xor (g v) (tm P N v)) v := by
        refine ⟨fun i => decide (i ∈ P),?_⟩
        have eg : g (flp x (fun i => decide (i ∈ P))) = g (fun i => decide (i ∈ P)) :=
          iP _ _ (fun i hi => by
            have : i ≠ x := fun e => hi (e ▸ hx)
            simp [flp, Function.update_of_ne this])
        have t1 : tm P N (fun i => decide (i ∈ P)) = true := by
          simp only [tm, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨fun j hj => by simpa using hj,fun j hj => by simpa using fun h => dj j h hj⟩
        have t2 : tm P N (flp x (fun i => decide (i ∈ P))) = false := by
          have : ¬ ∀ j ∈ P, flp x (fun i => decide (i ∈ P)) j = true :=
            fun h => by simpa [flp, hx] using h x hx
          simp only [tm, decide_eq_false this, Bool.false_and]
        show xor _ _ ≠ xor _ _
        rw [eg, t1, t2]
        cases g (fun i => decide (i ∈ P)) <;> simp
      obtain ⟨w,w',hw1,hw2,hw⟩ := termNC g P N ⟨x,hx⟩ hN nc iP iN true
      have hr := elim1 (fun v : X n => xor (g v) (tm P N v)) x true (s + (k + 1) + 5) dep
        ⟨w,w',hw1.1 x hx,hw2.1 x hx,hw⟩ hH
      have e : (fun v => (fun v : X n => xor (g v) (tm P N v)) (Function.update v x true)) =
          fun v : X n => xor (g v) (tm (P.erase x) N v) := funext fun v => by
        have eg : g (Function.update v x true) = g v :=
          iP _ _ (fun i hi => by
            have : i ≠ x := fun e => hi (e ▸ hx)
            simp [Function.update_of_ne this])
        have e1 : (∀ j ∈ N, Function.update v x true j = false) ↔ ∀ j ∈ N, v j = false :=
          forall₂_congr fun j hj => by
            have : j ≠ x := fun e => hxN (e ▸ hj)
            rw [Function.update_of_ne this]
        have e2 : (∀ j ∈ P, Function.update v x true j = true) ↔
            ∀ j ∈ P.erase x, v j = true := by
          constructor
          · intro h j hj
            have := h j (Finset.mem_of_mem_erase hj)
            rwa [Function.update_of_ne (Finset.ne_of_mem_erase hj)] at this
          · intro h j hj
            by_cases hjx : j = x
            · subst hjx
              simp
            · rw [Function.update_of_ne hjx]
              exact h j (Finset.mem_erase.2 ⟨hjx,hj⟩)
        show xor _ _ = xor _ _
        rw [eg]
        simp only [tm, e1, e2]
      rw [e] at hr
      obtain ⟨u,u',_,_,hu⟩ := termNC g (P.erase x) N hP' hN nc iP' iN true
      have hh := derH ⟨u,u',hu⟩ hr.2
      refine ih (P.erase x) N (by rw [Finset.card_erase_of_mem hx]; omega) hP' hN
        (Finset.disjoint_left.2 fun i h1 h2 => dj i (Finset.mem_of_mem_erase h1) h2) iP' iN s ?_
      exact hcsMono hh (by omega)

theorem termLowH {n : ℕ} (g : F n) (P N : Finset (Fin n)) (hP : P.Nonempty) (hN : N.Nonempty)
    (hd : Disjoint P N) (nc : ∃ v v', g v ≠ g v')
    (iP : ∀ v v' : X n, (∀ i, i ∉ P → v i = v' i) → g v = g v')
    (iN : ∀ v v' : X n, (∀ i, i ∉ N → v i = v' i) → g v = g v') (s : ℕ)
    (hH : HasCircuitSize n (fun v : X n => xor (g v) (tm P N v)) (s + P.card + N.card + 3)) :
    HasCircuitSize n g s ∧ HasCircuitSize n (fun v : X n => !(g v)) s := by
  have h1 := hP.card_pos
  have h2 := hN.card_pos
  obtain ⟨d1,d2⟩ := termLow g nc (P.card + N.card - 2) P N (by omega) hP hN hd iP iN s
    (hcsMono hH (by omega))
  obtain ⟨u,u',hu⟩ := nc
  exact ⟨derH ⟨u,u',hu⟩ d1,derH ⟨u,u',by simpa using hu⟩ d2⟩

theorem termExact {n : ℕ} (g : F n) (P N : Finset (Fin n)) (hP : P.Nonempty) (hN : N.Nonempty)
    (hd : Disjoint P N) (nc : ∃ v v', g v ≠ g v')
    (iP : ∀ v v' : X n, (∀ i, i ∉ P → v i = v' i) → g v = g v')
    (iN : ∀ v v' : X n, (∀ i, i ∉ N → v i = v' i) → g v = g v') (s t : ℕ)
    (hs : ∀ r : ℕ, HasCircuitSize n g r ↔ s ≤ r)
    (ht : ∀ r : ℕ, HasCircuitSize n (fun v : X n => !(g v)) r ↔ t ≤ r) (hst : s ≠ t) (r : ℕ) :
    HasCircuitSize n (fun v : X n => xor (g v) (tm P N v)) r ↔
      min s t + P.card + N.card + 4 ≤ r := by
  have ncf : ∃ v v', (fun v : X n => xor (g v) (tm P N v)) v ≠
      (fun v : X n => xor (g v) (tm P N v)) v' := by
    obtain ⟨v,v',_,_,h⟩ := termNC g P N hP hN nc iP iN false
    exact ⟨v,v',h⟩
  have ncn : ∃ v v', (fun v : X n => !(g v)) v ≠ (fun v : X n => !(g v)) v' := by
    obtain ⟨u,u',hu⟩ := nc
    exact ⟨u,u',by simpa using hu⟩
  have dg : Der (initial n) g s := origDer ((hs s).2 le_rfl)
  have dn : Der (initial n) (fun v => !g v) t := origDer ((ht t).2 le_rfl)
  have ts : t ≤ s + 1 := (ht (s + 1)).1 (derH ncn (derNot dg))
  have st : s ≤ t + 1 := (hs (t + 1)).1 (by
    have d := derNot dn
    have e : (fun x => !(fun v => !g v) x) = g := funext fun v => by simp
    rw [e] at d
    exact derH nc d)
  constructor
  · intro hH
    by_contra hlt
    have := termLowH g P N hP hN hd nc iP iN (max s t - 1) (hcsMono hH (by omega))
    have a := (hs _).1 this.1
    have b := (ht _).1 this.2
    omega
  · intro hr
    rcases Nat.le_total s t with h | h
    · exact hcsMono (derH ncf (termUp1 P N hP hN dg)) (by omega)
    · exact hcsMono (derH ncf (termUp2 P N hP hN dn)) (by omega)

theorem projS {n : ℕ} (y : Fin n) (r : ℕ) : HasCircuitSize n (fun v : X n => v y) r ↔ 0 ≤ r := by
  have d : Der (initial n) (fun v : X n => v y) 0 := Or.inr ⟨y,rfl⟩
  exact ⟨fun _ => Nat.zero_le _,fun _ =>
    hcsMono (derH ⟨fun _ => true,fun _ => false,by simp⟩ d) (Nat.zero_le _)⟩

theorem projT {n : ℕ} (y : Fin n) (r : ℕ) :
    HasCircuitSize n (fun v : X n => !(v y)) r ↔ 1 ≤ r := by
  constructor
  · intro h
    by_contra hc
    have h0 : r = 0 := by omega
    subst h0
    have d : Base (fun v : X n => !(v y)) := origDer h
    rcases d with ⟨b,hb⟩ | ⟨i,hi⟩
    · have e1 := congrFun hb (fun _ => true)
      have e2 := congrFun hb (fun _ => false)
      simp only [Bool.not_true, Bool.not_false] at e1 e2
      rw [← e1] at e2
      exact Bool.noConfusion e2
    · have e := congrFun hi (fun _ => false)
      simp at e
  · intro h
    have d : Der (initial n) (fun v : X n => v y) 0 := Or.inr ⟨y,rfl⟩
    exact hcsMono (derH ⟨fun _ => true,fun _ => false,by simp⟩ (derNot d)) h

theorem termFam {n : ℕ} (y : Fin n) (P N : Finset (Fin n)) (hP : P.Nonempty) (hN : N.Nonempty)
    (hd : Disjoint P N) (hyP : y ∉ P) (hyN : y ∉ N) (r : ℕ) :
    HasCircuitSize n (fun v : X n => xor (v y) (tm P N v)) r ↔ P.card + N.card + 4 ≤ r := by
  have h := termExact (fun v : X n => v y) P N hP hN hd ⟨fun _ => true,fun _ => false,by simp⟩
    (fun v v' hv => hv y hyP) (fun v v' hv => hv y hyN) 0 1 (projS y) (projT y) (by omega) r
  exact h.trans (by omega)

def bo (o : PEqualNP.ReadOnceFormula.Op) (a b : Bool) : Bool :=
  match o with
  | .and => a && b
  | .or => a || b

def nt (o : PEqualNP.ReadOnceFormula.Op) : Bool :=
  match o with
  | .and => true
  | .or => false

theorem bn1 (o : PEqualNP.ReadOnceFormula.Op) (a : Bool) : bo o a (nt o) = a := by
  cases o <;> simp [bo, nt]

theorem bn2 (o : PEqualNP.ReadOnceFormula.Op) (b : Bool) : bo o (nt o) b = b := by
  cases o <;> simp [bo, nt]

theorem boComm (o : PEqualNP.ReadOnceFormula.Op) (a b : Bool) : bo o a b = bo o b a := by
  cases o <;> simp [bo, Bool.and_comm, Bool.or_comm]

def sub1 {n : ℕ} (f : F n) (p q : Fin n) (o : PEqualNP.ReadOnceFormula.Op) : F n :=
  fun v => f (Function.update v p (bo o (v p) (v q)))

theorem stepSub {n : ℕ} (f : F n) (p q : Fin n) (hpq : q ≠ p) (o : PEqualNP.ReadOnceFormula.Op)
    (dep : ∃ w, f (Function.update w p true) ≠ f (Function.update w p false))
    (iq : ∀ v (b : Bool), f (Function.update v q b) = f v) (t : ℕ) :
    HasCircuitSize n (sub1 f p q o) t ↔ ∃ r, r + 1 ≤ t ∧ HasCircuitSize n f r := by
  obtain ⟨w,hw⟩ := dep
  have ncf : ∃ x y, f x ≠ f y := ⟨_,_,hw⟩
  have fq : ∀ v (c d : Bool),
      f (Function.update (Function.update v q c) p d) = f (Function.update v p d) := fun v c d => by
    rw [Function.update_comm hpq]
    exact iq _ _
  have key : ∀ v (b : Bool), sub1 f p q o (Function.update v q b) =
      f (Function.update v p (bo o (v p) b)) := fun v b => by
    show f (Function.update (Function.update v q b) p
      (bo o ((Function.update v q b) p) ((Function.update v q b) q))) = _
    rw [Function.update_of_ne hpq.symm, Function.update_self, fq]
  have res : ∀ v, sub1 f p q o (Function.update v q (nt o)) = f v := fun v => by
    rw [key, bn1, Function.update_eq_self]
  have val : ∀ b : Bool, sub1 f p q o (Function.update (Function.update w p (nt o)) q b) =
      f (Function.update w p b) := fun b => by
    rw [key, Function.update_self, bn2, Function.update_idem]
  have ncb : ∃ v v', v q = nt o ∧ v' q = nt o ∧ sub1 f p q o v ≠ sub1 f p q o v' :=
    ⟨Function.update (Function.update w p true) q (nt o),
      Function.update (Function.update w p false) q (nt o),by simp,by simp,by
        rw [res, res]
        exact hw⟩
  constructor
  · intro hH
    have dep1 : ∃ v, sub1 f p q o (flp q v) ≠ sub1 f p q o v := by
      refine ⟨Function.update (Function.update w p (nt o)) q true,?_⟩
      have e : flp q (Function.update (Function.update w p (nt o)) q true) =
          Function.update (Function.update w p (nt o)) q false := by
        simp [flp]
      rw [e, val, val]
      exact hw.symm
    obtain ⟨h1,d⟩ := elim1 (sub1 f p q o) q (nt o) t dep1 ncb hH
    have e : (fun v => sub1 f p q o (Function.update v q (nt o))) = f := funext res
    rw [e] at d
    exact ⟨t - 1,by omega,derH ncf d⟩
  · rintro ⟨r,hr,hH⟩
    have d := origDer hH
    obtain ⟨g',hd,he⟩ := transport
      (fun (z : X n) (x : X n) => z = Function.update x p (bo o (x p) (x q)))
      (T := insert (fun x : X n => bo o (x p) (x q)) (initial n)) d (by
        rintro v (⟨b,rfl⟩ | ⟨i,rfl⟩)
        · exact ⟨fun _ => b,Set.mem_insert_of_mem _ (Or.inl ⟨b,rfl⟩),fun _ _ _ => rfl⟩
        · by_cases hi : i = p
          · subst hi
            exact ⟨_,Set.mem_insert ..,fun z x e => by rw [e]; exact Function.update_self _ _ _⟩
          · exact ⟨fun x => x i,Set.mem_insert_of_mem _ (Or.inr ⟨i,rfl⟩),fun z x e => by
              rw [e]; exact Function.update_of_ne hi _ _⟩)
    have e : g' = sub1 f p q o := funext fun x => (he _ x rfl).symm
    rw [e] at hd
    have hop : Op (initial n) (fun x : X n => bo o (x p) (x q)) := by
      cases o
      · exact Or.inr ⟨true,fun x => x p,Or.inr ⟨p,rfl⟩,fun x => x q,Or.inr ⟨q,rfl⟩,rfl⟩
      · exact Or.inr ⟨false,fun x => x p,Or.inr ⟨p,rfl⟩,fun x => x q,Or.inr ⟨q,rfl⟩,rfl⟩
    have d1 : Der (initial n) (sub1 f p q o) (r + 1) := Or.inr ⟨_,hop,hd⟩
    obtain ⟨v,v',_,_,hv⟩ := ncb
    exact hcsMono (derH ⟨v,v',hv⟩ d1) hr

def SubOK {n : ℕ} (e : X n → Bool) (ls : List (Fin n)) : Prop :=
  ∀ (f : F n) (p : Fin n), p ∈ ls →
    (∃ w, f (Function.update w p true) ≠ f (Function.update w p false)) →
    (∀ x x' : X n, (∀ i, (i ∉ ls ∨ i = p) → x i = x' i) → f x = f x') →
    ∀ t, HasCircuitSize n (fun x => f (Function.update x p (e x))) t ↔
      ∃ r, r + (ls.length - 1) ≤ t ∧ HasCircuitSize n f r

theorem combine {n : ℕ} (o : PEqualNP.ReadOnceFormula.Op) (e1 e2 : X n → Bool)
    (l1 l2 : List (Fin n)) (h1 : SubOK e1 l1) (h2 : SubOK e2 l2)
    (c1 : ∀ x x' : X n, (∀ i ∈ l1, x i = x' i) → e1 x = e1 x')
    (k1 : ∀ (x : X n) (c : Bool), (∀ i ∈ l1, x i = c) → e1 x = c)
    (ne2 : l2 ≠ []) (dj : ∀ i, i ∈ l1 → i ∈ l2 → False)
    (f : F n) (p : Fin n) (hp : p ∈ l1)
    (dep : ∃ w, f (Function.update w p true) ≠ f (Function.update w p false))
    (ind : ∀ x x' : X n, (∀ i, (i ∉ l1 ++ l2 ∨ i = p) → x i = x' i) → f x = f x') (t : ℕ) :
    HasCircuitSize n (fun x => f (Function.update x p (bo o (e1 x) (e2 x)))) t ↔
      ∃ r, r + ((l1 ++ l2).length - 1) ≤ t ∧ HasCircuitSize n f r := by
  classical
  obtain ⟨q,hq⟩ := List.exists_mem_of_ne_nil l2 ne2
  have hqp : q ≠ p := fun e => dj p hp (e ▸ hq)
  have hq1 : q ∉ l1 := fun h => dj q h hq
  obtain ⟨w,hw⟩ := dep
  have fset : ∀ (x x' : X n) (c : Bool), (∀ i, i ∉ l1 ++ l2 → x i = x' i) →
      f (Function.update x p c) = f (Function.update x' p c) := fun x x' c h =>
    ind _ _ (fun i hi => by
      by_cases hip : i = p
      · subst hip
        simp
      · rw [Function.update_of_ne hip, Function.update_of_ne hip]
        exact h i (hi.resolve_right hip))
  have iq : ∀ v (b : Bool), f (Function.update v q b) = f v := fun v b =>
    ind _ _ (fun i hi => by
      have : i ≠ q := by
        rintro rfl
        rcases hi with hi | hi
        · exact hi (List.mem_append_right _ hq)
        · exact hqp hi
      rw [Function.update_of_ne this])
  have A : ∀ x (c : Bool), sub1 f p q o (Function.update x p c) =
      f (Function.update x p (bo o c (x q))) := fun x c => by
    show f (Function.update (Function.update x p c) p
      (bo o ((Function.update x p c) p) ((Function.update x p c) q))) = _
    rw [Function.update_self, Function.update_of_ne hqp, Function.update_idem]
  have A2 : ∀ x, sub1 f p q o (Function.update x p (e1 x)) =
      f (Function.update x p (bo o (e1 x) (x q))) := fun x => A x (e1 x)
  have B : ∀ x, sub1 f p q o (Function.update (Function.update x q (e2 x)) p
      (e1 (Function.update x q (e2 x)))) = f (Function.update x p (bo o (e1 x) (e2 x))) := fun x => by
    rw [A2, Function.update_self]
    have : e1 (Function.update x q (e2 x)) = e1 x :=
      c1 _ _ (fun i hi => Function.update_of_ne (fun e => hq1 (by rw [← e]; exact hi)) _ _)
    rw [this, Function.update_comm hqp]
    exact iq _ _
  have dep1 : ∃ w', sub1 f p q o (Function.update w' p true) ≠
      sub1 f p q o (Function.update w' p false) := by
    refine ⟨Function.update w q (nt o),?_⟩
    rw [A, A, Function.update_self, bn1, bn1, Function.update_comm hqp, Function.update_comm hqp,
      iq, iq]
    exact hw
  have ind1 : ∀ x x' : X n, (∀ i, (i ∉ l1 ∨ i = p) → x i = x' i) →
      sub1 f p q o x = sub1 f p q o x' := fun x x' h => by
    show f (Function.update x p (bo o (x p) (x q))) = f (Function.update x' p (bo o (x' p) (x' q)))
    rw [h p (Or.inr rfl), h q (Or.inl hq1)]
    exact fset _ _ _ (fun i hi => h i (Or.inl (fun hh => hi (List.mem_append_left _ hh))))
  have dep2 : ∃ w2, (fun x => sub1 f p q o (Function.update x p (e1 x))) (Function.update w2 q true) ≠
      (fun x => sub1 f p q o (Function.update x p (e1 x))) (Function.update w2 q false) := by
    refine ⟨fun i => if i ∈ l1 then nt o else w i,?_⟩
    have ev : ∀ b : Bool, sub1 f p q o (Function.update
        (Function.update (fun i => if i ∈ l1 then nt o else w i) q b) p
        (e1 (Function.update (fun i => if i ∈ l1 then nt o else w i) q b))) =
        f (Function.update w p b) := fun b => by
      rw [A2, Function.update_self]
      have : e1 (Function.update (fun i => if i ∈ l1 then nt o else w i) q b) = nt o :=
        k1 _ _ (fun i hi => by
          rw [Function.update_of_ne (fun e => hq1 (by rw [← e]; exact hi))]
          simp [hi])
      rw [this, bn2]
      exact fset _ _ _ (fun i hi => by
        have h1 : i ≠ q := fun e => hi (e ▸ List.mem_append_right _ hq)
        have h2 : i ∉ l1 := fun hh => hi (List.mem_append_left _ hh)
        rw [Function.update_of_ne h1]
        simp [h2])
    show sub1 f p q o _ ≠ sub1 f p q o _
    rw [ev, ev]
    exact hw
  have ind2 : ∀ x x' : X n, (∀ i, (i ∉ l2 ∨ i = q) → x i = x' i) →
      (fun x => sub1 f p q o (Function.update x p (e1 x))) x =
      (fun x => sub1 f p q o (Function.update x p (e1 x))) x' := fun x x' h => by
    show sub1 f p q o _ = sub1 f p q o _
    rw [A2, A2]
    have : e1 x = e1 x' := c1 _ _ (fun i hi => h i (Or.inl (fun hh => dj i hi hh)))
    rw [this, h q (Or.inr rfl)]
    exact fset _ _ _ (fun i hi => h i (Or.inl (fun hh => hi (List.mem_append_right _ hh))))
  have e : (fun x => f (Function.update x p (bo o (e1 x) (e2 x)))) =
      fun x => (fun x => sub1 f p q o (Function.update x p (e1 x))) (Function.update x q (e2 x)) :=
    funext fun x => (B x).symm
  rw [e, h2 (fun x => sub1 f p q o (Function.update x p (e1 x))) q hq dep2 ind2 t]
  have L1 := List.length_pos_of_mem hp
  have L2 := List.length_pos_of_mem hq
  rw [List.length_append]
  constructor
  · rintro ⟨r2,hr2,H2⟩
    obtain ⟨r1,hr1,H1⟩ := (h1 (sub1 f p q o) p hp dep1 ind1 r2).1 H2
    obtain ⟨r,hr,H0⟩ := (stepSub f p q hqp o ⟨w,hw⟩ iq r1).1 H1
    exact ⟨r,by omega,H0⟩
  · rintro ⟨r,hr,H0⟩
    exact ⟨r + 1 + (l1.length - 1),by omega,(h1 (sub1 f p q o) p hp dep1 ind1 _).2
      ⟨r + 1,le_refl _,(stepSub f p q hqp o ⟨w,hw⟩ iq (r + 1)).2 ⟨r,le_refl _,H0⟩⟩⟩

theorem fCongr {n : ℕ} (φ : PEqualNP.ReadOnceFormula.Formula n) (x x' : X n)
    (h : ∀ i ∈ φ.leaves, x i = x' i) : φ.eval x = φ.eval x' := by
  induction φ with
  | leaf i => exact h i (by simp [PEqualNP.ReadOnceFormula.Formula.leaves])
  | node o l r ihl ihr =>
    have hl := ihl (fun i hi => h i (by simp [PEqualNP.ReadOnceFormula.Formula.leaves, hi]))
    have hr := ihr (fun i hi => h i (by simp [PEqualNP.ReadOnceFormula.Formula.leaves, hi]))
    cases o <;> simp [PEqualNP.ReadOnceFormula.Formula.eval, hl, hr]

theorem fConst {n : ℕ} (φ : PEqualNP.ReadOnceFormula.Formula n) (x : X n) (c : Bool)
    (h : ∀ i ∈ φ.leaves, x i = c) : φ.eval x = c := by
  induction φ with
  | leaf i => exact h i (by simp [PEqualNP.ReadOnceFormula.Formula.leaves])
  | node o l r ihl ihr =>
    have hl := ihl (fun i hi => h i (by simp [PEqualNP.ReadOnceFormula.Formula.leaves, hi]))
    have hr := ihr (fun i hi => h i (by simp [PEqualNP.ReadOnceFormula.Formula.leaves, hi]))
    cases o <;> simp [PEqualNP.ReadOnceFormula.Formula.eval, hl, hr]

theorem fNe {n : ℕ} (φ : PEqualNP.ReadOnceFormula.Formula n) : φ.leaves ≠ [] := by
  induction φ with
  | leaf i => simp [PEqualNP.ReadOnceFormula.Formula.leaves]
  | node o l r ihl ihr => simp [PEqualNP.ReadOnceFormula.Formula.leaves, ihl]

theorem subF {n : ℕ} (φ : PEqualNP.ReadOnceFormula.Formula n) (hnd : φ.leaves.Nodup) :
    SubOK (fun x : X n => φ.eval x) φ.leaves := by
  induction φ with
  | leaf i =>
    intro f p hp dep ind t
    have hpi : p = i := by simpa [PEqualNP.ReadOnceFormula.Formula.leaves] using hp
    subst hpi
    have e : (fun x : X n => f (Function.update x p
        ((fun x : X n => (PEqualNP.ReadOnceFormula.Formula.leaf p).eval x) x))) = f :=
      funext fun x => by simp [PEqualNP.ReadOnceFormula.Formula.eval]
    rw [e]
    simp only [PEqualNP.ReadOnceFormula.Formula.leaves, List.length_singleton]
    exact ⟨fun h => ⟨t,by omega,h⟩,fun ⟨r,hr,h⟩ => hcsMono h (by omega)⟩
  | node o l r ihl ihr =>
    have hnd' : (l.leaves ++ r.leaves).Nodup := by
      simpa [PEqualNP.ReadOnceFormula.Formula.leaves] using hnd
    have nl := hnd'.of_append_left
    have nr := hnd'.of_append_right
    have dj : ∀ i, i ∈ l.leaves → i ∈ r.leaves → False := fun i a b =>
      (List.disjoint_of_nodup_append hnd') a b
    intro f p hp dep ind t
    have hp' : p ∈ l.leaves ++ r.leaves := by
      simpa [PEqualNP.ReadOnceFormula.Formula.leaves] using hp
    have ind0 : ∀ x x' : X n, (∀ i, (i ∉ l.leaves ++ r.leaves ∨ i = p) → x i = x' i) →
        f x = f x' := fun x x' hh => ind x x' (fun i hi => hh i (by
          simpa [PEqualNP.ReadOnceFormula.Formula.leaves] using hi))
    show HasCircuitSize n (fun x : X n => f (Function.update x p
      ((PEqualNP.ReadOnceFormula.Formula.node o l r).eval x))) t ↔
      ∃ r', r' + ((PEqualNP.ReadOnceFormula.Formula.node o l r).leaves.length - 1) ≤ t ∧
        HasCircuitSize n f r'
    have ev : (fun x : X n => f (Function.update x p
        ((PEqualNP.ReadOnceFormula.Formula.node o l r).eval x))) =
        fun x => f (Function.update x p (bo o (l.eval x) (r.eval x))) :=
      funext fun x => by cases o <;> rfl
    have el : (PEqualNP.ReadOnceFormula.Formula.node o l r).leaves.length =
        (l.leaves ++ r.leaves).length := by
      simp [PEqualNP.ReadOnceFormula.Formula.leaves]
    rw [ev, el]
    rcases List.mem_append.1 hp' with h | h
    · exact combine o _ _ l.leaves r.leaves (ihl nl) (ihr nr) (fCongr l) (fConst l) (fNe r) dj
        f p h dep ind0 t
    · have ind' : ∀ x x' : X n, (∀ i, (i ∉ r.leaves ++ l.leaves ∨ i = p) → x i = x' i) →
          f x = f x' := fun x x' hh => ind0 x x' (fun i hi => hh i (by
            simpa [List.mem_append, or_comm] using hi))
      have hc := combine o _ _ r.leaves l.leaves (ihr nr) (ihl nl) (fCongr r) (fConst r) (fNe l)
        (fun i h1 h2 => dj i h2 h1) f p h dep ind' t
      have e2 : (fun x : X n => f (Function.update x p (bo o (r.eval x) (l.eval x)))) =
          fun x => f (Function.update x p (bo o (l.eval x) (r.eval x))) :=
        funext fun x => by rw [boComm]
      have e3 : (r.leaves ++ l.leaves).length = (l.leaves ++ r.leaves).length := by
        simp [Nat.add_comm]
      rw [e2, e3] at hc
      exact hc

def lft {k n : ℕ} (p : Fin k → Fin n) (y : X k) : X n :=
  fun j => decide (∃ i, p i = j ∧ y i = true)

theorem lftAt {k n : ℕ} (p : Fin k → Fin n) (hp : Function.Injective p) (y : X k) (i : Fin k) :
    lft p y (p i) = y i := by
  cases h : y i
  · simp only [lft, decide_eq_false_iff_not]
    rintro ⟨i',e,h'⟩
    rw [hp e] at h'
    rw [h] at h'
    cases h'
  · simp only [lft, decide_eq_true_eq]
    exact ⟨i,rfl,h⟩

theorem moveIn {k n : ℕ} (p : Fin k → Fin n) (hp : Function.Injective p) (f : F k)
    (nc : ∃ y y', f y ≠ f y') (r : ℕ) :
    HasCircuitSize n (fun x : X n => f (fun i => x (p i))) r ↔ HasCircuitSize k f r := by
  have back : ∀ y : X k, (fun i => lft p y (p i)) = y := fun y => funext fun i => lftAt p hp y i
  constructor
  · intro h
    have d := origDer h
    obtain ⟨g',hd,he⟩ := transport (fun (x : X n) (y : X k) => x = lft p y)
      (T := initial k) d (by
        rintro v (⟨b,rfl⟩ | ⟨j,rfl⟩)
        · exact ⟨fun _ => b,Or.inl ⟨b,rfl⟩,fun _ _ _ => rfl⟩
        · by_cases hj : ∃ i, p i = j
          · obtain ⟨i,rfl⟩ := hj
            exact ⟨fun y => y i,Or.inr ⟨i,rfl⟩,fun x y e => by rw [e]; exact lftAt p hp y i⟩
          · refine ⟨fun _ => false,Or.inl ⟨false,rfl⟩,fun x y e => ?_⟩
            rw [e]
            simp only [lft, decide_eq_false_iff_not]
            rintro ⟨i,e',_⟩
            exact hj ⟨i,e'⟩)
    have e : g' = f := funext fun y => by
      rw [← he _ y rfl, back]
    rw [e] at hd
    exact derH nc hd
  · intro h
    have d := origDer h
    obtain ⟨g',hd,he⟩ := transport (fun (y : X k) (x : X n) => y = fun i => x (p i))
      (T := initial n) d (by
        rintro v (⟨b,rfl⟩ | ⟨i,rfl⟩)
        · exact ⟨fun _ => b,Or.inl ⟨b,rfl⟩,fun _ _ _ => rfl⟩
        · exact ⟨fun x => x (p i),Or.inr ⟨p i,rfl⟩,fun y x e => by rw [e]⟩)
    have e : g' = fun x : X n => f (fun i => x (p i)) := funext fun x => (he _ x rfl).symm
    rw [e] at hd
    obtain ⟨y,y',hy⟩ := nc
    exact derH ⟨lft p y,lft p y',by rw [back, back]; exact hy⟩ hd

def mix {k n : ℕ} (φ : Fin k → PEqualNP.ReadOnceFormula.Formula n) (p : Fin k → Fin n) (f : F k)
    (S : Finset (Fin k)) : F n :=
  fun x => f (fun i => if i ∈ S then (φ i).eval x else x (p i))

def lfm {k n : ℕ} (φ : Fin k → PEqualNP.ReadOnceFormula.Formula n) (y : X k) : X n :=
  fun j => decide (∃ i, j ∈ (φ i).leaves ∧ y i = true)

theorem lfmAt {k n : ℕ} (φ : Fin k → PEqualNP.ReadOnceFormula.Formula n)
    (dj : ∀ i j, i ≠ j → ∀ a, a ∈ (φ i).leaves → a ∉ (φ j).leaves) (y : X k) (i : Fin k)
    (j : Fin n) (hj : j ∈ (φ i).leaves) : lfm φ y j = y i := by
  cases h : y i
  · simp only [lfm, decide_eq_false_iff_not]
    rintro ⟨i',e,h'⟩
    by_cases ii : i = i'
    · subst ii
      rw [h] at h'
      cases h'
    · exact dj i i' ii j hj e
  · simp only [lfm, decide_eq_true_eq]
    exact ⟨i,hj,h⟩

theorem multi {k n : ℕ} (φ : Fin k → PEqualNP.ReadOnceFormula.Formula n) (p : Fin k → Fin n)
    (f : F k) (hnd : ∀ i, (φ i).leaves.Nodup)
    (dj : ∀ i j, i ≠ j → ∀ a, a ∈ (φ i).leaves → a ∉ (φ j).leaves)
    (hp : ∀ i, p i ∈ (φ i).leaves)
    (dep : ∀ i, ∃ y : X k, f (Function.update y i true) ≠ f (Function.update y i false))
    (S : Finset (Fin k)) : ∀ t, HasCircuitSize n (mix φ p f S) t ↔
      ∃ r, r + (∑ i ∈ S, ((φ i).leaves.length - 1)) ≤ t ∧ HasCircuitSize n (mix φ p f ∅) r := by
  induction S using Finset.induction_on with
  | empty =>
    intro t
    simp only [Finset.sum_empty, Nat.add_zero]
    exact ⟨fun h => ⟨t,le_refl _,h⟩,fun ⟨r,hr,h⟩ => hcsMono h hr⟩
  | insert a S ha ih =>
    intro t
    have pne : ∀ i, i ≠ a → p i ≠ p a := fun i hi e => dj i a hi (p i) (hp i) (e ▸ hp a)
    have evS : ∀ i, i ≠ a → ∀ (x : X n) (b : Bool),
        (φ i).eval (Function.update x (p a) b) = (φ i).eval x := fun i hi x b =>
      fCongr (φ i) _ _ (fun j hj => Function.update_of_ne
        (fun e => dj i a hi j hj (by rw [e]; exact hp a)) _ _)
    have e : mix φ p f (insert a S) =
        fun x => mix φ p f S (Function.update x (p a) ((fun x : X n => (φ a).eval x) x)) := by
      funext x
      show f _ = f _
      congr 1
      funext i
      by_cases hia : i = a
      · subst hia
        simp [ha]
      · by_cases hiS : i ∈ S
        · simp only [Finset.mem_insert, hia, hiS, or_true, ite_true]
          exact (evS i hia x _).symm
        · simp only [Finset.mem_insert, hia, hiS, or_self, ite_false]
          exact (Function.update_of_ne (pne i hia) _ _).symm
    have dep' : ∃ w, mix φ p f S (Function.update w (p a) true) ≠
        mix φ p f S (Function.update w (p a) false) := by
      obtain ⟨y,hy⟩ := dep a
      have val : ∀ b : Bool, mix φ p f S (Function.update (lfm φ y) (p a) b) =
          f (Function.update y a b) := fun b => by
        show f _ = f _
        congr 1
        funext i
        by_cases hia : i = a
        · subst hia
          simp [ha]
        · rw [Function.update_of_ne hia]
          by_cases hiS : i ∈ S
          · simp only [hiS, ite_true]
            rw [evS i hia]
            exact fConst (φ i) _ _ (fun j hj => lfmAt φ dj y i j hj)
          · simp only [hiS, ite_false]
            rw [Function.update_of_ne (pne i hia)]
            exact lfmAt φ dj y i _ (hp i)
      exact ⟨lfm φ y,by rw [val, val]; exact hy⟩
    have ind' : ∀ x x' : X n, (∀ j, (j ∉ (φ a).leaves ∨ j = p a) → x j = x' j) →
        mix φ p f S x = mix φ p f S x' := fun x x' hx => by
      show f _ = f _
      congr 1
      funext i
      by_cases hiS : i ∈ S
      · have hia : i ≠ a := fun e => ha (e ▸ hiS)
        simp only [hiS, ite_true]
        exact fCongr (φ i) _ _ (fun j hj => hx j (Or.inl (dj i a hia j hj)))
      · simp only [hiS, ite_false]
        by_cases hia : i = a
        · subst hia
          exact hx _ (Or.inr rfl)
        · exact hx _ (Or.inl (dj i a hia _ (hp i)))
    rw [e, subF (φ a) (hnd a) (mix φ p f S) (p a) (hp a) dep' ind' t, Finset.sum_insert ha]
    constructor
    · rintro ⟨r,hr,h⟩
      obtain ⟨r',hr',h'⟩ := (ih r).1 h
      exact ⟨r',by omega,h'⟩
    · rintro ⟨r,hr,h⟩
      exact ⟨r + ∑ i ∈ S, ((φ i).leaves.length - 1),by omega,(ih _).2 ⟨r,le_refl _,h⟩⟩

theorem comp {k n : ℕ} (φ : Fin k → PEqualNP.ReadOnceFormula.Formula n) (f : F k) (hk : 0 < k)
    (hnd : ∀ i, (φ i).leaves.Nodup)
    (dj : ∀ i j, i ≠ j → ∀ a, a ∈ (φ i).leaves → a ∉ (φ j).leaves)
    (dep : ∀ i, ∃ y : X k, f (Function.update y i true) ≠ f (Function.update y i false)) (t : ℕ) :
    HasCircuitSize n (fun x : X n => f (fun i => (φ i).eval x)) t ↔
      ∃ r, r + (∑ i, ((φ i).leaves.length - 1)) ≤ t ∧ HasCircuitSize k f r := by
  have hx : ∀ i, ∃ j, j ∈ (φ i).leaves := fun i => List.exists_mem_of_ne_nil _ (fNe (φ i))
  choose p hp using hx
  have inj : Function.Injective p := fun i j e => by
    by_contra hij
    exact dj i j hij (p i) (hp i) (e ▸ hp j)
  obtain ⟨y,hy⟩ := dep ⟨0,hk⟩
  have h := multi φ p f hnd dj hp dep Finset.univ t
  have e1 : mix φ p f Finset.univ = fun x : X n => f (fun i => (φ i).eval x) := by
    funext x
    simp [mix]
  have e2 : mix φ p f ∅ = fun x : X n => f (fun i => x (p i)) := by
    funext x
    simp [mix]
  rw [e1, e2] at h
  rw [h]
  constructor
  · rintro ⟨r,hr,hh⟩
    exact ⟨r,hr,(moveIn p inj f ⟨_,_,hy⟩ r).1 hh⟩
  · rintro ⟨r,hr,hh⟩
    exact ⟨r,hr,(moveIn p inj f ⟨_,_,hy⟩ r).2 hh⟩

theorem parDep (k : ℕ) (i : Fin k) : ∃ y : X k,
    (fun y : X k => decide ((Finset.univ.filter fun j : Fin k => y j = true).card % 2 = 1))
      (Function.update y i true) ≠
    (fun y : X k => decide ((Finset.univ.filter fun j : Fin k => y j = true).card % 2 = 1))
      (Function.update y i false) := by
  refine ⟨fun _ => false,?_⟩
  have e1 : (Finset.univ.filter fun j : Fin k =>
      Function.update (fun _ : Fin k => false) i true j = true) = {i} := by
    ext j
    by_cases h : j = i <;> simp [Function.update_apply, h]
  have e2 : (Finset.univ.filter fun j : Fin k =>
      Function.update (fun _ : Fin k => false) i false j = true) = ∅ := by
    ext j
    by_cases h : j = i <;> simp [Function.update_apply, h]
  simp only [e1, e2]
  simp

theorem lenSum {k n : ℕ} (φ : Fin k → PEqualNP.ReadOnceFormula.Formula n) :
    (∑ i, ((φ i).leaves.length - 1)) + k = ∑ i, (φ i).leaves.length := by
  have e : ∑ i, (φ i).leaves.length = ∑ i, (((φ i).leaves.length - 1) + 1) :=
    Finset.sum_congr rfl (fun i _ => by
      have := List.length_pos_of_ne_nil (fNe (φ i))
      omega)
  rw [e, Finset.sum_add_distrib]
  simp

theorem xorF {k n : ℕ} (φ : Fin k → PEqualNP.ReadOnceFormula.Formula n) (hk : 0 < k)
    (hnd : ∀ i, (φ i).leaves.Nodup)
    (dj : ∀ i j, i ≠ j → ∀ a, a ∈ (φ i).leaves → a ∉ (φ j).leaves) (r : ℕ) :
    HasCircuitSize n (fun x : X n =>
      decide ((Finset.univ.filter fun i : Fin k => (φ i).eval x = true).card % 2 = 1)) r ↔
      (∑ i, (φ i).leaves.length) + 3 * k - 4 ≤ r := by
  have h := comp φ
    (fun y : X k => decide ((Finset.univ.filter fun j : Fin k => y j = true).card % 2 = 1))
    hk hnd dj (parDep k) r
  have hs := lenSum φ
  refine h.trans ⟨?_,fun hr => ⟨4 * (k - 1),by omega,Par.parity_upper_alt k⟩⟩
  rintro ⟨r',hr',hh⟩
  have := Par.parity_lower4 k r' hh
  omega

theorem ipF (n : ℕ) (hn : 0 < n) (r : ℕ) :
    HasCircuitSize (n + n) (fun z : X (n + n) =>
      decide ((Finset.univ.filter fun i : Fin n =>
        z (Fin.castAdd n i) = true ∧ z (Fin.natAdd n i) = true).card % 2 = 1)) r ↔
      5 * n - 4 ≤ r := by
  have h := xorF (fun i : Fin n => PEqualNP.ReadOnceFormula.Formula.node
    PEqualNP.ReadOnceFormula.Op.and (PEqualNP.ReadOnceFormula.Formula.leaf (Fin.castAdd n i))
    (PEqualNP.ReadOnceFormula.Formula.leaf (Fin.natAdd n i))) hn
    (fun i => by
      simp [PEqualNP.ReadOnceFormula.Formula.leaves, Fin.ext_iff]
      omega)
    (fun i j hij a ha => by
      have hv : i.val ≠ j.val := fun e => hij (Fin.ext e)
      simp only [PEqualNP.ReadOnceFormula.Formula.leaves, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at ha ⊢
      rcases ha with rfl | rfl <;> simp [Fin.ext_iff] <;> omega) r
  have e : (fun x : X (n + n) => decide ((Finset.univ.filter fun i : Fin n =>
      (PEqualNP.ReadOnceFormula.Formula.node
        PEqualNP.ReadOnceFormula.Op.and (PEqualNP.ReadOnceFormula.Formula.leaf (Fin.castAdd n i))
        (PEqualNP.ReadOnceFormula.Formula.leaf (Fin.natAdd n i))).eval x = true).card % 2 = 1)) =
      (fun z : X (n + n) => decide ((Finset.univ.filter fun i : Fin n =>
        z (Fin.castAdd n i) = true ∧ z (Fin.natAdd n i) = true).card % 2 = 1)) := by
    funext x
    simp [PEqualNP.ReadOnceFormula.Formula.eval]
  rw [e] at h
  rw [h]
  simp [PEqualNP.ReadOnceFormula.Formula.leaves]
  omega

theorem mDup {n : ℕ} {f : F n} {gs : List Gate} {o : ℕ} (h : Mn n f gs o)
    {A B : List Gate} {t : Gate} (hd : gs = A ++ t :: B) (i : ℕ) (hi : i < n + A.length)
    (he : ∀ x, om gs n (n + A.length) x = om gs n i x) : False :=
  h.2.1 A t B hd i (funext fun x => by
    simp only [atWire]
    rw [← omWire hd, he, omPre hd x i hi])

theorem closedOff {n : ℕ} {f : F n} {gs : List Gate} {o : ℕ} (h : Mn n f gs o) (z : Fin n)
    (dep : ∃ v, f (flp z v) ≠ f v) (oz : o ≠ z.val) (S : Finset ℕ)
    (hR : ∀ i, rdw gs n z.val i → i ∈ S)
    (hcl : ∀ i ∈ S, ∀ q, rdw gs n i q → q ∈ S) (ho : o ∉ S) : False := by
  obtain ⟨v,hv⟩ := dep
  apply hv
  rw [← h.2.2.2, ← h.2.2.2]
  refine (soleQ gs z (fun i => i = z.val ∨ i ∈ S) (Or.inl rfl)
    (fun A t B hd hq i hi hqi => ?_) v o (fun e => e.elim oz ho)).symm
  exfalso
  rcases hqi with rfl | hqi
  · exact hq (Or.inr (hR _ ⟨A,t,B,hd,rfl,hi⟩))
  · exact hq (Or.inr (hcl i hqi _ ⟨A,t,B,hd,rfl,hi⟩))

theorem zShape {n : ℕ} {f : F n} {gs : List Gate} {o : ℕ} (h : Mn n f gs o) (z : Fin n) (i : ℕ)
    (hr : rdw gs n z.val i) :
    (∀ v, om gs n i v = !(v z)) ∨
    ∃ A t B a p, gs = A ++ t :: B ∧ i = n + A.length ∧ a ≠ z.val ∧ a < n + A.length ∧
      a ∈ active t ∧ z.val ∈ active t ∧ (∀ j ∈ active t, j = z.val ∨ j = a) ∧
      ∀ v, om gs n i v = bn p (v z) (om gs n a v) := by
  obtain ⟨A,t,B,hd,rfl,hza⟩ := hr
  have hmem : t ∈ gs := by rw [hd]; simp
  rcases shape t (h.1 t hmem).1 (h.1 t hmem).2 z.val hza with ⟨_,hv⟩ | ⟨_,hv⟩ | ⟨p,a,haz,haa,hall,hv⟩
  · exact (mCopyNo h hd z.val hv).elim
  · obtain ⟨_,he⟩ := mNegV h hd z.val hv
    exact Or.inl (fun v => by rw [he, omIn])
  · obtain ⟨_,ha,he⟩ := mBinV h hd p z.val a hv
    exact Or.inr ⟨A,t,B,a,p,hd,rfl,haz,ha,haa,hza,hall,fun v => by rw [he, omIn]⟩

theorem elim3 {n : ℕ} {f : F n} {gs : List Gate} {o : ℕ} (h : Mn n f gs o) (z : Fin n)
    (dep : ∃ v, f (flp z v) ≠ f v)
    (ncb : ∀ b : Bool, ∃ v v', v z = b ∧ v' z = b ∧ f v ≠ f v') :
    (∃ (b : Bool) (Z : Finset ℕ), 3 ≤ Z.card ∧ ∀ i ∈ Z, Good gs n z b i) ∨
    ∃ A t B a p, gs = A ++ t :: B ∧ (∀ i, rdw gs n z.val i → i = n + A.length) ∧ a ≠ z.val ∧
      a < n + A.length ∧ a ∈ active t ∧ z.val ∈ active t ∧
      (∀ j ∈ active t, j = z.val ∨ j = a) ∧
      ∀ v, om gs n (n + A.length) v = bn p (v z) (om gs n a v) := by
  classical
  obtain ⟨R,hR⟩ := rdFin gs n z.val
  have hfree : ∀ b, ∀ i ∈ R, Good gs n z b i := fun b i hi =>
    freeIn gs h.1 z b i ((hR i).1 hi)
  have oz : o ≠ z.val := by
    obtain ⟨w,w',hw1,hw2,hw⟩ := ncb true
    intro ho
    apply hw
    rw [← h.2.2.2, ← h.2.2.2, ho, omIn, omIn, hw1, hw2]
  have oC : ∀ (b c : Bool), (∀ v, om gs n o (Function.update v z b) = c) → False := by
    intro b c hc
    obtain ⟨w,w',hw1,hw2,hw⟩ := ncb b
    apply hw
    rw [← h.2.2.2, ← h.2.2.2, ← selfUpd w z b hw1, ← selfUpd w' z b hw2, hc, hc]
  have rdGood : ∀ (b c : Bool) (i q : ℕ), (∀ v, om gs n i (Function.update v z b) = c) →
      rdw gs n i q → Good gs n z b q := by
    intro b c i q hc hq
    obtain ⟨A',t',B',hd',rfl,ha'⟩ := hq
    have := decLen hd'
    exact ⟨by omega,by omega,freeRead z b h.1 hd' _ ha' c hc⟩
  have grow : ∀ S : Finset ℕ, (∀ i, rdw gs n z.val i → i ∈ S) → o ∉ S →
      ∃ i ∈ S, ∃ q, q ∉ S ∧ rdw gs n i q := by
    intro S hRS ho
    by_contra hno
    push Not at hno
    exact closedOff h z dep oz S hRS (fun i hi q hq => by
      by_contra hqS
      exact hno i hi q hqS hq) ho
  have zc : ∀ i ∈ R, ∃ b c, ∀ v, om gs n i (Function.update v z b) = c := by
    intro i hi
    rcases zShape h z i ((hR i).1 hi) with he | ⟨A,t,B,a,p,hd,rfl,_,_,_,_,_,he⟩
    · exact ⟨true,false,fun v => by rw [he]; simp⟩
    · exact ⟨!p,!p,fun v => by rw [he]; cases p <;> simp [bn]⟩
  rcases Nat.lt_or_ge R.card 3 with hc | hc
  swap
  · exact Or.inl ⟨false,R,hc,hfree false⟩
  have hc3 : R.card = 0 ∨ R.card = 1 ∨ R.card = 2 := by omega
  rcases hc3 with hc0 | hc1 | hc2
  · exfalso
    rw [Finset.card_eq_zero] at hc0
    exact closedOff h z dep oz ∅ (fun i hi => by
      have := (hR i).2 hi
      rw [hc0] at this
      exact this) (fun i hi => by simp at hi) (by simp)
  · obtain ⟨i0,hi0⟩ := Finset.card_eq_one.1 hc1
    have hsole : ∀ i, rdw gs n z.val i → i = i0 := fun i hi => by
      have := (hR i).2 hi
      rw [hi0] at this
      simpa using this
    have hi0R : i0 ∈ R := by rw [hi0]; simp
    rcases zShape h z i0 ((hR i0).1 hi0R) with he0 | ⟨A,t,B,a,p,hd,rfl,haz,ha,haa,hza,hall,he⟩
    · left
      have c0 : ∀ b v, om gs n i0 (Function.update v z b) = !b := fun b v => by rw [he0]; simp
      have ho0 : o ∉ ({i0} : Finset ℕ) := by
        intro ho
        rw [Finset.mem_singleton] at ho
        exact oC true false (fun v => by rw [ho, c0]; rfl)
      obtain ⟨i,hi,i1,hi1,hrd⟩ := grow {i0} (fun i hi => by
        rw [Finset.mem_singleton]; exact hsole i hi) ho0
      rw [Finset.mem_singleton] at hi
      subst hi
      rw [Finset.mem_singleton] at hi1
      obtain ⟨A1,t1,B1,hd1,rfl,ha1⟩ := hrd
      have hmem : t1 ∈ gs := by rw [hd1]; simp
      rcases shape t1 (h.1 t1 hmem).1 (h.1 t1 hmem).2 i ha1 with
        ⟨_,hv⟩ | ⟨_,hv⟩ | ⟨p,a,_,_,_,hv⟩
      · exact (mCopyNo h hd1 i hv).elim
      · exfalso
        obtain ⟨_,he1⟩ := mNegV h hd1 i hv
        have := decLen hd1
        exact mDup h hd1 z.val (by have := z.isLt; omega) (fun x => by
          rw [he1, he0, omIn]; simp)
      · obtain ⟨_,_,he1⟩ := mBinV h hd1 p i a hv
        have c1 : ∀ v, om gs n (n + A1.length) (Function.update v z p) = !p := fun v => by
          rw [he1, c0]; cases p <;> simp [bn]
        have ho1 : o ∉ ({i, n + A1.length} : Finset ℕ) := by
          intro ho
          rw [Finset.mem_insert, Finset.mem_singleton] at ho
          rcases ho with ho | ho
          · exact oC p (!p) (fun v => by rw [ho, c0])
          · exact oC p (!p) (fun v => by rw [ho, c1])
        obtain ⟨j,hj,q,hq,hrq⟩ := grow {i, n + A1.length} (fun j hj => by
          rw [Finset.mem_insert]; exact Or.inl (hsole j hj)) ho1
        have cj : ∀ v, om gs n j (Function.update v z p) = !p := by
          rw [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl
          · exact c0 p
          · exact c1
        refine ⟨p,insert q {i, n + A1.length},?_,fun k hk => ?_⟩
        · rw [Finset.card_insert_of_notMem hq, Finset.card_pair (fun e => hi1 e.symm)]
        · rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl | rfl
          · exact rdGood p (!p) j _ cj hrq
          · exact hfree p _ hi0R
          · exact rdGood p (!p) i _ (c0 p) ⟨A1,t1,B1,hd1,rfl,ha1⟩
    · exact Or.inr ⟨A,t,B,a,p,hd,hsole,haz,ha,haa,hza,hall,he⟩
  · left
    have hoR : o ∉ R := by
      intro ho
      obtain ⟨b,c,hc⟩ := zc o ho
      exact oC b c hc
    obtain ⟨i,hi,q,hq,hrq⟩ := grow R (fun i hi => (hR i).2 hi) hoR
    obtain ⟨b,c,hc⟩ := zc i hi
    refine ⟨b,insert q R,by rw [Finset.card_insert_of_notMem hq]; omega,fun k hk => ?_⟩
    rw [Finset.mem_insert] at hk
    rcases hk with rfl | hk
    · exact rdGood b c i _ hc hrq
    · exact hfree b k hk

def mj {n : ℕ} (g : F n) (x y : Fin n) : F n :=
  fun v => (v x && v y) || ((v x || v y) && g v)

theorem mjSymm {n : ℕ} (g : F n) (x y : Fin n) : mj g y x = mj g x y := by
  funext v
  simp only [mj]
  cases v x <;> cases v y <;> simp

theorem clashLE {n : ℕ} {f : F n} {gs : List Gate} {o : ℕ} (h : Mn n f gs o) (g : F n)
    (x y : Fin n) (hxy : x ≠ y) (nc : ∃ v v', g v ≠ g v') (hgy : ∀ v, g (flp y v) = g v)
    (sx : ∀ v, v y ≠ g v → f (flp x v) ≠ f v) (ox : o ≠ x.val)
    {Ax Bx : List Gate} {tx : Gate} (ax : ℕ) (px : Bool) (hdx : gs = Ax ++ tx :: Bx)
    (hsx : ∀ i, rdw gs n x.val i → i = n + Ax.length) (haxx : ax ≠ x.val)
    (hax : ax < n + Ax.length) (hmx : ax ∈ active tx)
    (hallx : ∀ j ∈ active tx, j = x.val ∨ j = ax)
    (hex : ∀ v, om gs n (n + Ax.length) v = bn px (v x) (om gs n ax v))
    {Ay By : List Gate} {ty : Gate} (hdy : gs = Ay ++ ty :: By)
    (hsy : ∀ i, rdw gs n y.val i → i = n + Ay.length) (hyy : y.val ∈ active ty)
    (hle : Ax.length ≤ Ay.length) : False := by
  have Sx : ∀ v, v y ≠ g v → om gs n ax v = px := fun v hv => by
    by_contra hc
    exact sx v hv (absorb h x px ax hdx hsx haxx hax hex ox v (by cases px <;> simpa using hc))
  have gy : ∀ v b, g (Function.update v y b) = g v := fun v b => fixed (fun w => hgy w) v b
  rcases Nat.lt_or_eq_of_le hle with hlt | heq
  · have hne : ax ≠ y.val := by
      rintro rfl
      have := hsy _ ⟨Ax,tx,Bx,hdx,rfl,hmx⟩
      omega
    have ly := decLen hdy
    obtain ⟨v,hv⟩ := mHit h ax (by omega) (!px)
    have e := before gs y Ay.length hsy v ax hne (by omega)
    by_cases hvy : v y ≠ g v
    · have := Sx v hvy
      rw [hv] at this
      cases px <;> simp at this
    · have hvy' : v y = g v := by
        by_contra hc
        exact hvy hc
      have := Sx (flp y v) (by
        rw [hgy]
        simp only [flp, Function.update_self, hvy']
        cases g v <;> simp)
      rw [← e, hv] at this
      cases px <;> simp at this
  · obtain ⟨rfl,rfl⟩ := sameGate hdx hdy (by omega)
    have hay : ax = y.val := by
      rcases hallx _ hyy with e | e
      · exact absurd (Fin.ext e) hxy.symm
      · exact e.symm
    obtain ⟨⟨u1,h1⟩,⟨u2,h2⟩⟩ := bits nc
    have hu : ∃ u, g u = px := by
      cases px
      · exact ⟨u2,h2⟩
      · exact ⟨u1,h1⟩
    obtain ⟨u,hu⟩ := hu
    have := Sx (Function.update u y (!px)) (by
      rw [gy, hu, Function.update_self]
      cases px <;> simp)
    rw [hay, omIn, Function.update_self] at this
    cases px <;> simp at this

theorem majFree {n : ℕ} (g : F n) (x y : Fin n) (hxy : x ≠ y) (nc : ∃ v v', g v ≠ g v')
    (hgx : ∀ v, g (flp x v) = g v) (hgy : ∀ v, g (flp y v) = g v)
    {gs : List Gate} {o : ℕ} (hM : Mn n (mj g x y) gs o) (b : Bool) (Z : Finset ℕ)
    (hZ3 : 3 ≤ Z.card) (hZ : ∀ i ∈ Z, Good gs n x b i) :
    4 ≤ gs.length ∧ Der (initial n) g (gs.length - 4) := by
  have gx : ∀ v c, g (Function.update v x c) = g v := fun v c => fixed (fun w => hgx w) v c
  have gy : ∀ v c, g (Function.update v y c) = g v := fun v c => fixed (fun w => hgy w) v c
  have hsd := side gs x b hM.1 Z hZ o
  have e : (fun v => om gs n o (Function.update v x b)) = bin (!b) (fun v : X n => v y) g :=
    funext fun v => by
      rw [hM.2.2.2]
      simp only [mj, bin, Function.update_self, Function.update_of_ne hxy.symm, gx]
      cases b <;> simp
  rw [e] at hsd
  obtain ⟨u1,u2,hu⟩ := nc
  have ncb : ∃ v v', v y = (!b) ∧ v' y = (!b) ∧
      bin (!b) (fun v : X n => v y) g v ≠ bin (!b) (fun v : X n => v y) g v' :=
    ⟨Function.update u1 y (!b),Function.update u2 y (!b),by simp,by simp,by
      cases b <;> simpa [bin, gy] using hu⟩
  have ncf : ∃ v v', bin (!b) (fun v : X n => v y) g v ≠ bin (!b) (fun v : X n => v y) g v' := by
    obtain ⟨v,v',_,_,hv⟩ := ncb
    exact ⟨v,v',hv⟩
  have hh := derH ncf (extendD hsd.1 (fun _ e => e) (by omega : gs.length - Z.card ≤ gs.length - 3))
  obtain ⟨⟨w1,h1⟩,⟨w2,h2⟩⟩ := bits ⟨u1,u2,hu⟩
  have dep1 : ∃ v, bin (!b) (fun v : X n => v y) g (flp y v) ≠
      bin (!b) (fun v : X n => v y) g v := by
    cases b
    · refine ⟨w1,?_⟩
      simp only [bin, hgy, h1]
      simp [flp]
    · refine ⟨w2,?_⟩
      simp only [bin, hgy, h2]
      simp [flp]
  obtain ⟨h1',d⟩ := elim1 (bin (!b) (fun v : X n => v y) g) y (!b) (gs.length - 3) dep1 ncb hh
  have e2 : (fun v => bin (!b) (fun v : X n => v y) g (Function.update v y (!b))) = g :=
    funext fun v => by cases b <;> simp [bin, gy]
  rw [e2] at d
  have e3 : gs.length - 3 - 1 = gs.length - 4 := by omega
  rw [e3] at d
  exact ⟨by omega,d⟩

theorem majLow {n : ℕ} (g : F n) (x y : Fin n) (hxy : x ≠ y) (nc : ∃ v v', g v ≠ g v')
    (hgx : ∀ v, g (flp x v) = g v) (hgy : ∀ v, g (flp y v) = g v) (t : ℕ)
    (hH : HasCircuitSize n (mj g x y) t) : 4 ≤ t ∧ Der (initial n) g (t - 4) := by
  have gx : ∀ v c, g (Function.update v x c) = g v := fun v c => fixed (fun w => hgx w) v c
  have gy : ∀ v c, g (Function.update v y c) = g v := fun v c => fixed (fun w => hgy w) v c
  obtain ⟨⟨uT,hT⟩,⟨uF,hF⟩⟩ := bits nc
  have ncbx : ∀ b : Bool, ∃ v v', v x = b ∧ v' x = b ∧ mj g x y v ≠ mj g x y v' := fun b =>
    ⟨Function.update (Function.update uT y true) x b,
      Function.update (Function.update uF y false) x b,by simp,by simp,by
        simp [mj, gx, gy, hT, hF, Function.update_of_ne hxy.symm]⟩
  have ncby : ∀ b : Bool, ∃ v v', v y = b ∧ v' y = b ∧ mj g x y v ≠ mj g x y v' := fun b =>
    ⟨Function.update (Function.update uT x true) y b,
      Function.update (Function.update uF x false) y b,by simp,by simp,by
        simp [mj, gx, gy, hT, hF, Function.update_of_ne hxy]⟩
  have ncf : ∃ v v', mj g x y v ≠ mj g x y v' := by
    obtain ⟨v,v',_,_,hv⟩ := ncbx true
    exact ⟨v,v',hv⟩
  have sx : ∀ v, v y ≠ g v → mj g x y (flp x v) ≠ mj g x y v := fun v hv => by
    simp only [mj, hgx]
    simp only [flp, Function.update_self, Function.update_of_ne hxy.symm]
    revert hv
    cases v x <;> cases v y <;> cases g v <;> simp
  have sy : ∀ v, v x ≠ g v → mj g x y (flp y v) ≠ mj g x y v := fun v hv => by
    simp only [mj, hgy]
    simp only [flp, Function.update_self, Function.update_of_ne hxy]
    revert hv
    cases v x <;> cases v y <;> cases g v <;> simp
  have depx : ∃ v, mj g x y (flp x v) ≠ mj g x y v :=
    ⟨Function.update uT y false,sx _ (by rw [gy, hT]; simp)⟩
  have depy : ∃ v, mj g x y (flp y v) ≠ mj g x y v :=
    ⟨Function.update uT x false,sy _ (by rw [gx, hT]; simp)⟩
  obtain ⟨gs,o,hM,hlen⟩ := mnOf (mj g x y) ncf t hH
  have hM' : Mn n (mj g y x) gs o := by rw [mjSymm]; exact hM
  rcases elim3 hM x depx ncbx with ⟨b,Z,h3,hZ⟩ |
    ⟨Ax,tx,Bx,ax,px,hdx,hsx,haxx,hax,hmx,hxx,hallx,hex⟩
  · obtain ⟨h4,d⟩ := majFree g x y hxy nc hgx hgy hM b Z h3 hZ
    exact ⟨by omega,extendD d (fun _ e => e) (by omega)⟩
  rcases elim3 hM y depy ncby with ⟨b,Z,h3,hZ⟩ |
    ⟨Ay,ty,By,ay,py,hdy,hsy,hayy,hay,hmy,hyy,hally,hey⟩
  · obtain ⟨h4,d⟩ := majFree g y x hxy.symm nc hgy hgx hM' b Z h3 hZ
    exact ⟨by omega,extendD d (fun _ e => e) (by omega)⟩
  exfalso
  have ox : o ≠ x.val := by
    obtain ⟨w,w',hw1,hw2,hw⟩ := ncbx true
    intro ho
    apply hw
    rw [← hM.2.2.2, ← hM.2.2.2, ho, omIn, omIn, hw1, hw2]
  have oy : o ≠ y.val := by
    obtain ⟨w,w',hw1,hw2,hw⟩ := ncby true
    intro ho
    apply hw
    rw [← hM.2.2.2, ← hM.2.2.2, ho, omIn, omIn, hw1, hw2]
  rcases Nat.le_total Ax.length Ay.length with hle | hle
  · exact clashLE hM g x y hxy nc hgy sx ox ax px hdx hsx haxx hax hmx hallx hex hdy hsy hyy hle
  · exact clashLE hM g y x hxy.symm nc hgx sy oy ay py hdy hsy hayy hay hmy hally hey hdx hsx hxx hle

theorem majUp {n : ℕ} (g : F n) (x y : Fin n) (r : ℕ) (d : Der (initial n) g r) :
    Der (initial n) (mj g x y) (r + 4) := by
  have hx : (fun v : X n => v x) ∈ initial n := Or.inr ⟨x,rfl⟩
  have hy : (fun v : X n => v y) ∈ initial n := Or.inr ⟨y,rfl⟩
  have d1 : Der (insert (bin false (fun v : X n => v x) (fun v : X n => v y))
      (insert (bin true (fun v : X n => v x) (fun v : X n => v y)) (initial n))) g r :=
    extendD d (fun _ e => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ e)) (le_refl _)
  have d2 := appendOp d1 true (a := bin false (fun v : X n => v x) (fun v : X n => v y))
    (Set.mem_insert ..)
  have d3 := appendOp d2 false (a := bin true (fun v : X n => v x) (fun v : X n => v y))
    (Set.mem_insert_of_mem _ (Set.mem_insert ..))
  have e : bin false (bin true (fun v : X n => v x) (fun v : X n => v y))
      (bin true (bin false (fun v : X n => v x) (fun v : X n => v y)) g) = mj g x y := by
    funext v
    simp [bin, mj]
  rw [e] at d3
  exact Or.inr ⟨_,Or.inr ⟨true,_,hx,_,hy,rfl⟩,
    Or.inr ⟨_,Or.inr ⟨false,_,Set.mem_insert_of_mem _ hx,_,Set.mem_insert_of_mem _ hy,rfl⟩,d3⟩⟩

theorem majExact {n : ℕ} (g : F n) (x y : Fin n) (hxy : x ≠ y) (nc : ∃ v v', g v ≠ g v')
    (hgx : ∀ v, g (flp x v) = g v) (hgy : ∀ v, g (flp y v) = g v) (t : ℕ) :
    HasCircuitSize n (mj g x y) t ↔ ∃ r, r + 4 ≤ t ∧ HasCircuitSize n g r := by
  constructor
  · intro hH
    obtain ⟨h4,d⟩ := majLow g x y hxy nc hgx hgy t hH
    exact ⟨t - 4,by omega,derH nc d⟩
  · rintro ⟨r,hr,hg⟩
    have gx : ∀ v c, g (Function.update v x c) = g v := fun v c => fixed (fun w => hgx w) v c
    have gy : ∀ v c, g (Function.update v y c) = g v := fun v c => fixed (fun w => hgy w) v c
    obtain ⟨⟨uT,hT⟩,⟨uF,hF⟩⟩ := bits nc
    have ncf : ∃ v v', mj g x y v ≠ mj g x y v' :=
      ⟨Function.update (Function.update uT y true) x true,
        Function.update (Function.update uF y false) x false,by
          simp [mj, gx, gy, hT, hF, Function.update_of_ne hxy.symm]⟩
    exact hcsMono (derH ncf (majUp g x y r (origDer hg))) (by omega)

def car {N : ℕ} (xs ys : ℕ → Fin N) (g : F N) : ℕ → F N
  | 0 => g
  | m + 1 => mj (car xs ys g m) (xs m) (ys m)

def bv {N : ℕ} (v : X N) (xs : ℕ → Fin N) (m : ℕ) : ℕ :=
  ∑ i ∈ Finset.range m, if v (xs i) = true then 2 ^ i else 0

theorem bvLt {N : ℕ} (v : X N) (xs : ℕ → Fin N) (m : ℕ) : bv v xs m < 2 ^ m := by
  induction m with
  | zero => simp [bv]
  | succ m ih =>
    have e : bv v xs (m + 1) = bv v xs m + if v (xs m) = true then 2 ^ m else 0 := by
      simp [bv, Finset.sum_range_succ]
    rw [e, pow_succ]
    split <;> omega

theorem carNum {N : ℕ} (xs ys : ℕ → Fin N) (g : F N) (m : ℕ) (v : X N) :
    car xs ys g m v =
      decide (2 ^ m ≤ bv v xs m + bv v ys m + if g v = true then 1 else 0) := by
  induction m with
  | zero => cases h : g v <;> simp [car, bv, h]
  | succ m ih =>
    have ex : bv v xs (m + 1) = bv v xs m + if v (xs m) = true then 2 ^ m else 0 := by
      simp [bv, Finset.sum_range_succ]
    have ey : bv v ys (m + 1) = bv v ys m + if v (ys m) = true then 2 ^ m else 0 := by
      simp [bv, Finset.sum_range_succ]
    have hx := bvLt v xs m
    have hy := bvLt v ys m
    show mj (car xs ys g m) (xs m) (ys m) v = _
    simp only [mj, ih]
    rw [ex, ey, pow_succ]
    cases hvx : v (xs m) <;> cases hvy : v (ys m) <;> cases hg : g v <;> simp <;> omega

theorem carInd {N : ℕ} (xs ys : ℕ → Fin N) (g : F N) (z : Fin N) (m : ℕ)
    (hz : ∀ i, i < m → xs i ≠ z ∧ ys i ≠ z) (hg : ∀ v, g (flp z v) = g v) (v : X N) :
    car xs ys g m (flp z v) = car xs ys g m v := by
  induction m with
  | zero => exact hg v
  | succ m ih =>
    show mj (car xs ys g m) (xs m) (ys m) (flp z v) = mj (car xs ys g m) (xs m) (ys m) v
    simp only [mj]
    rw [ih (fun i hi => hz i (by omega))]
    simp [flp, Function.update_of_ne (hz m (by omega)).1, Function.update_of_ne (hz m (by omega)).2]

theorem carNC {N : ℕ} (xs ys : ℕ → Fin N) (g : F N) (nc : ∃ v v', g v ≠ g v') (m : ℕ)
    (hm : ∀ i, i < m → xs i ≠ ys i) : ∃ v v', car xs ys g m v ≠ car xs ys g m v' := by
  cases m with
  | zero => exact nc
  | succ m =>
    have hne := hm m (by omega)
    refine ⟨Function.update (Function.update (fun _ => true) (xs m) true) (ys m) true,
      Function.update (Function.update (fun _ => false) (xs m) false) (ys m) false,?_⟩
    show mj _ _ _ _ ≠ mj _ _ _ _
    simp [mj, Function.update_of_ne hne]

theorem carExact {N : ℕ} (xs ys : ℕ → Fin N) (g : F N) (nc : ∃ v v', g v ≠ g v') (m : ℕ)
    (hxy : ∀ i, i < m → xs i ≠ ys i)
    (dist : ∀ i j, j < i → i < m → xs j ≠ xs i ∧ ys j ≠ xs i ∧ xs j ≠ ys i ∧ ys j ≠ ys i)
    (hg : ∀ i, i < m → (∀ v, g (flp (xs i) v) = g v) ∧ ∀ v, g (flp (ys i) v) = g v) (t : ℕ) :
    HasCircuitSize N (car xs ys g m) t ↔ ∃ r, r + 4 * m ≤ t ∧ HasCircuitSize N g r := by
  induction m generalizing t with
  | zero => exact ⟨fun h => ⟨t,by omega,h⟩,fun ⟨r,hr,h⟩ => hcsMono h (by omega)⟩
  | succ m ih =>
    have ih' := ih (fun i hi => hxy i (by omega)) (fun i j hj hi => dist i j hj (by omega))
      (fun i hi => hg i (by omega))
    have h := majExact (car xs ys g m) (xs m) (ys m) (hxy m (by omega))
      (carNC xs ys g nc m (fun i hi => hxy i (by omega)))
      (carInd xs ys g (xs m) m (fun i hi => ⟨(dist m i hi (by omega)).1,(dist m i hi (by omega)).2.1⟩)
        (hg m (by omega)).1)
      (carInd xs ys g (ys m) m (fun i hi => ⟨(dist m i hi (by omega)).2.2.1,(dist m i hi (by omega)).2.2.2⟩)
        (hg m (by omega)).2) t
    show HasCircuitSize N (mj (car xs ys g m) (xs m) (ys m)) t ↔ _
    rw [h]
    constructor
    · rintro ⟨r,hr,hh⟩
      obtain ⟨r',hr',hh'⟩ := (ih' r).1 hh
      exact ⟨r',by omega,hh'⟩
    · rintro ⟨r,hr,hh⟩
      exact ⟨r + 4 * m,by omega,(ih' _).2 ⟨r,le_refl _,hh⟩⟩

theorem carShift {N : ℕ} (xs ys : ℕ → Fin N) (g : F N) (m : ℕ) :
    car xs ys g (m + 1) =
      car (fun i => xs (i + 1)) (fun i => ys (i + 1)) (mj g (xs 0) (ys 0)) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show mj (car xs ys g (m + 1)) (xs (m + 1)) (ys (m + 1)) = _
    rw [ih]
    rfl

theorem andOne {N : ℕ} (x y : Fin N) (hxy : x ≠ y) (r : ℕ) :
    HasCircuitSize N (fun v : X N => v x && v y) r ↔ 1 ≤ r := by
  have ncb : ∃ v v' : X N, v x = true ∧ v' x = true ∧
      (fun v : X N => v x && v y) v ≠ (fun v : X N => v x && v y) v' :=
    ⟨fun _ => true,Function.update (fun _ => true) y false,rfl,
      by simp [Function.update_of_ne hxy],by simp⟩
  have ncf : ∃ v v' : X N, (fun v : X N => v x && v y) v ≠ (fun v : X N => v x && v y) v' := by
    obtain ⟨v,v',_,_,hv⟩ := ncb
    exact ⟨v,v',hv⟩
  constructor
  · intro h
    exact (elim1 (fun v : X N => v x && v y) x true r
      ⟨fun _ => true,by simp [flp, Function.update_of_ne hxy.symm]⟩ ncb h).1
  · intro hr
    have d : Der (initial N) (fun v : X N => v x && v y) 1 :=
      Or.inr ⟨_,Or.inr ⟨true,_,Or.inr ⟨x,rfl⟩,_,Or.inr ⟨y,rfl⟩,rfl⟩,by
        show _ ∈ insert _ _
        have e : (fun v : X N => v x && v y) =
            bin true (fun v : X N => v x) (fun v : X N => v y) := by
          funext v
          simp [bin]
        rw [e]
        exact Set.mem_insert ..⟩
    exact hcsMono (derH ncf d) hr

def cxs (n : ℕ) : ℕ → Fin (n + n + 1) :=
  fun i => if h : i < n then Fin.castAdd 1 (Fin.castAdd n ⟨i,h⟩) else Fin.last (n + n)

def cys (n : ℕ) : ℕ → Fin (n + n + 1) :=
  fun i => if h : i < n then Fin.castAdd 1 (Fin.natAdd n ⟨i,h⟩) else Fin.last (n + n)

theorem carryIn (n t : ℕ) :
    HasCircuitSize (n + n + 1) (fun z : X (n + n + 1) =>
      decide (2 ^ n ≤ (∑ i : Fin n, if z (Fin.castAdd 1 (Fin.castAdd n i)) = true then 2 ^ i.val else 0)
        + (∑ i : Fin n, if z (Fin.castAdd 1 (Fin.natAdd n i)) = true then 2 ^ i.val else 0)
        + (if z (Fin.last (n + n)) = true then 1 else 0))) t ↔ 4 * n ≤ t := by
  have hxv : ∀ i, i < n → (cxs n i).val = i := fun i hi => by simp [cxs, hi]
  have hyv : ∀ i, i < n → (cys n i).val = n + i := fun i hi => by simp [cys, hi]; omega
  have ne : ∀ {a b : Fin (n + n + 1)}, a.val ≠ b.val → a ≠ b := fun h e => h (congrArg Fin.val e)
  have gind : ∀ z : Fin (n + n + 1), z.val ≠ n + n → ∀ v : X (n + n + 1),
      (fun v : X (n + n + 1) => v (Fin.last (n + n))) (flp z v) =
        (fun v : X (n + n + 1) => v (Fin.last (n + n))) v := fun z hz v => by
    have hne : Fin.last (n + n) ≠ z := fun e => hz (by rw [← e]; rfl)
    simp [flp, Function.update_of_ne hne]
  have nc : ∃ v v' : X (n + n + 1), (fun v : X (n + n + 1) => v (Fin.last (n + n))) v ≠
      (fun v : X (n + n + 1) => v (Fin.last (n + n))) v' := ⟨fun _ => true,fun _ => false,by simp⟩
  have key := carExact (cxs n) (cys n) (fun v : X (n + n + 1) => v (Fin.last (n + n))) nc n
    (fun i hi => ne (by rw [hxv i hi, hyv i hi]; omega))
    (fun i j hj hi => ⟨ne (by rw [hxv j (by omega), hxv i hi]; omega),
      ne (by rw [hyv j (by omega), hxv i hi]; omega),
      ne (by rw [hxv j (by omega), hyv i hi]; omega),
      ne (by rw [hyv j (by omega), hyv i hi]; omega)⟩)
    (fun i hi => ⟨gind _ (by rw [hxv i hi]; omega),gind _ (by rw [hyv i hi]; omega)⟩) t
  have e : car (cxs n) (cys n) (fun v : X (n + n + 1) => v (Fin.last (n + n))) n =
      (fun z : X (n + n + 1) =>
      decide (2 ^ n ≤ (∑ i : Fin n, if z (Fin.castAdd 1 (Fin.castAdd n i)) = true then 2 ^ i.val else 0)
        + (∑ i : Fin n, if z (Fin.castAdd 1 (Fin.natAdd n i)) = true then 2 ^ i.val else 0)
        + (if z (Fin.last (n + n)) = true then 1 else 0))) := by
    funext v
    rw [carNum]
    have e1 : bv v (cxs n) n =
        ∑ i : Fin n, if v (Fin.castAdd 1 (Fin.castAdd n i)) = true then 2 ^ i.val else 0 := by
      unfold bv
      rw [Finset.sum_range (fun i => if v (cxs n i) = true then 2 ^ i else 0)]
      exact Finset.sum_congr rfl (fun i _ => by
        rw [show cxs n i.val = Fin.castAdd 1 (Fin.castAdd n i) from by unfold cxs; rw [dite_eq_left i.isLt]])
    have e2 : bv v (cys n) n =
        ∑ i : Fin n, if v (Fin.castAdd 1 (Fin.natAdd n i)) = true then 2 ^ i.val else 0 := by
      unfold bv
      rw [Finset.sum_range (fun i => if v (cys n i) = true then 2 ^ i else 0)]
      exact Finset.sum_congr rfl (fun i _ => by
        rw [show cys n i.val = Fin.castAdd 1 (Fin.natAdd n i) from by unfold cys; rw [dite_eq_left i.isLt]])
    rw [e1, e2]
  rw [e] at key
  rw [key]
  constructor
  · rintro ⟨r,hr,_⟩
    omega
  · intro h
    exact ⟨0,by omega,derH nc (direct (Or.inr ⟨Fin.last (n + n),rfl⟩) 0)⟩

def kxs (m : ℕ) : ℕ → Fin (m + 1 + (m + 1)) :=
  fun i => if h : i < m + 1 then Fin.castAdd (m + 1) ⟨i,h⟩ else ⟨0,by omega⟩

def kys (m : ℕ) : ℕ → Fin (m + 1 + (m + 1)) :=
  fun i => if h : i < m + 1 then Fin.natAdd (m + 1) ⟨i,h⟩ else ⟨0,by omega⟩

theorem carryOut (n t : ℕ) (hn : 1 ≤ n) :
    HasCircuitSize (n + n) (fun z : X (n + n) =>
      decide (2 ^ n ≤ (∑ i : Fin n, if z (Fin.castAdd n i) = true then 2 ^ i.val else 0)
        + (∑ i : Fin n, if z (Fin.natAdd n i) = true then 2 ^ i.val else 0))) t ↔
      4 * n - 3 ≤ t := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1,by omega⟩
  have hxv : ∀ i, i < m + 1 → (kxs m i).val = i := fun i hi => by simp [kxs, hi]
  have hyv : ∀ i, i < m + 1 → (kys m i).val = m + 1 + i := fun i hi => by simp [kys, hi]; omega
  have ne : ∀ {a b : Fin (m + 1 + (m + 1))}, a.val ≠ b.val → a ≠ b :=
    fun h e => h (congrArg Fin.val e)
  have e : (fun z : X (m + 1 + (m + 1)) =>
      decide (2 ^ (m + 1) ≤ (∑ i : Fin (m + 1), if z (Fin.castAdd (m + 1) i) = true then 2 ^ i.val else 0)
        + (∑ i : Fin (m + 1), if z (Fin.natAdd (m + 1) i) = true then 2 ^ i.val else 0))) =
      car (kxs m) (kys m) (fun _ => false) (m + 1) := by
    funext v
    rw [carNum]
    have e1 : bv v (kxs m) (m + 1) =
        ∑ i : Fin (m + 1), if v (Fin.castAdd (m + 1) i) = true then 2 ^ i.val else 0 := by
      unfold bv
      rw [Finset.sum_range (fun i => if v (kxs m i) = true then 2 ^ i else 0)]
      exact Finset.sum_congr rfl (fun i _ => by
        rw [show kxs m i.val = Fin.castAdd (m + 1) i from by unfold kxs; rw [dite_eq_left i.isLt]])
    have e2 : bv v (kys m) (m + 1) =
        ∑ i : Fin (m + 1), if v (Fin.natAdd (m + 1) i) = true then 2 ^ i.val else 0 := by
      unfold bv
      rw [Finset.sum_range (fun i => if v (kys m i) = true then 2 ^ i else 0)]
      exact Finset.sum_congr rfl (fun i _ => by
        rw [show kys m i.val = Fin.natAdd (m + 1) i from by unfold kys; rw [dite_eq_left i.isLt]])
    rw [e1, e2]
    simp
  rw [e, carShift]
  have h01 : kxs m 0 ≠ kys m 0 := ne (by rw [hxv 0 (by omega), hyv 0 (by omega)]; omega)
  have eg : mj (fun _ => false) (kxs m 0) (kys m 0) =
      fun v : X (m + 1 + (m + 1)) => v (kxs m 0) && v (kys m 0) := by
    funext v
    simp [mj]
  have nc : ∃ v v' : X (m + 1 + (m + 1)),
      mj (fun _ => false) (kxs m 0) (kys m 0) v ≠ mj (fun _ => false) (kxs m 0) (kys m 0) v' :=
    ⟨fun _ => true,fun _ => false,by simp [mj]⟩
  have gind : ∀ z : Fin (m + 1 + (m + 1)), kxs m 0 ≠ z → kys m 0 ≠ z →
      ∀ v, mj (fun _ => false) (kxs m 0) (kys m 0) (flp z v) =
        mj (fun _ => false) (kxs m 0) (kys m 0) v := fun z h1 h2 v => by
    simp [mj, flp, Function.update_of_ne h1, Function.update_of_ne h2]
  have key := carExact (fun i => kxs m (i + 1)) (fun i => kys m (i + 1))
    (mj (fun _ => false) (kxs m 0) (kys m 0)) nc m
    (fun i hi => ne (by rw [hxv _ (by omega), hyv _ (by omega)]; omega))
    (fun i j hj hi => ⟨ne (by rw [hxv _ (by omega), hxv _ (by omega)]; omega),
      ne (by rw [hyv _ (by omega), hxv _ (by omega)]; omega),
      ne (by rw [hxv _ (by omega), hyv _ (by omega)]; omega),
      ne (by rw [hyv _ (by omega), hyv _ (by omega)]; omega)⟩)
    (fun i hi => ⟨gind _ (ne (by rw [hxv _ (by omega), hxv _ (by omega)]; omega))
        (ne (by rw [hyv _ (by omega), hxv _ (by omega)]; omega)),
      gind _ (ne (by rw [hxv _ (by omega), hyv _ (by omega)]; omega))
        (ne (by rw [hyv _ (by omega), hyv _ (by omega)]; omega))⟩) t
  rw [key, eg]
  constructor
  · rintro ⟨r,hr,hh⟩
    have := (andOne _ _ h01 r).1 hh
    omega
  · intro h
    exact ⟨1,by omega,(andOne _ _ h01 1).2 (le_refl _)⟩

theorem xne {a b c : Bool} (h : b ≠ c) : xor a b ≠ xor a c := by
  cases a <;> cases b <;> cases c <;> simp at h ⊢

theorem xmajFree {n : ℕ} (g h : F n) (x y : Fin n) (hxy : x ≠ y) (nc : ∃ v v', g v ≠ g v')
    (nx : ∃ v v', xor (h v) (g v) ≠ xor (h v') (g v'))
    (hgx : ∀ v, g (flp x v) = g v) (hgy : ∀ v, g (flp y v) = g v)
    (hhx : ∀ v, h (flp x v) = h v) (hhy : ∀ v, h (flp y v) = h v)
    {gs : List Gate} {o : ℕ} (hM : Mn n (fun v => xor (h v) (mj g x y v)) gs o) (b : Bool)
    (Z : Finset ℕ) (hZ3 : 3 ≤ Z.card) (hZ : ∀ i ∈ Z, Good gs n x b i) :
    4 ≤ gs.length ∧ Der (initial n) (fun v => xor (h v) (g v)) (gs.length - 4) := by
  have gx : ∀ v c, g (Function.update v x c) = g v := fun v c => fixed (fun w => hgx w) v c
  have gy : ∀ v c, g (Function.update v y c) = g v := fun v c => fixed (fun w => hgy w) v c
  have hx : ∀ v c, h (Function.update v x c) = h v := fun v c => fixed (fun w => hhx w) v c
  have hy : ∀ v c, h (Function.update v y c) = h v := fun v c => fixed (fun w => hhy w) v c
  have hsd := side gs x b hM.1 Z hZ o
  have e : (fun v => om gs n o (Function.update v x b)) =
      fun v => xor (h v) (bin (!b) (fun v : X n => v y) g v) :=
    funext fun v => by
      rw [hM.2.2.2]
      simp only [mj, bin, Function.update_self, Function.update_of_ne hxy.symm, gx, hx]
      cases b <;> simp
  rw [e] at hsd
  obtain ⟨u1,u2,hu⟩ := nx
  have ncb : ∃ v v', v y = (!b) ∧ v' y = (!b) ∧
      (fun v => xor (h v) (bin (!b) (fun v : X n => v y) g v)) v ≠
        (fun v => xor (h v) (bin (!b) (fun v : X n => v y) g v)) v' :=
    ⟨Function.update u1 y (!b),Function.update u2 y (!b),by simp,by simp,by
      cases b <;> simpa [bin, gy, hy] using hu⟩
  have ncf : ∃ v v', (fun v => xor (h v) (bin (!b) (fun v : X n => v y) g v)) v ≠
      (fun v => xor (h v) (bin (!b) (fun v : X n => v y) g v)) v' := by
    obtain ⟨v,v',_,_,hv⟩ := ncb
    exact ⟨v,v',hv⟩
  have hh := derH ncf (extendD hsd.1 (fun _ e => e) (by omega : gs.length - Z.card ≤ gs.length - 3))
  obtain ⟨⟨w1,h1⟩,⟨w2,h2⟩⟩ := bits nc
  have dep1 : ∃ v, (fun v => xor (h v) (bin (!b) (fun v : X n => v y) g v)) (flp y v) ≠
      (fun v => xor (h v) (bin (!b) (fun v : X n => v y) g v)) v := by
    cases b
    · refine ⟨w1,?_⟩
      show xor (h (flp y w1)) _ ≠ xor (h w1) _
      rw [hhy]
      apply xne
      simp only [bin, hgy, h1]
      simp [flp]
    · refine ⟨w2,?_⟩
      show xor (h (flp y w2)) _ ≠ xor (h w2) _
      rw [hhy]
      apply xne
      simp only [bin, hgy, h2]
      simp [flp]
  obtain ⟨h1',d⟩ := elim1 (fun v => xor (h v) (bin (!b) (fun v : X n => v y) g v)) y (!b)
    (gs.length - 3) dep1 ncb hh
  have e2 : (fun v => (fun v => xor (h v) (bin (!b) (fun v : X n => v y) g v))
      (Function.update v y (!b))) = fun v => xor (h v) (g v) :=
    funext fun v => by cases b <;> simp [bin, gy, hy]
  rw [e2] at d
  have e3 : gs.length - 3 - 1 = gs.length - 4 := by omega
  rw [e3] at d
  exact ⟨by omega,d⟩

theorem xmajLow {n : ℕ} (g h : F n) (x y : Fin n) (hxy : x ≠ y) (nc : ∃ v v', g v ≠ g v')
    (nx : ∃ v v', xor (h v) (g v) ≠ xor (h v') (g v'))
    (hgx : ∀ v, g (flp x v) = g v) (hgy : ∀ v, g (flp y v) = g v)
    (hhx : ∀ v, h (flp x v) = h v) (hhy : ∀ v, h (flp y v) = h v) (t : ℕ)
    (hH : HasCircuitSize n (fun v => xor (h v) (mj g x y v)) t) :
    4 ≤ t ∧ Der (initial n) (fun v => xor (h v) (g v)) (t - 4) := by
  have gx : ∀ v c, g (Function.update v x c) = g v := fun v c => fixed (fun w => hgx w) v c
  have gy : ∀ v c, g (Function.update v y c) = g v := fun v c => fixed (fun w => hgy w) v c
  obtain ⟨⟨uT,hT⟩,⟨uF,hF⟩⟩ := bits nc
  have sx : ∀ v, v y ≠ g v → (fun v => xor (h v) (mj g x y v)) (flp x v) ≠
      (fun v => xor (h v) (mj g x y v)) v := fun v hv => by
    show xor (h (flp x v)) _ ≠ xor (h v) _
    rw [hhx]
    apply xne
    simp only [mj, hgx]
    simp only [flp, Function.update_self, Function.update_of_ne hxy.symm]
    revert hv
    cases v x <;> cases v y <;> cases g v <;> simp
  have sy : ∀ v, v x ≠ g v → (fun v => xor (h v) (mj g x y v)) (flp y v) ≠
      (fun v => xor (h v) (mj g x y v)) v := fun v hv => by
    show xor (h (flp y v)) _ ≠ xor (h v) _
    rw [hhy]
    apply xne
    simp only [mj, hgy]
    simp only [flp, Function.update_self, Function.update_of_ne hxy]
    revert hv
    cases v x <;> cases v y <;> cases g v <;> simp
  have pick : ∀ b : Bool, ∃ u, g u = !b := fun b => by
    cases b
    · exact ⟨uT,hT⟩
    · exact ⟨uF,hF⟩
  have ncbx : ∀ b : Bool, ∃ v v', v x = b ∧ v' x = b ∧
      (fun v => xor (h v) (mj g x y v)) v ≠ (fun v => xor (h v) (mj g x y v)) v' := fun b => by
    obtain ⟨u,hu⟩ := pick b
    refine ⟨flp y (Function.update u x b),Function.update u x b,?_,by simp,
      sy _ (by rw [gx, hu]; cases b <;> simp)⟩
    simp [flp, Function.update_of_ne hxy]
  have ncby : ∀ b : Bool, ∃ v v', v y = b ∧ v' y = b ∧
      (fun v => xor (h v) (mj g x y v)) v ≠ (fun v => xor (h v) (mj g x y v)) v' := fun b => by
    obtain ⟨u,hu⟩ := pick b
    refine ⟨flp x (Function.update u y b),Function.update u y b,?_,by simp,
      sx _ (by rw [gy, hu]; cases b <;> simp)⟩
    simp [flp, Function.update_of_ne hxy.symm]
  have ncf : ∃ v v', (fun v => xor (h v) (mj g x y v)) v ≠ (fun v => xor (h v) (mj g x y v)) v' := by
    obtain ⟨v,v',_,_,hv⟩ := ncbx true
    exact ⟨v,v',hv⟩
  have depx : ∃ v, (fun v => xor (h v) (mj g x y v)) (flp x v) ≠
      (fun v => xor (h v) (mj g x y v)) v :=
    ⟨Function.update uT y false,sx _ (by rw [gy, hT]; simp)⟩
  have depy : ∃ v, (fun v => xor (h v) (mj g x y v)) (flp y v) ≠
      (fun v => xor (h v) (mj g x y v)) v :=
    ⟨Function.update uT x false,sy _ (by rw [gx, hT]; simp)⟩
  obtain ⟨gs,o,hM,hlen⟩ := mnOf (fun v => xor (h v) (mj g x y v)) ncf t hH
  have hM' : Mn n (fun v => xor (h v) (mj g y x v)) gs o := by rw [mjSymm]; exact hM
  rcases elim3 hM x depx ncbx with ⟨b,Z,h3,hZ⟩ |
    ⟨Ax,tx,Bx,ax,px,hdx,hsx,haxx,hax,hmx,hxx,hallx,hex⟩
  · obtain ⟨h4,d⟩ := xmajFree g h x y hxy nc nx hgx hgy hhx hhy hM b Z h3 hZ
    exact ⟨by omega,extendD d (fun _ e => e) (by omega)⟩
  rcases elim3 hM y depy ncby with ⟨b,Z,h3,hZ⟩ |
    ⟨Ay,ty,By,ay,py,hdy,hsy,hayy,hay,hmy,hyy,hally,hey⟩
  · obtain ⟨h4,d⟩ := xmajFree g h y x hxy.symm nc nx hgy hgx hhy hhx hM' b Z h3 hZ
    exact ⟨by omega,extendD d (fun _ e => e) (by omega)⟩
  exfalso
  have ox : o ≠ x.val := by
    obtain ⟨w,w',hw1,hw2,hw⟩ := ncbx true
    intro ho
    apply hw
    have e1 := hM.2.2.2 w
    have e2 := hM.2.2.2 w'
    rw [ho, omIn] at e1 e2
    rw [← e1, ← e2, hw1, hw2]
  have oy : o ≠ y.val := by
    obtain ⟨w,w',hw1,hw2,hw⟩ := ncby true
    intro ho
    apply hw
    have e1 := hM.2.2.2 w
    have e2 := hM.2.2.2 w'
    rw [ho, omIn] at e1 e2
    rw [← e1, ← e2, hw1, hw2]
  rcases Nat.le_total Ax.length Ay.length with hle | hle
  · exact clashLE hM g x y hxy nc hgy sx ox ax px hdx hsx haxx hax hmx hallx hex hdy hsy hyy hle
  · exact clashLE hM g y x hxy.symm nc hgx sy oy ay py hdy hsy hayy hay hmy hally hey hdx hsx hxx hle

theorem xcarNC {N : ℕ} (xs ys : ℕ → Fin N) (g h : F N)
    (nx : ∃ v v', xor (h v) (g v) ≠ xor (h v') (g v')) (m : ℕ)
    (hm : ∀ i, i < m → xs i ≠ ys i)
    (hh : ∀ i, i < m → (∀ v, h (flp (xs i) v) = h v) ∧ ∀ v, h (flp (ys i) v) = h v) :
    ∃ v v', xor (h v) (car xs ys g m v) ≠ xor (h v') (car xs ys g m v') := by
  cases m with
  | zero => exact nx
  | succ m =>
    have hne := hm m (by omega)
    have hx : ∀ v c, h (Function.update v (xs m) c) = h v :=
      fun v c => fixed (fun w => (hh m (by omega)).1 w) v c
    have hy : ∀ v c, h (Function.update v (ys m) c) = h v :=
      fun v c => fixed (fun w => (hh m (by omega)).2 w) v c
    refine ⟨Function.update (Function.update (fun _ => true) (xs m) true) (ys m) true,
      Function.update (Function.update (fun _ => true) (xs m) false) (ys m) false,?_⟩
    rw [hy, hx, hy, hx]
    apply xne
    show mj _ _ _ _ ≠ mj _ _ _ _
    simp [mj, Function.update_of_ne hne]

theorem xcarLow {N : ℕ} (xs ys : ℕ → Fin N) (g h : F N) (nc : ∃ v v', g v ≠ g v')
    (nx : ∃ v v', xor (h v) (g v) ≠ xor (h v') (g v')) (m : ℕ)
    (hxy : ∀ i, i < m → xs i ≠ ys i)
    (dist : ∀ i j, j < i → i < m → xs j ≠ xs i ∧ ys j ≠ xs i ∧ xs j ≠ ys i ∧ ys j ≠ ys i)
    (hg : ∀ i, i < m → (∀ v, g (flp (xs i) v) = g v) ∧ ∀ v, g (flp (ys i) v) = g v)
    (hh : ∀ i, i < m → (∀ v, h (flp (xs i) v) = h v) ∧ ∀ v, h (flp (ys i) v) = h v) (t : ℕ)
    (hH : HasCircuitSize N (fun v => xor (h v) (car xs ys g m v)) t) :
    4 * m ≤ t ∧ HasCircuitSize N (fun v => xor (h v) (g v)) (t - 4 * m) := by
  induction m generalizing t with
  | zero => exact ⟨by omega,hH⟩
  | succ m ih =>
    have ncm := carNC xs ys g nc m (fun i hi => hxy i (by omega))
    have nxm := xcarNC xs ys g h nx m (fun i hi => hxy i (by omega)) (fun i hi => hh i (by omega))
    obtain ⟨h4,d⟩ := xmajLow (car xs ys g m) h (xs m) (ys m) (hxy m (by omega)) ncm nxm
      (carInd xs ys g (xs m) m (fun i hi => ⟨(dist m i hi (by omega)).1,(dist m i hi (by omega)).2.1⟩)
        (hg m (by omega)).1)
      (carInd xs ys g (ys m) m (fun i hi => ⟨(dist m i hi (by omega)).2.2.1,(dist m i hi (by omega)).2.2.2⟩)
        (hg m (by omega)).2)
      (hh m (by omega)).1 (hh m (by omega)).2 t hH
    obtain ⟨h1,h2⟩ := ih (fun i hi => hxy i (by omega)) (fun i j hj hi => dist i j hj (by omega))
      (fun i hi => hg i (by omega)) (fun i hi => hh i (by omega)) (t - 4) (derH nxm d)
    have e : t - 4 - 4 * m = t - 4 * (m + 1) := by omega
    rw [e] at h2
    exact ⟨by omega,h2⟩

def trf {N : ℕ} (a b c d : Fin N) : Fin 3 → PEqualNP.ReadOnceFormula.Formula N
  | 0 => PEqualNP.ReadOnceFormula.Formula.leaf a
  | 1 => PEqualNP.ReadOnceFormula.Formula.leaf b
  | 2 => PEqualNP.ReadOnceFormula.Formula.node PEqualNP.ReadOnceFormula.Op.and
      (PEqualNP.ReadOnceFormula.Formula.leaf c) (PEqualNP.ReadOnceFormula.Formula.leaf d)

theorem x3and {N : ℕ} (a b c d : Fin N) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (r : ℕ) :
    HasCircuitSize N (fun v : X N => xor (xor (v a) (v b)) (v c && v d)) r ↔ 9 ≤ r := by
  have hba := hab.symm
  have hca := hac.symm
  have hda := had.symm
  have hcb := hbc.symm
  have hdb := hbd.symm
  have hdc := hcd.symm
  have h := xorF (trf a b c d) (by omega)
    (fun i => by fin_cases i <;> simp [trf, PEqualNP.ReadOnceFormula.Formula.leaves, hcd])
    (fun i j hij x hx => by
      fin_cases i <;> fin_cases j <;> first
        | exact (hij rfl).elim
        | (simp [trf, PEqualNP.ReadOnceFormula.Formula.leaves] at hx ⊢
           aesop)) r
  have e : (fun x : X N => decide ((Finset.univ.filter fun i : Fin 3 =>
      (trf a b c d i).eval x = true).card % 2 = 1)) =
      fun v : X N => xor (xor (v a) (v b)) (v c && v d) := by
    funext x
    rw [Finset.card_filter, Fin.sum_univ_three]
    simp only [trf, PEqualNP.ReadOnceFormula.Formula.eval]
    cases x a <;> cases x b <;> cases x c <;> cases x d <;> simp
  rw [e] at h
  rw [h]
  simp [Fin.sum_univ_three, trf, PEqualNP.ReadOnceFormula.Formula.leaves]

theorem bitTop (P A B : ℕ) (hP : 0 < P) (hA : A < P) (hB : B < P) (a b : Bool) :
    decide (((A + if a = true then P else 0) + (B + if b = true then P else 0)) / P % 2 = 1) =
      xor (xor a b) (decide (P ≤ A + B)) := by
  have key : ∀ c : ℕ, (A + B + c * P) / P = (A + B) / P + c :=
    fun c => Nat.add_mul_div_right _ _ hP
  have q : (A + B) / P = if P ≤ A + B then 1 else 0 := by
    split
    · have e : A + B = (A + B - P) + 1 * P := by omega
      rw [e, Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt (by omega)]
    · exact Nat.div_eq_of_lt (by omega)
  cases a <;> cases b
  · have e : (A + if false = true then P else 0) + (B + if false = true then P else 0) =
        A + B + 0 * P := by simp
    rw [e, key, q]
    by_cases h : P ≤ A + B <;> simp [h]
  · have e : (A + if false = true then P else 0) + (B + if true = true then P else 0) =
        A + B + 1 * P := by simp; omega
    rw [e, key, q]
    by_cases h : P ≤ A + B <;> simp [h]
  · have e : (A + if true = true then P else 0) + (B + if false = true then P else 0) =
        A + B + 1 * P := by simp; omega
    rw [e, key, q]
    by_cases h : P ≤ A + B <;> simp [h]
  · have e : (A + if true = true then P else 0) + (B + if true = true then P else 0) =
        A + B + 2 * P := by simp; omega
    rw [e, key, q]
    by_cases h : P ≤ A + B <;> simp [h]

def tb (m : ℕ) : F (m + 1 + (m + 1)) := fun v => xor (v (kxs m m)) (v (kys m m))

theorem sumTop (k t : ℕ) :
    HasCircuitSize (k + 1 + 1 + (k + 1 + 1)) (fun z : X (k + 1 + 1 + (k + 1 + 1)) =>
      decide (((∑ i : Fin (k + 1 + 1), if z (Fin.castAdd (k + 1 + 1) i) = true then 2 ^ i.val else 0)
        + (∑ i : Fin (k + 1 + 1), if z (Fin.natAdd (k + 1 + 1) i) = true then 2 ^ i.val else 0))
          / 2 ^ (k + 1) % 2 = 1)) t ↔ 4 * k + 9 ≤ t := by
  have hxv : ∀ i, i < k + 1 + 1 → (kxs (k + 1) i).val = i := fun i hi => by simp [kxs, hi]
  have hyv : ∀ i, i < k + 1 + 1 → (kys (k + 1) i).val = k + 1 + 1 + i :=
    fun i hi => by simp [kys, hi]; omega
  have ne : ∀ {a b : Fin (k + 1 + 1 + (k + 1 + 1))}, a.val ≠ b.val → a ≠ b :=
    fun h e => h (congrArg Fin.val e)
  have e : (fun z : X (k + 1 + 1 + (k + 1 + 1)) =>
      decide (((∑ i : Fin (k + 1 + 1), if z (Fin.castAdd (k + 1 + 1) i) = true then 2 ^ i.val else 0)
        + (∑ i : Fin (k + 1 + 1), if z (Fin.natAdd (k + 1 + 1) i) = true then 2 ^ i.val else 0))
          / 2 ^ (k + 1) % 2 = 1)) =
      fun v => xor (tb (k + 1) v) (car (kxs (k + 1)) (kys (k + 1)) (fun _ => false) (k + 1) v) := by
    funext v
    rw [carNum]
    have e1 : (∑ i : Fin (k + 1 + 1), if v (Fin.castAdd (k + 1 + 1) i) = true then 2 ^ i.val else 0) =
        bv v (kxs (k + 1)) (k + 1) + if v (kxs (k + 1) (k + 1)) = true then 2 ^ (k + 1) else 0 := by
      have e0 : bv v (kxs (k + 1)) (k + 1 + 1) =
          ∑ i : Fin (k + 1 + 1), if v (Fin.castAdd (k + 1 + 1) i) = true then 2 ^ i.val else 0 := by
        unfold bv
        rw [Finset.sum_range (fun i => if v (kxs (k + 1) i) = true then 2 ^ i else 0)]
        exact Finset.sum_congr rfl (fun i _ => by
          rw [show kxs (k + 1) i.val = Fin.castAdd (k + 1 + 1) i from by
            unfold kxs; rw [dite_eq_left i.isLt]])
      rw [← e0]
      simp [bv, Finset.sum_range_succ]
    have e2 : (∑ i : Fin (k + 1 + 1), if v (Fin.natAdd (k + 1 + 1) i) = true then 2 ^ i.val else 0) =
        bv v (kys (k + 1)) (k + 1) + if v (kys (k + 1) (k + 1)) = true then 2 ^ (k + 1) else 0 := by
      have e0 : bv v (kys (k + 1)) (k + 1 + 1) =
          ∑ i : Fin (k + 1 + 1), if v (Fin.natAdd (k + 1 + 1) i) = true then 2 ^ i.val else 0 := by
        unfold bv
        rw [Finset.sum_range (fun i => if v (kys (k + 1) i) = true then 2 ^ i else 0)]
        exact Finset.sum_congr rfl (fun i _ => by
          rw [show kys (k + 1) i.val = Fin.natAdd (k + 1 + 1) i from by
            unfold kys; rw [dite_eq_left i.isLt]])
      rw [← e0]
      simp [bv, Finset.sum_range_succ]
    rw [e1, e2, bitTop (2 ^ (k + 1)) _ _ (by positivity) (bvLt v _ _) (bvLt v _ _)]
    simp [tb]
  have h01 : kxs (k + 1) 0 ≠ kys (k + 1) 0 := ne (by rw [hxv 0 (by omega), hyv 0 (by omega)]; omega)
  have eg : mj (fun _ => false) (kxs (k + 1) 0) (kys (k + 1) 0) =
      fun v : X (k + 1 + 1 + (k + 1 + 1)) => v (kxs (k + 1) 0) && v (kys (k + 1) 0) := by
    funext v
    simp [mj]
  have nc : ∃ v v' : X (k + 1 + 1 + (k + 1 + 1)),
      mj (fun _ => false) (kxs (k + 1) 0) (kys (k + 1) 0) v ≠
        mj (fun _ => false) (kxs (k + 1) 0) (kys (k + 1) 0) v' :=
    ⟨fun _ => true,fun _ => false,by simp [mj]⟩
  have gind : ∀ z : Fin (k + 1 + 1 + (k + 1 + 1)), kxs (k + 1) 0 ≠ z → kys (k + 1) 0 ≠ z →
      ∀ v, mj (fun _ => false) (kxs (k + 1) 0) (kys (k + 1) 0) (flp z v) =
        mj (fun _ => false) (kxs (k + 1) 0) (kys (k + 1) 0) v := fun z h1 h2 v => by
    simp [mj, flp, Function.update_of_ne h1, Function.update_of_ne h2]
  have hind : ∀ z : Fin (k + 1 + 1 + (k + 1 + 1)), kxs (k + 1) (k + 1) ≠ z →
      kys (k + 1) (k + 1) ≠ z → ∀ v, tb (k + 1) (flp z v) = tb (k + 1) v := fun z h1 h2 v => by
    simp [tb, flp, Function.update_of_ne h1, Function.update_of_ne h2]
  have hab : kxs (k + 1) (k + 1) ≠ kys (k + 1) (k + 1) :=
    ne (by rw [hxv _ (by omega), hyv _ (by omega)]; omega)
  have hac : kxs (k + 1) (k + 1) ≠ kxs (k + 1) 0 :=
    ne (by rw [hxv _ (by omega), hxv _ (by omega)]; omega)
  have had : kxs (k + 1) (k + 1) ≠ kys (k + 1) 0 :=
    ne (by rw [hxv _ (by omega), hyv _ (by omega)]; omega)
  have hbc : kys (k + 1) (k + 1) ≠ kxs (k + 1) 0 :=
    ne (by rw [hyv _ (by omega), hxv _ (by omega)]; omega)
  have hbd : kys (k + 1) (k + 1) ≠ kys (k + 1) 0 :=
    ne (by rw [hyv _ (by omega), hyv _ (by omega)]; omega)
  have nx : ∃ v v' : X (k + 1 + 1 + (k + 1 + 1)),
      xor (tb (k + 1) v) (mj (fun _ => false) (kxs (k + 1) 0) (kys (k + 1) 0) v) ≠
        xor (tb (k + 1) v') (mj (fun _ => false) (kxs (k + 1) 0) (kys (k + 1) 0) v') :=
    ⟨fun _ => false,Function.update (fun _ => false) (kxs (k + 1) (k + 1)) true,by
      simp [tb, mj, Function.update_of_ne hab.symm, Function.update_of_ne hac.symm]⟩
  have hxy : ∀ i, i < k → kxs (k + 1) (i + 1) ≠ kys (k + 1) (i + 1) :=
    fun i hi => ne (by rw [hxv _ (by omega), hyv _ (by omega)]; omega)
  have dist : ∀ i j, j < i → i < k →
      kxs (k + 1) (j + 1) ≠ kxs (k + 1) (i + 1) ∧ kys (k + 1) (j + 1) ≠ kxs (k + 1) (i + 1) ∧
      kxs (k + 1) (j + 1) ≠ kys (k + 1) (i + 1) ∧ kys (k + 1) (j + 1) ≠ kys (k + 1) (i + 1) :=
    fun i j hj hi => ⟨ne (by rw [hxv _ (by omega), hxv _ (by omega)]; omega),
      ne (by rw [hyv _ (by omega), hxv _ (by omega)]; omega),
      ne (by rw [hxv _ (by omega), hyv _ (by omega)]; omega),
      ne (by rw [hyv _ (by omega), hyv _ (by omega)]; omega)⟩
  have hg : ∀ i, i < k →
      (∀ v, mj (fun _ => false) (kxs (k + 1) 0) (kys (k + 1) 0) (flp (kxs (k + 1) (i + 1)) v) =
        mj (fun _ => false) (kxs (k + 1) 0) (kys (k + 1) 0) v) ∧
      ∀ v, mj (fun _ => false) (kxs (k + 1) 0) (kys (k + 1) 0) (flp (kys (k + 1) (i + 1)) v) =
        mj (fun _ => false) (kxs (k + 1) 0) (kys (k + 1) 0) v :=
    fun i hi => ⟨gind _ (ne (by rw [hxv _ (by omega), hxv _ (by omega)]; omega))
        (ne (by rw [hyv _ (by omega), hxv _ (by omega)]; omega)),
      gind _ (ne (by rw [hxv _ (by omega), hyv _ (by omega)]; omega))
        (ne (by rw [hyv _ (by omega), hyv _ (by omega)]; omega))⟩
  have hh : ∀ i, i < k →
      (∀ v, tb (k + 1) (flp (kxs (k + 1) (i + 1)) v) = tb (k + 1) v) ∧
      ∀ v, tb (k + 1) (flp (kys (k + 1) (i + 1)) v) = tb (k + 1) v :=
    fun i hi => ⟨hind _ (ne (by rw [hxv _ (by omega), hxv _ (by omega)]; omega))
        (ne (by rw [hyv _ (by omega), hxv _ (by omega)]; omega)),
      hind _ (ne (by rw [hxv _ (by omega), hyv _ (by omega)]; omega))
        (ne (by rw [hyv _ (by omega), hyv _ (by omega)]; omega))⟩
  rw [e, carShift]
  constructor
  · intro hH
    obtain ⟨h1,h2⟩ := xcarLow (fun i => kxs (k + 1) (i + 1)) (fun i => kys (k + 1) (i + 1))
      (mj (fun _ => false) (kxs (k + 1) 0) (kys (k + 1) 0)) (tb (k + 1)) nc nx k hxy dist hg hh t hH
    have ee : (fun v => xor (tb (k + 1) v) (mj (fun _ => false) (kxs (k + 1) 0) (kys (k + 1) 0) v)) =
        fun v : X (k + 1 + 1 + (k + 1 + 1)) =>
          xor (xor (v (kxs (k + 1) (k + 1))) (v (kys (k + 1) (k + 1))))
            (v (kxs (k + 1) 0) && v (kys (k + 1) 0)) := by
      funext v
      simp [tb, mj]
    rw [ee] at h2
    have := (x3and _ _ _ _ hab hac had hbc hbd h01 _).1 h2
    omega
  · intro ht
    have ha1 := (andOne _ _ h01 1).2 (le_refl _)
    rw [← eg] at ha1
    have hc := (carExact (fun i => kxs (k + 1) (i + 1)) (fun i => kys (k + 1) (i + 1))
      (mj (fun _ => false) (kxs (k + 1) 0) (kys (k + 1) 0)) nc k hxy dist hg (1 + 4 * k)).2
      ⟨1,le_refl _,ha1⟩
    have d := xorUp1 (kxs (k + 1) (k + 1)) (xorUp1 (kys (k + 1) (k + 1)) (origDer hc))
    have ef : (fun x : X (k + 1 + 1 + (k + 1 + 1)) => xor (x (kxs (k + 1) (k + 1)))
        ((fun x : X (k + 1 + 1 + (k + 1 + 1)) => xor (x (kys (k + 1) (k + 1)))
          (car (fun i => kxs (k + 1) (i + 1)) (fun i => kys (k + 1) (i + 1))
            (mj (fun _ => false) (kxs (k + 1) 0) (kys (k + 1) 0)) k x)) x)) =
        fun v => xor (tb (k + 1) v) (car (fun i => kxs (k + 1) (i + 1)) (fun i => kys (k + 1) (i + 1))
          (mj (fun _ => false) (kxs (k + 1) 0) (kys (k + 1) 0)) k v) := by
      funext v
      simp [tb]
    rw [ef] at d
    exact hcsMono (derH (xcarNC _ _ _ _ nx k hxy hh) d) (by omega)

theorem sumBit (n t : ℕ) (hn : 2 ≤ n) :
    HasCircuitSize (n + n) (fun z : X (n + n) =>
      decide (((∑ i : Fin n, if z (Fin.castAdd n i) = true then 2 ^ i.val else 0)
        + (∑ i : Fin n, if z (Fin.natAdd n i) = true then 2 ^ i.val else 0))
          / 2 ^ (n - 1) % 2 = 1)) t ↔ 4 * n + 1 ≤ t := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k + 1 + 1 := ⟨n - 2,by omega⟩
  have h := sumTop k t
  have e : k + 1 + 1 - 1 = k + 1 := by omega
  rw [e, h]
  omega

def trl {N : ℕ} (a b c : Fin N) : Fin 3 → PEqualNP.ReadOnceFormula.Formula N
  | 0 => PEqualNP.ReadOnceFormula.Formula.leaf a
  | 1 => PEqualNP.ReadOnceFormula.Formula.leaf b
  | 2 => PEqualNP.ReadOnceFormula.Formula.leaf c

theorem x3in {N : ℕ} (a b c : Fin N) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (r : ℕ) :
    HasCircuitSize N (fun v : X N => xor (xor (v a) (v b)) (v c)) r ↔ 8 ≤ r := by
  have hba := hab.symm
  have hca := hac.symm
  have hcb := hbc.symm
  have h := xorF (trl a b c) (by omega)
    (fun i => by fin_cases i <;> simp [trl, PEqualNP.ReadOnceFormula.Formula.leaves])
    (fun i j hij x hx => by
      fin_cases i <;> fin_cases j <;> first
        | exact (hij rfl).elim
        | (simp [trl, PEqualNP.ReadOnceFormula.Formula.leaves] at hx ⊢
           aesop)) r
  have e : (fun x : X N => decide ((Finset.univ.filter fun i : Fin 3 =>
      (trl a b c i).eval x = true).card % 2 = 1)) =
      fun v : X N => xor (xor (v a) (v b)) (v c) := by
    funext x
    rw [Finset.card_filter, Fin.sum_univ_three]
    simp only [trl, PEqualNP.ReadOnceFormula.Formula.eval]
    cases x a <;> cases x b <;> cases x c <;> simp
  rw [e] at h
  rw [h]
  simp [Fin.sum_univ_three, trl, PEqualNP.ReadOnceFormula.Formula.leaves]

theorem bitTop2 (P S : ℕ) (hP : 0 < P) (hS : S < 2 * P) (a b : Bool) :
    decide ((S + (if a = true then P else 0) + (if b = true then P else 0)) / P % 2 = 1) =
      xor (xor a b) (decide (P ≤ S)) := by
  have key : ∀ c : ℕ, (S + c * P) / P = S / P + c := fun c => Nat.add_mul_div_right _ _ hP
  have q : S / P = if P ≤ S then 1 else 0 := by
    split
    · have e : S = (S - P) + 1 * P := by omega
      rw [e, Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt (by omega)]
    · exact Nat.div_eq_of_lt (by omega)
  cases a <;> cases b
  · have e : S + (if false = true then P else 0) + (if false = true then P else 0) =
        S + 0 * P := by simp
    rw [e, key, q]
    by_cases h : P ≤ S <;> simp [h]
  · have e : S + (if false = true then P else 0) + (if true = true then P else 0) =
        S + 1 * P := by simp
    rw [e, key, q]
    by_cases h : P ≤ S <;> simp [h]
  · have e : S + (if true = true then P else 0) + (if false = true then P else 0) =
        S + 1 * P := by simp
    rw [e, key, q]
    by_cases h : P ≤ S <;> simp [h]
  · have e : S + (if true = true then P else 0) + (if true = true then P else 0) =
        S + 2 * P := by simp; omega
    rw [e, key, q]
    by_cases h : P ≤ S <;> simp [h]

theorem reArr (A B c p q : ℕ) : A + p + (B + q) + c = A + B + c + p + q := by omega

def tc (m : ℕ) : F (m + 1 + (m + 1) + 1) := fun v => xor (v (cxs (m + 1) m)) (v (cys (m + 1) m))

theorem sumTopIn (m t : ℕ) :
    HasCircuitSize (m + 1 + (m + 1) + 1) (fun z : X (m + 1 + (m + 1) + 1) =>
      decide (((∑ i : Fin (m + 1), if z (Fin.castAdd 1 (Fin.castAdd (m + 1) i)) = true then 2 ^ i.val else 0)
        + (∑ i : Fin (m + 1), if z (Fin.castAdd 1 (Fin.natAdd (m + 1) i)) = true then 2 ^ i.val else 0)
        + (if z (Fin.last (m + 1 + (m + 1))) = true then 1 else 0)) / 2 ^ m % 2 = 1)) t ↔
      4 * m + 8 ≤ t := by
  have hxv : ∀ i, i < m + 1 → (cxs (m + 1) i).val = i := fun i hi => by simp [cxs, hi]
  have hyv : ∀ i, i < m + 1 → (cys (m + 1) i).val = m + 1 + i := fun i hi => by simp [cys, hi]; omega
  have ne : ∀ {a b : Fin (m + 1 + (m + 1) + 1)}, a.val ≠ b.val → a ≠ b :=
    fun h e => h (congrArg Fin.val e)
  have e : (fun z : X (m + 1 + (m + 1) + 1) =>
      decide (((∑ i : Fin (m + 1), if z (Fin.castAdd 1 (Fin.castAdd (m + 1) i)) = true then 2 ^ i.val else 0)
        + (∑ i : Fin (m + 1), if z (Fin.castAdd 1 (Fin.natAdd (m + 1) i)) = true then 2 ^ i.val else 0)
        + (if z (Fin.last (m + 1 + (m + 1))) = true then 1 else 0)) / 2 ^ m % 2 = 1)) =
      fun v => xor (tc m v) (car (cxs (m + 1)) (cys (m + 1))
        (fun v : X (m + 1 + (m + 1) + 1) => v (Fin.last (m + 1 + (m + 1)))) m v) := by
    funext v
    rw [carNum]
    have e1 : (∑ i : Fin (m + 1), if v (Fin.castAdd 1 (Fin.castAdd (m + 1) i)) = true then 2 ^ i.val else 0) =
        bv v (cxs (m + 1)) m + if v (cxs (m + 1) m) = true then 2 ^ m else 0 := by
      have e0 : bv v (cxs (m + 1)) (m + 1) =
          ∑ i : Fin (m + 1), if v (Fin.castAdd 1 (Fin.castAdd (m + 1) i)) = true then 2 ^ i.val else 0 := by
        unfold bv
        rw [Finset.sum_range (fun i => if v (cxs (m + 1) i) = true then 2 ^ i else 0)]
        exact Finset.sum_congr rfl (fun i _ => by
          rw [show cxs (m + 1) i.val = Fin.castAdd 1 (Fin.castAdd (m + 1) i) from by
            unfold cxs; rw [dite_eq_left i.isLt]])
      rw [← e0]
      simp [bv, Finset.sum_range_succ]
    have e2 : (∑ i : Fin (m + 1), if v (Fin.castAdd 1 (Fin.natAdd (m + 1) i)) = true then 2 ^ i.val else 0) =
        bv v (cys (m + 1)) m + if v (cys (m + 1) m) = true then 2 ^ m else 0 := by
      have e0 : bv v (cys (m + 1)) (m + 1) =
          ∑ i : Fin (m + 1), if v (Fin.castAdd 1 (Fin.natAdd (m + 1) i)) = true then 2 ^ i.val else 0 := by
        unfold bv
        rw [Finset.sum_range (fun i => if v (cys (m + 1) i) = true then 2 ^ i else 0)]
        exact Finset.sum_congr rfl (fun i _ => by
          rw [show cys (m + 1) i.val = Fin.castAdd 1 (Fin.natAdd (m + 1) i) from by
            unfold cys; rw [dite_eq_left i.isLt]])
      rw [← e0]
      simp [bv, Finset.sum_range_succ]
    have hc : (if v (Fin.last (m + 1 + (m + 1))) = true then 1 else 0) ≤ 1 := by split <;> omega
    have hA := bvLt v (cxs (m + 1)) m
    have hB := bvLt v (cys (m + 1)) m
    rw [e1, e2, reArr, bitTop2 (2 ^ m) _ (by positivity) (by omega)]
    simp [tc]
  have gind : ∀ z : Fin (m + 1 + (m + 1) + 1), z.val ≠ m + 1 + (m + 1) → ∀ v : X (m + 1 + (m + 1) + 1),
      (fun v : X (m + 1 + (m + 1) + 1) => v (Fin.last (m + 1 + (m + 1)))) (flp z v) =
        (fun v : X (m + 1 + (m + 1) + 1) => v (Fin.last (m + 1 + (m + 1)))) v := fun z hz v => by
    have hne : Fin.last (m + 1 + (m + 1)) ≠ z := fun e => hz (by rw [← e]; rfl)
    simp [flp, Function.update_of_ne hne]
  have nc : ∃ v v' : X (m + 1 + (m + 1) + 1),
      (fun v : X (m + 1 + (m + 1) + 1) => v (Fin.last (m + 1 + (m + 1)))) v ≠
      (fun v : X (m + 1 + (m + 1) + 1) => v (Fin.last (m + 1 + (m + 1)))) v' :=
    ⟨fun _ => true,fun _ => false,by simp⟩
  have hab : cxs (m + 1) m ≠ cys (m + 1) m := ne (by rw [hxv _ (by omega), hyv _ (by omega)]; omega)
  have hac : cxs (m + 1) m ≠ Fin.last (m + 1 + (m + 1)) :=
    ne (by rw [hxv _ (by omega)]; simp; omega)
  have hbc : cys (m + 1) m ≠ Fin.last (m + 1 + (m + 1)) :=
    ne (by rw [hyv _ (by omega)]; simp)
  have hind : ∀ z : Fin (m + 1 + (m + 1) + 1), cxs (m + 1) m ≠ z → cys (m + 1) m ≠ z →
      ∀ v, tc m (flp z v) = tc m v := fun z h1 h2 v => by
    simp [tc, flp, Function.update_of_ne h1, Function.update_of_ne h2]
  have nx : ∃ v v' : X (m + 1 + (m + 1) + 1),
      xor (tc m v) ((fun v : X (m + 1 + (m + 1) + 1) => v (Fin.last (m + 1 + (m + 1)))) v) ≠
        xor (tc m v') ((fun v : X (m + 1 + (m + 1) + 1) => v (Fin.last (m + 1 + (m + 1)))) v') :=
    ⟨fun _ => false,Function.update (fun _ => false) (cxs (m + 1) m) true,by
      simp [tc, Function.update_of_ne hab.symm, Function.update_of_ne hac.symm]⟩
  have hxy : ∀ i, i < m → cxs (m + 1) i ≠ cys (m + 1) i :=
    fun i hi => ne (by rw [hxv _ (by omega), hyv _ (by omega)]; omega)
  have dist : ∀ i j, j < i → i < m →
      cxs (m + 1) j ≠ cxs (m + 1) i ∧ cys (m + 1) j ≠ cxs (m + 1) i ∧
      cxs (m + 1) j ≠ cys (m + 1) i ∧ cys (m + 1) j ≠ cys (m + 1) i :=
    fun i j hj hi => ⟨ne (by rw [hxv _ (by omega), hxv _ (by omega)]; omega),
      ne (by rw [hyv _ (by omega), hxv _ (by omega)]; omega),
      ne (by rw [hxv _ (by omega), hyv _ (by omega)]; omega),
      ne (by rw [hyv _ (by omega), hyv _ (by omega)]; omega)⟩
  have hg : ∀ i, i < m →
      (∀ v, (fun v : X (m + 1 + (m + 1) + 1) => v (Fin.last (m + 1 + (m + 1)))) (flp (cxs (m + 1) i) v) =
        (fun v : X (m + 1 + (m + 1) + 1) => v (Fin.last (m + 1 + (m + 1)))) v) ∧
      ∀ v, (fun v : X (m + 1 + (m + 1) + 1) => v (Fin.last (m + 1 + (m + 1)))) (flp (cys (m + 1) i) v) =
        (fun v : X (m + 1 + (m + 1) + 1) => v (Fin.last (m + 1 + (m + 1)))) v :=
    fun i hi => ⟨gind _ (by rw [hxv _ (by omega)]; omega),gind _ (by rw [hyv _ (by omega)]; omega)⟩
  have hh : ∀ i, i < m →
      (∀ v, tc m (flp (cxs (m + 1) i) v) = tc m v) ∧ ∀ v, tc m (flp (cys (m + 1) i) v) = tc m v :=
    fun i hi => ⟨hind _ (ne (by rw [hxv _ (by omega), hxv _ (by omega)]; omega))
        (ne (by rw [hyv _ (by omega), hxv _ (by omega)]; omega)),
      hind _ (ne (by rw [hxv _ (by omega), hyv _ (by omega)]; omega))
        (ne (by rw [hyv _ (by omega), hyv _ (by omega)]; omega))⟩
  rw [e]
  constructor
  · intro hH
    obtain ⟨h1,h2⟩ := xcarLow (cxs (m + 1)) (cys (m + 1))
      (fun v : X (m + 1 + (m + 1) + 1) => v (Fin.last (m + 1 + (m + 1)))) (tc m) nc nx m hxy dist hg hh t hH
    have := (x3in _ _ _ hab hac hbc _).1 h2
    omega
  · intro ht
    have hc := (carExact (cxs (m + 1)) (cys (m + 1))
      (fun v : X (m + 1 + (m + 1) + 1) => v (Fin.last (m + 1 + (m + 1)))) nc m hxy dist hg (0 + 4 * m)).2
      ⟨0,le_refl _,derH nc (direct (Or.inr ⟨Fin.last (m + 1 + (m + 1)),rfl⟩) 0)⟩
    have d := xorUp1 (cxs (m + 1) m) (xorUp1 (cys (m + 1) m) (origDer hc))
    have ef : (fun x : X (m + 1 + (m + 1) + 1) => xor (x (cxs (m + 1) m))
        ((fun x : X (m + 1 + (m + 1) + 1) => xor (x (cys (m + 1) m))
          (car (cxs (m + 1)) (cys (m + 1))
            (fun v : X (m + 1 + (m + 1) + 1) => v (Fin.last (m + 1 + (m + 1)))) m x)) x)) =
        fun v => xor (tc m v) (car (cxs (m + 1)) (cys (m + 1))
          (fun v : X (m + 1 + (m + 1) + 1) => v (Fin.last (m + 1 + (m + 1)))) m v) := by
      funext v
      simp [tc]
    rw [ef] at d
    exact hcsMono (derH (xcarNC _ _ _ _ nx m hxy hh) d) (by omega)

theorem sumBitIn (n t : ℕ) (hn : 1 ≤ n) :
    HasCircuitSize (n + n + 1) (fun z : X (n + n + 1) =>
      decide (((∑ i : Fin n, if z (Fin.castAdd 1 (Fin.castAdd n i)) = true then 2 ^ i.val else 0)
        + (∑ i : Fin n, if z (Fin.castAdd 1 (Fin.natAdd n i)) = true then 2 ^ i.val else 0)
        + (if z (Fin.last (n + n)) = true then 1 else 0)) / 2 ^ (n - 1) % 2 = 1)) t ↔ 4 * n + 4 ≤ t := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1,by omega⟩
  have h := sumTopIn m t
  have e : m + 1 - 1 = m := by omega
  rw [e, h]
  omega

theorem core : ∀ n t : ℕ, 1 ≤ n → (PEqualNP.MetaComplexity.HasCircuitSize (n + n + 1) (fun z : Fin (n + n + 1) → Bool => decide (((∑ i : Fin n, if z (Fin.castAdd 1 (Fin.castAdd n i)) = true then 2 ^ i.val else 0) + (∑ i : Fin n, if z (Fin.castAdd 1 (Fin.natAdd n i)) = true then 2 ^ i.val else 0) + (if z (Fin.last (n + n)) = true then 1 else 0)) / 2 ^ (n - 1) % 2 = 1)) t ↔ 4 * n + 4 ≤ t) := by
  intro n t hn
  exact sumBitIn n t hn

end PEqualNP.Outside.L_meta_169589

theorem PEqualNP.Outside.L_meta_169589 :
    ∀ n s : ℕ, 1 ≤ n →
  (PEqualNP.MetaComplexity.HasCircuitSize (n + n + 1)
    (fun z : Fin (n + n + 1) → Bool =>
      let a : ℕ := ∑ i : Fin n, if z (Fin.castAdd 1 (Fin.castAdd n i)) = true then 2 ^ i.val else 0
      let b : ℕ := ∑ i : Fin n, if z (Fin.castAdd 1 (Fin.natAdd n i)) = true then 2 ^ i.val else 0
      let c : ℕ := if z (Fin.last (n + n)) = true then 1 else 0
      decide ((a + b + c) / 2 ^ (n - 1) % 2 = 1)) s ↔
  4 * n + 4 ≤ s) := by
  intro n s hn
  exact PEqualNP.Outside.L_meta_169589.core n s hn
