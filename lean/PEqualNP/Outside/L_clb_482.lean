import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_482

open PEqualNP.CircuitLowerBounds
open scoped BigOperators

abbrev V (m : ℕ) := Fin m
abbrev Edges (m : ℕ) := V m → V m → Prop

def First {m : ℕ} (P : V m → Prop) (i : V m) : Prop :=
  P i ∧ ¬ ∃ j, j < i ∧ P j

private theorem first_exists {m : ℕ} {P : V m → Prop}
    (h : ∃ i, P i) : ∃ i, First P i := by
  classical
  let a := Finset.univ.filter P
  have ha : a.Nonempty := by
    obtain ⟨i, hi⟩ := h
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let i := a.min' ha
  have hi : i ∈ a := Finset.min'_mem a ha
  refine ⟨i, (Finset.mem_filter.mp hi).2, ?_⟩
  rintro ⟨j, hji, hj⟩
  have hj' : j ∈ a := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
  exact (not_lt_of_ge (Finset.min'_le a j hj')) hji

private theorem first_unique {m : ℕ} {P : V m → Prop} {i j : V m}
    (hi : First P i) (hj : First P j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim (hj.2 ⟨i, h, hi.1⟩)
  · exact h
  · exact False.elim (hi.2 ⟨j, h, hj.1⟩)

structure St (m : ℕ) where
  owns : V m → V m → Prop
  price : V m → ℕ

def initial (m : ℕ) : St m := ⟨fun _ _ => False, fun _ => 0⟩

def freeRow {m} (s : St m) (i : V m) := ¬ ∃ j, s.owns i j
def full {m} (s : St m) := ∀ i, ∃ j, s.owns i j
def bidder {m} (s : St m) := First (freeRow s)

def eligible {m} (A : Edges m) (s : St m) (j : V m) :=
  ∃ i, bidder s i ∧ A i j

def usedLevel {m} (A : Edges m) (s : St m) (t : V m) :=
  ∃ j, eligible A s j ∧ s.price j = t.val

def lowLevel {m} (A : Edges m) (s : St m) := First (usedLevel A s)

def candidate {m} (A : Edges m) (s : St m) (j : V m) :=
  eligible A s j ∧ ∃ t, lowLevel A s t ∧ s.price j = t.val

def chosen {m} (A : Edges m) (s : St m) := First (candidate A s)

noncomputable def next {m} (A : Edges m) (s : St m) : St m := by
  classical
  exact
    ⟨fun i j =>
       (chosen A s j ∧ bidder s i) ∨ (¬ chosen A s j ∧ s.owns i j),
     fun j => if chosen A s j then s.price j + 1 else s.price j⟩

noncomputable def run {m} (A : Edges m) : ℕ → St m
  | 0 => initial m
  | t + 1 => next A (run A t)

structure Good {m} (A : Edges m) (s : St m) : Prop where
  row : ∀ {i j l}, s.owns i j → s.owns i l → j = l
  col : ∀ {i k j}, s.owns i j → s.owns k j → i = k
  edge : ∀ {i j}, s.owns i j → A i j
  cap : ∀ j, s.price j ≤ m
  occupied : ∀ j, 0 < s.price j → ∃ i, s.owns i j
  near : ∀ {i j l}, s.owns i j → A i l → s.price j ≤ s.price l + 1

private theorem cheapest {m} {A : Edges m} {s : St m} {j : V m}
    (hj : chosen A s j) :
    eligible A s j ∧ s.price j < m ∧
      ∀ l, eligible A s l → s.price j ≤ s.price l := by
  obtain ⟨he, t, ht, hp⟩ := hj.1
  refine ⟨he, hp ▸ t.isLt, ?_⟩
  intro l hl
  by_contra! hlt
  have hlm : s.price l < m := lt_trans hlt (hp ▸ t.isLt)
  let u : V m := ⟨s.price l, hlm⟩
  have hut : u < t := by
    change s.price l < t.val
    omega
  exact ht.2 ⟨u, hut, l, hl, rfl⟩

private theorem price_mono {m} (A : Edges m) (s : St m) (j : V m) :
    s.price j ≤ (next A s).price j := by
  classical
  by_cases h : chosen A s j <;> simp [next, h]

private theorem next_good {m} {A : Edges m} {s : St m} (g : Good A s) :
    Good A (next A s) := by
  classical
  constructor
  · intro i j l hj hl
    rcases hj with ⟨hj, hi⟩ | ⟨_, hj⟩ <;>
      rcases hl with ⟨hl, hk⟩ | ⟨_, hl⟩
    · exact first_unique hj hl
    · exact False.elim (hi.1 ⟨l, hl⟩)
    · exact False.elim (hk.1 ⟨j, hj⟩)
    · exact g.row hj hl
  · intro i k j hi hk
    rcases hi with ⟨hc, hi⟩ | ⟨hn, hi⟩ <;>
      rcases hk with ⟨hd, hk⟩ | ⟨hm, hk⟩
    · exact first_unique hi hk
    · exact False.elim (hm hc)
    · exact False.elim (hn hd)
    · exact g.col hi hk
  · intro i j hij
    rcases hij with ⟨hc, hb⟩ | ⟨_, ho⟩
    · obtain ⟨k, hk, he⟩ := (cheapest hc).1
      have hki : k = i := first_unique hk hb
      exact hki ▸ he
    · exact g.edge ho
  · intro j
    by_cases hc : chosen A s j
    · have hp := (cheapest hc).2.1
      simpa [next, hc] using Nat.succ_le_of_lt hp
    · simpa [next, hc] using g.cap j
  · intro j hp
    by_cases hc : chosen A s j
    · obtain ⟨i, hi, _⟩ := (cheapest hc).1
      exact ⟨i, Or.inl ⟨hc, hi⟩⟩
    · have hold : 0 < s.price j := by simpa [next, hc] using hp
      obtain ⟨i, hi⟩ := g.occupied j hold
      exact ⟨i, Or.inr ⟨hc, hi⟩⟩
  · intro i j l hij hil
    have hmono := price_mono A s l
    rcases hij with ⟨hc, hb⟩ | ⟨hn, ho⟩
    · have hmin := (cheapest hc).2.2 l ⟨i, hb, hil⟩
      have hnew : (next A s).price j = s.price j + 1 := by simp [next, hc]
      omega
    · have hold := g.near ho hil
      have hnew : (next A s).price j = s.price j := by simp [next, hn]
      omega

private theorem run_good {m} (A : Edges m) (t : ℕ) : Good A (run A t) := by
  induction t with
  | zero =>
    constructor <;> simp [run, initial]
  | succ t ih => exact next_good ih

private theorem onto_self {α : Type} [Finite α] {f : α → α}
    (hf : Function.Injective f) : Function.Surjective f := by
  first
  | exact Finite.surjective_of_injective hf
  | exact Finite.surjective_of_injective f hf
  | exact Finite.injective_iff_surjective.mp hf

private theorem affordable {m} {A : Edges m} {s : St m}
    (g : Good A s) (σ : Equiv.Perm (V m)) (hσ : ∀ i, A i (σ i))
    {i : V m} (hi : freeRow s i) : s.price (σ i) < m := by
  classical
  by_contra! hhigh
  have htop : s.price (σ i) = m := Nat.le_antisymm (g.cap _) hhigh
  have hgap : ∃ t : V m, ∀ j, s.price j ≠ t.val := by
    by_contra! hall
    have hcover : ∀ u : Fin (m + 1), ∃ j, s.price j = u.val := by
      intro u
      by_cases hu : u.val < m
      · exact hall ⟨u.val, hu⟩
      · have hul := u.isLt
        have hue : u.val = m := by omega
        exact ⟨σ i, htop.trans hue.symm⟩
    choose f hf using hcover
    have hinj : Function.Injective f := by
      intro a b hab
      apply Fin.ext
      exact (hf a).symm.trans ((congrArg s.price hab).trans (hf b))
    have hcard := Fintype.card_le_of_injective f hinj
    simp only [Fintype.card_fin] at hcard
    omega
  obtain ⟨t, ht⟩ := hgap
  let H := {j : V m // t.val < s.price j}
  have hex (j : H) : ∃ k, s.owns k j.val := by
    have hj := j.property
    exact g.occupied j.val (by omega)
  let owner (j : H) : V m := Classical.choose (hex j)
  have hown (j : H) : s.owns (owner j) j.val := Classical.choose_spec (hex j)
  have hstay (j : H) : t.val < s.price (σ (owner j)) := by
    have hn := g.near (hown j) (hσ (owner j))
    have hg := ht (σ (owner j))
    have hj := j.property
    omega
  let f (j : H) : H := ⟨σ (owner j), hstay j⟩
  have hf : Function.Injective f := by
    intro a b hab
    have hv : σ (owner a) = σ (owner b) := congrArg Subtype.val hab
    have ho := σ.injective hv
    apply Subtype.ext
    exact g.row (hown a) (ho.symm ▸ hown b)
  have hmem : t.val < s.price (σ i) := by rw [htop]; exact t.isLt
  obtain ⟨a, ha⟩ := onto_self hf (⟨σ i, hmem⟩ : H)
  have hv : σ (owner a) = σ i := congrArg Subtype.val ha
  have ho := σ.injective hv
  exact hi ⟨a.val, ho ▸ hown a⟩

private theorem exists_bid {m} {A : Edges m} {s : St m}
    (g : Good A s) (σ : Equiv.Perm (V m)) (hσ : ∀ i, A i (σ i))
    (hn : ¬ full s) : ∃ j, chosen A s j := by
  classical
  have hfree : ∃ i, freeRow s i := Classical.not_forall.mp hn
  obtain ⟨i, hi⟩ := first_exists hfree
  have hp := affordable g σ hσ hi.1
  let t : V m := ⟨s.price (σ i), hp⟩
  have ht : usedLevel A s t := ⟨σ i, ⟨i, hi, hσ i⟩, rfl⟩
  obtain ⟨u, hu⟩ := first_exists (⟨t, ht⟩ : ∃ v, usedLevel A s v)
  obtain ⟨j, hj, he⟩ := hu.1
  apply first_exists
  exact ⟨j, hj, u, hu, he⟩

private theorem full_next {m} {A : Edges m} {s : St m}
    (hs : full s) : full (next A s) := by
  intro i
  obtain ⟨j, hj⟩ := hs i
  have hn : ¬ chosen A s j := by
    intro hc
    obtain ⟨k, hk, _⟩ := (cheapest hc).1
    exact hk.1 (hs k)
  exact ⟨j, Or.inr ⟨hn, hj⟩⟩

def mass {m} (s : St m) := ∑ j, s.price j

private theorem bid_mass {m} {A : Edges m} {s : St m} {j : V m}
    (hj : chosen A s j) : mass (next A s) = mass s + 1 := by
  classical
  have h (l : V m) :
      (next A s).price l = s.price l + (if l = j then 1 else 0) := by
    by_cases hl : l = j
    · subst l
      simp [next, hj]
    · have hn : ¬ chosen A s l := fun hc => hl (first_unique hc hj)
      simp [next, hn, hl]
  simp [mass, h, Finset.sum_add_distrib]

private theorem auction {m} (A : Edges m) :
    full (run A (m ^ 2 + 1)) ↔ ∃ σ : Equiv.Perm (V m), ∀ i, A i (σ i) := by
  classical
  constructor
  · intro h
    let s := run A (m ^ 2 + 1)
    have hs : full s := h
    have g : Good A s := run_good A _
    choose f hf using hs
    have hinj : Function.Injective f := by
      intro i k hik
      exact g.col (hf i) (hik.symm ▸ hf k)
    let σ := Equiv.ofBijective f ⟨hinj, onto_self hinj⟩
    exact ⟨σ, fun i => g.edge (hf i)⟩
  · rintro ⟨σ, hσ⟩
    have htime (t : ℕ) : ¬ full (run A t) → t ≤ mass (run A t) := by
      induction t with
      | zero => exact fun _ => Nat.zero_le _
      | succ t ih =>
        intro hn
        have hold : ¬ full (run A t) := fun hf => hn (full_next hf)
        obtain ⟨j, hj⟩ := exists_bid (run_good A t) σ hσ hold
        have hstep := bid_mass hj
        change t + 1 ≤ mass (next A (run A t))
        rw [hstep]
        exact Nat.add_le_add_right (ih hold) 1
    let t := m ^ 2 + 1
    by_contra hn
    have hlo := htime t hn
    have hle : mass (run A t) ≤ ∑ _j : V m, m := by
      exact Finset.sum_le_sum (fun j _ => (run_good A t).cap j)
    have he : (∑ _j : V m, m) = m ^ 2 := by simp [pow_two]
    rw [he] at hle
    dsimp [t] at hlo hle
    omega

/- A bank is an actual initial segment of a circuit. A signal is specified by the
   predicate on inputs for which its wire reads true. -/

abbrev Inp (n : ℕ) := Fin n → Bool
abbrev Sig (n : ℕ) := Inp n → Prop

def legal (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧
    g.inputs.length ≤ 2

structure Bank (n : ℕ) where
  gs : List Gate
  ok : ∀ g ∈ gs, legal g

def vals {n} (b : Bank n) (x : Inp n) :=
  (Circuit.mk b.gs 0).wires (List.ofFn x)

def Has {n} (b : Bank n) (p : Sig n) : Prop :=
  ∃ i, i < n + b.gs.length ∧ ∀ x, (vals b x).getD i false = true ↔ p x

def Incl {n} (b c : Bank n) := ∀ {p : Sig n}, Has b p → Has c p

private theorem incId {n} (b : Bank n) : Incl b b := fun {_} h => h

structure Ext {n} (b c : Bank n) (k : ℕ) : Prop where
  keep : Incl b c
  len : c.gs.length ≤ b.gs.length + k

private theorem Ext.join {n k l} {b c d : Bank n}
    (e : Ext b c k) (f : Ext c d l) : Ext b d (k + l) := by
  refine ⟨fun {_} h => f.keep (e.keep h), ?_⟩
  have he := e.len
  have hf := f.len
  omega

private theorem sameHas {n} {b : Bank n} {p q : Sig n}
    (hp : Has b p) (h : ∀ x, p x ↔ q x) : Has b q := by
  obtain ⟨i, hi, hv⟩ := hp
  exact ⟨i, hi, fun x => (hv x).trans (h x)⟩

private theorem old_get {α : Type} (w : List α) (a d : α) (i : ℕ)
    (hi : i < w.length) : (w ++ [a]).getD i d = w.getD i d := by
  induction w generalizing i with
  | nil => simp at hi
  | cons b w ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have ht : i < w.length := by simpa using hi
      exact ih i ht

private theorem last_get {α : Type} (w : List α) (a d : α) :
    (w ++ [a]).getD w.length d = a := by
  induction w with
  | nil => rfl
  | cons b w ih => exact ih

private def pushVal (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem fold_len (gs : List Gate) (w : List Bool) :
    (gs.foldl pushVal w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    change (gs.foldl pushVal (pushVal w g)).length = _
    rw [ih]
    simp [pushVal, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private theorem vals_len {n} (b : Bank n) (x : Inp n) :
    (vals b x).length = n + b.gs.length := by
  change (b.gs.foldl pushVal (List.ofFn x)).length = _
  rw [fold_len, List.length_ofFn]

private theorem emit {n} (b : Bank n) (g : Gate) (hg : legal g) (p : Sig n)
    (hs : ∀ x, g.op.eval (g.inputs.map fun i => (vals b x).getD i false) = true ↔ p x) :
    ∃ c, Ext b c 1 ∧ Has c p := by
  let c : Bank n :=
    ⟨b.gs ++ [g], by
      intro q hq
      rcases List.mem_append.mp hq with ho | hn
      · exact b.ok q ho
      · have he : q = g := by simpa using hn
        exact he ▸ hg⟩
  have hv (x : Inp n) : vals c x = pushVal (vals b x) g := by
    change ((b.gs ++ [g]).foldl pushVal (List.ofFn x)) = _
    rw [List.foldl_append]
    rfl
  have hl : c.gs.length = b.gs.length + 1 := by simp [c]
  refine ⟨c, ⟨?_, by omega⟩, ?_⟩
  · intro q hq
    obtain ⟨i, hi, ht⟩ := hq
    refine ⟨i, by omega, ?_⟩
    intro x
    rw [hv]
    have hib : i < (vals b x).length := by rwa [vals_len]
    unfold pushVal
    rw [old_get _ _ _ _ hib]
    exact ht x
  · refine ⟨n + b.gs.length, by omega, ?_⟩
    intro x
    rw [hv, ← vals_len b x]
    unfold pushVal
    rw [last_get]
    exact hs x

/- A task may start after other gates have been appended. This lets two
   independently described computations share all their input wires. -/

def Task {n} (b : Bank n) (k : ℕ) (P : Bank n → Prop) : Prop :=
  ∀ c, Incl b c → ∃ d, Ext c d k ∧ P d

abbrev One {n} (b : Bank n) (k : ℕ) (p : Sig n) :=
  Task b k (fun c => Has c p)

private theorem useWire {n} {b : Bank n} {p : Sig n} (h : Has b p) :
    One b 0 p := by
  intro c hc
  exact ⟨c, ⟨incId c, by omega⟩, hc h⟩

private theorem iffOne {n k} {b : Bank n} {p q : Sig n} (hp : One b k p)
    (h : ∀ x, p x ↔ q x) : One b k q := by
  intro c hc
  obtain ⟨d, e, hd⟩ := hp c hc
  exact ⟨d, e, sameHas hd h⟩

private theorem binOne {n k l} {b : Bank n} {p q : Sig n}
    (op : GateOp) (F : Prop → Prop → Prop)
    (hok : ∀ i j, legal ⟨op, [i,j]⟩)
    (hev : ∀ a z : Bool, op.eval [a,z] = true ↔ F (a = true) (z = true))
    (hp : One b k p) (hq : One b l q) :
    One b (k + l + 1) (fun x => F (p x) (q x)) := by
  intro c hc
  obtain ⟨d, e, hd⟩ := hp c hc
  obtain ⟨f, h, hf⟩ := hq d (fun {_} v => e.keep (hc v))
  obtain ⟨i, _, hi⟩ := h.keep hd
  obtain ⟨j, _, hj⟩ := hf
  obtain ⟨a, u, ha⟩ := emit f ⟨op, [i,j]⟩ (hok i j) (fun x => F (p x) (q x)) (by
    intro x
    change op.eval [_, _] = true ↔ _
    rw [hev, hi x, hj x])
  exact ⟨a, (e.join h).join u, ha⟩

private theorem andOne {n k l} {b : Bank n} {p q : Sig n}
    (hp : One b k p) (hq : One b l q) :
    One b (k + l + 1) (fun x => p x ∧ q x) :=
  binOne .and And (by intro i j; simp [legal])
    (by intro a z; cases a <;> cases z <;> decide) hp hq

private theorem orOne {n k l} {b : Bank n} {p q : Sig n}
    (hp : One b k p) (hq : One b l q) :
    One b (k + l + 1) (fun x => p x ∨ q x) :=
  binOne .or Or (by intro i j; simp [legal])
    (by intro a z; cases a <;> cases z <;> decide) hp hq

private theorem notOne {n k} {b : Bank n} {p : Sig n} (h : One b k p) :
    One b (k + 1) (fun x => ¬p x) := by
  intro c hc
  obtain ⟨d, e, i, _, hi⟩ := h c hc
  obtain ⟨f, u, hf⟩ := emit d ⟨.not, [i]⟩ (by simp [legal]) (fun x => ¬p x) (by
    intro x
    rw [← hi x]
    change GateOp.not.eval [(vals d x).getD i false] = true ↔ _
    cases (vals d x).getD i false <;> decide)
  exact ⟨f, e.join u, hf⟩

private theorem anyOne {n m k} {b : Bank n} {p : V m → Sig n}
    (hz : Has b (fun _ => False)) (h : ∀ i, One b k (p i)) :
    One b (m * (k + 1)) (fun x => ∃ i, p i x) := by
  induction m with
  | zero =>
    simp only [Nat.zero_mul]
    exact iffOne (useWire hz) (by intro x; simp)
  | succ m ih =>
    have tail := ih (p := fun i => p i.succ) (fun i => h i.succ)
    have ht := orOne (h 0) tail
    have he : k + m * (k + 1) + 1 = (m + 1) * (k + 1) := by ring
    rw [he] at ht
    apply iffOne ht
    intro x
    constructor
    · rintro (h0 | ⟨i, hi⟩)
      · exact ⟨0, h0⟩
      · exact ⟨i.succ, hi⟩
    · rintro ⟨i, hi⟩
      refine Fin.cases ?_ ?_ i hi
      · exact Or.inl
      · intro j hj
        exact Or.inr ⟨j, hj⟩

private theorem parTask {n m k} {b : Bank n} {P : V m → Bank n → Prop}
    (hm : ∀ i c d, Incl c d → P i c → P i d)
    (h : ∀ i, Task b k (P i)) :
    Task b (m * k) (fun d => ∀ i, P i d) := by
  induction m with
  | zero =>
    intro c hc
    exact ⟨c, ⟨incId c, by simp⟩, fun i => Fin.elim0 i⟩
  | succ m ih =>
    intro c hc
    obtain ⟨d, e, h0⟩ := h 0 c hc
    have tail := ih (P := fun i => P i.succ)
      (fun i => hm i.succ) (fun i => h i.succ)
    obtain ⟨f, u, hf⟩ := tail d (fun {_} v => e.keep (hc v))
    have he := e.join u
    have hk : k + m * k = (m + 1) * k := by ring
    rw [hk] at he
    exact ⟨f, he, fun i => Fin.cases (hm 0 d f u.keep h0) hf i⟩

private theorem vector {n m k} {b : Bank n} {p : V m → Sig n}
    (h : ∀ i, One b k (p i)) :
    Task b (m * k) (fun d => ∀ i, Has d (p i)) :=
  parTask (fun _ _ _ hd hp => hd hp) h

private theorem square {n m k} {b : Bank n} {p : V m → V m → Sig n}
    (h : ∀ i j, One b k (p i j)) :
    Task b (m * (m * k)) (fun d => ∀ i j, Has d (p i j)) :=
  parTask (fun _ _ _ hd hp j => hd (hp j)) (fun i => vector (h i))

private theorem priority {n m} {b : Bank n} {p : V m → Sig n}
    (hz : Has b (fun _ => False)) (h : ∀ i, Has b (p i)) (i : V m) :
    One b (m + 2) (fun x => First (fun j => p j x) i) := by
  have term (j : V m) : One b 0 (fun x => j < i ∧ p j x) := by
    by_cases hj : j < i
    · exact iffOne (useWire (h j)) (by intro x; simp [hj])
    · exact iffOne (useWire hz) (by intro x; simp [hj])
  have a := andOne (useWire (h i)) (notOne (anyOne hz term))
  simpa [First] using a

private theorem mux {n} {b : Bank n} {p q r : Sig n}
    (hp : Has b p) (hq : Has b q) (hr : Has b r) :
    One b 4 (fun x => (p x ∧ q x) ∨ (¬ p x ∧ r x)) :=
  orOne (andOne (useWire hp) (useWire hq))
    (andOne (notOne (useWire hp)) (useWire hr))

abbrev X (m : ℕ) := Inp (m * m)

def adj {m} (x : X m) (i j : V m) : Prop :=
  (List.ofFn x).getD (i.val * m + j.val) false = true

structure Stored {m} (b : Bank (m * m)) (s : X m → St m) : Prop where
  zero : Has b (fun _ => False)
  input : ∀ i j, Has b (fun x => adj x i j)
  mat : ∀ i j, Has b (fun x => (s x).owns i j)
  level : ∀ j t : V m, Has b (fun x => (s x).price j = t.val)

private theorem Stored.move {m} {b c : Bank (m * m)} {s : X m → St m}
    (h : Stored b s) (e : Incl b c) : Stored c s :=
  ⟨e h.zero, fun i j => e (h.input i j), fun i j => e (h.mat i j),
    fun j t => e (h.level j t)⟩

private theorem init_bank (m : ℕ) :
    ∃ b : Bank (m * m), b.gs.length ≤ 2 ∧ Stored b (fun _ => initial m) := by
  let a : Bank (m * m) := ⟨[], by intro g hg; cases hg⟩
  obtain ⟨b, e, hz⟩ := emit a ⟨.or, []⟩ (by simp [legal])
    (fun _ => False) (by
      intro x
      change GateOp.or.eval [] = true ↔ False
      decide)
  obtain ⟨c, u, ht⟩ := emit b ⟨.and, []⟩ (by simp [legal])
    (fun _ => True) (by
      intro x
      change GateOp.and.eval [] = true ↔ True
      decide)
  have he := (e.join u).len
  have ha : a.gs.length = 0 := rfl
  have hc := u.keep hz
  refine ⟨c, by omega, hc, ?_, fun _ _ => hc, ?_⟩
  · intro i j
    apply u.keep
    apply e.keep
    have hij : i.val * m + j.val < m * m := by
      calc
        i.val * m + j.val < i.val * m + m := Nat.add_lt_add_left j.isLt _
        _ = (i.val + 1) * m := (Nat.succ_mul _ _).symm
        _ ≤ m * m := Nat.mul_le_mul_right m i.isLt
    exact ⟨i.val * m + j.val, by simpa [a] using hij, fun _ => Iff.rfl⟩
  · intro j t
    by_cases heq : 0 = t.val
    · exact sameHas ht (by intro x; simp [initial, heq])
    · exact sameHas hc (by intro x; simp [initial, heq])

def roundCost (m : ℕ) := 18 * m ^ 2 + 8 * m

private theorem one_round {m} {b : Bank (m * m)} {s : X m → St m}
    (S : Stored b s) :
    ∃ d, Ext b d (roundCost m) ∧ Stored d (fun x => next (adj x) (s x)) := by
  classical
  let F (i : V m) (x : X m) := freeRow (s x) i
  let B (i : V m) (x : X m) := bidder (s x) i
  let E (j : V m) (x : X m) := eligible (adj x) (s x) j
  let U (t : V m) (x : X m) := usedLevel (adj x) (s x) t
  let L (t : V m) (x : X m) := lowLevel (adj x) (s x) t
  let K (j : V m) (x : X m) := candidate (adj x) (s x) j
  let C (j : V m) (x : X m) := chosen (adj x) (s x) j

  have r1 (i : V m) : One b (m + 1) (F i) := by
    simpa [F, freeRow] using
      notOne (anyOne S.zero (fun j => useWire (S.mat i j)))
  obtain ⟨b1, e1, hF⟩ := vector r1 b (incId b)
  let S1 := S.move e1.keep
  have r2 (i : V m) : One b1 (m + 2) (B i) :=
    priority S1.zero hF i
  obtain ⟨b2, e2, hB⟩ := vector r2 b1 (incId b1)
  let S2 := S1.move e2.keep
  have r3 (j : V m) : One b2 (m * 2) (E j) :=
    anyOne S2.zero (fun i => andOne (useWire (hB i)) (useWire (S2.input i j)))
  obtain ⟨b3, e3, hE⟩ := vector r3 b2 (incId b2)
  let S3 := S2.move e3.keep
  have r4 (t : V m) : One b3 (m * 2) (U t) :=
    anyOne S3.zero (fun j => andOne (useWire (hE j)) (useWire (S3.level j t)))
  obtain ⟨b4, e4, hU⟩ := vector r4 b3 (incId b3)
  let S4 := S3.move e4.keep
  have r5 (t : V m) : One b4 (m + 2) (L t) :=
    priority S4.zero hU t
  obtain ⟨b5, e5, hL⟩ := vector r5 b4 (incId b4)
  let S5 := S4.move e5.keep
  have r6 (j : V m) : One b5 (m * 2 + 1) (K j) := by
    have a : One b5 (m * 2)
        (fun x => ∃ t : V m, L t x ∧ (s x).price j = t.val) :=
      anyOne S5.zero (fun t =>
        andOne (useWire (hL t)) (useWire (S5.level j t)))
    change One b5 (m * 2 + 1)
      (fun x => E j x ∧ ∃ t : V m, L t x ∧ (s x).price j = t.val)
    have h := andOne (useWire (e5.keep (e4.keep (hE j)))) a
    rw [Nat.zero_add] at h
    exact h
  obtain ⟨b6, e6, hK⟩ := vector r6 b5 (incId b5)
  let S6 := S5.move e6.keep
  have r7 (j : V m) : One b6 (m + 2) (C j) :=
    priority S6.zero hK j
  obtain ⟨b7, e7, hC⟩ := vector r7 b6 (incId b6)
  let S7 := S6.move e7.keep
  have hB7 (i : V m) : Has b7 (B i) :=
    e7.keep (e6.keep (e5.keep (e4.keep (e3.keep (hB i)))))
  have r8 (i j : V m) :
      One b7 4 (fun x => (next (adj x) (s x)).owns i j) :=
    mux (hC j) (hB7 i) (S7.mat i j)
  obtain ⟨b8, e8, hM⟩ := square r8 b7 (incId b7)
  let S8 := S7.move e8.keep
  have prev (j t : V m) :
      Has b8 (fun x => (s x).price j + 1 = t.val) := by
    by_cases ht : t.val = 0
    · apply sameHas S8.zero
      intro x
      simp [ht]
    · have htm := t.isLt
      let u : V m := ⟨t.val - 1, by omega⟩
      apply sameHas (S8.level j u)
      intro x
      change (s x).price j = t.val - 1 ↔ _
      omega
  have r9 (j t : V m) :
      One b8 4 (fun x => (next (adj x) (s x)).price j = t.val) := by
    apply iffOne (mux (e8.keep (hC j)) (prev j t) (S8.level j t))
    intro x
    by_cases hc : chosen (adj x) (s x) j <;> simp [C, next, hc]
  obtain ⟨b9, e9, hP⟩ := square r9 b8 (incId b8)
  let S9 := S8.move e9.keep
  have e := (((((((e1.join e2).join e3).join e4).join e5).join e6).join e7).join e8).join e9
  refine ⟨b9, ⟨e.keep, ?_⟩, S9.zero, S9.input, fun i j => e9.keep (hM i j), hP⟩
  have hl := e.len
  unfold roundCost
  ring_nf at hl ⊢
  exact hl

private theorem built (m t : ℕ) :
    ∃ b : Bank (m * m), b.gs.length ≤ 2 + t * roundCost m ∧
      Stored b (fun x => run (adj x) t) := by
  induction t with
  | zero =>
    obtain ⟨b, hl, hs⟩ := init_bank m
    exact ⟨b, by simpa using hl, hs⟩
  | succ t ih =>
    obtain ⟨b, hl, hs⟩ := ih
    obtain ⟨d, e, hd⟩ := one_round hs
    have he := e.len
    refine ⟨d, ?_, hd⟩
    rw [Nat.succ_mul]
    omega

private theorem final_budget {m : ℕ} (hm : 2 ≤ m) :
    2 + (m ^ 2 + 1) * roundCost m + (m * (m + 2) + 1) ≤ 31 * m ^ 4 := by
  obtain ⟨a, ha⟩ : ∃ a, m = a + 2 := ⟨m - 2, by omega⟩
  rw [ha]
  unfold roundCost
  ring_nf
  omega

theorem large {m : ℕ} (hm : 2 ≤ m) :
    ∃ C : Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧
      C.size ≤ 31 * m ^ 4 ∧ ∀ x : X m,
      (C.eval (List.ofFn x) = true ↔ ∃ σ : Equiv.Perm (V m), ∀ i, adj x i (σ i)) := by
  classical
  let t := m ^ 2 + 1
  let s (x : X m) := run (adj x) t
  obtain ⟨b, hl, hs⟩ := built m t
  have hfree (i : V m) : One b (m + 1) (fun x => freeRow (s x) i) := by
    simpa [s, freeRow] using
      notOne (anyOne hs.zero (fun j => useWire (hs.mat i j)))
  have hf : One b (m * (m + 2) + 1) (fun x => full (s x)) := by
    apply iffOne (notOne (anyOne hs.zero hfree))
    intro x
    change (¬ ∃ i, ¬ ∃ j, (s x).owns i j) ↔ ∀ i, ∃ j, (s x).owns i j
    constructor
    · intro h i
      by_contra hn
      exact h ⟨i, hn⟩
    · intro h
      rintro ⟨i, hn⟩
      exact hn (h i)
  obtain ⟨d, e, out, _, hv⟩ := hf b (incId b)
  refine ⟨⟨d.gs, out⟩, d.ok, ?_, ?_⟩
  · change d.gs.length ≤ _
    have he := e.len
    have hb := final_budget hm
    dsimp [t] at hl
    omega
  · intro x
    exact (hv x).trans (auction (adj x))

end PEqualNP.Outside.L_clb_482

theorem PEqualNP.Outside.L_clb_482 :
∀ m : ℕ, 1 ≤ m →
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 31 * m ^ 4 ∧
    ∀ x : Fin (m * m) → Bool,
      (C.eval (List.ofFn x) = true ↔
        ∃ σ : Equiv.Perm (Fin m), ∀ u : Fin m,
          (List.ofFn x).getD ((u : ℕ) * m + (σ u : ℕ)) false = true) := by
  intro m hm
  by_cases h : m = 1
  · subst m
    refine ⟨⟨[], 0⟩, ?_, by decide, ?_⟩
    · intro g hg
      cases hg
    · intro x
      change (List.ofFn x).getD 0 false = true ↔ _
      constructor
      · intro hx
        refine ⟨Equiv.refl _, ?_⟩
        intro u
        fin_cases u
        exact hx
      · rintro ⟨σ, hσ⟩
        have hz : σ 0 = 0 := Subsingleton.elim _ _
        simpa [hz] using hσ 0
  · exact PEqualNP.Outside.L_clb_482.large (m := m) (by omega)
