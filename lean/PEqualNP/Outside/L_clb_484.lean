import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_484

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

private def padded {n k : ℕ} (e : ℕ) (y : Fin k → Bool) (i : Fin n) : Bool :=
  if h : i.val < k then y ⟨i.val, h⟩ else decide (i.val < k + e)

private theorem padded_weight {n k e : ℕ} (hn : e + k ≤ n)
    (y : Fin k → Bool) :
    e ≤ (Finset.univ.filter (fun i : Fin n => padded e y i = true)).card ∧
    (Finset.univ.filter (fun i : Fin n => padded e y i = true)).card ≤ e + k := by
  let A : Finset (Fin n) :=
    Finset.univ.filter (fun i : Fin n => padded e y i = true)
  change e ≤ A.card ∧ A.card ≤ e + k
  let idx (j : Fin e) : Fin n :=
    ⟨k + j.val, by
      have hj := j.isLt
      omega⟩
  have hmem (j : Fin e) : idx j ∈ A := by
    change idx j ∈ Finset.univ.filter (fun i : Fin n => padded e y i = true)
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    have hj := j.isLt
    have hfirst : ¬ k + j.val < k := by omega
    have hlast : k + j.val < k + e := by omega
    simp [idx, padded, hfirst, hlast]
  let f (j : Fin e) : ↥A := ⟨idx j, hmem j⟩
  have hf : Function.Injective f := by
    intro a b hab
    have hv := congrArg (fun z : ↥A => z.val.val) hab
    change k + a.val = k + b.val at hv
    apply Fin.ext
    omega
  have hbound (j : ↥A) : j.val.val < k + e := by
    have hj : j.val ∈ Finset.univ.filter
        (fun i : Fin n => padded e y i = true) := j.property
    have hx := (Finset.mem_filter.mp hj).2
    by_cases hfirst : j.val.val < k
    · omega
    · simpa [padded, hfirst] using hx
  let t (j : ↥A) : Fin (k + e) := ⟨j.val.val, hbound j⟩
  have ht : Function.Injective t := by
    intro a b hab
    apply Subtype.ext
    apply Fin.ext
    exact congrArg (fun z : Fin (k + e) => z.val) hab
  constructor
  · simpa using (Fintype.card_le_of_injective f hf)
  · have hu : A.card ≤ k + e := by
      simpa using (Fintype.card_le_of_injective t ht)
    omega

private theorem read_zero (a : Bool) (l : List Bool) :
    (a :: l).getD 0 false = a := by
  first | rfl | simp [List.getD]

private theorem read_succ (a : Bool) (l : List Bool) (i : ℕ) :
    (a :: l).getD i.succ false = l.getD i false := by
  first | rfl | simp [List.getD]

private theorem read_inside (l : List Bool) (i : ℕ) (hi : i < l.length) :
    l.getD i false = l[i]'hi := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    cases i with
    | zero => exact read_zero a l
    | succ i =>
      have ht : i < l.length := by
        simpa only [List.length_cons, Nat.succ_lt_succ_iff] using hi
      exact (read_succ a l i).trans (ih i ht)

private theorem read_ofFn {m : ℕ} (z : Fin m → Bool) (i : ℕ) (hi : i < m) :
    (List.ofFn z).getD i false = z ⟨i, hi⟩ := by
  have hl : i < (List.ofFn z).length := by
    simpa only [List.length_ofFn] using hi
  simpa only [List.getElem_ofFn] using (read_inside (List.ofFn z) i hl)

private theorem read_left (a b : List Bool) (i : ℕ) (hi : i < a.length) :
    (a ++ b).getD i false = a.getD i false := by
  induction a generalizing i with
  | nil => simp at hi
  | cons z a ih =>
    cases i with
    | zero =>
      exact (read_zero z (a ++ b)).trans (read_zero z a).symm
    | succ i =>
      have ht : i < a.length := by
        simpa only [List.length_cons, Nat.succ_lt_succ_iff] using hi
      exact (read_succ z (a ++ b) i).trans
        ((ih i ht).trans (read_succ z a i).symm)

private theorem read_right (a b : List Bool) (j : ℕ) :
    (a ++ b).getD (a.length + j) false = b.getD j false := by
  induction a with
  | nil => simp only [List.nil_append, List.length_nil, Nat.zero_add]
  | cons z a ih =>
    have hp : (z :: a).length + j = (a.length + j).succ := by
      simp only [List.length_cons] <;> omega
    rw [hp]
    exact (read_succ z (a ++ b) (a.length + j)).trans ih

private def wire (n k e i : ℕ) : ℕ :=
  if i < n then
    if i < k then i else if i < k + e then k else k + 1
  else
    (k + 2) + (i - n)

private theorem wire_read (n k e : ℕ) (y : Fin k → Bool)
    (s : List Bool) (i : ℕ) :
    ((List.ofFn y ++ [true, false]) ++ s).getD (wire n k e i) false =
      (List.ofFn (padded (n := n) e y) ++ s).getD i false := by
  let a := List.ofFn y
  let b := List.ofFn (padded (n := n) e y)
  let c := a ++ [true, false]
  have ha : a.length = k := by simp [a]
  have hb : b.length = n := by simp [b]
  have hc : c.length = k + 2 := by simp [c, ha]
  have ht : c.getD k false = true := by
    have hr := read_right a [true, false] 0
    rw [ha, Nat.add_zero] at hr
    exact hr.trans (read_zero true [false])
  have hf : c.getD (k + 1) false = false := by
    have hr := read_right a [true, false] 1
    rw [ha] at hr
    exact hr.trans ((read_succ true [false] 0).trans (read_zero false []))
  change (c ++ s).getD (wire n k e i) false = (b ++ s).getD i false
  by_cases hin : i < n
  · have hib : i < b.length := by omega
    have hx : b.getD i false = padded (n := n) e y ⟨i, hin⟩ :=
      read_ofFn (padded (n := n) e y) i hin
    rw [read_left b s i hib, hx]
    by_cases hik : i < k
    · have hw : wire n k e i = i := by simp [wire, hin, hik]
      have hic : i < c.length := by omega
      have hia : i < a.length := by omega
      rw [hw, read_left c s i hic]
      calc
        c.getD i false = a.getD i false := read_left a [true, false] i hia
        _ = y ⟨i, hik⟩ := read_ofFn y i hik
        _ = padded (n := n) e y ⟨i, hin⟩ := by simp [padded, hik]
    · by_cases hke : i < k + e
      · have hw : wire n k e i = k := by simp [wire, hin, hik, hke]
        have hkc : k < c.length := by omega
        rw [hw, read_left c s k hkc, ht]
        simp [padded, hik, hke]
      · have hw : wire n k e i = k + 1 := by simp [wire, hin, hik, hke]
        have hkc : k + 1 < c.length := by omega
        rw [hw, read_left c s (k + 1) hkc, hf]
        simp [padded, hik, hke]
  · have hw : wire n k e i = c.length + (i - n) := by
      simp [wire, hin, hc]
    have hp : b.length + (i - n) = i := by omega
    have hr := read_right b s (i - n)
    rw [hp] at hr
    rw [hw, read_right c s (i - n)]
    exact hr.symm

private def push (w : List Bool) (q : Gate) : List Bool :=
  w ++ [q.op.eval (q.inputs.map (fun i => w.getD i false))]

private def rewire (f : ℕ → ℕ) (q : Gate) : Gate :=
  ⟨q.op, q.inputs.map f⟩

private theorem fold_read (a b : List Bool) (f : ℕ → ℕ)
    (h : ∀ (s : List Bool) (i : ℕ),
      (a ++ s).getD (f i) false = (b ++ s).getD i false)
    (gs : List Gate) (s : List Bool) (i : ℕ) :
    ((gs.map (rewire f)).foldl push (a ++ s)).getD (f i) false =
      (gs.foldl push (b ++ s)).getD i false := by
  induction gs generalizing s with
  | nil => exact h s i
  | cons q gs ih =>
    let v := q.op.eval (q.inputs.map (fun j => (b ++ s).getD j false))
    have heq :
        ((fun j : ℕ => (a ++ s).getD j false) ∘ f) =
          (fun j : ℕ => (b ++ s).getD j false) := funext (h s)
    have hm :
        (q.inputs.map f).map (fun j => (a ++ s).getD j false) =
          q.inputs.map (fun j => (b ++ s).getD j false) := by
      rw [List.map_map, heq]
    have hnew : push (a ++ s) (rewire f q) = a ++ (s ++ [v]) := by
      change (a ++ s) ++
        [q.op.eval ((q.inputs.map f).map (fun j => (a ++ s).getD j false))] = _
      rw [hm, List.append_assoc]
    have hold : push (b ++ s) q = b ++ (s ++ [v]) :=
      List.append_assoc b s [v]
    change ((gs.map (rewire f)).foldl push (push (a ++ s) (rewire f q))).getD
        (f i) false = (gs.foldl push (push (b ++ s) q)).getD i false
    rw [hnew, hold]
    exact ih (s ++ [v])

private def oneGate : Gate := ⟨GateOp.and, []⟩
private def zeroGate : Gate := ⟨GateOp.or, []⟩

private def restricted (n k e : ℕ) (M : Circuit) : Circuit :=
  ⟨oneGate :: zeroGate :: M.gates.map (rewire (wire n k e)),
    wire n k e M.output⟩

private theorem restricted_mono (n k e : ℕ) (M : Circuit) (hM : Monotone2 M) :
    Monotone2 (restricted n k e M) := by
  intro q hq
  change q ∈ oneGate :: zeroGate :: M.gates.map (rewire (wire n k e)) at hq
  rcases List.mem_cons.mp hq with hOne | hrest
  · subst q
    exact ⟨by simp [oneGate], by decide⟩
  · rcases List.mem_cons.mp hrest with hZero | hm
    · subst q
      exact ⟨by simp [zeroGate], by decide⟩
    · obtain ⟨p, hp, heq⟩ := List.mem_map.mp hm
      subst q
      obtain ⟨hop, hlen⟩ := hM p hp
      exact ⟨hop, by simpa only [rewire, List.length_map] using hlen⟩

private theorem restricted_eval (n k e : ℕ) (M : Circuit) (y : Fin k → Bool) :
    (restricted n k e M).eval (List.ofFn y) =
      M.eval (List.ofFn (padded (n := n) e y)) := by
  let f := wire n k e
  let a := List.ofFn y ++ [true, false]
  let b := List.ofFn (padded (n := n) e y)
  have hrun := fold_read a b f (wire_read n k e y) M.gates [] M.output
  simp only [List.append_nil] at hrun
  have hstart : push (push (List.ofFn y) oneGate) zeroGate = a := by
    change (List.ofFn y ++ [true]) ++ [false] = List.ofFn y ++ [true, false]
    exact List.append_assoc (List.ofFn y) [true] [false]
  change ((M.gates.map (rewire f)).foldl push
      (push (push (List.ofFn y) oneGate) zeroGate)).getD (f M.output) false =
    (M.gates.foldl push b).getD M.output false
  rw [hstart]
  exact hrun

theorem restriction_witness {n k e : ℕ} (hn : e + k ≤ n)
    (M : Circuit) (hM : Monotone2 M) (g : (Fin k → Bool) → Bool)
    (hslice : ∀ x : Fin n → Bool,
      e ≤ (Finset.univ.filter (fun i : Fin n => x i = true)).card →
      (Finset.univ.filter (fun i : Fin n => x i = true)).card ≤ e + k →
      M.eval (List.ofFn x) = g (fun i : Fin k => (List.ofFn x).getD i.val false)) :
    ∃ D : Circuit, Monotone2 D ∧
      (∀ y : Fin k → Bool, D.eval (List.ofFn y) = g y) ∧ D.size = M.size + 2 := by
  refine ⟨restricted n k e M, restricted_mono n k e M hM, ?_, ?_⟩
  · intro y
    let x : Fin n → Bool := padded e y
    obtain ⟨hlo, hhi⟩ := padded_weight hn y
    have hprefix : (fun i : Fin k => (List.ofFn x).getD i.val false) = y := by
      funext i
      have hik := i.isLt
      have hin : i.val < n := by omega
      calc
        (List.ofFn x).getD i.val false = x ⟨i.val, hin⟩ := read_ofFn x i.val hin
        _ = y i := by simp [x, padded, hik]
    calc
      (restricted n k e M).eval (List.ofFn y) = M.eval (List.ofFn x) :=
        restricted_eval n k e M y
      _ = g (fun i : Fin k => (List.ofFn x).getD i.val false) := hslice x hlo hhi
      _ = g y := congrArg g hprefix
  · simp only [restricted, Circuit.size, List.length_cons, List.length_map]

end PEqualNP.Outside.L_clb_484

theorem PEqualNP.Outside.L_clb_484 :
∀ (n k e S : ℕ) (g : (Fin k → Bool) → Bool),
  e + k ≤ n →
  (∀ D : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 D →
    (∀ y : Fin k → Bool, D.eval (List.ofFn y) = g y) → S ≤ D.size) →
  ∀ M : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 M →
    (∀ x : Fin n → Bool,
      e ≤ (Finset.univ.filter (fun i : Fin n => x i = true)).card →
      (Finset.univ.filter (fun i : Fin n => x i = true)).card ≤ e + k →
      M.eval (List.ofFn x) = g (fun i : Fin k => (List.ofFn x).getD (i : ℕ) false)) →
    S ≤ M.size + 2 := by
  intro n k e S g hn hmin M hM hslice
  obtain ⟨D, hD, heval, hsize⟩ :=
    PEqualNP.Outside.L_clb_484.restriction_witness hn M hM g hslice
  calc
    S ≤ D.size := hmin D hD heval
    _ = M.size + 2 := hsize
