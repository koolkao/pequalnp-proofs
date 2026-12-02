import PEqualNP.Defs

namespace PEqualNP.Outside.L7485
open PEqualNP.UniformTemplate

-- Base-three encoding and the bit semantics of width-three rules.
lemma encode_col {n m : ℕ} (col : ℕ → ℕ) (hcol : ∀ u < n, col u < 3)
    (hproper : ∀ u < n, ∀ v < n, adj m u v = true → col u ≠ col v) :
    threeCol n m = true := by
  let ds := (List.range n).map col
  have hds : ∀ d ∈ ds, d < 3 := by
    intro d hd
    rcases List.mem_map.mp (show d ∈ (List.range n).map col from hd) with ⟨u, hu, rfl⟩
    exact hcol u (List.mem_range.mp hu)
  have hc : Nat.ofDigits 3 ds < 3 ^ n := by
    simpa only [ds, List.length_map, List.length_range] using
      Nat.ofDigits_lt_base_pow_length (by decide : 1 < (3 : ℕ)) hds
  have hdig (u : ℕ) (hu : u < n) : dig 3 (Nat.ofDigits 3 ds) (u + 1) = col u := by
    have hidx : u < ds.length := by
      simpa only [ds, List.length_map, List.length_range] using hu
    have hh : (ds.drop u).head! = col u := by
      apply List.head!_of_head?
      rw [List.head?_drop, List.getElem?_eq_getElem hidx]
      simp only [ds, List.getElem_map, List.getElem_range]
    rw [dig, Nat.add_sub_cancel,
      Nat.ofDigits_div_pow_eq_ofDigits_drop u (by decide) ds hds,
      Nat.ofDigits_mod_eq_head!, hh, Nat.mod_eq_of_lt (hcol u hu)]
  unfold threeCol
  refine List.any_eq_true.mpr ⟨Nat.ofDigits 3 ds, List.mem_range.mpr hc, ?_⟩
  refine List.all_eq_true.mpr fun u hu => List.all_eq_true.mpr fun v hv => ?_
  have hu' := List.mem_range.mp hu
  have hv' := List.mem_range.mp hv
  cases he : adj m u v with
  | false => simp
  | true =>
    have hne : (col u == col v) = false := beq_eq_false_iff_ne.mpr (hproper u hu' v hv' he)
    simp [hdig u hu', hdig v hv', hne]

theorem roundMaskBit (N : ℕ) (p : ℕ → Bool) (t : ℕ) :
    (maskOf N p).testBit t = (decide (t < N) && p t) := by
  unfold maskOf
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    by_cases hp : p N = true
    · simp only [hp, ↓reduceIte]
      rw [Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases h1 : t < N
      · have h2 : ¬ N = t := by omega
        have h3 : t < N + 1 := by omega
        simp [h1, h2, h3]
      · by_cases h2 : N = t
        · subst h2
          simp [hp]
        · have h3 : ¬ t < N + 1 := by omega
          simp [h1, h2, h3]
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      by_cases h1 : t < N
      · have h3 : t < N + 1 := by omega
        simp [h1, h3]
      · by_cases h2 : N = t
        · subst h2
          simp at hp
          simp [hp]
        · have h3 : ¬ t < N + 1 := by omega
          simp [h1, h3]

theorem roundRelEarly (cur : List ℕ) (z i : ℕ) (hi : 0 < i)
    (hj : i ≤ cur.length) : getRel (cur ++ [z]) i = getRel cur i := by
  unfold getRel
  exact List.getD_append _ _ _ _ (by omega)

theorem roundRelLast (cur : List ℕ) (z : ℕ) :
    getRel (cur ++ [z]) (cur.length + 1) = z := by
  unfold getRel
  rw [Nat.add_sub_cancel, List.getD_append_right _ _ _ _ (Nat.le_refl _)]
  simp

def tuple {n} (x y z : Fin n) := x.val + n * (y.val + n * z.val)

lemma twoBound {n} (x y : Fin n) : x.val + n * y.val < n^2 := by
  calc
    _ < n * (y.val+1) := by rw [Nat.mul_succ]; have := x.isLt; omega
    _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul_left _ y.isLt

lemma tupleBound {n} (x y z : Fin n) : tuple x y z < n^3 := by
  calc
    _ < n * ((y.val + n*z.val)+1) := by unfold tuple; rw [Nat.mul_succ]; have := x.isLt; omega
    _ ≤ _ := by rw [show n^3 = n * n^2 by ring]; exact Nat.mul_le_mul_left _ (twoBound y z)

lemma digit1 {n} (x y z : Fin n) : dig n (tuple x y z) 1 = x.val := by
  simp [dig, tuple, Nat.mod_eq_of_lt x.isLt]

lemma digit2 {n} (x y z : Fin n) : dig n (tuple x y z) 2 = y.val := by
  have hn : 0 < n := Nat.zero_lt_of_lt x.isLt
  simp [dig, tuple, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt]

lemma digit3 {n} (x y z : Fin n) : dig n (tuple x y z) 3 = z.val := by
  have hn : 0 < n := Nat.zero_lt_of_lt x.isLt
  simp [dig, tuple, pow_two, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hn,
    Nat.div_eq_of_lt x.isLt, Nat.div_eq_of_lt y.isLt, Nat.mod_eq_of_lt z.isLt]

lemma set1 {n} (x y z v : Fin n) : setDig n (tuple x y z) 1 v.val = tuple v y z := by
  rw [setDig, digit1]
  simp [tuple, Nat.add_comm]

lemma set2 {n} (x y z v : Fin n) : setDig n (tuple x y z) 2 v.val = tuple x v z := by
  rw [setDig, digit2]
  simp only [tuple, show 2-1=1 by decide, pow_one, Nat.mul_add]
  rw [Nat.mul_comm y.val n, Nat.mul_comm v.val n]
  omega

lemma set3 {n} (x y z v : Fin n) : setDig n (tuple x y z) 3 v.val = tuple x y v := by
  rw [setDig, digit3]
  simp only [tuple, show 3-1=2 by decide, pow_two, Nat.mul_add, ← Nat.mul_assoc]
  rw [Nat.mul_assoc z.val, Nat.mul_assoc v.val, Nat.mul_comm z.val (n*n), Nat.mul_comm v.val (n*n)]
  omega

def Earlier (j : ℕ) : Rule → Prop
  | .and i k | .or i k => (0 < i ∧ i ≤ j) ∧ (0 < k ∧ k ≤ j)
  | .ex _ i | .not i => 0 < i ∧ i ≤ j
  | _ => True

lemma evalSnoc {n m p c v r} (h : Earlier c.length r) :
    evalRule n 3 m p (c ++ [v]) r = evalRule n 3 m p c r := by
  cases r <;> simp only [Earlier] at h <;> first
    | rfl
    | simp only [evalRule, roundRelEarly _ _ _ h.1.1 h.1.2, roundRelEarly _ _ _ h.2.1 h.2.2]
    | simp only [evalRule, roundRelEarly _ _ _ h.1 h.2]

lemma roundSize (n m : ℕ) (rs : List Rule) (s : List ℕ) :
    (UniformTemplate.round n 3 m rs s).length = rs.length := by
  induction rs using List.reverseRecOn with
  | nil => rfl
  | append_singleton rs r ih => simpa [UniformTemplate.round, List.foldl_append] using ih

lemma earlierMono {i j r} (h : Earlier i r) (hle : i ≤ j) : Earlier j r := by
  cases r <;> simp_all [Earlier] <;> omega

lemma roundGate {n m : ℕ} {s : List ℕ} (rs : List Rule) {j r}
    (h : rs[j]? = some r) (he : Earlier j r) :
    getRel (UniformTemplate.round n 3 m rs s) (j+1) =
      evalRule n 3 m s (UniformTemplate.round n 3 m rs s) r := by
  induction rs using List.reverseRecOn with
  | nil => simp at h
  | append_singleton rs a ih =>
    let c := UniformTemplate.round n 3 m rs s
    have hc : c.length = rs.length := roundSize _ _ _ _
    have hs : UniformTemplate.round n 3 m (rs++[a]) s = c ++ [evalRule n 3 m s c a] := by
      simp [c, UniformTemplate.round, List.foldl_append]
    rw [hs]
    by_cases hj : j < rs.length
    · rw [List.getElem?_append_left hj] at h
      rw [roundRelEarly _ _ _ (by omega) (by omega), evalSnoc (earlierMono he (by omega))]
      exact ih h
    · have heq : j = rs.length := by
        have := (List.getElem?_eq_some_iff.mp h).1
        simp at this
        omega
      subst j
      simp at h
      subst a
      rw [← hc, roundRelLast, evalSnoc (hc ▸ he)]

abbrev Rel (n : ℕ) := Fin n → Fin n → Fin n → Prop
def bit {n} (s : List ℕ) (i : ℕ) : Rel n :=
  fun x y z => (getRel s i).testBit (tuple x y z) = true

def coord {n} (a : ℕ) (x y z : Fin n) := if a = 1 then x else if a = 2 then y else z

def meaning {n} (m : ℕ) (prv cur : ℕ → Rel n) : Rule → Rel n
  | .E a b => fun x y z => adj m (coord a x y z) (coord b x y z) = true
  | .eq a b => fun x y z => coord a x y z = coord b x y z
  | .lt a b => fun x y z => coord a x y z < coord b x y z
  | .and i k => fun x y z => cur i x y z ∧ cur k x y z
  | .or i k => fun x y z => cur i x y z ∨ cur k x y z
  | .not i => fun x y z => ¬cur i x y z
  | .prev i => prv i
  | .ex a i => fun x y z => if a = 1 then ∃ v, cur i v y z else
      if a = 2 then ∃ v, cur i x v z else ∃ v, cur i x y v

lemma anyFin {n} (p : ℕ → Bool) :
    (List.range n).any p = true ↔ ∃ v : Fin n, p v = true := by
  simp only [List.any_eq_true, List.mem_range, Fin.exists_iff]
  grind

def Valid : Rule → Prop
  | .E a b | .eq a b | .lt a b => (a=1 ∨ a=2 ∨ a=3) ∧ (b=1 ∨ b=2 ∨ b=3)
  | .ex a _ => a=1 ∨ a=2 ∨ a=3
  | _ => True

lemma ruleSem {n m} {s : List ℕ} {rs : List Rule} {j r}
    (h : rs[j]? = some r) (he : Earlier j r) (hv : Valid r) (x y z : Fin n) :
    bit (UniformTemplate.round n 3 m rs s) (j+1) x y z ↔
    meaning m (bit s) (bit (UniformTemplate.round n 3 m rs s)) r x y z := by
  unfold bit
  rw [roundGate rs h he]
  have ht := tupleBound x y z
  cases r <;> simp only [Valid] at hv
  case E | eq | lt =>
    rcases hv with ⟨h₁,h₂⟩
    rcases h₁ with rfl|rfl|rfl <;> rcases h₂ with rfl|rfl|rfl <;>
      simp [evalRule, meaning, coord, roundMaskBit, ht, digit1, digit2, digit3, Fin.ext_iff]
  case ex =>
    rcases hv with rfl|rfl|rfl <;>
      simp only [evalRule, meaning, roundMaskBit, ht, decide_true, Bool.true_and, anyFin, set1, set2, set3] <;> simp
  all_goals simp [evalRule, meaning, ht]

end PEqualNP.Outside.L7485

namespace PEqualNP.Outside.L7485
open PEqualNP.UniformTemplate

-- These twelve registers are the only values read across rounds.
structure State (n m : ℕ) where
  cursor : Fin n → Prop
  joined : Fin n → Fin n → Prop
  edge : Fin n → Fin n → Prop
  dirty : Prop
  ready : Prop
  red : Fin n → Prop
  green : Fin n → Prop
  blue : Fin n → Prop
  reject : Prop
  rg : Fin n → Prop
  rb : Fin n → Prop
  gb : Fin n → Prop

namespace State
variable {n m : ℕ} (s : State n m)

def extendQ (q e : Fin n → Fin n → Prop) (p : Fin n → Prop) (x y : Fin n) : Prop :=
  q x y ∨ (∃ z, q x z ∧ q z y) ∨
    ((∃ a, p a ∧ e a x) ∧ (∃ a, p a ∧ e a y)) ∧
      ∃ z, (∃ a, p a ∧ e a z) ∧ e x z ∧ e z y

def extendE (q e : Fin n → Fin n → Prop) (x y : Fin n) : Prop :=
  e x y ∨ (∃ z, q x z ∧ e z y) ∨ ∃ z, e x z ∧ q z y

def baseQ (x y : Fin n) : Prop :=
  s.joined x y ∨ (x = y)

def baseE (x y : Fin n) : Prop :=
  s.edge x y ∨ (adj m x y = true)

def later (x : Fin n) : Prop :=
  ∃ u, s.cursor u ∧ (u < x)

def hasLater : Prop :=
  ∃ u, s.later u

def eligible (x : Fin n) : Prop :=
  s.later x ∨ (¬s.hasLater)

def pivot (x : Fin n) : Prop :=
  s.eligible x ∧ (¬(∃ u, s.eligible u ∧ (u < x)))

def nextCursor (x : Fin n) : Prop :=
  (s.ready ∧ s.cursor x) ∨ ((¬s.ready) ∧ s.pivot x)

def touchesPivot (y : Fin n) : Prop :=
  ∃ u, s.pivot u ∧ s.baseE u y

def nextQ (x y : Fin n) : Prop :=
  extendQ s.baseQ s.baseE s.pivot x y

def nextE (x y : Fin n) : Prop :=
  extendE s.baseQ s.baseE x y

def grew : Prop :=
  (∃ v, ∃ u, s.nextQ u v ∧ (¬s.joined u v)) ∨ (∃ v, ∃ u, s.nextE u v ∧ (¬s.edge u v))

def changed : Prop :=
  s.dirty ∨ s.grew

def nextReady : Prop :=
  s.ready ∨ (((∃ u, s.cursor u) ∧ (¬s.hasLater)) ∧ (¬s.changed))

def nextDirty : Prop :=
  ((¬s.nextReady) ∧ s.hasLater) ∧ s.changed

def looped : Prop :=
  ∃ u, s.nextE u u

def active : Prop :=
  s.ready ∧ ((¬s.looped) ∧ (¬s.reject))

def free (x : Fin n) : Prop :=
  ¬((s.red x ∨ s.green x) ∨ s.blue x)

def seesR (x : Fin n) : Prop :=
  ∃ u, s.nextE x u ∧ s.red u

def seesG (x : Fin n) : Prop :=
  ∃ u, s.nextE x u ∧ s.green u

def seesB (x : Fin n) : Prop :=
  ∃ u, s.nextE x u ∧ s.blue u

def full (x : Fin n) : Prop :=
  (s.seesR x ∧ s.seesG x) ∧ s.seesB x

def priority (x : Fin n) : Prop :=
  ((s.free x ∧ s.full x) ∨ ((¬(∃ u, s.free u ∧ s.full u)) ∧ (s.free x ∧ (((s.seesR x ∧ s.seesG x) ∨ (s.seesR x ∧ s.seesB x)) ∨ (s.seesG x ∧ s.seesB x))))) ∨ (((¬(∃ u, s.free u ∧ (((s.seesR u ∧ s.seesG u) ∨ (s.seesR u ∧ s.seesB u)) ∨ (s.seesG u ∧ s.seesB u)))) ∧ (s.free x ∧ ((s.seesR x ∨ s.seesG x) ∨ s.seesB x))) ∨ ((¬(∃ u, s.free u ∧ ((s.seesR u ∨ s.seesG u) ∨ s.seesB u))) ∧ s.free x))

def leastPriority (x : Fin n) : Prop :=
  s.priority x ∧ (¬(∃ u, s.priority u ∧ (u < x)))

def chosen (x : Fin n) : Prop :=
  s.active ∧ s.leastPriority x

def group (x : Fin n) : Prop :=
  ∃ u, s.nextQ x u ∧ s.chosen u

def addR (x : Fin n) : Prop :=
  s.group x ∧ (¬s.seesR x)

def addG (x : Fin n) : Prop :=
  s.group x ∧ (s.seesR x ∧ (¬s.seesG x))

def addB (x : Fin n) : Prop :=
  s.group x ∧ ((s.seesR x ∧ s.seesG x) ∧ (¬s.seesB x))

def hard (x : Fin n) : Prop :=
  s.group x ∧ s.full x

def repairing : Prop :=
  ∃ u, s.hard u

def fringe (x : Fin n) : Prop :=
  ∃ u, s.nextE x u ∧ s.hard u

def seedR (x : Fin n) : Prop :=
  s.fringe x ∧ s.red x

def seedG (x : Fin n) : Prop :=
  s.fringe x ∧ s.green x

def seedB (x : Fin n) : Prop :=
  s.fringe x ∧ s.blue x

def spreadRG (x : Fin n) : Prop :=
  (s.rg x ∨ s.seedR x) ∨ ((s.red x ∨ s.green x) ∧ (∃ u, s.nextE x u ∧ s.rg u))

def spreadRB (x : Fin n) : Prop :=
  (s.rb x ∨ s.seedR x) ∨ ((s.red x ∨ s.blue x) ∧ (∃ u, s.nextE x u ∧ s.rb u))

def spreadGB (x : Fin n) : Prop :=
  (s.gb x ∨ s.seedG x) ∨ ((s.green x ∨ s.blue x) ∧ (∃ u, s.nextE x u ∧ s.gb u))

def growing : Prop :=
  ((∃ u, s.spreadRG u ∧ (¬s.rg u)) ∨ (∃ u, s.spreadRB u ∧ (¬s.rb u))) ∨ (∃ u, s.spreadGB u ∧ (¬s.gb u))

def settled : Prop :=
  s.repairing ∧ (¬s.growing)

def useRG : Prop :=
  s.settled ∧ (¬(∃ u, s.rg u ∧ s.seedG u))

def useRB : Prop :=
  (s.settled ∧ (¬s.useRG)) ∧ (¬(∃ u, s.rb u ∧ s.seedB u))

def useGB : Prop :=
  (s.settled ∧ ((¬s.useRG) ∧ (¬s.useRB))) ∧ (¬(∃ u, s.gb u ∧ s.seedB u))

def failed : Prop :=
  s.settled ∧ (((¬s.useRG) ∧ (¬s.useRB)) ∧ (¬s.useGB))

def flipRG (x : Fin n) : Prop :=
  s.useRG ∧ s.rg x

def flipRB (x : Fin n) : Prop :=
  s.useRB ∧ s.rb x

def flipGB (x : Fin n) : Prop :=
  s.useGB ∧ s.gb x

def nextR (x : Fin n) : Prop :=
  (((s.red x ∧ (¬(s.flipRG x ∨ s.flipRB x))) ∨ (s.green x ∧ s.flipRG x)) ∨ (s.blue x ∧ s.flipRB x)) ∨ (s.addR x ∨ ((s.useRG ∨ s.useRB) ∧ s.hard x))

def nextG (x : Fin n) : Prop :=
  (((s.green x ∧ (¬(s.flipRG x ∨ s.flipGB x))) ∨ (s.red x ∧ s.flipRG x)) ∨ (s.blue x ∧ s.flipGB x)) ∨ (s.addG x ∨ (s.useGB ∧ s.hard x))

def nextB (x : Fin n) : Prop :=
  (((s.blue x ∧ (¬(s.flipRB x ∨ s.flipGB x))) ∨ (s.red x ∧ s.flipRB x)) ∨ (s.green x ∧ s.flipGB x)) ∨ s.addB x

def nextReject : Prop :=
  s.reject ∨ (s.failed ∨ s.looped)

def searching : Prop :=
  s.repairing ∧ s.growing

def nextRG (x : Fin n) : Prop :=
  s.searching ∧ s.spreadRG x

def nextRB (x : Fin n) : Prop :=
  s.searching ∧ s.spreadRB x

def nextGB (x : Fin n) : Prop :=
  s.searching ∧ s.spreadGB x

def accepts (x : Fin n) : Prop :=
  (¬s.nextReject) ∧ ((s.nextR x ∨ s.nextG x) ∨ s.nextB x)

def next : State n m where
  cursor := s.nextCursor
  joined := s.nextQ
  edge := s.nextE
  dirty := s.nextDirty
  ready := s.nextReady
  red := s.nextR
  green := s.nextG
  blue := s.nextB
  reject := s.nextReject
  rg := s.nextRG
  rb := s.nextRB
  gb := s.nextGB

end State

def template : List Rule :=
  [.prev 37, .prev 60, .prev 66, .prev 83, .prev 80, .prev 226, .prev 236, .prev 244,
   .prev 246, .prev 248, .prev 249, .prev 250, .eq 1 2, .eq 1 3, .eq 2 3, .lt 2 1,
   .E 1 2, .or 2 13, .or 3 17, .ex 1 1, .and 13 1, .ex 1 21, .and 22 16, .ex 2 23,
   .ex 1 24, .not 25, .or 24 26, .and 13 27, .ex 1 28, .and 29 16, .ex 2 30, .not 31,
   .and 27 32, .and 5 1, .not 5, .and 35 33, .or 34 36, .and 33 19, .ex 1 38, .and 13 39,
   .ex 2 40, .and 15 39, .ex 2 42, .and 15 18, .ex 2 44, .and 14 18, .ex 1 46, .and 15 19,
   .ex 2 48, .and 14 19, .ex 1 50, .and 45 47, .ex 3 52, .and 49 51, .and 43 54, .ex 3 55,
   .and 41 39, .and 57 56, .or 53 58, .or 18 59, .and 45 51, .ex 3 61, .and 49 47, .ex 3 63,
   .or 62 64, .or 19 65, .not 2, .and 60 67, .ex 1 68, .ex 2 69, .not 3, .and 66 71,
   .ex 1 72, .ex 2 73, .or 70 74, .or 4 75, .and 20 26, .not 76, .and 77 78, .or 5 79,
   .not 80, .and 81 25, .and 82 76, .and 13 66, .ex 1 84, .ex 2 85, .not 86, .not 9,
   .and 87 88, .and 5 89, .or 6 7, .or 6 8, .or 7 8, .or 91 8, .not 94, .and 13 6,
   .ex 1 96, .and 66 97, .ex 2 98, .and 13 7, .ex 1 100, .and 66 101, .ex 2 102, .and 13 8,
   .ex 1 104, .and 66 105, .ex 2 106, .and 99 103, .and 99 107, .and 103 107, .and 108 107, .and 95 111,
   .or 108 109, .or 113 110, .and 95 114, .or 99 103, .or 116 107, .and 95 117, .ex 1 112, .ex 1 115,
   .ex 1 118, .not 119, .and 122 115, .or 112 123, .not 120, .and 125 118, .not 121, .and 127 95,
   .or 126 128, .or 124 129, .and 13 130, .ex 1 131, .and 132 16, .ex 2 133, .not 134, .and 130 135,
   .and 90 136, .and 13 137, .ex 1 138, .and 60 139, .ex 2 140, .not 99, .and 141 142, .not 103,
   .and 99 144, .and 141 145, .not 107, .and 108 147, .and 141 148, .and 141 111, .ex 1 150, .and 13 150,
   .ex 1 152, .and 66 153, .ex 2 154, .and 155 6, .and 155 7, .and 155 8, .or 10 156, .and 13 10,
   .ex 1 160, .and 66 161, .ex 2 162, .and 91 163, .or 159 164, .not 10, .and 165 166, .ex 1 167,
   .or 11 156, .and 13 11, .ex 1 170, .and 66 171, .ex 2 172, .and 92 173, .or 169 174, .not 11,
   .and 175 176, .ex 1 177, .or 12 157, .and 13 12, .ex 1 180, .and 66 181, .ex 2 182, .and 93 183,
   .or 179 184, .not 12, .and 185 186, .ex 1 187, .or 168 178, .or 189 188, .not 190, .and 151 191,
   .and 10 157, .ex 1 193, .not 194, .and 192 195, .not 196, .and 192 197, .and 11 158, .ex 1 199,
   .not 200, .and 198 201, .not 202, .and 197 203, .and 192 204, .and 12 158, .ex 1 206, .not 207,
   .and 205 208, .not 209, .and 204 210, .and 192 211, .and 196 10, .and 202 11, .and 209 12, .or 213 214,
   .not 216, .and 6 217, .and 7 213, .or 218 219, .and 8 214, .or 220 221, .or 196 202, .and 223 150,
   .or 143 224, .or 222 225, .or 213 215, .not 227, .and 7 228, .and 6 213, .or 229 230, .and 8 215,
   .or 231 232, .and 209 150, .or 146 234, .or 233 235, .or 214 215, .not 237, .and 8 238, .and 6 214,
   .or 239 240, .and 7 215, .or 241 242, .or 243 149, .or 212 86, .or 9 245, .and 151 190, .and 247 165,
   .and 247 175, .and 247 185, .not 246, .or 226 236, .or 252 244, .and 251 253]

structure Represents {n m} (raw : List ℕ) (s : State n m) : Prop where
  cursor : bit raw 37 = (fun x _ _ => s.cursor x : Rel n)
  joined : bit raw 60 = (fun x y _ => s.joined x y : Rel n)
  edge : bit raw 66 = (fun x y _ => s.edge x y : Rel n)
  dirty : bit raw 83 = (fun _ _ _ => s.dirty : Rel n)
  ready : bit raw 80 = (fun _ _ _ => s.ready : Rel n)
  red : bit raw 226 = (fun x _ _ => s.red x : Rel n)
  green : bit raw 236 = (fun x _ _ => s.green x : Rel n)
  blue : bit raw 244 = (fun x _ _ => s.blue x : Rel n)
  reject : bit raw 246 = (fun _ _ _ => s.reject : Rel n)
  rg : bit raw 248 = (fun x _ _ => s.rg x : Rel n)
  rb : bit raw 249 = (fun x _ _ => s.rb x : Rel n)
  gb : bit raw 250 = (fun x _ _ => s.gb x : Rel n)

end PEqualNP.Outside.L7485

namespace PEqualNP.Outside.L7485
open PEqualNP.UniformTemplate State

variable {n m : ℕ} {raw : List ℕ} {s : State n m}

-- Each numbered lemma interprets one rule at its one-based register index.
lemma gateEq {j r} (h : template[j]? = some r) (he : Earlier j r) (hv : Valid r) :
    bit (UniformTemplate.round n 3 m template raw) (j+1) =
      meaning (n := n) m (bit raw) (bit (UniformTemplate.round n 3 m template raw)) r := by
  funext x y z
  exact propext (ruleSem h he hv x y z)

lemma read1 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 1 = (fun x _ _ => s.cursor x : Rel n) := by
  apply Eq.trans (gateEq (j := 0) (r := .prev 37) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  exact h.cursor

lemma read2 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 2 = (fun x y _ => s.joined x y : Rel n) := by
  apply Eq.trans (gateEq (j := 1) (r := .prev 60) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  exact h.joined

lemma read3 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 3 = (fun x y _ => s.edge x y : Rel n) := by
  apply Eq.trans (gateEq (j := 2) (r := .prev 66) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  exact h.edge

lemma read4 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 4 = (fun _ _ _ => s.dirty : Rel n) := by
  apply Eq.trans (gateEq (j := 3) (r := .prev 83) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  exact h.dirty

lemma read5 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 5 = (fun _ _ _ => s.ready : Rel n) := by
  apply Eq.trans (gateEq (j := 4) (r := .prev 80) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  exact h.ready

lemma read6 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 6 = (fun x _ _ => s.red x : Rel n) := by
  apply Eq.trans (gateEq (j := 5) (r := .prev 226) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  exact h.red

lemma read7 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 7 = (fun x _ _ => s.green x : Rel n) := by
  apply Eq.trans (gateEq (j := 6) (r := .prev 236) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  exact h.green

lemma read8 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 8 = (fun x _ _ => s.blue x : Rel n) := by
  apply Eq.trans (gateEq (j := 7) (r := .prev 244) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  exact h.blue

lemma read9 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 9 = (fun _ _ _ => s.reject : Rel n) := by
  apply Eq.trans (gateEq (j := 8) (r := .prev 246) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  exact h.reject

lemma read10 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 10 = (fun x _ _ => s.rg x : Rel n) := by
  apply Eq.trans (gateEq (j := 9) (r := .prev 248) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  exact h.rg

lemma read11 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 11 = (fun x _ _ => s.rb x : Rel n) := by
  apply Eq.trans (gateEq (j := 10) (r := .prev 249) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  exact h.rb

lemma read12 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 12 = (fun x _ _ => s.gb x : Rel n) := by
  apply Eq.trans (gateEq (j := 11) (r := .prev 250) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  exact h.gb

lemma read13 :
    bit (UniformTemplate.round n 3 m template raw) 13 = (fun x y _ => x = y : Rel n) := by
  apply Eq.trans (gateEq (j := 12) (r := .eq 1 2) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, coord]

lemma read14 :
    bit (UniformTemplate.round n 3 m template raw) 14 = (fun x _ z => x = z : Rel n) := by
  apply Eq.trans (gateEq (j := 13) (r := .eq 1 3) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, coord]

lemma read15 :
    bit (UniformTemplate.round n 3 m template raw) 15 = (fun _ y z => y = z : Rel n) := by
  apply Eq.trans (gateEq (j := 14) (r := .eq 2 3) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, coord]

lemma read16 :
    bit (UniformTemplate.round n 3 m template raw) 16 = (fun x y _ => y < x : Rel n) := by
  apply Eq.trans (gateEq (j := 15) (r := .lt 2 1) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, coord]

lemma read17 :
    bit (UniformTemplate.round n 3 m template raw) 17 = (fun x y _ => adj m x y = true : Rel n) := by
  apply Eq.trans (gateEq (j := 16) (r := .E 1 2) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, coord]

lemma read18 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 18 = (fun x y _ => s.baseQ x y : Rel n) := by
  apply Eq.trans (gateEq (j := 17) (r := .or 2 13) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read2 h, read13, State.baseQ]

lemma read19 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 19 = (fun x y _ => s.baseE x y : Rel n) := by
  apply Eq.trans (gateEq (j := 18) (r := .or 3 17) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read3 h, read17, State.baseE]

lemma read20 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 20 = (fun _ _ _ => ∃ u, s.cursor u : Rel n) := by
  apply Eq.trans (gateEq (j := 19) (r := .ex 1 1) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read1 h]

lemma read21 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 21 = (fun x y _ => (x = y) ∧ s.cursor x : Rel n) := by
  apply Eq.trans (gateEq (j := 20) (r := .and 13 1) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read13, read1 h]

lemma read22 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 22 = (fun _ y _ => s.cursor y : Rel n) := by
  apply Eq.trans (gateEq (j := 21) (r := .ex 1 21) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read21 h]

lemma read23 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 23 = (fun x y _ => s.cursor y ∧ (y < x) : Rel n) := by
  apply Eq.trans (gateEq (j := 22) (r := .and 22 16) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read22 h, read16]

lemma read24 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 24 = (fun x _ _ => s.later x : Rel n) := by
  apply Eq.trans (gateEq (j := 23) (r := .ex 2 23) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read23 h, State.later]

lemma read25 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 25 = (fun _ _ _ => s.hasLater : Rel n) := by
  apply Eq.trans (gateEq (j := 24) (r := .ex 1 24) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read24 h, State.hasLater]

lemma read26 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 26 = (fun _ _ _ => ¬s.hasLater : Rel n) := by
  apply Eq.trans (gateEq (j := 25) (r := .not 25) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read25 h]

lemma read27 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 27 = (fun x _ _ => s.eligible x : Rel n) := by
  apply Eq.trans (gateEq (j := 26) (r := .or 24 26) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read24 h, read26 h, State.eligible]

lemma read28 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 28 = (fun x y _ => (x = y) ∧ s.eligible x : Rel n) := by
  apply Eq.trans (gateEq (j := 27) (r := .and 13 27) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read13, read27 h]

lemma read29 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 29 = (fun _ y _ => s.eligible y : Rel n) := by
  apply Eq.trans (gateEq (j := 28) (r := .ex 1 28) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read28 h]

lemma read30 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 30 = (fun x y _ => s.eligible y ∧ (y < x) : Rel n) := by
  apply Eq.trans (gateEq (j := 29) (r := .and 29 16) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read29 h, read16]

lemma read31 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 31 = (fun x _ _ => ∃ u, s.eligible u ∧ (u < x) : Rel n) := by
  apply Eq.trans (gateEq (j := 30) (r := .ex 2 30) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read30 h]

lemma read32 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 32 = (fun x _ _ => ¬(∃ u, s.eligible u ∧ (u < x)) : Rel n) := by
  apply Eq.trans (gateEq (j := 31) (r := .not 31) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read31 h]

lemma read33 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 33 = (fun x _ _ => s.pivot x : Rel n) := by
  apply Eq.trans (gateEq (j := 32) (r := .and 27 32) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read27 h, read32 h, State.pivot]

lemma read34 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 34 = (fun x _ _ => s.ready ∧ s.cursor x : Rel n) := by
  apply Eq.trans (gateEq (j := 33) (r := .and 5 1) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read5 h, read1 h]

lemma read35 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 35 = (fun _ _ _ => ¬s.ready : Rel n) := by
  apply Eq.trans (gateEq (j := 34) (r := .not 5) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read5 h]

lemma read36 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 36 = (fun x _ _ => (¬s.ready) ∧ s.pivot x : Rel n) := by
  apply Eq.trans (gateEq (j := 35) (r := .and 35 33) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read35 h, read33 h]

lemma read37 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 37 = (fun x _ _ => s.nextCursor x : Rel n) := by
  apply Eq.trans (gateEq (j := 36) (r := .or 34 36) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read34 h, read36 h, State.nextCursor]

lemma read38 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 38 = (fun x y _ => s.pivot x ∧ s.baseE x y : Rel n) := by
  apply Eq.trans (gateEq (j := 37) (r := .and 33 19) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read33 h, read19 h]

lemma read39 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 39 = (fun _ y _ => s.touchesPivot y : Rel n) := by
  apply Eq.trans (gateEq (j := 38) (r := .ex 1 38) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read38 h, State.touchesPivot]

lemma read40 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 40 = (fun x y _ => (x = y) ∧ s.touchesPivot y : Rel n) := by
  apply Eq.trans (gateEq (j := 39) (r := .and 13 39) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read13, read39 h]

lemma read41 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 41 = (fun x _ _ => s.touchesPivot x : Rel n) := by
  apply Eq.trans (gateEq (j := 40) (r := .ex 2 40) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read40 h]

lemma read42 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 42 = (fun _ y z => (y = z) ∧ s.touchesPivot y : Rel n) := by
  apply Eq.trans (gateEq (j := 41) (r := .and 15 39) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read15, read39 h]

lemma read43 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 43 = (fun _ _ z => s.touchesPivot z : Rel n) := by
  apply Eq.trans (gateEq (j := 42) (r := .ex 2 42) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read42 h]

lemma read44 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 44 = (fun x y z => (y = z) ∧ s.baseQ x y : Rel n) := by
  apply Eq.trans (gateEq (j := 43) (r := .and 15 18) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read15, read18 h]

lemma read45 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 45 = (fun x _ z => s.baseQ x z : Rel n) := by
  apply Eq.trans (gateEq (j := 44) (r := .ex 2 44) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read44 h]

lemma read46 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 46 = (fun x y z => (x = z) ∧ s.baseQ x y : Rel n) := by
  apply Eq.trans (gateEq (j := 45) (r := .and 14 18) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read14, read18 h]

lemma read47 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 47 = (fun _ y z => s.baseQ z y : Rel n) := by
  apply Eq.trans (gateEq (j := 46) (r := .ex 1 46) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read46 h]

lemma read48 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 48 = (fun x y z => (y = z) ∧ s.baseE x y : Rel n) := by
  apply Eq.trans (gateEq (j := 47) (r := .and 15 19) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read15, read19 h]

lemma read49 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 49 = (fun x _ z => s.baseE x z : Rel n) := by
  apply Eq.trans (gateEq (j := 48) (r := .ex 2 48) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read48 h]

lemma read50 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 50 = (fun x y z => (x = z) ∧ s.baseE x y : Rel n) := by
  apply Eq.trans (gateEq (j := 49) (r := .and 14 19) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read14, read19 h]

lemma read51 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 51 = (fun _ y z => s.baseE z y : Rel n) := by
  apply Eq.trans (gateEq (j := 50) (r := .ex 1 50) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read50 h]

lemma read52 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 52 = (fun x y z => s.baseQ x z ∧ s.baseQ z y : Rel n) := by
  apply Eq.trans (gateEq (j := 51) (r := .and 45 47) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read45 h, read47 h]

lemma read53 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 53 = (fun x y _ => ∃ u, s.baseQ x u ∧ s.baseQ u y : Rel n) := by
  apply Eq.trans (gateEq (j := 52) (r := .ex 3 52) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read52 h]

lemma read54 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 54 = (fun x y z => s.baseE x z ∧ s.baseE z y : Rel n) := by
  apply Eq.trans (gateEq (j := 53) (r := .and 49 51) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read49 h, read51 h]

lemma read55 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 55 = (fun x y z => s.touchesPivot z ∧ (s.baseE x z ∧ s.baseE z y) : Rel n) := by
  apply Eq.trans (gateEq (j := 54) (r := .and 43 54) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read43 h, read54 h]

lemma read56 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 56 = (fun x y _ => ∃ u, s.touchesPivot u ∧ (s.baseE x u ∧ s.baseE u y) : Rel n) := by
  apply Eq.trans (gateEq (j := 55) (r := .ex 3 55) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read55 h]

lemma read57 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 57 = (fun x y _ => s.touchesPivot x ∧ s.touchesPivot y : Rel n) := by
  apply Eq.trans (gateEq (j := 56) (r := .and 41 39) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read41 h, read39 h]

lemma read58 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 58 = (fun x y _ => (s.touchesPivot x ∧ s.touchesPivot y) ∧ (∃ u, s.touchesPivot u ∧ (s.baseE x u ∧ s.baseE u y)) : Rel n) := by
  apply Eq.trans (gateEq (j := 57) (r := .and 57 56) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read57 h, read56 h]

lemma read59 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 59 = (fun x y _ => (∃ u, s.baseQ x u ∧ s.baseQ u y) ∨ ((s.touchesPivot x ∧ s.touchesPivot y) ∧ (∃ u, s.touchesPivot u ∧ (s.baseE x u ∧ s.baseE u y))) : Rel n) := by
  apply Eq.trans (gateEq (j := 58) (r := .or 53 58) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read53 h, read58 h]

lemma read60 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 60 = (fun x y _ => s.nextQ x y : Rel n) := by
  apply Eq.trans (gateEq (j := 59) (r := .or 18 59) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read18 h, read59 h, State.nextQ, extendQ, State.touchesPivot]

lemma read61 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 61 = (fun x y z => s.baseQ x z ∧ s.baseE z y : Rel n) := by
  apply Eq.trans (gateEq (j := 60) (r := .and 45 51) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read45 h, read51 h]

lemma read62 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 62 = (fun x y _ => ∃ u, s.baseQ x u ∧ s.baseE u y : Rel n) := by
  apply Eq.trans (gateEq (j := 61) (r := .ex 3 61) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read61 h]

lemma read63 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 63 = (fun x y z => s.baseE x z ∧ s.baseQ z y : Rel n) := by
  apply Eq.trans (gateEq (j := 62) (r := .and 49 47) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read49 h, read47 h]

lemma read64 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 64 = (fun x y _ => ∃ u, s.baseE x u ∧ s.baseQ u y : Rel n) := by
  apply Eq.trans (gateEq (j := 63) (r := .ex 3 63) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read63 h]

lemma read65 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 65 = (fun x y _ => (∃ u, s.baseQ x u ∧ s.baseE u y) ∨ (∃ u, s.baseE x u ∧ s.baseQ u y) : Rel n) := by
  apply Eq.trans (gateEq (j := 64) (r := .or 62 64) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read62 h, read64 h]

lemma read66 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 66 = (fun x y _ => s.nextE x y : Rel n) := by
  apply Eq.trans (gateEq (j := 65) (r := .or 19 65) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read19 h, read65 h, State.nextE, extendE]

lemma read67 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 67 = (fun x y _ => ¬s.joined x y : Rel n) := by
  apply Eq.trans (gateEq (j := 66) (r := .not 2) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read2 h]

lemma read68 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 68 = (fun x y _ => s.nextQ x y ∧ (¬s.joined x y) : Rel n) := by
  apply Eq.trans (gateEq (j := 67) (r := .and 60 67) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read60 h, read67 h]

lemma read69 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 69 = (fun _ y _ => ∃ u, s.nextQ u y ∧ (¬s.joined u y) : Rel n) := by
  apply Eq.trans (gateEq (j := 68) (r := .ex 1 68) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read68 h]

lemma read70 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 70 = (fun _ _ _ => ∃ v, ∃ u, s.nextQ u v ∧ (¬s.joined u v) : Rel n) := by
  apply Eq.trans (gateEq (j := 69) (r := .ex 2 69) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read69 h]

lemma read71 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 71 = (fun x y _ => ¬s.edge x y : Rel n) := by
  apply Eq.trans (gateEq (j := 70) (r := .not 3) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read3 h]

lemma read72 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 72 = (fun x y _ => s.nextE x y ∧ (¬s.edge x y) : Rel n) := by
  apply Eq.trans (gateEq (j := 71) (r := .and 66 71) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read66 h, read71 h]

lemma read73 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 73 = (fun _ y _ => ∃ u, s.nextE u y ∧ (¬s.edge u y) : Rel n) := by
  apply Eq.trans (gateEq (j := 72) (r := .ex 1 72) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read72 h]

lemma read74 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 74 = (fun _ _ _ => ∃ v, ∃ u, s.nextE u v ∧ (¬s.edge u v) : Rel n) := by
  apply Eq.trans (gateEq (j := 73) (r := .ex 2 73) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read73 h]

lemma read75 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 75 = (fun _ _ _ => s.grew : Rel n) := by
  apply Eq.trans (gateEq (j := 74) (r := .or 70 74) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read70 h, read74 h, State.grew]

lemma read76 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 76 = (fun _ _ _ => s.changed : Rel n) := by
  apply Eq.trans (gateEq (j := 75) (r := .or 4 75) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read4 h, read75 h, State.changed]

lemma read77 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 77 = (fun _ _ _ => (∃ u, s.cursor u) ∧ (¬s.hasLater) : Rel n) := by
  apply Eq.trans (gateEq (j := 76) (r := .and 20 26) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read20 h, read26 h]

lemma read78 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 78 = (fun _ _ _ => ¬s.changed : Rel n) := by
  apply Eq.trans (gateEq (j := 77) (r := .not 76) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read76 h]

lemma read79 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 79 = (fun _ _ _ => ((∃ u, s.cursor u) ∧ (¬s.hasLater)) ∧ (¬s.changed) : Rel n) := by
  apply Eq.trans (gateEq (j := 78) (r := .and 77 78) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read77 h, read78 h]

lemma read80 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 80 = (fun _ _ _ => s.nextReady : Rel n) := by
  apply Eq.trans (gateEq (j := 79) (r := .or 5 79) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read5 h, read79 h, State.nextReady]

lemma read81 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 81 = (fun _ _ _ => ¬s.nextReady : Rel n) := by
  apply Eq.trans (gateEq (j := 80) (r := .not 80) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read80 h]

lemma read82 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 82 = (fun _ _ _ => (¬s.nextReady) ∧ s.hasLater : Rel n) := by
  apply Eq.trans (gateEq (j := 81) (r := .and 81 25) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read81 h, read25 h]

lemma read83 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 83 = (fun _ _ _ => s.nextDirty : Rel n) := by
  apply Eq.trans (gateEq (j := 82) (r := .and 82 76) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read82 h, read76 h, State.nextDirty]

lemma read84 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 84 = (fun x y _ => (x = y) ∧ s.nextE x y : Rel n) := by
  apply Eq.trans (gateEq (j := 83) (r := .and 13 66) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read13, read66 h]

lemma read85 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 85 = (fun _ y _ => s.nextE y y : Rel n) := by
  apply Eq.trans (gateEq (j := 84) (r := .ex 1 84) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read84 h]

lemma read86 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 86 = (fun _ _ _ => s.looped : Rel n) := by
  apply Eq.trans (gateEq (j := 85) (r := .ex 2 85) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read85 h, State.looped]

lemma read87 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 87 = (fun _ _ _ => ¬s.looped : Rel n) := by
  apply Eq.trans (gateEq (j := 86) (r := .not 86) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read86 h]

lemma read88 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 88 = (fun _ _ _ => ¬s.reject : Rel n) := by
  apply Eq.trans (gateEq (j := 87) (r := .not 9) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read9 h]

lemma read89 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 89 = (fun _ _ _ => (¬s.looped) ∧ (¬s.reject) : Rel n) := by
  apply Eq.trans (gateEq (j := 88) (r := .and 87 88) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read87 h, read88 h]

lemma read90 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 90 = (fun _ _ _ => s.active : Rel n) := by
  apply Eq.trans (gateEq (j := 89) (r := .and 5 89) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read5 h, read89 h, State.active]

lemma read91 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 91 = (fun x _ _ => s.red x ∨ s.green x : Rel n) := by
  apply Eq.trans (gateEq (j := 90) (r := .or 6 7) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read6 h, read7 h]

lemma read92 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 92 = (fun x _ _ => s.red x ∨ s.blue x : Rel n) := by
  apply Eq.trans (gateEq (j := 91) (r := .or 6 8) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read6 h, read8 h]

lemma read93 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 93 = (fun x _ _ => s.green x ∨ s.blue x : Rel n) := by
  apply Eq.trans (gateEq (j := 92) (r := .or 7 8) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read7 h, read8 h]

lemma read94 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 94 = (fun x _ _ => (s.red x ∨ s.green x) ∨ s.blue x : Rel n) := by
  apply Eq.trans (gateEq (j := 93) (r := .or 91 8) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read91 h, read8 h]

lemma read95 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 95 = (fun x _ _ => s.free x : Rel n) := by
  apply Eq.trans (gateEq (j := 94) (r := .not 94) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read94 h, State.free]

lemma read96 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 96 = (fun x y _ => (x = y) ∧ s.red x : Rel n) := by
  apply Eq.trans (gateEq (j := 95) (r := .and 13 6) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read13, read6 h]

lemma read97 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 97 = (fun _ y _ => s.red y : Rel n) := by
  apply Eq.trans (gateEq (j := 96) (r := .ex 1 96) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read96 h]

lemma read98 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 98 = (fun x y _ => s.nextE x y ∧ s.red y : Rel n) := by
  apply Eq.trans (gateEq (j := 97) (r := .and 66 97) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read66 h, read97 h]

lemma read99 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 99 = (fun x _ _ => s.seesR x : Rel n) := by
  apply Eq.trans (gateEq (j := 98) (r := .ex 2 98) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read98 h, State.seesR]

lemma read100 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 100 = (fun x y _ => (x = y) ∧ s.green x : Rel n) := by
  apply Eq.trans (gateEq (j := 99) (r := .and 13 7) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read13, read7 h]

lemma read101 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 101 = (fun _ y _ => s.green y : Rel n) := by
  apply Eq.trans (gateEq (j := 100) (r := .ex 1 100) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read100 h]

lemma read102 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 102 = (fun x y _ => s.nextE x y ∧ s.green y : Rel n) := by
  apply Eq.trans (gateEq (j := 101) (r := .and 66 101) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read66 h, read101 h]

lemma read103 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 103 = (fun x _ _ => s.seesG x : Rel n) := by
  apply Eq.trans (gateEq (j := 102) (r := .ex 2 102) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read102 h, State.seesG]

lemma read104 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 104 = (fun x y _ => (x = y) ∧ s.blue x : Rel n) := by
  apply Eq.trans (gateEq (j := 103) (r := .and 13 8) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read13, read8 h]

lemma read105 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 105 = (fun _ y _ => s.blue y : Rel n) := by
  apply Eq.trans (gateEq (j := 104) (r := .ex 1 104) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read104 h]

lemma read106 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 106 = (fun x y _ => s.nextE x y ∧ s.blue y : Rel n) := by
  apply Eq.trans (gateEq (j := 105) (r := .and 66 105) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read66 h, read105 h]

lemma read107 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 107 = (fun x _ _ => s.seesB x : Rel n) := by
  apply Eq.trans (gateEq (j := 106) (r := .ex 2 106) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read106 h, State.seesB]

lemma read108 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 108 = (fun x _ _ => s.seesR x ∧ s.seesG x : Rel n) := by
  apply Eq.trans (gateEq (j := 107) (r := .and 99 103) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read99 h, read103 h]

lemma read109 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 109 = (fun x _ _ => s.seesR x ∧ s.seesB x : Rel n) := by
  apply Eq.trans (gateEq (j := 108) (r := .and 99 107) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read99 h, read107 h]

lemma read110 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 110 = (fun x _ _ => s.seesG x ∧ s.seesB x : Rel n) := by
  apply Eq.trans (gateEq (j := 109) (r := .and 103 107) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read103 h, read107 h]

lemma read111 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 111 = (fun x _ _ => s.full x : Rel n) := by
  apply Eq.trans (gateEq (j := 110) (r := .and 108 107) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read108 h, read107 h, State.full]

lemma read112 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 112 = (fun x _ _ => s.free x ∧ s.full x : Rel n) := by
  apply Eq.trans (gateEq (j := 111) (r := .and 95 111) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read95 h, read111 h]

lemma read113 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 113 = (fun x _ _ => (s.seesR x ∧ s.seesG x) ∨ (s.seesR x ∧ s.seesB x) : Rel n) := by
  apply Eq.trans (gateEq (j := 112) (r := .or 108 109) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read108 h, read109 h]

lemma read114 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 114 = (fun x _ _ => ((s.seesR x ∧ s.seesG x) ∨ (s.seesR x ∧ s.seesB x)) ∨ (s.seesG x ∧ s.seesB x) : Rel n) := by
  apply Eq.trans (gateEq (j := 113) (r := .or 113 110) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read113 h, read110 h]

lemma read115 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 115 = (fun x _ _ => s.free x ∧ (((s.seesR x ∧ s.seesG x) ∨ (s.seesR x ∧ s.seesB x)) ∨ (s.seesG x ∧ s.seesB x)) : Rel n) := by
  apply Eq.trans (gateEq (j := 114) (r := .and 95 114) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read95 h, read114 h]

lemma read116 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 116 = (fun x _ _ => s.seesR x ∨ s.seesG x : Rel n) := by
  apply Eq.trans (gateEq (j := 115) (r := .or 99 103) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read99 h, read103 h]

lemma read117 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 117 = (fun x _ _ => (s.seesR x ∨ s.seesG x) ∨ s.seesB x : Rel n) := by
  apply Eq.trans (gateEq (j := 116) (r := .or 116 107) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read116 h, read107 h]

lemma read118 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 118 = (fun x _ _ => s.free x ∧ ((s.seesR x ∨ s.seesG x) ∨ s.seesB x) : Rel n) := by
  apply Eq.trans (gateEq (j := 117) (r := .and 95 117) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read95 h, read117 h]

lemma read119 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 119 = (fun _ _ _ => ∃ u, s.free u ∧ s.full u : Rel n) := by
  apply Eq.trans (gateEq (j := 118) (r := .ex 1 112) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read112 h]

lemma read120 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 120 = (fun _ _ _ => ∃ u, s.free u ∧ (((s.seesR u ∧ s.seesG u) ∨ (s.seesR u ∧ s.seesB u)) ∨ (s.seesG u ∧ s.seesB u)) : Rel n) := by
  apply Eq.trans (gateEq (j := 119) (r := .ex 1 115) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read115 h]

lemma read121 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 121 = (fun _ _ _ => ∃ u, s.free u ∧ ((s.seesR u ∨ s.seesG u) ∨ s.seesB u) : Rel n) := by
  apply Eq.trans (gateEq (j := 120) (r := .ex 1 118) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read118 h]

lemma read122 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 122 = (fun _ _ _ => ¬(∃ u, s.free u ∧ s.full u) : Rel n) := by
  apply Eq.trans (gateEq (j := 121) (r := .not 119) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read119 h]

lemma read123 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 123 = (fun x _ _ => (¬(∃ u, s.free u ∧ s.full u)) ∧ (s.free x ∧ (((s.seesR x ∧ s.seesG x) ∨ (s.seesR x ∧ s.seesB x)) ∨ (s.seesG x ∧ s.seesB x))) : Rel n) := by
  apply Eq.trans (gateEq (j := 122) (r := .and 122 115) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read122 h, read115 h]

lemma read124 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 124 = (fun x _ _ => (s.free x ∧ s.full x) ∨ ((¬(∃ u, s.free u ∧ s.full u)) ∧ (s.free x ∧ (((s.seesR x ∧ s.seesG x) ∨ (s.seesR x ∧ s.seesB x)) ∨ (s.seesG x ∧ s.seesB x)))) : Rel n) := by
  apply Eq.trans (gateEq (j := 123) (r := .or 112 123) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read112 h, read123 h]

lemma read125 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 125 = (fun _ _ _ => ¬(∃ u, s.free u ∧ (((s.seesR u ∧ s.seesG u) ∨ (s.seesR u ∧ s.seesB u)) ∨ (s.seesG u ∧ s.seesB u))) : Rel n) := by
  apply Eq.trans (gateEq (j := 124) (r := .not 120) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read120 h]

lemma read126 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 126 = (fun x _ _ => (¬(∃ u, s.free u ∧ (((s.seesR u ∧ s.seesG u) ∨ (s.seesR u ∧ s.seesB u)) ∨ (s.seesG u ∧ s.seesB u)))) ∧ (s.free x ∧ ((s.seesR x ∨ s.seesG x) ∨ s.seesB x)) : Rel n) := by
  apply Eq.trans (gateEq (j := 125) (r := .and 125 118) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read125 h, read118 h]

lemma read127 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 127 = (fun _ _ _ => ¬(∃ u, s.free u ∧ ((s.seesR u ∨ s.seesG u) ∨ s.seesB u)) : Rel n) := by
  apply Eq.trans (gateEq (j := 126) (r := .not 121) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read121 h]

lemma read128 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 128 = (fun x _ _ => (¬(∃ u, s.free u ∧ ((s.seesR u ∨ s.seesG u) ∨ s.seesB u))) ∧ s.free x : Rel n) := by
  apply Eq.trans (gateEq (j := 127) (r := .and 127 95) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read127 h, read95 h]

lemma read129 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 129 = (fun x _ _ => ((¬(∃ u, s.free u ∧ (((s.seesR u ∧ s.seesG u) ∨ (s.seesR u ∧ s.seesB u)) ∨ (s.seesG u ∧ s.seesB u)))) ∧ (s.free x ∧ ((s.seesR x ∨ s.seesG x) ∨ s.seesB x))) ∨ ((¬(∃ u, s.free u ∧ ((s.seesR u ∨ s.seesG u) ∨ s.seesB u))) ∧ s.free x) : Rel n) := by
  apply Eq.trans (gateEq (j := 128) (r := .or 126 128) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read126 h, read128 h]

lemma read130 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 130 = (fun x _ _ => s.priority x : Rel n) := by
  apply Eq.trans (gateEq (j := 129) (r := .or 124 129) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read124 h, read129 h, State.priority]

lemma read131 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 131 = (fun x y _ => (x = y) ∧ s.priority x : Rel n) := by
  apply Eq.trans (gateEq (j := 130) (r := .and 13 130) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read13, read130 h]

lemma read132 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 132 = (fun _ y _ => s.priority y : Rel n) := by
  apply Eq.trans (gateEq (j := 131) (r := .ex 1 131) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read131 h]

lemma read133 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 133 = (fun x y _ => s.priority y ∧ (y < x) : Rel n) := by
  apply Eq.trans (gateEq (j := 132) (r := .and 132 16) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read132 h, read16]

lemma read134 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 134 = (fun x _ _ => ∃ u, s.priority u ∧ (u < x) : Rel n) := by
  apply Eq.trans (gateEq (j := 133) (r := .ex 2 133) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read133 h]

lemma read135 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 135 = (fun x _ _ => ¬(∃ u, s.priority u ∧ (u < x)) : Rel n) := by
  apply Eq.trans (gateEq (j := 134) (r := .not 134) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read134 h]

lemma read136 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 136 = (fun x _ _ => s.leastPriority x : Rel n) := by
  apply Eq.trans (gateEq (j := 135) (r := .and 130 135) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read130 h, read135 h, State.leastPriority]

lemma read137 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 137 = (fun x _ _ => s.chosen x : Rel n) := by
  apply Eq.trans (gateEq (j := 136) (r := .and 90 136) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read90 h, read136 h, State.chosen]

lemma read138 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 138 = (fun x y _ => (x = y) ∧ s.chosen x : Rel n) := by
  apply Eq.trans (gateEq (j := 137) (r := .and 13 137) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read13, read137 h]

lemma read139 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 139 = (fun _ y _ => s.chosen y : Rel n) := by
  apply Eq.trans (gateEq (j := 138) (r := .ex 1 138) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read138 h]

lemma read140 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 140 = (fun x y _ => s.nextQ x y ∧ s.chosen y : Rel n) := by
  apply Eq.trans (gateEq (j := 139) (r := .and 60 139) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read60 h, read139 h]

lemma read141 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 141 = (fun x _ _ => s.group x : Rel n) := by
  apply Eq.trans (gateEq (j := 140) (r := .ex 2 140) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read140 h, State.group]

lemma read142 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 142 = (fun x _ _ => ¬s.seesR x : Rel n) := by
  apply Eq.trans (gateEq (j := 141) (r := .not 99) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read99 h]

lemma read143 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 143 = (fun x _ _ => s.addR x : Rel n) := by
  apply Eq.trans (gateEq (j := 142) (r := .and 141 142) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read141 h, read142 h, State.addR]

lemma read144 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 144 = (fun x _ _ => ¬s.seesG x : Rel n) := by
  apply Eq.trans (gateEq (j := 143) (r := .not 103) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read103 h]

lemma read145 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 145 = (fun x _ _ => s.seesR x ∧ (¬s.seesG x) : Rel n) := by
  apply Eq.trans (gateEq (j := 144) (r := .and 99 144) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read99 h, read144 h]

lemma read146 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 146 = (fun x _ _ => s.addG x : Rel n) := by
  apply Eq.trans (gateEq (j := 145) (r := .and 141 145) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read141 h, read145 h, State.addG]

lemma read147 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 147 = (fun x _ _ => ¬s.seesB x : Rel n) := by
  apply Eq.trans (gateEq (j := 146) (r := .not 107) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read107 h]

lemma read148 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 148 = (fun x _ _ => (s.seesR x ∧ s.seesG x) ∧ (¬s.seesB x) : Rel n) := by
  apply Eq.trans (gateEq (j := 147) (r := .and 108 147) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read108 h, read147 h]

lemma read149 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 149 = (fun x _ _ => s.addB x : Rel n) := by
  apply Eq.trans (gateEq (j := 148) (r := .and 141 148) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read141 h, read148 h, State.addB]

lemma read150 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 150 = (fun x _ _ => s.hard x : Rel n) := by
  apply Eq.trans (gateEq (j := 149) (r := .and 141 111) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read141 h, read111 h, State.hard]

lemma read151 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 151 = (fun _ _ _ => s.repairing : Rel n) := by
  apply Eq.trans (gateEq (j := 150) (r := .ex 1 150) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read150 h, State.repairing]

lemma read152 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 152 = (fun x y _ => (x = y) ∧ s.hard x : Rel n) := by
  apply Eq.trans (gateEq (j := 151) (r := .and 13 150) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read13, read150 h]

lemma read153 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 153 = (fun _ y _ => s.hard y : Rel n) := by
  apply Eq.trans (gateEq (j := 152) (r := .ex 1 152) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read152 h]

lemma read154 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 154 = (fun x y _ => s.nextE x y ∧ s.hard y : Rel n) := by
  apply Eq.trans (gateEq (j := 153) (r := .and 66 153) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read66 h, read153 h]

lemma read155 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 155 = (fun x _ _ => s.fringe x : Rel n) := by
  apply Eq.trans (gateEq (j := 154) (r := .ex 2 154) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read154 h, State.fringe]

lemma read156 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 156 = (fun x _ _ => s.seedR x : Rel n) := by
  apply Eq.trans (gateEq (j := 155) (r := .and 155 6) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read155 h, read6 h, State.seedR]

lemma read157 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 157 = (fun x _ _ => s.seedG x : Rel n) := by
  apply Eq.trans (gateEq (j := 156) (r := .and 155 7) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read155 h, read7 h, State.seedG]

lemma read158 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 158 = (fun x _ _ => s.seedB x : Rel n) := by
  apply Eq.trans (gateEq (j := 157) (r := .and 155 8) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read155 h, read8 h, State.seedB]

lemma read159 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 159 = (fun x _ _ => s.rg x ∨ s.seedR x : Rel n) := by
  apply Eq.trans (gateEq (j := 158) (r := .or 10 156) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read10 h, read156 h]

lemma read160 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 160 = (fun x y _ => (x = y) ∧ s.rg x : Rel n) := by
  apply Eq.trans (gateEq (j := 159) (r := .and 13 10) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read13, read10 h]

lemma read161 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 161 = (fun _ y _ => s.rg y : Rel n) := by
  apply Eq.trans (gateEq (j := 160) (r := .ex 1 160) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read160 h]

lemma read162 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 162 = (fun x y _ => s.nextE x y ∧ s.rg y : Rel n) := by
  apply Eq.trans (gateEq (j := 161) (r := .and 66 161) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read66 h, read161 h]

lemma read163 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 163 = (fun x _ _ => ∃ u, s.nextE x u ∧ s.rg u : Rel n) := by
  apply Eq.trans (gateEq (j := 162) (r := .ex 2 162) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read162 h]

lemma read164 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 164 = (fun x _ _ => (s.red x ∨ s.green x) ∧ (∃ u, s.nextE x u ∧ s.rg u) : Rel n) := by
  apply Eq.trans (gateEq (j := 163) (r := .and 91 163) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read91 h, read163 h]

lemma read165 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 165 = (fun x _ _ => s.spreadRG x : Rel n) := by
  apply Eq.trans (gateEq (j := 164) (r := .or 159 164) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read159 h, read164 h, State.spreadRG]

lemma read166 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 166 = (fun x _ _ => ¬s.rg x : Rel n) := by
  apply Eq.trans (gateEq (j := 165) (r := .not 10) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read10 h]

lemma read167 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 167 = (fun x _ _ => s.spreadRG x ∧ (¬s.rg x) : Rel n) := by
  apply Eq.trans (gateEq (j := 166) (r := .and 165 166) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read165 h, read166 h]

lemma read168 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 168 = (fun _ _ _ => ∃ u, s.spreadRG u ∧ (¬s.rg u) : Rel n) := by
  apply Eq.trans (gateEq (j := 167) (r := .ex 1 167) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read167 h]

lemma read169 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 169 = (fun x _ _ => s.rb x ∨ s.seedR x : Rel n) := by
  apply Eq.trans (gateEq (j := 168) (r := .or 11 156) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read11 h, read156 h]

lemma read170 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 170 = (fun x y _ => (x = y) ∧ s.rb x : Rel n) := by
  apply Eq.trans (gateEq (j := 169) (r := .and 13 11) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read13, read11 h]

lemma read171 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 171 = (fun _ y _ => s.rb y : Rel n) := by
  apply Eq.trans (gateEq (j := 170) (r := .ex 1 170) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read170 h]

lemma read172 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 172 = (fun x y _ => s.nextE x y ∧ s.rb y : Rel n) := by
  apply Eq.trans (gateEq (j := 171) (r := .and 66 171) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read66 h, read171 h]

lemma read173 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 173 = (fun x _ _ => ∃ u, s.nextE x u ∧ s.rb u : Rel n) := by
  apply Eq.trans (gateEq (j := 172) (r := .ex 2 172) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read172 h]

lemma read174 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 174 = (fun x _ _ => (s.red x ∨ s.blue x) ∧ (∃ u, s.nextE x u ∧ s.rb u) : Rel n) := by
  apply Eq.trans (gateEq (j := 173) (r := .and 92 173) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read92 h, read173 h]

lemma read175 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 175 = (fun x _ _ => s.spreadRB x : Rel n) := by
  apply Eq.trans (gateEq (j := 174) (r := .or 169 174) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read169 h, read174 h, State.spreadRB]

lemma read176 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 176 = (fun x _ _ => ¬s.rb x : Rel n) := by
  apply Eq.trans (gateEq (j := 175) (r := .not 11) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read11 h]

lemma read177 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 177 = (fun x _ _ => s.spreadRB x ∧ (¬s.rb x) : Rel n) := by
  apply Eq.trans (gateEq (j := 176) (r := .and 175 176) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read175 h, read176 h]

lemma read178 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 178 = (fun _ _ _ => ∃ u, s.spreadRB u ∧ (¬s.rb u) : Rel n) := by
  apply Eq.trans (gateEq (j := 177) (r := .ex 1 177) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read177 h]

lemma read179 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 179 = (fun x _ _ => s.gb x ∨ s.seedG x : Rel n) := by
  apply Eq.trans (gateEq (j := 178) (r := .or 12 157) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read12 h, read157 h]

lemma read180 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 180 = (fun x y _ => (x = y) ∧ s.gb x : Rel n) := by
  apply Eq.trans (gateEq (j := 179) (r := .and 13 12) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read13, read12 h]

lemma read181 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 181 = (fun _ y _ => s.gb y : Rel n) := by
  apply Eq.trans (gateEq (j := 180) (r := .ex 1 180) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read180 h]

lemma read182 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 182 = (fun x y _ => s.nextE x y ∧ s.gb y : Rel n) := by
  apply Eq.trans (gateEq (j := 181) (r := .and 66 181) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read66 h, read181 h]

lemma read183 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 183 = (fun x _ _ => ∃ u, s.nextE x u ∧ s.gb u : Rel n) := by
  apply Eq.trans (gateEq (j := 182) (r := .ex 2 182) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read182 h]

lemma read184 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 184 = (fun x _ _ => (s.green x ∨ s.blue x) ∧ (∃ u, s.nextE x u ∧ s.gb u) : Rel n) := by
  apply Eq.trans (gateEq (j := 183) (r := .and 93 183) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read93 h, read183 h]

lemma read185 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 185 = (fun x _ _ => s.spreadGB x : Rel n) := by
  apply Eq.trans (gateEq (j := 184) (r := .or 179 184) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read179 h, read184 h, State.spreadGB]

lemma read186 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 186 = (fun x _ _ => ¬s.gb x : Rel n) := by
  apply Eq.trans (gateEq (j := 185) (r := .not 12) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read12 h]

lemma read187 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 187 = (fun x _ _ => s.spreadGB x ∧ (¬s.gb x) : Rel n) := by
  apply Eq.trans (gateEq (j := 186) (r := .and 185 186) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read185 h, read186 h]

lemma read188 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 188 = (fun _ _ _ => ∃ u, s.spreadGB u ∧ (¬s.gb u) : Rel n) := by
  apply Eq.trans (gateEq (j := 187) (r := .ex 1 187) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read187 h]

lemma read189 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 189 = (fun _ _ _ => (∃ u, s.spreadRG u ∧ (¬s.rg u)) ∨ (∃ u, s.spreadRB u ∧ (¬s.rb u)) : Rel n) := by
  apply Eq.trans (gateEq (j := 188) (r := .or 168 178) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read168 h, read178 h]

lemma read190 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 190 = (fun _ _ _ => s.growing : Rel n) := by
  apply Eq.trans (gateEq (j := 189) (r := .or 189 188) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read189 h, read188 h, State.growing]

lemma read191 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 191 = (fun _ _ _ => ¬s.growing : Rel n) := by
  apply Eq.trans (gateEq (j := 190) (r := .not 190) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read190 h]

lemma read192 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 192 = (fun _ _ _ => s.settled : Rel n) := by
  apply Eq.trans (gateEq (j := 191) (r := .and 151 191) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read151 h, read191 h, State.settled]

lemma read193 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 193 = (fun x _ _ => s.rg x ∧ s.seedG x : Rel n) := by
  apply Eq.trans (gateEq (j := 192) (r := .and 10 157) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read10 h, read157 h]

lemma read194 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 194 = (fun _ _ _ => ∃ u, s.rg u ∧ s.seedG u : Rel n) := by
  apply Eq.trans (gateEq (j := 193) (r := .ex 1 193) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read193 h]

lemma read195 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 195 = (fun _ _ _ => ¬(∃ u, s.rg u ∧ s.seedG u) : Rel n) := by
  apply Eq.trans (gateEq (j := 194) (r := .not 194) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read194 h]

lemma read196 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 196 = (fun _ _ _ => s.useRG : Rel n) := by
  apply Eq.trans (gateEq (j := 195) (r := .and 192 195) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read192 h, read195 h, State.useRG]

lemma read197 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 197 = (fun _ _ _ => ¬s.useRG : Rel n) := by
  apply Eq.trans (gateEq (j := 196) (r := .not 196) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read196 h]

lemma read198 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 198 = (fun _ _ _ => s.settled ∧ (¬s.useRG) : Rel n) := by
  apply Eq.trans (gateEq (j := 197) (r := .and 192 197) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read192 h, read197 h]

lemma read199 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 199 = (fun x _ _ => s.rb x ∧ s.seedB x : Rel n) := by
  apply Eq.trans (gateEq (j := 198) (r := .and 11 158) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read11 h, read158 h]

lemma read200 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 200 = (fun _ _ _ => ∃ u, s.rb u ∧ s.seedB u : Rel n) := by
  apply Eq.trans (gateEq (j := 199) (r := .ex 1 199) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read199 h]

lemma read201 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 201 = (fun _ _ _ => ¬(∃ u, s.rb u ∧ s.seedB u) : Rel n) := by
  apply Eq.trans (gateEq (j := 200) (r := .not 200) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read200 h]

lemma read202 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 202 = (fun _ _ _ => s.useRB : Rel n) := by
  apply Eq.trans (gateEq (j := 201) (r := .and 198 201) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read198 h, read201 h, State.useRB]

lemma read203 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 203 = (fun _ _ _ => ¬s.useRB : Rel n) := by
  apply Eq.trans (gateEq (j := 202) (r := .not 202) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read202 h]

lemma read204 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 204 = (fun _ _ _ => (¬s.useRG) ∧ (¬s.useRB) : Rel n) := by
  apply Eq.trans (gateEq (j := 203) (r := .and 197 203) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read197 h, read203 h]

lemma read205 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 205 = (fun _ _ _ => s.settled ∧ ((¬s.useRG) ∧ (¬s.useRB)) : Rel n) := by
  apply Eq.trans (gateEq (j := 204) (r := .and 192 204) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read192 h, read204 h]

lemma read206 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 206 = (fun x _ _ => s.gb x ∧ s.seedB x : Rel n) := by
  apply Eq.trans (gateEq (j := 205) (r := .and 12 158) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read12 h, read158 h]

lemma read207 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 207 = (fun _ _ _ => ∃ u, s.gb u ∧ s.seedB u : Rel n) := by
  apply Eq.trans (gateEq (j := 206) (r := .ex 1 206) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read206 h]

lemma read208 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 208 = (fun _ _ _ => ¬(∃ u, s.gb u ∧ s.seedB u) : Rel n) := by
  apply Eq.trans (gateEq (j := 207) (r := .not 207) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read207 h]

lemma read209 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 209 = (fun _ _ _ => s.useGB : Rel n) := by
  apply Eq.trans (gateEq (j := 208) (r := .and 205 208) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read205 h, read208 h, State.useGB]

lemma read210 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 210 = (fun _ _ _ => ¬s.useGB : Rel n) := by
  apply Eq.trans (gateEq (j := 209) (r := .not 209) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read209 h]

lemma read211 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 211 = (fun _ _ _ => ((¬s.useRG) ∧ (¬s.useRB)) ∧ (¬s.useGB) : Rel n) := by
  apply Eq.trans (gateEq (j := 210) (r := .and 204 210) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read204 h, read210 h]

lemma read212 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 212 = (fun _ _ _ => s.failed : Rel n) := by
  apply Eq.trans (gateEq (j := 211) (r := .and 192 211) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read192 h, read211 h, State.failed]

lemma read213 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 213 = (fun x _ _ => s.flipRG x : Rel n) := by
  apply Eq.trans (gateEq (j := 212) (r := .and 196 10) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read196 h, read10 h, State.flipRG]

lemma read214 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 214 = (fun x _ _ => s.flipRB x : Rel n) := by
  apply Eq.trans (gateEq (j := 213) (r := .and 202 11) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read202 h, read11 h, State.flipRB]

lemma read215 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 215 = (fun x _ _ => s.flipGB x : Rel n) := by
  apply Eq.trans (gateEq (j := 214) (r := .and 209 12) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read209 h, read12 h, State.flipGB]

lemma read216 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 216 = (fun x _ _ => s.flipRG x ∨ s.flipRB x : Rel n) := by
  apply Eq.trans (gateEq (j := 215) (r := .or 213 214) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read213 h, read214 h]

lemma read217 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 217 = (fun x _ _ => ¬(s.flipRG x ∨ s.flipRB x) : Rel n) := by
  apply Eq.trans (gateEq (j := 216) (r := .not 216) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read216 h]

lemma read218 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 218 = (fun x _ _ => s.red x ∧ (¬(s.flipRG x ∨ s.flipRB x)) : Rel n) := by
  apply Eq.trans (gateEq (j := 217) (r := .and 6 217) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read6 h, read217 h]

lemma read219 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 219 = (fun x _ _ => s.green x ∧ s.flipRG x : Rel n) := by
  apply Eq.trans (gateEq (j := 218) (r := .and 7 213) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read7 h, read213 h]

lemma read220 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 220 = (fun x _ _ => (s.red x ∧ (¬(s.flipRG x ∨ s.flipRB x))) ∨ (s.green x ∧ s.flipRG x) : Rel n) := by
  apply Eq.trans (gateEq (j := 219) (r := .or 218 219) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read218 h, read219 h]

lemma read221 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 221 = (fun x _ _ => s.blue x ∧ s.flipRB x : Rel n) := by
  apply Eq.trans (gateEq (j := 220) (r := .and 8 214) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read8 h, read214 h]

lemma read222 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 222 = (fun x _ _ => ((s.red x ∧ (¬(s.flipRG x ∨ s.flipRB x))) ∨ (s.green x ∧ s.flipRG x)) ∨ (s.blue x ∧ s.flipRB x) : Rel n) := by
  apply Eq.trans (gateEq (j := 221) (r := .or 220 221) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read220 h, read221 h]

lemma read223 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 223 = (fun _ _ _ => s.useRG ∨ s.useRB : Rel n) := by
  apply Eq.trans (gateEq (j := 222) (r := .or 196 202) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read196 h, read202 h]

lemma read224 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 224 = (fun x _ _ => (s.useRG ∨ s.useRB) ∧ s.hard x : Rel n) := by
  apply Eq.trans (gateEq (j := 223) (r := .and 223 150) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read223 h, read150 h]

lemma read225 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 225 = (fun x _ _ => s.addR x ∨ ((s.useRG ∨ s.useRB) ∧ s.hard x) : Rel n) := by
  apply Eq.trans (gateEq (j := 224) (r := .or 143 224) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read143 h, read224 h]

lemma read226 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 226 = (fun x _ _ => s.nextR x : Rel n) := by
  apply Eq.trans (gateEq (j := 225) (r := .or 222 225) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read222 h, read225 h, State.nextR]

lemma read227 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 227 = (fun x _ _ => s.flipRG x ∨ s.flipGB x : Rel n) := by
  apply Eq.trans (gateEq (j := 226) (r := .or 213 215) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read213 h, read215 h]

lemma read228 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 228 = (fun x _ _ => ¬(s.flipRG x ∨ s.flipGB x) : Rel n) := by
  apply Eq.trans (gateEq (j := 227) (r := .not 227) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read227 h]

lemma read229 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 229 = (fun x _ _ => s.green x ∧ (¬(s.flipRG x ∨ s.flipGB x)) : Rel n) := by
  apply Eq.trans (gateEq (j := 228) (r := .and 7 228) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read7 h, read228 h]

lemma read230 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 230 = (fun x _ _ => s.red x ∧ s.flipRG x : Rel n) := by
  apply Eq.trans (gateEq (j := 229) (r := .and 6 213) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read6 h, read213 h]

lemma read231 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 231 = (fun x _ _ => (s.green x ∧ (¬(s.flipRG x ∨ s.flipGB x))) ∨ (s.red x ∧ s.flipRG x) : Rel n) := by
  apply Eq.trans (gateEq (j := 230) (r := .or 229 230) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read229 h, read230 h]

lemma read232 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 232 = (fun x _ _ => s.blue x ∧ s.flipGB x : Rel n) := by
  apply Eq.trans (gateEq (j := 231) (r := .and 8 215) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read8 h, read215 h]

lemma read233 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 233 = (fun x _ _ => ((s.green x ∧ (¬(s.flipRG x ∨ s.flipGB x))) ∨ (s.red x ∧ s.flipRG x)) ∨ (s.blue x ∧ s.flipGB x) : Rel n) := by
  apply Eq.trans (gateEq (j := 232) (r := .or 231 232) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read231 h, read232 h]

lemma read234 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 234 = (fun x _ _ => s.useGB ∧ s.hard x : Rel n) := by
  apply Eq.trans (gateEq (j := 233) (r := .and 209 150) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read209 h, read150 h]

lemma read235 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 235 = (fun x _ _ => s.addG x ∨ (s.useGB ∧ s.hard x) : Rel n) := by
  apply Eq.trans (gateEq (j := 234) (r := .or 146 234) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read146 h, read234 h]

lemma read236 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 236 = (fun x _ _ => s.nextG x : Rel n) := by
  apply Eq.trans (gateEq (j := 235) (r := .or 233 235) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read233 h, read235 h, State.nextG]

lemma read237 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 237 = (fun x _ _ => s.flipRB x ∨ s.flipGB x : Rel n) := by
  apply Eq.trans (gateEq (j := 236) (r := .or 214 215) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read214 h, read215 h]

lemma read238 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 238 = (fun x _ _ => ¬(s.flipRB x ∨ s.flipGB x) : Rel n) := by
  apply Eq.trans (gateEq (j := 237) (r := .not 237) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read237 h]

lemma read239 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 239 = (fun x _ _ => s.blue x ∧ (¬(s.flipRB x ∨ s.flipGB x)) : Rel n) := by
  apply Eq.trans (gateEq (j := 238) (r := .and 8 238) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read8 h, read238 h]

lemma read240 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 240 = (fun x _ _ => s.red x ∧ s.flipRB x : Rel n) := by
  apply Eq.trans (gateEq (j := 239) (r := .and 6 214) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read6 h, read214 h]

lemma read241 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 241 = (fun x _ _ => (s.blue x ∧ (¬(s.flipRB x ∨ s.flipGB x))) ∨ (s.red x ∧ s.flipRB x) : Rel n) := by
  apply Eq.trans (gateEq (j := 240) (r := .or 239 240) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read239 h, read240 h]

lemma read242 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 242 = (fun x _ _ => s.green x ∧ s.flipGB x : Rel n) := by
  apply Eq.trans (gateEq (j := 241) (r := .and 7 215) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read7 h, read215 h]

lemma read243 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 243 = (fun x _ _ => ((s.blue x ∧ (¬(s.flipRB x ∨ s.flipGB x))) ∨ (s.red x ∧ s.flipRB x)) ∨ (s.green x ∧ s.flipGB x) : Rel n) := by
  apply Eq.trans (gateEq (j := 242) (r := .or 241 242) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read241 h, read242 h]

lemma read244 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 244 = (fun x _ _ => s.nextB x : Rel n) := by
  apply Eq.trans (gateEq (j := 243) (r := .or 243 149) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read243 h, read149 h, State.nextB]

lemma read245 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 245 = (fun _ _ _ => s.failed ∨ s.looped : Rel n) := by
  apply Eq.trans (gateEq (j := 244) (r := .or 212 86) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read212 h, read86 h]

lemma read246 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 246 = (fun _ _ _ => s.nextReject : Rel n) := by
  apply Eq.trans (gateEq (j := 245) (r := .or 9 245) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read9 h, read245 h, State.nextReject]

lemma read247 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 247 = (fun _ _ _ => s.searching : Rel n) := by
  apply Eq.trans (gateEq (j := 246) (r := .and 151 190) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read151 h, read190 h, State.searching]

lemma read248 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 248 = (fun x _ _ => s.nextRG x : Rel n) := by
  apply Eq.trans (gateEq (j := 247) (r := .and 247 165) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read247 h, read165 h, State.nextRG]

lemma read249 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 249 = (fun x _ _ => s.nextRB x : Rel n) := by
  apply Eq.trans (gateEq (j := 248) (r := .and 247 175) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read247 h, read175 h, State.nextRB]

lemma read250 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 250 = (fun x _ _ => s.nextGB x : Rel n) := by
  apply Eq.trans (gateEq (j := 249) (r := .and 247 185) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read247 h, read185 h, State.nextGB]

lemma read251 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 251 = (fun _ _ _ => ¬s.nextReject : Rel n) := by
  apply Eq.trans (gateEq (j := 250) (r := .not 246) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read246 h]

lemma read252 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 252 = (fun x _ _ => s.nextR x ∨ s.nextG x : Rel n) := by
  apply Eq.trans (gateEq (j := 251) (r := .or 226 236) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read226 h, read236 h]

lemma read253 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 253 = (fun x _ _ => (s.nextR x ∨ s.nextG x) ∨ s.nextB x : Rel n) := by
  apply Eq.trans (gateEq (j := 252) (r := .or 252 244) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read252 h, read244 h]

lemma read254 (h : Represents raw s) :
    bit (UniformTemplate.round n 3 m template raw) 254 = (fun x _ _ => s.accepts x : Rel n) := by
  apply Eq.trans (gateEq (j := 253) (r := .and 251 253) (by rfl) (by norm_num [Earlier]) (by norm_num [Valid]))
  funext x y z
  apply propext
  simp [meaning, read251 h, read253 h, State.accepts]

lemma repNext (h : Represents raw s) : Represents (UniformTemplate.round n 3 m template raw) s.next :=
  ⟨read37 h, read60 h, read66 h, read83 h, read80 h, read226 h, read236 h, read244 h, read246 h, read248 h, read249 h, read250 h⟩

end PEqualNP.Outside.L7485

namespace PEqualNP.Outside.L7485
open PEqualNP.UniformTemplate State
variable {n m : ℕ} {s : State n m}

lemma minUnique {P : Fin n → Prop} {x y : Fin n}
    (hx : P x ∧ ¬∃ u, P u ∧ u < x) (hy : P y ∧ ¬∃ u, P u ∧ u < y) : x = y := by
  rcases lt_trichotomy x y with h|h|h
  · exact False.elim (hy.2 ⟨x,hx.1,h⟩)
  · exact h
  · exact False.elim (hx.2 ⟨y,hy.1,h⟩)

lemma pivotExists [Nonempty (Fin n)] (s : State n m) : ∃ p, s.pivot p := by
  classical
  have he : ∃ x, s.eligible x := by
    by_cases h : s.hasLater
    · obtain ⟨x,hx⟩ := h
      exact ⟨x, Or.inl hx⟩
    · exact ⟨Classical.ofNonempty, Or.inr h⟩
  let a := Finset.univ.filter s.eligible
  have ha : a.Nonempty := by
    obtain ⟨x,hx⟩ := he
    exact ⟨x, by simp [a,hx]⟩
  have hm := a.min'_mem ha
  refine ⟨a.min' ha, (Finset.mem_filter.mp hm).2, ?_⟩
  rintro ⟨u,hu,hl⟩
  exact (not_lt_of_ge (a.min'_le u (by simp [a,hu]))) hl

def Tested (s : State n m) (p : Fin n) :=
  extendQ s.baseQ s.baseE (· = p) = s.joined ∧ extendE s.baseQ s.baseE = s.edge

def Fixed (s : State n m) := s.nextQ = s.joined ∧ s.nextE = s.edge

lemma fixedOfNoGrowth (hn : ¬s.grew) : Fixed s := by
  constructor <;> funext x y <;> apply propext
  · exact ⟨fun h => by_contra fun h' => hn (Or.inl ⟨y,x,h,h'⟩),
      fun h => Or.inl (Or.inl h)⟩
  · exact ⟨fun h => by_contra fun h' => hn (Or.inr ⟨y,x,h,h'⟩),
      fun h => Or.inl (Or.inl h)⟩

lemma pivotSingleton {p} (h : s.pivot p) : s.pivot = (· = p) := by
  funext x
  exact propext ⟨fun hx => minUnique hx h, fun e => e ▸ h⟩

lemma testedIff {p} (h : s.pivot p) : Tested s p ↔ Fixed s := by
  unfold Tested Fixed nextQ nextE
  rw [pivotSingleton h]

lemma testedNext (h : Fixed s) {p} (ht : Tested s p) : Tested s.next p := by
  unfold Tested
  have hq : s.next.baseQ = s.baseQ := by funext x y; change (s.nextQ x y ∨ _) = _; rw [h.1]; rfl
  have he : s.next.baseE = s.baseE := by funext x y; change (s.nextE x y ∨ _) = _; rw [h.2]; rfl
  rw [hq,he]
  change _ = s.nextQ ∧ _ = s.nextE
  rw [h.1,h.2]
  exact ht

-- A clean sweep records every tested nonminimum pivot up to the cursor.
-- The wraparound tests the minimum and freezes the graph for every pivot.
structure Sweep (s : State n m) : Prop where
  unique : ∀ {x y}, s.cursor x → s.cursor y → x = y
  checked : ¬s.ready → ¬s.dirty → ∀ {c}, s.cursor c → ∀ p, (∃ q, q < p) → p ≤ c → Tested s p
  frozen : s.ready → ∀ p, Tested s p

lemma frozenFixed [Nonempty (Fin n)] (hs : Sweep s) (hr : s.ready) : Fixed s := by
  obtain ⟨p,hp⟩ := pivotExists s
  exact (testedIff hp).mp (hs.frozen hr p)

lemma sweepNext [Nonempty (Fin n)] (hs : Sweep s) : Sweep s.next := by
  classical
  constructor
  · intro x y hx hy
    change s.nextCursor x at hx
    change s.nextCursor y at hy
    by_cases h : s.ready
    · exact hs.unique (by simpa [nextCursor,h] using hx) (by simpa [nextCursor,h] using hy)
    · apply minUnique (P := s.eligible)
      · change s.pivot x; simpa [nextCursor,h] using hx
      · change s.pivot y; simpa [nextCursor,h] using hy
  · intro hnr hnd c hc p hp hpc
    change ¬s.nextReady at hnr
    change ¬s.nextDirty at hnd
    have hr : ¬s.ready := fun h => hnr (Or.inl h)
    obtain hc : s.pivot c := by simpa [State.next,nextCursor,hr] using hc
    by_cases hl : s.hasLater
    · have hch : ¬s.changed := fun h => hnd ⟨⟨hnr,hl⟩,h⟩
      have hfix := fixedOfNoGrowth (s := s) (fun h => hch (Or.inr h))
      apply testedNext hfix
      rcases eq_or_lt_of_le hpc with rfl|hlt
      · exact (testedIff hc).mpr hfix
      · obtain ⟨d,hd,hdc⟩ : s.later c := hc.1.resolve_right (not_not_intro hl)
        have hpd : p ≤ d := le_of_not_gt (fun h => hc.2 ⟨p,Or.inl ⟨d,hd,h⟩,hlt⟩)
        exact hs.checked hr (fun h => hch (Or.inl h)) hd p hp hpd
    · obtain ⟨q,hq⟩ := hp
      exact False.elim (hc.2 ⟨q,Or.inr hl,lt_of_lt_of_le hq hpc⟩)
  · intro hnext p
    change s.nextReady at hnext
    rcases hnext with hr | ⟨⟨⟨c,hc⟩,hl⟩,hch⟩
    · exact testedNext (frozenFixed hs hr) (hs.frozen hr p)
    · have hfix := fixedOfNoGrowth (s := s) (fun h => hch (Or.inr h))
      apply testedNext hfix
      by_cases hr : s.ready
      · exact hs.frozen hr p
      · by_cases hp : ∃ q, q < p
        · apply hs.checked hr (fun h => hch (Or.inl h)) hc p hp
          exact le_of_not_gt (fun h => hl ⟨p,c,hc,h⟩)
        · apply (testedIff (p := p) ⟨Or.inr hl,fun ⟨q,_,hq⟩ => hp ⟨q,hq⟩⟩).mpr hfix

lemma adjSymm (m : ℕ) (x y : ℕ) : adj m x y = adj m y x := by
  simp only [adj, pairIdx, min_comm x y, max_comm x y, bne_comm (a := x) (b := y)]

def IsSym {V : Type} (r : V → V → Prop) := ∀ {x y}, r x y → r y x

def SymmetricGraph (s : State n m) := IsSym s.joined ∧ IsSym s.edge

lemma graphSymmNext (hs : SymmetricGraph s) : SymmetricGraph s.next := by
  have hq : IsSym s.baseQ := by
    intro x y h
    exact h.elim (fun h => Or.inl (hs.1 h)) (fun h => Or.inr h.symm)
  have he : IsSym s.baseE := by
    intro x y h
    exact h.elim (fun h => Or.inl (hs.2 h)) (fun h => Or.inr ((adjSymm m x y) ▸ h))
  constructor
  · intro x y h
    rcases h with h|⟨z,h,k⟩|⟨⟨a,b⟩,z,c,d,e⟩
    · exact Or.inl (hq h)
    · exact Or.inr (Or.inl ⟨z,hq k,hq h⟩)
    · exact Or.inr (Or.inr ⟨⟨b,a⟩,z,c,he e,he d⟩)
  · intro x y h
    rcases h with h|⟨z,h,k⟩|⟨z,h,k⟩
    · exact Or.inl (he h)
    · exact Or.inr (Or.inr ⟨z,he k,hq h⟩)
    · exact Or.inr (Or.inl ⟨z,hq k,he h⟩)

end PEqualNP.Outside.L7485

namespace PEqualNP.Outside.L7485
open State
variable {V : Type} {n m : ℕ} {s : State n m}

def Indep (e : V → V → Prop) (a : V → Prop) := ∀ ⦃x y⦄, e x y → a x → a y → False

lemma indepSubset {e : V → V → Prop} {a b : V → Prop} (hb : Indep e b) (h : ∀ x, a x → b x) :
    Indep e a := fun {_ _} he hx hy => hb he (h _ hx) (h _ hy)

lemma edgeTransport (hf : Fixed s) {x y z} (hq : s.nextQ x y) (he : s.nextE y z) :
    s.nextE x z := by
  rw [hf.1] at hq
  rw [hf.2] at he
  exact Or.inr (Or.inl ⟨y, Or.inl hq, Or.inl he⟩)

lemma groupEdges [Nonempty (Fin n)] (hw : Sweep s) (hg : SymmetricGraph s) {x y}
    (hx : s.group x) (hy : s.group y) {z} (he : s.nextE x z) : s.nextE y z := by
  obtain ⟨p,hp,cp⟩ := hx
  obtain ⟨q,hq,cq⟩ := hy
  obtain rfl : p = q := minUnique cp.2 cq.2
  have hf := frozenFixed hw cp.1.1
  exact edgeTransport hf hq (edgeTransport hf ((graphSymmNext hg).1 hp) he)

lemma groupIndep [Nonempty (Fin n)] (hw : Sweep s) (hg : SymmetricGraph s) :
    Indep s.nextE s.group := by
  intro x y he hx hy
  have hl := groupEdges hw hg hx hy he
  obtain ⟨_,_,hc⟩ := hy
  exact hc.1.2.1 ⟨y,hl⟩

lemma groupFull [Nonempty (Fin n)] (hw : Sweep s) (hg : SymmetricGraph s)
    (hr : s.repairing) {y} (hy : s.group y) : s.full y := by
  obtain ⟨x,hx,⟨⟨⟨r,er,cr⟩,⟨g,eg,cg⟩⟩,⟨b,eb,cb⟩⟩⟩ := hr
  exact ⟨⟨⟨r,groupEdges hw hg hx hy er,cr⟩, ⟨g,groupEdges hw hg hx hy eg,cg⟩⟩,
    ⟨b,groupEdges hw hg hx hy eb,cb⟩⟩

lemma noDirect [Nonempty (Fin n)] (hw : Sweep s) (hg : SymmetricGraph s)
    (hr : s.repairing) (x : Fin n) : ¬s.addR x ∧ ¬s.addG x ∧ ¬s.addB x := by
  exact ⟨fun h => h.2 (groupFull hw hg hr h.1).1.1,
    fun h => h.2.2 (groupFull hw hg hr h.1).1.2,
    fun h => h.2.2 (groupFull hw hg hr h.1).2⟩

lemma directIndep {e : V → V → Prop} {a g d : V → Prop} (sym : IsSym e)
    (ha : Indep e a) (hg : Indep e g)
    (hd : ∀ x, d x → g x ∧ ¬∃ y, e x y ∧ a y) : Indep e (fun x => a x ∨ d x) := by
  intro x y he hx hy
  rcases hx with ax|dx <;> rcases hy with ay|dy
  · exact ha he ax ay
  · exact (hd y dy).2 ⟨x,sym he,ax⟩
  · exact (hd x dx).2 ⟨y,he,ay⟩
  · exact hg he (hd x dx).1 (hd y dy).1

def swapSet (a b mark : V → Prop) (x : V) := (a x ∧ ¬mark x) ∨ (b x ∧ mark x)

lemma swapIndep {e : V → V → Prop} {a b mark : V → Prop} (sym : IsSym e)
    (ha : Indep e a) (hb : Indep e b)
    (closed : ∀ {x y}, e x y → a x → mark y → mark x) :
    Indep e (swapSet a b mark) := by
  intro x y he hx hy
  rcases hx with ⟨ax,nx⟩|⟨bx,mx⟩ <;> rcases hy with ⟨ay,ny⟩|⟨by',my⟩
  · exact ha he ax ay
  · exact nx (closed he ax my)
  · exact ny (closed (sym he) ay mx)
  · exact hb he bx by'

-- A completed search marks both ends of every relevant crossing edge.
-- Its seed and clearance conditions free the first color around the hard group.
structure SafeSwap (e : V → V → Prop) (a b mark hard : V → Prop) : Prop where
  closed : ∀ {x y}, e x y → (a x ∨ b x) → mark y → mark x
  seeds : ∀ {x y}, e x y → hard y → a x → mark x
  clear : ∀ {x y}, e x y → hard y → b x → ¬mark x

lemma performSwap {e : V → V → Prop} {a b mark hard : V → Prop} (sym : IsSym e)
    (ha : Indep e a) (hb : Indep e b) (hh : Indep e hard) (h : SafeSwap e a b mark hard) :
    Indep e (fun x => swapSet a b mark x ∨ hard x) ∧ Indep e (swapSet b a mark) := by
  refine ⟨directIndep sym (swapIndep sym ha hb (fun he ax my => h.closed he (Or.inl ax) my))
      hh ?_, swapIndep sym hb ha (fun he bx my => h.closed he (Or.inr bx) my)⟩
  intro x hx
  refine ⟨hx, ?_⟩
  rintro ⟨y,he,⟨ay,ny⟩|⟨by',my⟩⟩
  · exact ny (h.seeds (sym he) hx ay)
  · exact h.clear (sym he) hx by' my

lemma safeRG (h : s.useRG) : SafeSwap s.nextE s.red s.green s.rg s.hard := by
  have closed {x} (hx : s.spreadRG x) : s.rg x :=
    by_contra fun hn => h.1.2 (Or.inl (Or.inl ⟨x,hx,hn⟩))
  exact ⟨fun {_ y} he hc hy => closed (Or.inr ⟨hc,y,he,hy⟩),
    fun {_ y} he hy hr => closed (Or.inl (Or.inr ⟨⟨y,he,hy⟩,hr⟩)),
    fun {x y} he hy hg hx => h.2 ⟨x,hx,⟨y,he,hy⟩,hg⟩⟩

lemma safeRB (h : s.useRB) : SafeSwap s.nextE s.red s.blue s.rb s.hard := by
  have closed {x} (hx : s.spreadRB x) : s.rb x :=
    by_contra fun hn => h.1.1.2 (Or.inl (Or.inr ⟨x,hx,hn⟩))
  exact ⟨fun {_ y} he hc hy => closed (Or.inr ⟨hc,y,he,hy⟩),
    fun {_ y} he hy hr => closed (Or.inl (Or.inr ⟨⟨y,he,hy⟩,hr⟩)),
    fun {x y} he hy hb hx => h.2 ⟨x,hx,⟨y,he,hy⟩,hb⟩⟩

lemma safeGB (h : s.useGB) : SafeSwap s.nextE s.green s.blue s.gb s.hard := by
  have closed {x} (hx : s.spreadGB x) : s.gb x :=
    by_contra fun hn => h.1.1.2 (Or.inr ⟨x,hx,hn⟩)
  exact ⟨fun {_ y} he hc hy => closed (Or.inr ⟨hc,y,he,hy⟩),
    fun {_ y} he hy hg => closed (Or.inl (Or.inr ⟨⟨y,he,hy⟩,hg⟩)),
    fun {x y} he hy hb hx => h.2 ⟨x,hx,⟨y,he,hy⟩,hb⟩⟩

def IndependentColors (e : V → V → Prop) (a b c : V → Prop) :=
  Indep e a ∧ Indep e b ∧ Indep e c

lemma paint [Nonempty (Fin n)] (hw : Sweep s) (hg : SymmetricGraph s)
    (hc : IndependentColors s.nextE s.red s.green s.blue) :
    IndependentColors s.nextE s.nextR s.nextG s.nextB := by
  have sym : IsSym s.nextE := (graphSymmNext hg).2
  have group := groupIndep hw hg
  have hard : Indep s.nextE s.hard := indepSubset group (fun _ h => h.1)
  rcases hc with ⟨r,g,b⟩
  by_cases rg : s.useRG
  · have rb : ¬s.useRB := fun h => h.1.2 rg
    have gb : ¬s.useGB := fun h => h.1.2.1 rg
    have nd := noDirect hw hg rg.1.1
    obtain ⟨a,d⟩ := performSwap sym r g hard (safeRG rg)
    refine ⟨indepSubset a ?_, indepSubset d ?_, indepSubset b ?_⟩ <;> intro x hx <;>
      obtain ⟨nr,ng,nb⟩ := nd x <;>
      simpa [nextR,nextG,nextB,flipRG,flipRB,flipGB,rg,rb,gb,nr,ng,nb,swapSet] using hx
  by_cases rb : s.useRB
  · have gb : ¬s.useGB := fun h => h.1.2.2 rb
    have nd := noDirect hw hg rb.1.1.1
    obtain ⟨a,d⟩ := performSwap sym r b hard (safeRB rb)
    refine ⟨indepSubset a ?_, indepSubset g ?_, indepSubset d ?_⟩ <;> intro x hx <;>
      obtain ⟨nr,ng,nb⟩ := nd x <;>
      simpa [nextR,nextG,nextB,flipRG,flipRB,flipGB,rg,rb,gb,nr,ng,nb,swapSet] using hx
  by_cases gb : s.useGB
  · have nd := noDirect hw hg gb.1.1.1
    obtain ⟨a,d⟩ := performSwap sym g b hard (safeGB gb)
    refine ⟨indepSubset r ?_, indepSubset a ?_, indepSubset d ?_⟩ <;> intro x hx <;>
      obtain ⟨nr,ng,nb⟩ := nd x <;>
      simpa [nextR,nextG,nextB,flipRG,flipRB,flipGB,rg,rb,gb,nr,ng,nb,swapSet] using hx
  have r' := directIndep (d := s.addR) sym r group (fun _ h => ⟨h.1,h.2⟩)
  have g' := directIndep (d := s.addG) sym g group (fun _ h => ⟨h.1,h.2.2⟩)
  have b' := directIndep (d := s.addB) sym b group (fun _ h => ⟨h.1,h.2.2⟩)
  refine ⟨indepSubset r' ?_, indepSubset g' ?_, indepSubset b' ?_⟩ <;> intro x hx <;>
    simpa [nextR,nextG,nextB,flipRG,flipRB,flipGB,rg,rb,gb] using hx

end PEqualNP.Outside.L7485

namespace PEqualNP.Outside.L7485
open PEqualNP.UniformTemplate State
variable {n m : ℕ} {s : State n m}

def EmptyColors (s : State n m) := ∀ x, ¬s.red x ∧ ¬s.green x ∧ ¬s.blue x

lemma emptyNext (hc : EmptyColors s) (hr : ¬s.ready) : EmptyColors s.next := by
  have emptyGroup (x : Fin n) : ¬s.group x := fun ⟨_,_,h⟩ => hr h.1.1
  intro x
  obtain ⟨nr,ng,nb⟩ := hc x
  change ¬s.nextR x ∧ ¬s.nextG x ∧ ¬s.nextB x
  simp [nextR,nextG,nextB,nr,ng,nb,addR,addG,addB,hard,emptyGroup x]

structure Invariant (s : State n m) : Prop where
  sweep : Sweep s
  symm : SymmetricGraph s
  cold : ¬s.ready → EmptyColors s
  proper : IndependentColors s.edge s.red s.green s.blue

lemma invariantNext [Nonempty (Fin n)] (h : Invariant s) : Invariant s.next := by
  refine ⟨sweepNext h.sweep, graphSymmNext h.symm, ?_, paint h.sweep h.symm ?_⟩
  · intro hn
    have hr : ¬s.ready := fun hr => hn (Or.inl hr)
    exact emptyNext (h.cold hr) hr
  · by_cases hr : s.ready
    · rw [(frozenFixed h.sweep hr).2]
      exact h.proper
    · have hc := h.cold hr
      exact ⟨fun {x _} _ hx _ => (hc x).1 hx,
        fun {x _} _ hx _ => (hc x).2.1 hx, fun {x _} _ hx _ => (hc x).2.2 hx⟩

def initial (n m : ℕ) : State n m :=
  ⟨fun _ => False,fun _ _ => False,fun _ _ => False,False,False,
   fun _ => False,fun _ => False,fun _ => False,False,fun _ => False,fun _ => False,fun _ => False⟩

lemma initialInv : Invariant (initial n m) := by
  constructor
  · exact ⟨fun {_ _} h => h.elim, fun _ _ {_} h => h.elim, fun h => h.elim⟩
  · exact ⟨fun {_ _} h => h, fun {_ _} h => h⟩
  · exact fun _ _ => ⟨id,id,id⟩
  · exact ⟨fun {_ _} h => h.elim, fun {_ _} h => h.elim, fun {_ _} h => h.elim⟩

lemma zeroBit (i : ℕ) (x y z : Fin n) : ¬bit (template.map fun _ => 0) i x y z := by
  have hz : getRel (template.map fun _ => 0) i = 0 := by
    unfold getRel List.getD
    simp
  unfold bit
  rw [hz]
  simp

lemma initialRep : Represents (template.map fun _ => 0) (initial n m) := by
  constructor <;> funext x y z <;> apply propext <;> exact iff_false_intro (zeroBit _ x y z)

structure Certifies (raw : List ℕ) (s : State n m) : Prop where
  registers : Represents raw s
  inv : Invariant s
  output : ∀ x y z, bit raw 254 x y z → (s.red x ∨ s.green x) ∨ s.blue x
  edges : ∀ x y : Fin n, UniformTemplate.adj m x y = true → s.edge x y ∨ EmptyColors s

lemma certNext [Nonempty (Fin n)] {raw} (h : Certifies raw s) :
    Certifies (UniformTemplate.round n 3 m template raw) s.next := by
  refine ⟨repNext h.registers, invariantNext h.inv, ?_, ?_⟩
  · intro x y z hb
    rw [read254 h.registers] at hb
    exact hb.2
  · intro x y he
    exact Or.inl (Or.inl (Or.inr he))

lemma certIter [Nonempty (Fin n)] (k : ℕ) {raw : List ℕ} (h : Certifies raw s) :
    ∃ t : State n m, Certifies (iter n 3 m template k raw) t := by
  induction k generalizing raw s with
  | zero => exact ⟨s,h⟩
  | succ k ih => exact ih (certNext h)

lemma allSizes (hn : 1 ≤ n) (ha : answer n 3 m template = true) : threeCol n m = true := by
  classical
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have h0 : Certifies (template.map fun _ => 0) (initial n m) :=
    ⟨initialRep,initialInv,fun x y z h => (zeroBit _ x y z h).elim,
      fun _ _ _ => Or.inr (fun _ => ⟨id,id,id⟩)⟩
  obtain ⟨s,h⟩ := certIter (template.length * n^3) h0
  let raw := iter n 3 m template (template.length * n^3) (template.map fun _ => 0)
  have len : template.length = 254 := by decide +kernel
  have hm : getRel raw 254 = 2^(n^3)-1 := by
    have := beq_iff_eq.mp ha
    change getRel raw template.length = _ at this
    rwa [len] at this
  have cover (x : Fin n) : (s.red x ∨ s.green x) ∨ s.blue x := by
    apply h.output x x x
    change (getRel raw 254).testBit (tuple x x x) = true
    simp [hm,tupleBound]
  let col (u : ℕ) := if hu : u < n then
    if s.red ⟨u,hu⟩ then 0 else if s.green ⟨u,hu⟩ then 1 else 2
    else 0
  apply encode_col col
  · intro u hu
    simp only [col,dite_eq_left hu]
    split <;> first | decide | split <;> decide
  · intro u hu v hv he
    let x : Fin n := ⟨u,hu⟩
    let y : Fin n := ⟨v,hv⟩
    obtain he|empty := h.edges x y he
    · have hr := @h.inv.proper.1 x y he
      have hg := @h.inv.proper.2.1 x y he
      have hb := @h.inv.proper.2.2 x y he
      have cx := cover x
      have cy := cover y
      simp only [col,dite_eq_left hu,dite_eq_left hv]
      change (if s.red x then 0 else if s.green x then 1 else 2) ≠
        (if s.red y then 0 else if s.green y then 1 else 2)
      grind
    · obtain r | g | b := or_assoc.mp (cover x)
      · exact (empty x |>.1 r).elim
      · exact (empty x |>.2.1 g).elim
      · exact (empty x |>.2.2 b).elim

end PEqualNP.Outside.L7485

theorem PEqualNP.Outside.L_lib_7485 : let T : List PEqualNP.UniformTemplate.Rule :=
  [PEqualNP.UniformTemplate.Rule.prev 37, PEqualNP.UniformTemplate.Rule.prev 60, PEqualNP.UniformTemplate.Rule.prev 66, PEqualNP.UniformTemplate.Rule.prev 83, PEqualNP.UniformTemplate.Rule.prev 80, PEqualNP.UniformTemplate.Rule.prev 226, PEqualNP.UniformTemplate.Rule.prev 236, PEqualNP.UniformTemplate.Rule.prev 244, PEqualNP.UniformTemplate.Rule.prev 246, PEqualNP.UniformTemplate.Rule.prev 248, PEqualNP.UniformTemplate.Rule.prev 249, PEqualNP.UniformTemplate.Rule.prev 250, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.eq 1 3, PEqualNP.UniformTemplate.Rule.eq 2 3, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.or 2 13, PEqualNP.UniformTemplate.Rule.or 3 17, PEqualNP.UniformTemplate.Rule.ex 1 1, PEqualNP.UniformTemplate.Rule.and 13 1, PEqualNP.UniformTemplate.Rule.ex 1 21, PEqualNP.UniformTemplate.Rule.and 22 16, PEqualNP.UniformTemplate.Rule.ex 2 23, PEqualNP.UniformTemplate.Rule.ex 1 24, PEqualNP.UniformTemplate.Rule.not 25, PEqualNP.UniformTemplate.Rule.or 24 26, PEqualNP.UniformTemplate.Rule.and 13 27, PEqualNP.UniformTemplate.Rule.ex 1 28, PEqualNP.UniformTemplate.Rule.and 29 16, PEqualNP.UniformTemplate.Rule.ex 2 30, PEqualNP.UniformTemplate.Rule.not 31, PEqualNP.UniformTemplate.Rule.and 27 32, PEqualNP.UniformTemplate.Rule.and 5 1, PEqualNP.UniformTemplate.Rule.not 5, PEqualNP.UniformTemplate.Rule.and 35 33, PEqualNP.UniformTemplate.Rule.or 34 36, PEqualNP.UniformTemplate.Rule.and 33 19, PEqualNP.UniformTemplate.Rule.ex 1 38, PEqualNP.UniformTemplate.Rule.and 13 39, PEqualNP.UniformTemplate.Rule.ex 2 40, PEqualNP.UniformTemplate.Rule.and 15 39, PEqualNP.UniformTemplate.Rule.ex 2 42, PEqualNP.UniformTemplate.Rule.and 15 18, PEqualNP.UniformTemplate.Rule.ex 2 44, PEqualNP.UniformTemplate.Rule.and 14 18, PEqualNP.UniformTemplate.Rule.ex 1 46, PEqualNP.UniformTemplate.Rule.and 15 19, PEqualNP.UniformTemplate.Rule.ex 2 48, PEqualNP.UniformTemplate.Rule.and 14 19, PEqualNP.UniformTemplate.Rule.ex 1 50, PEqualNP.UniformTemplate.Rule.and 45 47, PEqualNP.UniformTemplate.Rule.ex 3 52, PEqualNP.UniformTemplate.Rule.and 49 51, PEqualNP.UniformTemplate.Rule.and 43 54, PEqualNP.UniformTemplate.Rule.ex 3 55, PEqualNP.UniformTemplate.Rule.and 41 39, PEqualNP.UniformTemplate.Rule.and 57 56, PEqualNP.UniformTemplate.Rule.or 53 58, PEqualNP.UniformTemplate.Rule.or 18 59, PEqualNP.UniformTemplate.Rule.and 45 51, PEqualNP.UniformTemplate.Rule.ex 3 61, PEqualNP.UniformTemplate.Rule.and 49 47, PEqualNP.UniformTemplate.Rule.ex 3 63, PEqualNP.UniformTemplate.Rule.or 62 64, PEqualNP.UniformTemplate.Rule.or 19 65, PEqualNP.UniformTemplate.Rule.not 2, PEqualNP.UniformTemplate.Rule.and 60 67, PEqualNP.UniformTemplate.Rule.ex 1 68, PEqualNP.UniformTemplate.Rule.ex 2 69, PEqualNP.UniformTemplate.Rule.not 3, PEqualNP.UniformTemplate.Rule.and 66 71, PEqualNP.UniformTemplate.Rule.ex 1 72, PEqualNP.UniformTemplate.Rule.ex 2 73, PEqualNP.UniformTemplate.Rule.or 70 74, PEqualNP.UniformTemplate.Rule.or 4 75, PEqualNP.UniformTemplate.Rule.and 20 26, PEqualNP.UniformTemplate.Rule.not 76, PEqualNP.UniformTemplate.Rule.and 77 78, PEqualNP.UniformTemplate.Rule.or 5 79, PEqualNP.UniformTemplate.Rule.not 80, PEqualNP.UniformTemplate.Rule.and 81 25, PEqualNP.UniformTemplate.Rule.and 82 76, PEqualNP.UniformTemplate.Rule.and 13 66, PEqualNP.UniformTemplate.Rule.ex 1 84, PEqualNP.UniformTemplate.Rule.ex 2 85, PEqualNP.UniformTemplate.Rule.not 86, PEqualNP.UniformTemplate.Rule.not 9, PEqualNP.UniformTemplate.Rule.and 87 88, PEqualNP.UniformTemplate.Rule.and 5 89, PEqualNP.UniformTemplate.Rule.or 6 7, PEqualNP.UniformTemplate.Rule.or 6 8, PEqualNP.UniformTemplate.Rule.or 7 8, PEqualNP.UniformTemplate.Rule.or 91 8, PEqualNP.UniformTemplate.Rule.not 94, PEqualNP.UniformTemplate.Rule.and 13 6, PEqualNP.UniformTemplate.Rule.ex 1 96, PEqualNP.UniformTemplate.Rule.and 66 97, PEqualNP.UniformTemplate.Rule.ex 2 98, PEqualNP.UniformTemplate.Rule.and 13 7, PEqualNP.UniformTemplate.Rule.ex 1 100, PEqualNP.UniformTemplate.Rule.and 66 101, PEqualNP.UniformTemplate.Rule.ex 2 102, PEqualNP.UniformTemplate.Rule.and 13 8, PEqualNP.UniformTemplate.Rule.ex 1 104, PEqualNP.UniformTemplate.Rule.and 66 105, PEqualNP.UniformTemplate.Rule.ex 2 106, PEqualNP.UniformTemplate.Rule.and 99 103, PEqualNP.UniformTemplate.Rule.and 99 107, PEqualNP.UniformTemplate.Rule.and 103 107, PEqualNP.UniformTemplate.Rule.and 108 107, PEqualNP.UniformTemplate.Rule.and 95 111, PEqualNP.UniformTemplate.Rule.or 108 109, PEqualNP.UniformTemplate.Rule.or 113 110, PEqualNP.UniformTemplate.Rule.and 95 114, PEqualNP.UniformTemplate.Rule.or 99 103, PEqualNP.UniformTemplate.Rule.or 116 107, PEqualNP.UniformTemplate.Rule.and 95 117, PEqualNP.UniformTemplate.Rule.ex 1 112, PEqualNP.UniformTemplate.Rule.ex 1 115, PEqualNP.UniformTemplate.Rule.ex 1 118, PEqualNP.UniformTemplate.Rule.not 119, PEqualNP.UniformTemplate.Rule.and 122 115, PEqualNP.UniformTemplate.Rule.or 112 123, PEqualNP.UniformTemplate.Rule.not 120, PEqualNP.UniformTemplate.Rule.and 125 118, PEqualNP.UniformTemplate.Rule.not 121, PEqualNP.UniformTemplate.Rule.and 127 95, PEqualNP.UniformTemplate.Rule.or 126 128, PEqualNP.UniformTemplate.Rule.or 124 129, PEqualNP.UniformTemplate.Rule.and 13 130, PEqualNP.UniformTemplate.Rule.ex 1 131, PEqualNP.UniformTemplate.Rule.and 132 16, PEqualNP.UniformTemplate.Rule.ex 2 133, PEqualNP.UniformTemplate.Rule.not 134, PEqualNP.UniformTemplate.Rule.and 130 135, PEqualNP.UniformTemplate.Rule.and 90 136, PEqualNP.UniformTemplate.Rule.and 13 137, PEqualNP.UniformTemplate.Rule.ex 1 138, PEqualNP.UniformTemplate.Rule.and 60 139, PEqualNP.UniformTemplate.Rule.ex 2 140, PEqualNP.UniformTemplate.Rule.not 99, PEqualNP.UniformTemplate.Rule.and 141 142, PEqualNP.UniformTemplate.Rule.not 103, PEqualNP.UniformTemplate.Rule.and 99 144, PEqualNP.UniformTemplate.Rule.and 141 145, PEqualNP.UniformTemplate.Rule.not 107, PEqualNP.UniformTemplate.Rule.and 108 147, PEqualNP.UniformTemplate.Rule.and 141 148, PEqualNP.UniformTemplate.Rule.and 141 111, PEqualNP.UniformTemplate.Rule.ex 1 150, PEqualNP.UniformTemplate.Rule.and 13 150, PEqualNP.UniformTemplate.Rule.ex 1 152, PEqualNP.UniformTemplate.Rule.and 66 153, PEqualNP.UniformTemplate.Rule.ex 2 154, PEqualNP.UniformTemplate.Rule.and 155 6, PEqualNP.UniformTemplate.Rule.and 155 7, PEqualNP.UniformTemplate.Rule.and 155 8, PEqualNP.UniformTemplate.Rule.or 10 156, PEqualNP.UniformTemplate.Rule.and 13 10, PEqualNP.UniformTemplate.Rule.ex 1 160, PEqualNP.UniformTemplate.Rule.and 66 161, PEqualNP.UniformTemplate.Rule.ex 2 162, PEqualNP.UniformTemplate.Rule.and 91 163, PEqualNP.UniformTemplate.Rule.or 159 164, PEqualNP.UniformTemplate.Rule.not 10, PEqualNP.UniformTemplate.Rule.and 165 166, PEqualNP.UniformTemplate.Rule.ex 1 167, PEqualNP.UniformTemplate.Rule.or 11 156, PEqualNP.UniformTemplate.Rule.and 13 11, PEqualNP.UniformTemplate.Rule.ex 1 170, PEqualNP.UniformTemplate.Rule.and 66 171, PEqualNP.UniformTemplate.Rule.ex 2 172, PEqualNP.UniformTemplate.Rule.and 92 173, PEqualNP.UniformTemplate.Rule.or 169 174, PEqualNP.UniformTemplate.Rule.not 11, PEqualNP.UniformTemplate.Rule.and 175 176, PEqualNP.UniformTemplate.Rule.ex 1 177, PEqualNP.UniformTemplate.Rule.or 12 157, PEqualNP.UniformTemplate.Rule.and 13 12, PEqualNP.UniformTemplate.Rule.ex 1 180, PEqualNP.UniformTemplate.Rule.and 66 181, PEqualNP.UniformTemplate.Rule.ex 2 182, PEqualNP.UniformTemplate.Rule.and 93 183, PEqualNP.UniformTemplate.Rule.or 179 184, PEqualNP.UniformTemplate.Rule.not 12, PEqualNP.UniformTemplate.Rule.and 185 186, PEqualNP.UniformTemplate.Rule.ex 1 187, PEqualNP.UniformTemplate.Rule.or 168 178, PEqualNP.UniformTemplate.Rule.or 189 188, PEqualNP.UniformTemplate.Rule.not 190, PEqualNP.UniformTemplate.Rule.and 151 191, PEqualNP.UniformTemplate.Rule.and 10 157, PEqualNP.UniformTemplate.Rule.ex 1 193, PEqualNP.UniformTemplate.Rule.not 194, PEqualNP.UniformTemplate.Rule.and 192 195, PEqualNP.UniformTemplate.Rule.not 196, PEqualNP.UniformTemplate.Rule.and 192 197, PEqualNP.UniformTemplate.Rule.and 11 158, PEqualNP.UniformTemplate.Rule.ex 1 199, PEqualNP.UniformTemplate.Rule.not 200, PEqualNP.UniformTemplate.Rule.and 198 201, PEqualNP.UniformTemplate.Rule.not 202, PEqualNP.UniformTemplate.Rule.and 197 203, PEqualNP.UniformTemplate.Rule.and 192 204, PEqualNP.UniformTemplate.Rule.and 12 158, PEqualNP.UniformTemplate.Rule.ex 1 206, PEqualNP.UniformTemplate.Rule.not 207, PEqualNP.UniformTemplate.Rule.and 205 208, PEqualNP.UniformTemplate.Rule.not 209, PEqualNP.UniformTemplate.Rule.and 204 210, PEqualNP.UniformTemplate.Rule.and 192 211, PEqualNP.UniformTemplate.Rule.and 196 10, PEqualNP.UniformTemplate.Rule.and 202 11, PEqualNP.UniformTemplate.Rule.and 209 12, PEqualNP.UniformTemplate.Rule.or 213 214, PEqualNP.UniformTemplate.Rule.not 216, PEqualNP.UniformTemplate.Rule.and 6 217, PEqualNP.UniformTemplate.Rule.and 7 213, PEqualNP.UniformTemplate.Rule.or 218 219, PEqualNP.UniformTemplate.Rule.and 8 214, PEqualNP.UniformTemplate.Rule.or 220 221, PEqualNP.UniformTemplate.Rule.or 196 202, PEqualNP.UniformTemplate.Rule.and 223 150, PEqualNP.UniformTemplate.Rule.or 143 224, PEqualNP.UniformTemplate.Rule.or 222 225, PEqualNP.UniformTemplate.Rule.or 213 215, PEqualNP.UniformTemplate.Rule.not 227, PEqualNP.UniformTemplate.Rule.and 7 228, PEqualNP.UniformTemplate.Rule.and 6 213, PEqualNP.UniformTemplate.Rule.or 229 230, PEqualNP.UniformTemplate.Rule.and 8 215, PEqualNP.UniformTemplate.Rule.or 231 232, PEqualNP.UniformTemplate.Rule.and 209 150, PEqualNP.UniformTemplate.Rule.or 146 234, PEqualNP.UniformTemplate.Rule.or 233 235, PEqualNP.UniformTemplate.Rule.or 214 215, PEqualNP.UniformTemplate.Rule.not 237, PEqualNP.UniformTemplate.Rule.and 8 238, PEqualNP.UniformTemplate.Rule.and 6 214, PEqualNP.UniformTemplate.Rule.or 239 240, PEqualNP.UniformTemplate.Rule.and 7 215, PEqualNP.UniformTemplate.Rule.or 241 242, PEqualNP.UniformTemplate.Rule.or 243 149, PEqualNP.UniformTemplate.Rule.or 212 86, PEqualNP.UniformTemplate.Rule.or 9 245, PEqualNP.UniformTemplate.Rule.and 151 190, PEqualNP.UniformTemplate.Rule.and 247 165, PEqualNP.UniformTemplate.Rule.and 247 175, PEqualNP.UniformTemplate.Rule.and 247 185, PEqualNP.UniformTemplate.Rule.not 246, PEqualNP.UniformTemplate.Rule.or 226 236, PEqualNP.UniformTemplate.Rule.or 252 244, PEqualNP.UniformTemplate.Rule.and 251 253]
(PEqualNP.UniformTemplate.WellFormed 3 true T = true ∧
  ∀ n m : ℕ, 1 ≤ n →
    PEqualNP.UniformTemplate.answer n 3 m T = true →
    PEqualNP.UniformTemplate.threeCol n m = true) := by
  exact ⟨by decide +kernel, fun _ _ hn ha => PEqualNP.Outside.L7485.allSizes hn ha⟩
