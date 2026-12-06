import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25560

open PEqualNP.UniformTemplate

private theorem bitMask (N : ℕ) (p : ℕ → Bool) (i : ℕ) :
    (maskOf N p).testBit i = (decide (i < N) && p i) := by
  induction N with
  | zero => simp [maskOf]
  | succ k ih =>
    simp only [maskOf, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at *
    split
    next h =>
      rw [Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases he : i = k
      · subst i
        simp [h]
      · have hlt : i < k + 1 ↔ i < k := by omega
        simp [hlt, Ne.symm he]
    next h =>
      rw [ih]
      by_cases he : i = k
      · subst i
        simp_all
      · have hlt : i < k + 1 ↔ i < k := by omega
        simp only [hlt]

private theorem maskBound (w : ℕ) (p : ℕ → Bool) : maskOf w p < 2^w := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  simp [bitMask, Nat.not_lt.mpr hi]

private def Bounded (w : ℕ) (s : List ℕ) := ∀ a ∈ s, a < 2^w

private theorem getBound {w : ℕ} {s : List ℕ} (hs : Bounded w s) (i : ℕ) :
    getRel s i < 2^w := by
  unfold getRel List.getD
  cases h : s[i-1]? with
  | none => exact Nat.two_pow_pos _
  | some a => exact hs a (List.mem_of_getElem? h)

private theorem ruleBound {n r : ℕ} (m : ℕ) {s t : List ℕ}
    (hs : Bounded (n^r) s) (ht : Bounded (n^r) t) (rl : Rule) :
    evalRule n r m s t rl < 2^(n^r) := by
  cases rl with
  | E | eq | lt | ex => apply maskBound
  | and i j => exact lt_of_le_of_lt Nat.and_le_left (getBound ht i)
  | or i j => exact Nat.or_lt_two_pow (getBound ht i) (getBound ht j)
  | not i => exact Nat.xor_lt_two_pow (Nat.sub_lt (Nat.two_pow_pos _) (by decide)) (getBound ht i)
  | prev i => exact getBound hs i

private theorem foldBound {n r : ℕ} (m : ℕ) {s : List ℕ} (hs : Bounded (n^r) s)
    (rules : List Rule) (t : List ℕ) (ht : Bounded (n^r) t) :
    let l := rules.foldl (fun cur rl => cur ++ [evalRule n r m s cur rl]) t
    l.length = t.length + rules.length ∧ Bounded (n^r) l := by
  induction rules generalizing t with
  | nil => exact ⟨rfl, ht⟩
  | cons rl rs ih =>
    have he := ruleBound m hs ht rl
    have hn : Bounded (n^r) (t ++ [evalRule n r m s t rl]) := by
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact ht a ha
      · simpa only [List.mem_singleton.mp ha] using he
    obtain ⟨hl, hb⟩ := ih _ hn
    exact ⟨by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hl, hb⟩

private abbrev run (n r m : ℕ) (rs : List Rule) (k : ℕ) :=
  iter n r m rs k (rs.map fun _ => 0)

private theorem iterStep (n r m : ℕ) (rs : List Rule) (k : ℕ) (s : List ℕ) :
    iter n r m rs (k+1) s = round n r m rs (iter n r m rs k s) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => exact ih (round n r m rs s)

private theorem valid (n r m : ℕ) (rs : List Rule) (k : ℕ) :
    (run n r m rs k).length = rs.length ∧ Bounded (n^r) (run n r m rs k) := by
  induction k with
  | zero =>
    constructor
    · simp [run, iter]
    · intro a ha
      simp only [run, iter, List.mem_map] at ha
      obtain ⟨_, _, rfl⟩ := ha
      exact Nat.two_pow_pos _
  | succ k ih =>
    unfold run
    rw [iterStep]
    simpa only [UniformTemplate.round, List.length_nil, Nat.zero_add] using foldBound m ih.2 rs [] (by simp [Bounded])

private theorem repeats (n r m : ℕ) (rs : List Rule) :
    ∃ a p : ℕ, 1 ≤ p ∧ ∀ k, a ≤ k → run n r m rs (k+p) = run n r m rs k := by
  let s := run n r m rs
  have hv := valid n r m rs
  let f (k : ℕ) (i : Fin rs.length) : Fin (2^(n^r)) :=
    ⟨(s k)[i.val]'(by rw [(hv k).1]; exact i.isLt), (hv k).2 _ (List.getElem_mem _)⟩
  obtain ⟨a, b, hab, he⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hstate : s a = s b := by
    apply List.ext_getElem ((hv a).1.trans (hv b).1.symm)
    intro i hi _
    exact congrArg Fin.val (congrFun he ⟨i, hi.trans_le (hv a).1.le⟩)
  have rep (x y : ℕ) (hlt : x < y) (eqs : s x = s y) :
      ∃ a p : ℕ, 1 ≤ p ∧ ∀ k, a ≤ k → s (k+p) = s k := by
    refine ⟨x, y-x, by omega, ?_⟩
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => simpa only [Nat.add_sub_of_le hlt.le] using eqs.symm
    | succ k _ ih =>
      rw [Nat.succ_add]
      exact (iterStep _ _ _ _ _ _).trans
        ((congrArg (round n r m rs) ih).trans (iterStep _ _ _ _ _ _).symm)
  rcases lt_or_gt_of_ne hab with hl | hl
  · exact rep a b hl hstate
  · exact rep b a hl hstate.symm

private theorem reducePeriod {α : Type} (s : ℕ → α) (a p t : ℕ)
    (h : ∀ k, a ≤ k → s (k+p) = s k) (ha : a ≤ t) : s t = s (a+(t-a)%p) := by
  let b := a+(t-a)%p
  have hh (j : ℕ) : s (b+p*j) = s b := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, h _ (by dsimp [b]; omega), ih]
  have ht : b+p*((t-a)/p) = t := by
    dsimp [b]
    have := Nat.mod_add_div (t-a) p
    omega
  exact (congrArg s ht).symm.trans (hh ((t-a)/p))

private def t3 : List Rule := [.prev 2, .not 1, .not 2]
private def t4 : List Rule := [.prev 2, .not 1, .eq 1 1, .not 2]

private theorem roundVals (n m : ℕ) (rs : List Rule) (hr : rs = t3 ∨ rs = t4) (s : List ℕ) :
    getRel (round n 1 m rs s) 2 = (2^n-1) ^^^ getRel s 2 ∧
    getRel (round n 1 m rs s) rs.length = getRel s 2 := by
  rcases hr with rfl | rfl <;>
    simp [t3, t4, UniformTemplate.round, evalRule, getRel, List.getD]

private theorem secondVal (n m : ℕ) (rs : List Rule) (hr : rs = t3 ∨ rs = t4) (k : ℕ) :
    getRel (run n 1 m rs k) 2 = if Even k then 0 else 2^n-1 := by
  induction k with
  | zero => rcases hr with rfl | rfl <;> simp [run, iter, t3, t4, getRel, List.getD]
  | succ k ih =>
    unfold run
    rw [iterStep, (roundVals n m rs hr _).1]
    change (2^n-1) ^^^ getRel (run n 1 m rs k) 2 = _
    simp only [ih, Nat.even_add_one]
    by_cases h : Even k <;> simp [h]

private theorem answerEven (n m : ℕ) (hn : 1 ≤ n) (rs : List Rule) (hr : rs = t3 ∨ rs = t4) :
    answer n 1 m rs = true ↔ Even (rs.length*n) := by
  have hl : 0 < rs.length := by rcases hr with rfl | rfl <;> decide
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.mul_pos hl hn))
  unfold answer
  simp only [pow_one, hk, iterStep, (roundVals n m rs hr _).2, beq_iff_eq, Nat.even_add_one]
  change getRel (run n 1 m rs k) 2 = 2^n-1 ↔ ¬Even k
  rw [secondVal n m rs hr]
  have hpos : 1 < 2^n := one_lt_pow₀ (by decide) (by omega)
  by_cases h : Even k <;> simp [h]
  omega

end PEqualNP.Outside.L_lib_25560

theorem PEqualNP.Outside.L_lib_25560 : let T3 : List PEqualNP.UniformTemplate.Rule :=
  [PEqualNP.UniformTemplate.Rule.prev 2, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.not 2]
let T4 : List PEqualNP.UniformTemplate.Rule :=
  [PEqualNP.UniformTemplate.Rule.prev 2, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.eq 1 1, PEqualNP.UniformTemplate.Rule.not 2];
(∀ (n r m : ℕ) (rules : List PEqualNP.UniformTemplate.Rule),
  let s : ℕ → List ℕ := fun k => PEqualNP.UniformTemplate.iter n r m rules k (rules.map fun _ => 0);
  (∃ mu p : ℕ, 1 ≤ p ∧ ∀ k : ℕ, mu ≤ k → s (k + p) = s k) ∧
  ∀ mu p : ℕ, 1 ≤ p → (∀ k : ℕ, mu ≤ k → s (k + p) = s k) → mu ≤ rules.length * n ^ r →
    PEqualNP.UniformTemplate.answer n r m rules =
      (PEqualNP.UniformTemplate.getRel (s (mu + (rules.length * n ^ r - mu) % p)) rules.length == 2 ^ (n ^ r) - 1)) ∧
PEqualNP.UniformTemplate.WellFormed 1 false T4 = true ∧ PEqualNP.UniformTemplate.WellFormed 1 false T3 = true ∧
(∀ n m : ℕ, 1 ≤ n → PEqualNP.UniformTemplate.answer n 1 m T4 = true) ∧
(∀ n m : ℕ, 1 ≤ n → (PEqualNP.UniformTemplate.answer n 1 m T3 = true ↔ Even n)) := by
  refine ⟨?_, by decide, by decide, ?_, ?_⟩
  · intro n r m rs
    refine ⟨L_lib_25560.repeats n r m rs, ?_⟩
    intro a p _ hp ha
    exact congrArg (fun l => PEqualNP.UniformTemplate.getRel l rs.length == 2^(n^r)-1)
      (L_lib_25560.reducePeriod (L_lib_25560.run n r m rs) a p _ hp ha)
  · intro n m hn
    apply (L_lib_25560.answerEven n m hn L_lib_25560.t4 (Or.inr rfl)).mpr
    exact Even.mul_right (by decide : Even 4) n
  · intro n m hn
    change PEqualNP.UniformTemplate.answer n 1 m L_lib_25560.t3 = true ↔ Even n
    rw [L_lib_25560.answerEven n m hn L_lib_25560.t3 (Or.inl rfl)]
    change Even (3*n) ↔ Even n
    simp [Nat.even_mul, show ¬Even 3 by decide]
