import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_606

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def run (gs : List Gate) (w : List Bool) :=
  gs.foldl (fun s g => s ++ [g.op.eval (g.inputs.map (fun j => s.getD j false))]) w

private def ok (gs : List Gate) :=
  ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set _) ∧ g.inputs.length ≤ 2

private theorem okAppend {gs hs : List Gate} (hg : ok gs) (hh : ok hs) : ok (gs ++ hs) := by
  intro g h
  rcases List.mem_append.mp h with h | h
  · exact hg g h
  · exact hh g h

private theorem runAppend (gs hs : List Gate) (w : List Bool) :
    run (gs ++ hs) w = run hs (run gs w) := by simp [run]

private theorem runLength (gs : List Gate) (w : List Bool) :
    (run gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [run]
  | cons g gs ih =>
    change (run gs (w ++ [_])).length = _
    rw [ih]
    simp
    omega

private theorem runOld (gs : List Gate) (w : List Bool) {j : ℕ} (hj : j < w.length) :
    (run gs w).getD j false = w.getD j false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (run gs (w ++ [_])).getD j false = _
    rw [ih (w ++ [_]) (by simp; omega)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]

private abbrev Bit (r : ℕ) := (Fin r → Bool) → Bool

private def Known {r : ℕ} (g : List Gate) (f : Bit r) :=
  ∃ i, i < r + g.length ∧ ∀ x, (run g (List.ofFn x)).getD i false = f x

private def Next (g h : List Gate) (n : ℕ) :=
  ∃ t, h = g ++ t ∧ ok t ∧ t.length ≤ n

private theorem same (g : List Gate) : Next g g 0 :=
  ⟨[], by simp, by simp [ok], by simp⟩

private theorem chain {g h l : List Gate} {a b c : ℕ} (p : Next g h a)
    (q : Next h l b) (bound : a+b ≤ c) : Next g l c := by
  obtain ⟨s,rfl,hs,ha⟩ := p
  obtain ⟨t,rfl,ht,hb⟩ := q
  exact ⟨s++t, List.append_assoc .., okAppend hs ht, by simp; omega⟩

private theorem carry {r : ℕ} {g h : List Gate} {n : ℕ} (p : Next g h n)
    {f : Bit r} (hf : Known g f) : Known h f := by
  obtain ⟨t,rfl,_,_⟩ := p
  obtain ⟨i,hi,he⟩ := hf
  refine ⟨i, by simp; omega, fun x => ?_⟩
  rw [runAppend, runOld _ _ (by simpa [runLength] using hi), he]

private theorem gate {r : ℕ} (g : List Gate) (op : GateOp)
    (hop : op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set _))
    (w : List ℕ) (hw : w.length ≤ 2) (f : Bit r)
    (hf : ∀ x, op.eval (w.map (fun i => (run g (List.ofFn x)).getD i false)) = f x) :
    ∃ h, Next g h 1 ∧ Known h f := by
  refine ⟨g ++ [⟨op,w⟩], ⟨_,rfl,?_,by simp⟩,r+g.length,by simp,?_⟩
  · intro j hj
    obtain rfl := List.mem_singleton.mp hj
    exact ⟨hop, hw⟩
  · intro x
    rw [runAppend]
    change ((run g (List.ofFn x)) ++ [_]).getD _ false = _
    rw [show r+g.length = (run g (List.ofFn x)).length by simp [runLength]]
    simpa [List.getD_eq_getElem?_getD] using hf x

private theorem andG {r : ℕ} {g : List Gate} {a b : Bit r}
    (ha : Known g a) (hb : Known g b) :
    ∃ h, Next g h 1 ∧ Known h (fun x => a x && b x) := by
  obtain ⟨i,_,hi⟩ := ha
  obtain ⟨j,_,hj⟩ := hb
  exact gate g .and (by simp) [i,j] (by simp) _ (by intro x; simp only [List.map_cons, List.map_nil, hi, hj]; simp [GateOp.eval])

private theorem orG {r : ℕ} {g : List Gate} {a b : Bit r}
    (ha : Known g a) (hb : Known g b) :
    ∃ h, Next g h 1 ∧ Known h (fun x => a x || b x) := by
  obtain ⟨i,_,hi⟩ := ha
  obtain ⟨j,_,hj⟩ := hb
  exact gate g .or (by simp) [i,j] (by simp) _ (by intro x; simp only [List.map_cons, List.map_nil, hi, hj]; simp [GateOp.eval])

private theorem notG {r : ℕ} {g : List Gate} {a : Bit r} (ha : Known g a) :
    ∃ h, Next g h 1 ∧ Known h (fun x => !(a x)) := by
  obtain ⟨i,_,hi⟩ := ha
  exact gate g .not (by simp) [i] (by simp) _ (by intro x; simp only [List.map_cons, List.map_nil, hi]; rfl)

private theorem many {r m : ℕ} (n : ℕ) (g : List Gate) (f : Fin m → Bit r)
    (one : ∀ i h u, Next g h u → ∃ l, Next h l n ∧ Known l (f i)) :
    ∃ h, Next g h (m*n) ∧ ∀ i, Known h (f i) := by
  induction m with
  | zero => exact ⟨g, by simpa using same g, fun i => i.elim0⟩
  | succ m ih =>
    obtain ⟨h,p,v⟩ := ih (fun i => f i.castSucc) (fun i => one i.castSucc)
    obtain ⟨l,q,z⟩ := one (Fin.last m) h _ p
    exact ⟨l,chain p q (by rw [Nat.succ_mul]),Fin.lastCases z (fun i => carry q (v i))⟩

private abbrev Input (b : ℕ) := Fin b → Bool

private def digit {b : ℕ} (x : Input b) (j : ℕ) := (List.ofFn x).getD j false

private def val {b : ℕ} (x : Input b) (n : ℕ) :=
  (Finset.range n).sum fun j => if digit x j then 2 ^ j else 0

private theorem valStep {b : ℕ} (x : Input b) (j : ℕ) :
    val x (j+1) = val x j + if digit x j then 2^j else 0 := Finset.sum_range_succ ..

private theorem valLt {b : ℕ} (x : Input b) (j : ℕ) : val x j < 2^j := by
  induction j with
  | zero => simp [val]
  | succ j ih =>
    rw [valStep, Nat.pow_succ]
    split <;> omega

private theorem gap {b : ℕ} (x : Input b) {j n : ℕ} (h : j ≤ n) :
    val x n = val x j ∨ 2^j ≤ val x n := by
  induction n, h using Nat.le_induction with
  | base => exact Or.inl rfl
  | succ n h ih =>
    rw [valStep]
    split
    · have : (2:ℕ)^j ≤ 2^n := Nat.pow_le_pow_right (by decide) h
      omega
    · simpa using ih

private theorem highStep {b : ℕ} (x : Input b) {j : ℕ} (hj : j < b) :
    (decide (2^(j+1) ≤ val x b) || digit x j) = decide (2^j ≤ val x b) := by
  have hg := gap x (j := j+1) (n := b) (by omega)
  rw [valStep] at hg
  have hl := valLt x j
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  rw [Nat.pow_succ] at hg ⊢
  cases hd : digit x j <;> simp [hd] at hg ⊢ <;> omega

private theorem strictStep {b : ℕ} (x : Input b) {j : ℕ} (hj : j < b) :
    (decide (2^(j+1) ≤ val x b) || (digit x j && decide (0 < val x j))) =
      decide (2^j < val x b) := by
  have hg := gap x (j := j+1) (n := b) (by omega)
  rw [valStep] at hg
  have hl := valLt x j
  have hp : 0 < (2:ℕ)^j := by positivity
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  rw [Nat.pow_succ] at hg ⊢
  cases hd : digit x j <;> simp [hd] at hg ⊢ <;> omega

private theorem inputKnown {b : ℕ} (g : List Gate) {j : ℕ} (hj : j < b) :
    Known g (fun x : Input b => digit x j) := by
  exact ⟨j, by omega, fun x => runOld _ _ (by simpa using hj)⟩

private theorem scan {b : ℕ} (g : List Gate) (m : ℕ) (f : ℕ → Bit b) (base : Known g (f 0))
    (step : ∀ j < m, ∀ h u, Next g h u → Known h (f j) →
      ∃ l, Next h l 1 ∧ Known l (f (j+1))) :
    ∃ h, Next g h m ∧ ∀ j ≤ m, Known h (f j) := by
  induction m with
  | zero => exact ⟨g, same g, by simpa using base⟩
  | succ m ih =>
    obtain ⟨h,p,hf⟩ := ih (fun j hj => step j (by omega))
    obtain ⟨l,q,hl⟩ := step m (by omega) h _ p (hf m (by omega))
    refine ⟨l, chain p q (by omega), fun j hj => ?_⟩
    by_cases he : j = m+1
    · simpa only [he] using hl
    · exact carry q (hf j (by omega))

private theorem combine {b n : ℕ} (g : List Gate) (f : Fin n → Bit b)
    (hf : ∀ i, Known g (f i)) (hz : Known g (fun _ : Input b => false)) :
    ∃ h, Next g h n ∧ Known h (fun x => decide (∃ j, f j x = true)) := by
  induction n with
  | zero => exact ⟨g,same g,by simpa using hz⟩
  | succ n ih =>
    obtain ⟨h,p,hf'⟩ := ih (fun j x => f j.castSucc x) (fun j => hf j.castSucc)
    obtain ⟨l,q,hl⟩ := orG hf' (carry p (hf (Fin.last n)))
    refine ⟨l,chain p q (by omega),?_⟩
    convert hl using 1
    funext x
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, Bool.or_eq_true, Fin.exists_fin_succ']

private theorem build (b : ℕ) (hb : 0 < b) :
    ∃ g : List Gate, ok g ∧ g.length ≤ b^2 + 14*b ∧
      ∀ k : Fin b, Known g (fun x : Input b => (Nat.clog 2 (val x b)).testBit k) := by
  obtain ⟨g,p,hz⟩ := gate (r := b) [] .or (by simp) [] (by simp) (fun _ => false)
    (fun _ => rfl)
  obtain ⟨a,pa,ha⟩ := scan g b (fun j x : _ => decide (0 < val x j))
    (by simpa [val] using hz) (by
      intro j hj h u _ hlow
      obtain ⟨l,q,hl⟩ := orG hlow (inputKnown h hj)
      refine ⟨l,q,?_⟩
      convert hl using 1
      funext x
      rw [valStep]
      cases hd : digit x j <;> simp)
  obtain ⟨d,pd,hd⟩ := scan a b (fun j x : _ => decide (2^(b-j) ≤ val x b))
    (by simpa [Nat.not_le.mpr (valLt _ _)] using carry pa hz) (by
      intro j hj h u _ hhigh
      let k := b-(j+1)
      have hk : k < b := by dsimp [k]; omega
      have he : b-j = k+1 := by dsimp [k]; omega
      rw [he] at hhigh
      obtain ⟨l,q,hl⟩ := orG hhigh (inputKnown h hk)
      exact ⟨l,q,by simpa only [highStep _ hk] using hl⟩)
  have high (j : ℕ) (hj : j ≤ b) :
      Known d (fun x : Input b => decide (2^j ≤ val x b)) := by
    simpa only [show b-(b-j) = j by omega] using hd (b-j) (by omega)
  obtain ⟨e,pe,he⟩ := many 2 d (fun i : Fin b => fun x : Input b => decide (2^i.val < val x b)) (by
    intro i h u r
    obtain ⟨l,q,hl⟩ := andG (inputKnown h i.isLt) (carry r (carry pd (ha i (by omega))))
    obtain ⟨t,s,ht⟩ := orG (carry q (carry r (high (i+1) (by omega)))) hl
    exact ⟨t,chain q s (by decide),by simpa only [strictStep _ i.isLt] using ht⟩)
  have zeroE := carry pe (carry pd (carry pa hz))
  have strict (j : ℕ) (hj : j ≤ b) : Known e (fun x : Input b => decide (2^j < val x b)) := by
    by_cases h : j < b
    · exact he ⟨j,h⟩
    · obtain rfl : j = b := by omega
      simpa [Nat.not_lt.mpr (Nat.le_of_lt (valLt _ _))] using zeroE
  obtain ⟨v,pv,hv⟩ := many 2 e (fun i : Fin b => fun x : Input b =>
    decide (Nat.clog 2 (val x b) = i.val+1)) (by
      intro i h u r
      obtain ⟨l,q,hl⟩ := notG (carry r (strict (i.val+1) (by omega)))
      obtain ⟨t,s,ht⟩ := andG (carry q (carry r (he i))) hl
      refine ⟨t,chain q s (by decide),?_⟩
      convert ht using 1
      funext x
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
        ← Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)]
      omega)
  let f (k i : Fin b) (x : Input b) :=
    if (i.val+1).testBit k then decide (Nat.clog 2 (val x b) = i.val+1) else false
  obtain ⟨t,pt,ht⟩ := many b v (fun k : Fin b => fun x : Input b =>
    decide (∃ i, f k i x = true)) (by
      intro k h u r
      apply combine
      · intro i
        by_cases hi : (i.val+1).testBit k = true
        · simpa [f,hi] using carry r (hv i)
        · simpa [f,hi] using carry r (carry pv zeroE)
      · exact carry r (carry pv zeroE))
  have allG := chain (chain (chain (chain (chain p pa (le_refl _)) pd (le_refl _)) pe
    (le_refl _)) pv (le_refl _)) pt (le_refl _)
  obtain ⟨gs,hh,hok,hlen⟩ := allG
  simp only [List.nil_append] at hh
  refine ⟨t,hh ▸ hok,by rw [hh]; simp only [pow_two]; omega,?_⟩
  intro k
  convert ht k using 1
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  let n := Nat.clog 2 (val x b)
  have hn : n ≤ b := (Nat.clog_le_iff_le_pow (by decide)).2 (Nat.le_of_lt (valLt x b))
  change n.testBit k = true ↔ ∃ i : Fin b, (if (i.val+1).testBit k then decide (n = i.val+1) else false) = true
  constructor
  · intro h
    have hp : 0 < n := by
      by_contra! he
      simp [show n = 0 by omega] at h
    let i : Fin b := ⟨n-1, by omega⟩
    exact ⟨i,by simp [show i.val+1 = n by dsimp [i]; omega,h]⟩
  · rintro ⟨i,hi⟩
    split at hi
    · rename_i h
      simpa only [of_decide_eq_true hi] using h
    · contradiction

end PEqualNP.Outside.L_clb_606

theorem PEqualNP.Outside.L_clb_606 : ∀ b : ℕ, ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (out : Fin b → ℕ),
  PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ b ^ 2 + 14 * b ∧
  ∀ (x : Fin b → Bool) (i : Fin b),
    (C.wires (List.ofFn x)).getD (out i) false =
      Nat.testBit (Nat.clog 2 ((Finset.range b).sum (fun j => if (List.ofFn x).getD j false = true then 2 ^ j else 0))) (i : ℕ) := by
  intro b
  by_cases hb : 0 < b
  · obtain ⟨g,hg,hs,ho⟩ := L_clb_606.build b hb
    choose out _ hv using ho
    exact ⟨⟨g,0⟩,out,hg,hs,fun x i => hv i x⟩
  · obtain rfl : b = 0 := by omega
    exact ⟨⟨[],0⟩,Fin.elim0,by simp [PEqualNP.MetaComplexity.FanInTwo],by decide,fun _ i => i.elim0⟩
