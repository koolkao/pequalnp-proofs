import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_607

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

private theorem inputKnown {b : ℕ} (g : List Gate) {j : ℕ} (hj : j < b) :
    Known g (fun x : Input b => digit x j) := by
  exact ⟨j, by omega, fun x => runOld _ _ (by simpa using hj)⟩

private def value {r : ℕ} (x : Input r) (a n : ℕ) :=
  (Finset.range n).sum fun j => if digit x (a+j) then 2^j else 0

private theorem valueStep {r} (x : Input r) (a n : ℕ) :
    value x a (n+1) = value x a n + if digit x (a+n) then 2^n else 0 :=
  Finset.sum_range_succ ..

private theorem valueLt {r} (x : Input r) (a n : ℕ) : value x a n < 2^n := by
  induction n with
  | zero => simp [value]
  | succ n ih =>
    rw [valueStep,Nat.pow_succ]
    split <;> omega

private theorem valueBit {r} (x : Input r) (n i : ℕ) (hi : i < n) :
    (value x 0 n).testBit i = digit x i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [valueStep,Nat.zero_add]
    have hz := Nat.testBit_lt_two_pow (valueLt x 0 n)
    by_cases he : i = n
    · subst i
      cases h : digit x n <;> simp [Nat.add_comm,Nat.testBit_two_pow_add_eq,hz]
    · have hil : i < n := by omega
      cases h : digit x n <;> simp [Nat.add_comm,Nat.testBit_two_pow_add_gt hil,ih hil]

private theorem gap {r} (x : Input r) (a : ℕ) {j n : ℕ} (h : j ≤ n) :
    value x a n = value x a j ∨ 2^j ≤ value x a n := by
  induction n, h using Nat.le_induction with
  | base => exact Or.inl rfl
  | succ n h ih =>
    rw [valueStep]
    split
    · have : (2:ℕ)^j ≤ 2^n := Nat.pow_le_pow_right (by decide) h
      omega
    · simpa using ih

private def shifted (b j i : ℕ) (x : Input (2*b)) :=
  (value x 0 b).testBit (i + value x b j)

private theorem outsideBit {b j i : ℕ} (h : b ≤ i) (x : Input (2*b)) :
    shifted b j i x = false :=
  Nat.testBit_lt_two_pow ((valueLt x 0 b).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))

private theorem stages (b n : ℕ) (hn : n ≤ b) (g : List Gate)
    (hz : Known g (fun _ : Input (2*b) => false)) :
    ∃ h, Next g h (n*(1+b*3)) ∧ ∀ i : Fin b, Known h (shifted b n i) := by
  induction n with
  | zero =>
    refine ⟨g,by simpa using same g,fun i => ?_⟩
    have he : shifted b 0 i = fun x => digit x i := by
      funext x
      change (value x 0 b).testBit (i.val + value x b 0) = _
      rw [show value x b 0 = 0 by simp [value],Nat.add_zero]
      exact valueBit x b i i.isLt
    rw [he]
    exact inputKnown g (by omega)
  | succ n ih =>
    obtain ⟨w,p,hw⟩ := ih (by omega)
    have ctrl := inputKnown (b := 2*b) w (j := b+n) (by omega)
    obtain ⟨v,q,hnot⟩ := notG ctrl
    obtain ⟨d,s,hd⟩ := many 3 v (fun i : Fin b => shifted b (n+1) i) (by
      intro i k l hk
      have cur := carry hk (carry q (hw i))
      have other : Known k (shifted b n (i.val+2^n)) := by
        by_cases h : i.val+2^n < b
        · exact carry hk (carry q (hw ⟨_,h⟩))
        · rw [show shifted b n (i.val+2^n) = fun _ => false from funext (outsideBit (by omega))]
          exact carry hk (carry q (carry p hz))
      obtain ⟨c,pc,hc⟩ := andG (carry hk hnot) cur
      obtain ⟨e,pe,he⟩ := andG (carry pc (carry hk (carry q ctrl))) (carry pc other)
      obtain ⟨f,pf,hf⟩ := orG (carry pe hc) he
      refine ⟨f,chain pc (chain pe pf (le_refl _)) (by decide),?_⟩
      convert hf using 1
      funext x
      simp only [shifted,valueStep]
      cases h : digit x (b+n) <;> simp [Nat.add_assoc,Nat.add_comm])
    exact ⟨d,chain p (chain q s (le_refl _)) (by rw [Nat.succ_mul]),hd⟩

private theorem mask (b t k : ℕ) (hk : t+k ≤ b) (g : List Gate)
    (ht : Known g (fun _ : Input (2*b) => true)) :
    ∃ h, Next g h (2*k) ∧ Known h (fun x : Input (2*b) => decide (value x b (t+k) = value x b t)) := by
  induction k with
  | zero => exact ⟨g,by simpa using same g,by simpa using ht⟩
  | succ k ih =>
    obtain ⟨v,p,hv⟩ := ih (by omega)
    obtain ⟨w,q,hw⟩ := notG (inputKnown (b := 2*b) v (j := b+(t+k)) (by omega))
    obtain ⟨z,s,hs⟩ := andG (carry q hv) hw
    refine ⟨z,chain p (chain q s (le_refl _)) (by omega),?_⟩
    convert hs using 1
    funext x
    rw [show t+(k+1) = (t+k)+1 by omega,valueStep]
    have hl := valueLt x b t
    have hp : (2:ℕ)^t ≤ 2^(t+k) := Nat.pow_le_pow_right (by decide) (by omega)
    cases h : digit x (b+(t+k)) <;> simp [show value x b (t+k) + 2^(t+k) ≠ value x b t by omega]

private theorem enough (n : ℕ) : 3*n+3 ≤ 2^(n+3) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show n+1+3 = (n+3)+1 by omega,Nat.pow_succ]
    omega

private theorem build (b : ℕ) (hb : 0 < b) :
    ∃ g : List Gate, ok g ∧ g.length ≤ b^2+14*b ∧
      ∀ i : Fin b, Known g (shifted b b i) := by
  let t := min b (b/3+3)
  have ht : t ≤ b := Nat.min_le_left .. 
  have hp : b ≤ 2^t := by
    dsimp [t]
    rcases le_total b (b/3+3) with h|h
    · rw [min_eq_left h]
      exact Nat.le_of_lt (Nat.lt_two_pow_self)
    · rw [min_eq_right h]
      have := enough (b/3)
      omega
  obtain ⟨a,p,ha⟩ := gate (r := 2*b) [] .or (by simp) [] (by simp) (fun _ => false) (fun _ => rfl)
  obtain ⟨v,q,hv⟩ := stages b t ht a ha
  obtain ⟨w,s,hw⟩ := notG (carry q ha)
  obtain ⟨m,u,hm⟩ := mask b t (b-t) (by omega) w (by simpa using hw)
  rw [show t+(b-t) = b by omega] at hm
  obtain ⟨f,y,hy⟩ := many 1 m (fun i : Fin b => shifted b b i) (by
    intro i z k hz
    obtain ⟨l,pl,hl⟩ := andG (carry hz hm) (carry hz (carry u (carry s (hv i))))
    refine ⟨l,pl,?_⟩
    convert hl using 1
    funext x
    by_cases h : value x b b = value x b t
    · simp [shifted,h]
    · have hh := (gap x b ht).resolve_left h
      have he : b ≤ i.val + value x b b := by omega
      have hf := Nat.testBit_lt_two_pow ((valueLt x 0 b).trans_le (Nat.pow_le_pow_right (by decide) he))
      simp [shifted,h,hf])
  obtain ⟨gs,he,hok,hlen⟩ := chain (chain (chain (chain p q (le_refl _)) s (le_refl _)) u (le_refl _)) y (le_refl _)
  simp only [List.nil_append] at he
  have ht' : t ≤ b/3+3 := Nat.min_le_right .. 
  have h3 : 3*t ≤ b+9 := by omega
  have hh := Nat.mul_le_mul_right b h3
  refine ⟨f,he ▸ hok,by rw [he]; nlinarith [Nat.sub_le b t],hy⟩

end PEqualNP.Outside.L_clb_607

theorem PEqualNP.Outside.L_clb_607 : ∀ b : ℕ, ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (out : Fin b → ℕ),
  PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ b ^ 2 + 14 * b ∧
  ∀ (x : Fin (2 * b) → Bool) (i : Fin b),
    (C.wires (List.ofFn x)).getD (out i) false =
      Nat.testBit ((Finset.range b).sum (fun j => if (List.ofFn x).getD j false = true then 2 ^ j else 0) /
        2 ^ ((Finset.range b).sum (fun j => if (List.ofFn x).getD (b + j) false = true then 2 ^ j else 0))) (i : ℕ) := by
  intro b
  by_cases hb : 0 < b
  · obtain ⟨g,hg,hs,ho⟩ := L_clb_607.build b hb
    choose out _ hv using ho
    refine ⟨⟨g,0⟩,out,hg,hs,fun x i => ?_⟩
    rw [Nat.testBit_div_two_pow]
    apply (hv i x).trans
    simp only [L_clb_607.shifted,L_clb_607.value,L_clb_607.digit,Nat.zero_add]
    rfl
  · obtain rfl : b = 0 := by omega
    exact ⟨⟨[],0⟩,Fin.elim0,by simp [PEqualNP.MetaComplexity.FanInTwo],by decide,fun _ i => i.elim0⟩
