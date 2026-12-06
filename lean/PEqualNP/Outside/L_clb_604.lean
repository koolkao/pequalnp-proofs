import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_604

open CircuitLowerBounds

abbrev Gates := List Gate
abbrev Signal := List Bool → Bool

def run (s : Gates) (x : List Bool) := (Circuit.mk s 0).wires x

def Has (b : ℕ) (s : Gates) (f : Signal) : Prop :=
  ∃ j < b + s.length, ∀ x : List Bool, x.length = b → (run s x).getD j false = f x

def Good (s : Gates) := MetaComplexity.FanInTwo ⟨s, 0⟩

def More (b n : ℕ) (s t : Gates) := t.length ≤ s.length + n ∧
  (Good s → Good t) ∧ ∀ f, Has b s f → Has b t f

theorem same (b : ℕ) (s : Gates) : More b 0 s s := ⟨by simp, id, fun _ => id⟩

theorem join {b m n k : ℕ} {s t u : Gates} (p : More b m s t) (q : More b n t u)
    (h : m + n ≤ k) : More b k s u :=
  ⟨by have := p.1; have := q.1; omega, q.2.1 ∘ p.2.1, fun f => q.2.2 f ∘ p.2.2 f⟩

def readAt (j : ℕ) : Signal := fun x => x.getD j false

theorem input {b j : ℕ} (h : j < b) : Has b [] (readAt j) :=
  ⟨j, by simpa using h, fun _ _ => rfl⟩

theorem runLen (s : Gates) (x : List Bool) : (run s x).length = x.length + s.length := by
  induction s generalizing x with
  | nil => rfl
  | cons g s ih =>
    change (run s (x ++ [_])).length = _
    rw [ih]
    simp only [List.length_append, List.length_nil, List.length_cons]
    omega

theorem gate {b : ℕ} (s : Gates) (g : Gate) (hg : Good [g]) (f : Signal)
    (hf : ∀ x : List Bool, x.length = b →
      g.op.eval (g.inputs.map fun j => (run s x).getD j false) = f x) :
    ∃ t, More b 1 s t ∧ Has b t f := by
  let t := s ++ [g]
  have hr (x : List Bool) : run t x = run s x ++
      [g.op.eval (g.inputs.map fun j => (run s x).getD j false)] := by
    simp [t, run, Circuit.wires, List.foldl_append]
  refine ⟨t, ⟨by simp [t], ?_, ?_⟩, b + s.length, by simp [t], ?_⟩
  · intro hs a ha
    rcases List.mem_append.mp ha with h | h
    · exact hs a h
    · exact hg a h
  · rintro F ⟨j, hj, hv⟩
    refine ⟨j, by simp [t]; omega, fun x hx => ?_⟩
    rw [hr, List.getD_append _ _ _ _ (by simpa [runLen, hx] using hj), hv x hx]
  · intro x hx
    rw [hr, List.getD_append_right _ _ _ _ (by simp [runLen, hx]), runLen, hx]
    simpa using hf x hx

theorem constant {b : ℕ} (s : Gates) (v : Bool) :
    ∃ t, More b 1 s t ∧ Has b t (fun _ => v) := by
  cases v
  · apply gate s ⟨.or, []⟩
    · simp [Good, MetaComplexity.FanInTwo]
    · intros; rfl
  · apply gate s ⟨.and, []⟩
    · simp [Good, MetaComplexity.FanInTwo]
    · intros; rfl

def combine (a : Bool) (x y : Bool) := if a then x && y else x || y

theorem binary {b : ℕ} {s : Gates} {f g : Signal} (hf : Has b s f) (hg : Has b s g)
    (a : Bool) : ∃ t, More b 1 s t ∧ Has b t (fun x => combine a (f x) (g x)) := by
  obtain ⟨i, _, hi⟩ := hf
  obtain ⟨j, _, hj⟩ := hg
  apply gate s ⟨if a then .and else .or, [i,j]⟩
  · cases a <;> simp [Good, MetaComplexity.FanInTwo]
  · intro x hx
    simp only [List.map_cons, List.map_nil, hi x hx, hj x hx]
    cases a <;> simp [combine, GateOp.eval]

theorem negate {b : ℕ} {s : Gates} {f : Signal} (hf : Has b s f) :
    ∃ t, More b 1 s t ∧ Has b t (fun x => !(f x)) := by
  obtain ⟨i, _, hi⟩ := hf
  apply gate s ⟨.not, [i]⟩
  · simp [Good, MetaComplexity.FanInTwo]
  · intro x hx
    simp only [List.map_cons, List.map_nil, hi x hx]
    rfl

def value (x : List Bool) : ℕ → ℕ
  | 0 => 0
  | k+1 => (if readAt k x then 2^k else 0) + value x k

theorem small (x : List Bool) (k : ℕ) : value x k < 2^k := by
  induction k with
  | zero => simp [value]
  | succ k ih => rw [value, pow_succ]; split <;> omega

theorem bits (x : List Bool) (k i : ℕ) (hi : i < k) :
    (value x k).testBit i = readAt i x := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [value]
    cases h : readAt k x <;> simp only [Bool.false_eq_true, ite_false, ite_true, Nat.zero_add]
    · obtain rfl | hlt := eq_or_lt_of_le (Nat.le_of_lt_succ hi)
      · exact (Nat.testBit_lt_two_pow (small x i)).trans h.symm
      · exact ih hlt
    · obtain rfl | hlt := eq_or_lt_of_le (Nat.le_of_lt_succ hi)
      · simp [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow (small x i), h]
      · rw [Nat.testBit_two_pow_add_gt hlt, ih hlt]

def geSig (k d : ℕ) : Signal := fun x => decide (d ≤ value x k)

theorem compareBits {b : ℕ} (s : Gates) (base : ∀ i < b, Has b s (readAt i))
    (k d : ℕ) (hk : k ≤ b) : ∃ t, More b (k+1) s t ∧ Has b t (geSig k d) := by
  induction k generalizing d with
  | zero => exact constant s (decide (d ≤ 0))
  | succ k ih =>
    let a := decide (2^k ≤ d)
    obtain ⟨t, p, ht⟩ := ih (if a then d-2^k else d) (by omega)
    obtain ⟨u, q, hu⟩ := binary (p.2.2 _ (base k (by omega))) ht a
    refine ⟨u, join p q (by omega), ?_⟩
    convert hu using 1
    funext x
    have hx := small x k
    dsimp [combine, geSig, value, a]
    by_cases hd : 2^k ≤ d <;> by_cases h : readAt k x = true <;>
      simp [hd, h] <;> omega

def high (k c : ℕ) : Signal := fun x => !(readAt k x) && geSig k (c+1) x
def low (k c : ℕ) : Signal := fun x => readAt k x && !(geSig k (2^k-c) x)

def Controls (b : ℕ) (s : Gates) (f : Signal) :=
  Has b s f ∧ Has b s (fun x => !(f x))

theorem carry {b n : ℕ} {s t : Gates} {f : Signal} (p : More b n s t)
    (hf : Controls b s f) : Controls b t f := ⟨p.2.2 _ hf.1, p.2.2 _ hf.2⟩

theorem controls (k c : ℕ) : ∃ s, More (k+1) (2*(k+1)+6) [] s ∧
    Controls (k+1) s (high k c) ∧ Controls (k+1) s (low k c) := by
  obtain ⟨s₁,p₁,h₁⟩ := compareBits (b := k+1) [] (fun _ h => input h) k (c+1) (by omega)
  obtain ⟨s₂,p₂,h₂⟩ := compareBits s₁ (fun _ h => p₁.2.2 _ (input h)) k (2^k-c) (by omega)
  have hs := p₂.2.2 _ (p₁.2.2 _ (input (Nat.lt_succ_self k)))
  obtain ⟨s₃,p₃,h₃⟩ := negate hs
  obtain ⟨s₄,p₄,h₄⟩ := binary h₃ (p₃.2.2 _ (p₂.2.2 _ h₁)) true
  have hh : Has (k+1) s₄ (high k c) := h₄
  obtain ⟨s₅,p₅,h₅⟩ := negate hh
  obtain ⟨s₆,p₆,h₆⟩ := negate (p₅.2.2 _ (p₄.2.2 _ (p₃.2.2 _ h₂)))
  have p₇ := join (join (join p₃ p₄ (by decide : 1+1 ≤ 2)) p₅ (by decide : 2+1 ≤ 3)) p₆
    (by decide : 3+1 ≤ 4)
  obtain ⟨s₇,p₈,h₇⟩ := binary (p₇.2.2 _ hs) h₆ true
  have hl : Has (k+1) s₇ (low k c) := h₇
  obtain ⟨s₈,p₉,h₈⟩ := negate hl
  have p := join p₁ p₂ (by omega : (k+1)+(k+1) ≤ 2*(k+1))
  have q := join p₈ p₉ (by decide : 1+1 ≤ 2)
  exact ⟨s₈, join p (join p₇ q (by decide : 4+2 ≤ 6)) (by omega),
    carry q (carry p₆ ⟨p₅.2.2 _ hh,h₅⟩), p₉.2.2 _ hl,h₈⟩

theorem selectBit {b : ℕ} {s : Gates} {f g : Signal} (hf : Controls b s f)
    (hg : Has b s g) (a : Bool) :
    ∃ t, More b 1 s t ∧ Has b t (fun x => if f x then a else g x) := by
  cases a with
  | false =>
    obtain ⟨t,p,h⟩ := binary hf.2 hg true
    refine ⟨t,p,?_⟩
    convert h using 1
    funext x
    cases f x <;> rfl
  | true =>
    obtain ⟨t,p,h⟩ := binary hf.1 hg false
    refine ⟨t,p,?_⟩
    convert h using 1
    funext x
    cases f x <;> rfl

def encode (b : ℕ) (z : ℤ) := (z % 2^b).toNat

def result (k c i : ℕ) : Signal := fun x =>
  if high k c x then (encode (k+1) c).testBit i
  else if low k c x then (encode (k+1) (-(c : ℤ))).testBit i
  else readAt i x

theorem buildBits (k c : ℕ) {s : Gates} (base : ∀ i < k+1, Has (k+1) s (readAt i))
    (hh : Controls (k+1) s (high k c)) (hl : Controls (k+1) s (low k c))
    (n : ℕ) (hn : n ≤ k+1) : ∃ t, More (k+1) (2*n) s t ∧
      ∀ i < n, Has (k+1) t (result k c i) := by
  induction n with
  | zero => exact ⟨s,same _ _, fun i hi => (Nat.not_lt_zero i hi).elim⟩
  | succ n ih =>
    obtain ⟨t,p,h⟩ := ih (by omega)
    obtain ⟨u,q,hu⟩ := selectBit (carry p hl) (p.2.2 _ (base n (by omega)))
      ((encode (k+1) (-(c : ℤ))).testBit n)
    obtain ⟨v,r,hv⟩ := selectBit (carry q (carry p hh)) hu ((encode (k+1) c).testBit n)
    refine ⟨v,join p (join q r (by decide : 1+1 ≤ 2)) (by omega), fun i hi => ?_⟩
    obtain rfl | hlt := eq_or_lt_of_le (Nat.le_of_lt_succ hi)
    · exact hv
    · exact r.2.2 _ (q.2.2 _ (h i hlt))

theorem sumVal (x : List Bool) (b : ℕ) :
    (Finset.range b).sum (fun j => if x.getD j false = true then (2 : ℤ)^j else 0) =
      (value x b : ℤ) := by
  induction b with
  | zero => simp [value]
  | succ b ih =>
    rw [Finset.sum_range_succ, ih, value]
    unfold readAt
    split <;> simp [*, add_comm]

def signed (k : ℕ) (x : List Bool) : ℤ :=
  (value x (k+1) : ℤ) - (if readAt k x then 2^(k+1) else 0)

theorem encSigned (k : ℕ) (x : List Bool) : encode (k+1) (signed k x) = value x (k+1) := by
  have hv : (value x (k+1) : ℤ) < 2^(k+1) := by exact_mod_cast small x (k+1)
  have he := Int.emod_eq_of_lt (Int.natCast_nonneg (value x (k+1))) hv
  unfold encode signed
  split
  · rw [Int.sub_emod, Int.emod_self, sub_zero, Int.emod_emod, he, Int.toNat_natCast]
  · rw [sub_zero, he, Int.toNat_natCast]

theorem interpreted (k c i : ℕ) (hi : i < k+1) (x : List Bool) :
    result k c i x = (encode (k+1) (max (-(c : ℤ)) (min (signed k x) (c : ℤ)))).testBit i := by
  have hu := small x k
  have hpow : (2 : ℤ)^(k+1) = 2^k + 2^k := by rw [pow_succ]; ring
  have hsign : signed k x = if readAt k x then (value x k : ℤ) - 2^k else (value x k : ℤ) := by
    unfold signed
    rw [value]
    split <;> simp [*]
  have castPow : (2:ℤ)^k = ((2^k : ℕ) : ℤ) := by norm_cast
  rw [castPow] at hsign
  unfold result high low geSig
  by_cases hs : readAt k x = true
  · simp [hs] at hsign ⊢
    have hn : signed k x ≤ c := by omega
    rw [min_eq_left hn]
    split
    · have hz : signed k x ≤ -(c : ℤ) := by omega
      rw [max_eq_left hz]
    · have hz : -(c : ℤ) ≤ signed k x := by omega
      rw [max_eq_right hz, encSigned, bits x (k+1) i hi]
  · simp [hs] at hsign ⊢
    split
    · have hz : (c : ℤ) ≤ signed k x := by omega
      rw [min_eq_right hz, max_eq_right (by omega)]
    · have hz : signed k x ≤ c := by omega
      have hy : -(c : ℤ) ≤ signed k x := by omega
      rw [min_eq_left hz, max_eq_right hy, encSigned, bits x (k+1) i hi]

end PEqualNP.Outside.L_clb_604

theorem PEqualNP.Outside.L_clb_604 : ∀ b c : ℕ, 1 ≤ b → c < 2 ^ (b - 1) → ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (out : Fin b → ℕ),
  PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 * b ∧
  ∀ (x : Fin b → Bool) (i : Fin b),
    (C.wires (List.ofFn x)).getD (out i) false =
      Nat.testBit (Int.toNat ((max (-(c : ℤ)) (min ((Finset.range b).sum (fun j => if (List.ofFn x).getD j false = true then (2 : ℤ) ^ j else 0) -
          (if (List.ofFn x).getD (b - 1) false = true then (2 : ℤ) ^ b else 0))
        (c : ℤ))) % 2 ^ b)) (i : ℕ) := by
  intro b c hb _
  cases b with
  | zero => omega
  | succ k =>
    obtain ⟨s,p,hh,hl⟩ := L_clb_604.controls k c
    obtain ⟨t,q,hs⟩ := L_clb_604.buildBits k c (fun _ h => p.2.2 _ (L_clb_604.input h))
      hh hl (k+1) le_rfl
    classical
    let out (i : Fin (k+1)) := (hs i i.isLt).choose
    refine ⟨⟨t,0⟩, out, q.2.1 (p.2.1 (by simp [L_clb_604.Good, MetaComplexity.FanInTwo])), ?_, ?_⟩
    · change t.length ≤ 14*(k+1)
      have h := p.1
      simp only [List.length_nil, Nat.zero_add] at h
      have := q.1
      omega
    · intro x i
      have h := (hs i i.isLt).choose_spec.2 (List.ofFn x) (List.length_ofFn (f := x))
      change (L_clb_604.run t (List.ofFn x)).getD (out i) false = _
      rw [show (L_clb_604.run t (List.ofFn x)).getD (out i) false = _ from h,
        L_clb_604.interpreted k c i i.isLt, L_clb_604.sumVal]
      rfl
