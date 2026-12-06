import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_601

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

variable {X : Type} {n : ℕ}

def run (gs : List Gate) (w : List Bool) : List Bool :=
  (Circuit.mk gs 0).wires w

theorem runCat (gs hs : List Gate) (w : List Bool) :
    run (gs ++ hs) w = run hs (run gs w) := by
  simp [run, Circuit.wires, List.foldl_append]

theorem runLen (gs : List Gate) (w : List Bool) :
    (run gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [run, Circuit.wires]
  | cons g gs ih =>
    change (run gs (w ++ [_])).length = _
    rw [ih]
    simp
    omega

def OK (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

def negs (gs : List Gate) := (gs.filter (fun g => g.op.eval [true] = false)).length

def Has (v : X → Fin n → Bool) (gs : List Gate) (f : X → Bool) : Prop :=
  ∃ i < n + gs.length, ∀ x, (run gs (List.ofFn (v x))).getD i false = f x

def Grows (v : X → Fin n → Bool) (G H : List Gate) (a b : ℕ) : Prop :=
  H.length ≤ G.length + a ∧ negs H ≤ negs G + b ∧
  ((∀ g ∈ G, OK g) → ∀ g ∈ H, OK g) ∧
  ∀ ⦃f⦄, Has v G f → Has v H f

theorem stay (v : X → Fin n → Bool) (G : List Gate) : Grows v G G 0 0 :=
  ⟨by simp, by simp, id, fun _ h => h⟩

variable {v : X → Fin n → Bool} {G H K : List Gate} {a b c d : ℕ}

theorem Grows.keep (h : Grows v G H a b) {f} (hf : Has v G f) : Has v H f :=
  h.2.2.2 hf

theorem Grows.join (h : Grows v G H a b) (j : Grows v H K c d) :
    Grows v G K (a + c) (b + d) :=
  ⟨by have := h.1; have := j.1; omega, by have := h.2.1; have := j.2.1; omega,
   j.2.2.1 ∘ h.2.2.1, fun _ hf => j.keep (h.keep hf)⟩

theorem Grows.bound (h : Grows v G H a b) (ha : a ≤ c) (hb : b ≤ d) :
    Grows v G H c d :=
  ⟨by have := h.1; omega, by have := h.2.1; omega, h.2.2⟩

def Builds (v : X → Fin n → Bool) (G : List Gate) (a b : ℕ) (P : List Gate → Prop) :=
  ∃ H, Grows v G H a b ∧ P H

theorem gate {fs : List (X → Bool)} (op : GateOp)
    (hf : ∀ f ∈ fs, Has v G f) (hok : OK ⟨op, List.range fs.length⟩) :
    Builds v G 1 (if op.eval [true] = false then 1 else 0)
      (fun H => Has v H (fun x => op.eval (fs.map (fun f => f x)))) := by
  classical
  let pick (f : X → Bool) := if h : Has v G f then h.choose else 0
  let g : Gate := ⟨op, fs.map pick⟩
  have hval (f) (h : Has v G f) (x : X) :
      (run G (List.ofFn (v x))).getD (pick f) false = f x := by
    simpa [pick, h] using h.choose_spec.2 x
  have he (x : X) : run (G ++ [g]) (List.ofFn (v x)) =
      run G (List.ofFn (v x)) ++ [op.eval (fs.map (fun f => f x))] := by
    rw [runCat]
    change _ ++ [op.eval ((fs.map pick).map _)] = _
    rw [List.map_map]
    congr 3
    apply List.map_congr_left
    intro f hm
    exact hval f (hf f hm) x
  refine ⟨G ++ [g], ⟨by simp, ?_, ?_, ?_⟩, n + G.length, by simp, ?_⟩
  · by_cases ht : op.eval [true] = false <;> simp [negs, List.filter_append, g, ht]
  · intro h i hi
    simp only [List.mem_append, List.mem_singleton] at hi
    rcases hi with hi | rfl
    · exact h i hi
    · exact ⟨hok.1, by simpa [g] using (show (List.range fs.length).length ≤ 2 from hok.2)⟩
  · intro f hf'
    obtain ⟨i, hi, h⟩ := hf'
    refine ⟨i, by simp; omega, fun x => ?_⟩
    rw [he, List.getD_append _ _ _ _ (by simpa [runLen] using hi), h]
  · intro x
    rw [he]
    have hl : (run G (List.ofFn (v x))).length = n + G.length := by simp [runLen]
    rw [← hl]
    simp

theorem conjGate {f g : X → Bool} (hf : Has v G f) (hg : Has v G g) :
    Builds v G 1 0 (fun H => Has v H (fun x => f x && g x)) := by
  simpa [GateOp.eval] using gate (fs := [f,g]) .and (by simpa using And.intro hf hg)
    (by simp [OK])

theorem disjGate {f g : X → Bool} (hf : Has v G f) (hg : Has v G g) :
    Builds v G 1 0 (fun H => Has v H (fun x => f x || g x)) := by
  simpa [GateOp.eval] using gate (fs := [f,g]) .or (by simpa using And.intro hf hg)
    (by simp [OK])

theorem notGate {f : X → Bool} (hf : Has v G f) :
    Builds v G 1 1 (fun H => Has v H (fun x => !(f x))) := by
  simpa [GateOp.eval] using gate (fs := [f]) .not (by simpa using hf) (by simp [OK])

theorem constants (v : X → Fin n → Bool) (G : List Gate) :
    Builds v G 2 0 (fun H => Has v H (fun _ => false) ∧ Has v H (fun _ => true)) := by
  obtain ⟨H, h, hf⟩ := gate (v := v) (G := G) (fs := []) .or (by simp) (by simp [OK])
  obtain ⟨K, j, ht⟩ := gate (v := v) (G := H) (fs := []) .and (by simp) (by simp [OK])
  exact ⟨K, h.join j, j.keep hf, ht⟩

theorem inputWire (v : X → Fin n → Bool) (i : Fin n) :
    Has v [] (fun x => v x i) := by
  refine ⟨i, by simp, fun x => ?_⟩
  change (List.ofFn (v x)).getD i.val false = _
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp

theorem xorGate {f g : X → Bool} (hf : Has v G f) (hg : Has v G g) :
    Builds v G 4 1 (fun H => Has v H (fun x => Bool.xor (f x) (g x))) := by
  obtain ⟨A, a, ha⟩ := conjGate hf hg
  obtain ⟨B, b, hb⟩ := disjGate (a.keep hf) (a.keep hg)
  obtain ⟨C, c, hc⟩ := notGate (b.keep ha)
  obtain ⟨D, d, hd⟩ := conjGate (c.keep hb) hc
  refine ⟨D, ((a.join b).join c).join d, ?_⟩
  convert hd using 1
  funext x
  cases f x <;> cases g x <;> rfl

def nextBit (p q c z : Bool) := if Bool.xor p q then z else c

theorem cell {p q r z : X → Bool} (hp : Has v G p) (hq : Has v G q)
    (hr : Has v G r) (hz : Has v G z) :
    Builds v G 12 3 (fun H => Has v H (fun x => Bool.xor (Bool.xor (p x) (q x)) (r x)) ∧
      Has v H (fun x => nextBit (p x) (q x) (r x) (z x))) := by
  obtain ⟨A, a, ha⟩ := xorGate hp hq
  obtain ⟨B, b, hb⟩ := xorGate ha (a.keep hr)
  obtain ⟨C, c, hc⟩ := conjGate (b.keep ha) ((a.join b).keep hz)
  obtain ⟨D, d, hd⟩ := notGate (c.keep (b.keep ha))
  obtain ⟨E, e, he⟩ := conjGate hd ((((a.join b).join c).join d).keep hr)
  obtain ⟨F, f, hF⟩ := disjGate ((d.join e).keep hc) he
  refine ⟨F, ((((a.join b).join c).join d).join e).join f,
    (((c.join d).join e).join f).keep hb, ?_⟩
  convert hF using 1
  funext x
  cases p x <;> cases q x <;> cases r x <;> cases z x <;> rfl

def borrow (p q : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | i+1 => nextBit (p i) (q i) (borrow p q i) (q i)

def digit (p q : ℕ → Bool) (i : ℕ) := Bool.xor (Bool.xor (p i) (q i)) (borrow p q i)

def signBit (p q : ℕ → Bool) (i : ℕ) := nextBit (p i) (q i) (borrow p q i) (p i)

theorem rows (v : X → Fin n → Bool) (p q : X → ℕ → Bool) (k : ℕ)
    (hp : ∀ j < k, Has v [] (fun x => p x j)) (hq : ∀ j < k, Has v [] (fun x => q x j)) :
    Builds v [] (2+12*k) (3*k) (fun H =>
      (∀ j < k, Has v H (fun x => digit (p x) (q x) j)) ∧
      Has v H (fun x => borrow (p x) (q x) k)) := by
  induction k with
  | zero =>
    obtain ⟨H, h, hf, _⟩ := constants v []
    exact ⟨H, h, by simp, hf⟩
  | succ k ih =>
    obtain ⟨H, h, hs, hc⟩ := ih (fun j hj => hp j (by omega)) (fun j hj => hq j (by omega))
    have hb := h.keep (hq k (by omega))
    obtain ⟨K, g, hv, hn⟩ := cell (h.keep (hp k (by omega))) hb hc hb
    refine ⟨K, (h.join g).bound (by omega) (by omega), fun j hj => ?_, hn⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | rfl
    · exact g.keep (hs j hj)
    · exact hv

def pushBit (i : ℕ) (z : Bool) (u : ℕ) := if z then 2^i + u else u

def pack (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | i+1 => pushBit i (f i) (pack f i)

theorem push_lt {i u : ℕ} (z : Bool) (hu : u < 2^i) :
    pushBit i z u < 2^(i+1) := by
  cases z <;> simp only [pushBit, Bool.false_eq_true, ite_false, ite_true, pow_succ] <;> omega

theorem pack_lt (f : ℕ → Bool) (i : ℕ) : pack f i < 2^i := by
  induction i with
  | zero => simp [pack]
  | succ i ih => exact push_lt _ ih

theorem push_low {i j u : ℕ} (hj : j < i) (z : Bool) :
    (pushBit i z u).testBit j = u.testBit j := by
  cases z
  · rfl
  · exact Nat.testBit_two_pow_add_gt hj u

theorem push_high {i u : ℕ} (hu : u < 2^i) (z : Bool) :
    (pushBit i z u).testBit i = z := by
  cases z
  · exact Nat.testBit_lt_two_pow hu
  · exact (Nat.testBit_two_pow_add_eq u i).trans (by rw [Nat.testBit_lt_two_pow hu]; rfl)

theorem pack_bit (f : ℕ → Bool) (i j : ℕ) (hj : j < i) : (pack f i).testBit j = f j := by
  induction i with
  | zero => omega
  | succ i ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | rfl
    · exact (push_low hj _).trans (ih hj)
    · exact push_high (pack_lt f _) _

def raw (f : ℕ → Bool) (i : ℕ) : ℤ :=
  (Finset.range i).sum (fun j => if f j then (2 : ℤ)^j else 0)

theorem raw_succ (f : ℕ → Bool) (i : ℕ) :
    raw f (i+1) = raw f i + (if f i then (2:ℤ)^i else 0) := by
  simp [raw, Finset.sum_range_succ]

theorem diff_eq (p q : ℕ → Bool) (i : ℕ) : raw p i - raw q i =
    (pack (digit p q) i : ℤ) - (if borrow p q i then (2:ℤ)^i else 0) := by
  induction i with
  | zero => simp [pack, raw, borrow]
  | succ i ih =>
    rw [raw_succ, raw_succ]
    cases hp : p i <;> cases hq : q i <;> cases hc : borrow p q i <;>
      simp [pack, pushBit, digit, borrow, nextBit, hp, hq, hc, pow_succ] at * <;> omega

def signedVal (p : ℕ → Bool) (k : ℕ) :=
  raw p (k+1) - (if p k then (2:ℤ)^(k+1) else 0)

def resultVal (p q : ℕ → Bool) (k : ℕ) :=
  pushBit (k+1) (signBit p q k) (pack (digit p q) (k+1))

theorem signed_eq (p q : ℕ → Bool) (k : ℕ) : signedVal p k - signedVal q k =
    (resultVal p q k : ℤ) - (2:ℤ)^(k+1+1) * (if signBit p q k then 1 else 0) := by
  have ih := diff_eq p q k
  unfold signedVal
  rw [raw_succ, raw_succ]
  cases hp : p k <;> cases hq : q k <;> cases hc : borrow p q k <;>
    simp [resultVal, pack, pushBit, digit, nextBit, signBit, hp, hq, hc, pow_succ] at * <;> omega

theorem residue (p q : ℕ → Bool) (k : ℕ) :
    ((signedVal p k - signedVal q k) % (2:ℤ)^(k+1+1)).toNat = resultVal p q k := by
  have h : resultVal p q k < 2^(k+1+1) := push_lt _ (pack_lt _ _)
  rw [signed_eq, Int.sub_mul_emod_self_left, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast h),
    Int.toNat_natCast]

def readAt {m : ℕ} (x : Fin m → Bool) (i : ℕ) := (List.ofFn x).getD i false

theorem inputAt {m i : ℕ} (hi : i < m) :
    Has (id : (Fin m → Bool) → Fin m → Bool) [] (fun x => readAt x i) := by
  exact ⟨i, by simpa using hi, fun _ => rfl⟩

theorem solveRow (k : ℕ) :
    ∃ (C : Circuit) (out : Fin (k+1+1) → ℕ), FanInTwo C ∧ C.size ≤ 14*(k+1) ∧
    ∀ (x : Fin (2*(k+1)) → Bool) (i : Fin (k+1+1)),
      (C.wires (List.ofFn x)).getD (out i) false =
        (resultVal (readAt x) (fun j => readAt x (k+1+j)) k).testBit i := by
  let v := (id : (Fin (2*(k+1)) → Bool) → Fin (2*(k+1)) → Bool)
  let p (x : Fin (2*(k+1)) → Bool) := readAt x
  let q (x : Fin (2*(k+1)) → Bool) (j : ℕ) := readAt x (k+1+j)
  obtain ⟨H, h, hs, hc⟩ := rows v p q k (fun _ hj => inputAt (by omega))
    (fun _ hj => inputAt (by omega))
  have ha : Has v H (fun x => p x k) := h.keep (inputAt (by omega))
  have hb : Has v H (fun x => q x k) := h.keep (inputAt (by omega))
  obtain ⟨K, g, hd, ht⟩ := cell ha hb hc ha
  have allBits (i : Fin (k+1+1)) :
      Has v K (fun x => (resultVal (p x) (q x) k).testBit i) := by
    by_cases hi : i.val < k+1
    · have he (x) : (resultVal (p x) (q x) k).testBit i = digit (p x) (q x) i :=
        (push_low hi _).trans (pack_bit _ _ _ hi)
      simp only [he]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hj | hj
      · exact g.keep (hs _ hj)
      · simpa only [hj, digit] using hd
    · have hi' : i.val = k+1 := by omega
      simp only [hi', resultVal, push_high (pack_lt _ _)]
      exact ht
  refine ⟨⟨K, 0⟩, fun i => (allBits i).choose, (h.join g).2.2.1 (by simp), ?_,
    fun x i => (allBits i).choose_spec.2 x⟩
  change K.length ≤ _
  have hlen := (h.join g).1
  simp only [List.length_nil, Nat.zero_add] at hlen
  omega

end PEqualNP.Outside.L_clb_601

theorem PEqualNP.Outside.L_clb_601 : ∀ b : ℕ, 1 ≤ b → ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (out : Fin (b + 1) → ℕ),
  PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 * b ∧
  ∀ (x : Fin (2 * b) → Bool) (i : Fin (b + 1)),
    (C.wires (List.ofFn x)).getD (out i) false =
      Nat.testBit (Int.toNat ((((Finset.range b).sum (fun j => if (List.ofFn x).getD j false = true then (2 : ℤ) ^ j else 0) -
          (if (List.ofFn x).getD (b - 1) false = true then (2 : ℤ) ^ b else 0)) -
        ((Finset.range b).sum (fun j => if (List.ofFn x).getD (b + j) false = true then (2 : ℤ) ^ j else 0) -
          (if (List.ofFn x).getD (b + (b - 1)) false = true then (2 : ℤ) ^ b else 0))) % 2 ^ (b + 1))) (i : ℕ) := by
  intro b hb
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  obtain ⟨C, out, hfan, hsize, hbits⟩ := PEqualNP.Outside.L_clb_601.solveRow k
  refine ⟨C, out, hfan, hsize, fun x i => ?_⟩
  rw [hbits]
  exact congrArg (fun u : ℕ => u.testBit i) (PEqualNP.Outside.L_clb_601.residue
    (PEqualNP.Outside.L_clb_601.readAt x) (fun j => PEqualNP.Outside.L_clb_601.readAt x (k+1+j)) k).symm
