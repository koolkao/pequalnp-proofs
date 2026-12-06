import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_840

open PEqualNP.ReadOnceFormula

variable {n : ℕ} {X : Type} (input : X → Fin n → Bool)

def Built (f : X → Bool) (k : ℕ) : Prop :=
  ∃ t : Formula n, t.leaves.length ≤ k ∧ ∀ x, t.eval (input x) = f x

private theorem gate {f g : X → Bool} {a b : ℕ} (op : Op)
    (hf : Built input f a) (hg : Built input g b) :
    Built input (fun x => match op with
      | .and => f x && g x
      | .or => f x || g x) (a+b) := by
  obtain ⟨s,hs,es⟩ := hf
  obtain ⟨t,ht,et⟩ := hg
  refine ⟨.node op s t, ?_, ?_⟩
  · simpa only [Formula.leaves,List.length_append] using Nat.add_le_add hs ht
  · intro x
    cases op <;> simp [Formula.eval, es, et]

private theorem weaken {f : X → Bool} {a b : ℕ}
    (h : Built input f a) (hab : a ≤ b) : Built input f b := by
  obtain ⟨t,ht,e⟩ := h
  exact ⟨t,ht.trans hab,e⟩

def Rails (f : X → Bool) (k : ℕ) : Prop :=
  ∀ v : Bool, Built input (fun x => decide (f x = v)) k

private theorem twoGate {f g : X → Bool} {k : ℕ} (op : Bool → Bool → Bool)
    (hf : Rails input f k) (hg : Rails input g k) :
    Rails input (fun x => op (f x) (g x)) (8*k) := by
  intro v
  let both (a b : Bool) := fun x => decide (f x = a) && decide (g x = b)
  have H (a b : Bool) : Built input (both a b) (k+k) := gate input .and (hf a) (hg b)
  let term (a b : Bool) := if op a b = v then both a b else
    fun x => decide (f x = false) && decide (f x = true)
  have ht (a b : Bool) : Built input (term a b) (k+k) := by
    dsimp only [term]
    split
    · exact H _ _
    · exact gate input .and (hf false) (hf true)
  have hh := gate input .or (gate input .or (ht false false) (ht false true))
    (gate input .or (ht true false) (ht true true))
  have he : (fun x => (term false false x || term false true x) ||
      (term true false x || term true true x)) = (fun x => decide (op (f x) (g x) = v)) := by
    funext x
    cases h : f x <;> cases j : g x <;> simp [term, both, h, j, ite_apply]
  change Built input _ _ at hh
  rw [← he]
  exact weaken input hh (by omega)

def Word (f : X → ℕ) (k : ℕ) : Prop :=
  ∀ i : ℕ, Rails input (fun x => (f x).testBit i) k

private def high (a b c : ℕ) := (a &&& b) ||| ((a ^^^ b) &&& c)

private theorem halves (a b : ℕ) : (a ^^^ b) + 2 * (a &&& b) = a+b := by
  induction a using Nat.binaryRec generalizing b with
  | zero => simp
  | bit i a ih =>
    induction b using Nat.binaryRec with
    | zero => simp
    | bit j b _ =>
      change Nat.bitwise Bool.xor (Nat.bit i a) (Nat.bit j b) +
        2 * Nat.bitwise Bool.and (Nat.bit i a) (Nat.bit j b) = _
      rw [Nat.bitwise_bit, Nat.bitwise_bit]
      have H := ih b
      change Nat.bitwise Bool.xor a b + 2 * Nat.bitwise Bool.and a b = a+b at H
      cases i <;> cases j <;> simp [Nat.bit_val] <;> omega

private theorem carrySum (a b c : ℕ) :
    (a ^^^ b ^^^ c) + 2 * high a b c = a+b+c := by
  have hij : (a &&& b) &&& ((a ^^^ b) &&& c) = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_land,Nat.testBit_xor,Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have eqor : (a &&& b) ||| ((a ^^^ b) &&& c) =
      (a &&& b) ^^^ ((a ^^^ b) &&& c) := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_land,Nat.testBit_xor,Nat.testBit_or]
    cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;> rfl
  have h := halves (a &&& b) ((a ^^^ b) &&& c)
  rw [hij] at h
  unfold high
  rw [eqor]
  have := halves a b
  have := halves (a ^^^ b) c
  omega

private theorem wider {f : X → Bool} {k t : ℕ} (h : Rails input f k) (e : k ≤ t) :
    Rails input f t := fun b => weaken input (h b) e

private theorem compress {a b c : X → ℕ} {k : ℕ} (A : Word input a k)
    (B : Word input b k) (C : Word input c k) (Z : Rails input (fun _ => false) k) :
    Word input (fun x => a x ^^^ b x ^^^ c x) (512*k) ∧
    Word input (fun x => high (a x) (b x) (c x) <<< 1) (512*k) := by
  constructor
  · intro i
    simp only [Nat.testBit_xor]
    exact wider input (twoGate input Bool.xor (twoGate input Bool.xor (A i) (B i))
      (wider input (C i) (by omega))) (by omega)
  · intro i
    cases i with
    | zero =>
      simpa [Nat.testBit_shiftLeft] using (wider input Z (show k ≤ 512*k by omega))
    | succ i =>
      simp only [Nat.testBit_shiftLeft, Nat.succ_le_succ_iff, Nat.zero_le, decide_true,
        Bool.true_and, Nat.succ_sub_one, high, Nat.testBit_or,Nat.testBit_land,Nat.testBit_xor]
      have ab := twoGate input Bool.and (A i) (B i)
      have ac := twoGate input Bool.and (twoGate input Bool.xor (A i) (B i))
        (wider input (C i) (by omega))
      exact wider input (twoGate input Bool.or (wider input ab (by omega)) ac) (by omega)

private theorem combine {a b c d : X → ℕ} {k : ℕ}
    (A : Word input a k) (B : Word input b k) (C : Word input c k)
    (D : Word input d k) (Z : Rails input (fun _ => false) k) :
    ∃ e f : X → ℕ, (∀ x, e x + f x = (a x + b x) + (c x + d x)) ∧
    Word input e (2^18*k) ∧ Word input f (2^18*k) := by
  obtain ⟨U,V⟩ := compress input A B C Z
  obtain ⟨W,J⟩ := compress input U V (fun i => wider input (D i) (by omega))
    (wider input Z (by omega))
  refine ⟨_,_,?_,fun i => wider input (W i) (by omega),fun i => wider input (J i) (by omega)⟩
  intro x
  have H := carrySum (a x) (b x) (c x)
  have K := carrySum (a x ^^^ b x ^^^ c x) (high (a x) (b x) (c x) <<< 1) (d x)
  simp only [Nat.shiftLeft_eq, pow_one] at K ⊢
  omega

private theorem tree (h j k : ℕ) (a : ℕ → X → ℕ)
    (A : ∀ i, Word input (a i) k) (Z : Rails input (fun _ => false) k) :
    ∃ e f : X → ℕ, (∀ x, e x + f x = ∑ i ∈ Finset.range (2^h), a (j+i) x) ∧
    Word input e ((2^18)^h*k) ∧ Word input f ((2^18)^h*k) := by
  induction h generalizing j with
  | zero =>
    refine ⟨a j,fun _ => 0,by simp,by simpa using A j,?_⟩
    intro i
    simpa using Z
  | succ h ih =>
    obtain ⟨b,c,H,B,C⟩ := ih j
    obtain ⟨d,e,J,D,E⟩ := ih (j+2^h)
    obtain ⟨f,g,K,F,G⟩ := combine input B C D E (wider input Z
      (Nat.le_mul_of_pos_left _ (by positivity)))
    refine ⟨f,g,?_,?_,?_⟩
    · intro x
      rw [K,H,J,pow_succ,Nat.mul_two,Finset.sum_range_add]
      simp only [Nat.add_assoc]
    · rw [pow_succ' (2^18), Nat.mul_assoc]
      exact F
    · rw [pow_succ' (2^18), Nat.mul_assoc]
      exact G

private theorem listGate (op : Op) {ι : Type} (l : List ι) (f : ι → X → Bool)
    (k : ℕ) (base : Bool) (z : Built input (fun _ => base) k)
    (H : ∀ i ∈ l, Built input (f i) k) :
    Built input (fun x => l.foldr (fun i s => match op with
      | .and => f i x && s | .or => f i x || s) base) ((l.length+1)*k) := by
  induction l with
  | nil => simpa using z
  | cons i l ih =>
    have F := gate input op (H i (by simp)) (ih (fun j hj => H j (by simp [hj])))
    convert F using 1
    · cases op <;> rfl
    · simp [Nat.add_mul]
      ring

private theorem allTests {ι : Type} [Fintype ι] (f : ι → X → Bool) (k : ℕ)
    (z : Built input (fun _ => true) k) (H : ∀ i, Built input (f i) k) [DecidableEq ι] :
    Built input (fun x => decide (∀ i, f i x = true)) ((Fintype.card ι+1)*k) := by
  classical
  have eqn (l : List ι) (x : X) : l.foldr (fun i s => f i x && s) true =
      decide (∀ i ∈ l, f i x = true) := by
    induction l with
    | nil => simp
    | cons i l ih => simp [ih]
  have h := listGate input .and Finset.univ.toList f k true z (fun i _ => H i)
  simpa [eqn] using h

private theorem anyTest {ι : Type} [Fintype ι] (f : ι → X → Bool) (k : ℕ)
    (z : Built input (fun _ => false) k) (H : ∀ i, Built input (f i) k) :
    Built input (fun x => decide (∃ i, f i x = true)) ((Fintype.card ι+1)*k) := by
  classical
  have eqn (l : List ι) (x : X) : l.foldr (fun i s => f i x || s) false =
      decide (∃ i ∈ l, f i x = true) := by
    induction l with
    | nil => simp
    | cons i l ih => simp [ih]
  have h := listGate input .or Finset.univ.toList f k false z (fun i _ => H i)
  simpa [eqn] using h

private theorem wordEq {f : X → ℕ} {k N : ℕ} (h : Word input f k)
    (Z : Built input (fun _ => true) k) (hN : ∀ x, f x < N) (v : Fin N) :
    Built input (fun x => decide (f x = v.val)) ((N+1)*k) := by
  have H := allTests input (fun (i : Fin N) x => decide ((f x).testBit i = v.val.testBit i))
    k Z (fun i => h i _)
  have EQ (x : X) : (∀ i : Fin N, decide ((f x).testBit i = v.val.testBit i) = true) ↔ f x = v := by
    constructor
    · intro he
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : i < N
      · exact of_decide_eq_true (he ⟨i,hi⟩)
      · have hn := @Nat.lt_two_pow_self i
        rw [Nat.testBit_eq_false_of_lt (show f x < 2^i by have := hN x; omega),
          Nat.testBit_eq_false_of_lt (show v.val < 2^i by omega)]
    · intro e i
      simp [e]
  simpa only [EQ,Fintype.card_fin] using H

private theorem wordTest {e f : X → ℕ} {k N : ℕ} (p τ : ℕ) (E : Word input e k)
    (F : Word input f k) (Z : Rails input (fun _ => false) k) (hN : ∀ x, e x + f x < N) :
    Built input (fun x => decide ((e x+f x)%p = τ%p)) (((N*N+1)*(2*(N+1)))*k) := by
  have z : Built input (fun _ => false) k := by simpa using Z true
  have t : Built input (fun _ => true) k := by simpa using Z false
  let I := Fin N × Fin N
  let test (i : I) (x : X) := decide (e x = i.1.val ∧ f x = i.2.val ∧
    (i.1.val+i.2.val)%p = τ%p)
  have T (i : I) : Built input (test i) (2*((N+1)*k)) := by
    by_cases h : (i.1.val+i.2.val)%p = τ%p
    · have a := wordEq input E t (fun x => by have := hN x; omega) i.1
      have b := wordEq input F t (fun x => by have := hN x; omega) i.2
      simpa [test,h,two_mul] using gate input .and a b
    · simpa [test,h] using (weaken input z (show k ≤ 2*((N+1)*k) by
        have := Nat.le_mul_of_pos_left k (show 0 < N+1 by omega); omega))
  have H := anyTest input test _ (weaken input z (show k ≤ 2*((N+1)*k) by
    have := Nat.le_mul_of_pos_left k (show 0 < N+1 by omega); omega)) T
  have eqn (x : X) : (∃ i : I, test i x = true) ↔ (e x+f x)%p = τ%p := by
    simp only [test,decide_eq_true_eq]
    constructor
    · rintro ⟨i,ha,hb,h⟩
      simpa [ha,hb] using h
    · intro h
      have hn := hN x
      exact ⟨(⟨_,by omega⟩,⟨_,by omega⟩),rfl,rfl,h⟩
  simpa only [I,eqn,Fintype.card_prod,Fintype.card_fin,Nat.mul_assoc] using H

private theorem totalTest {m k N : ℕ} (p τ : ℕ) (a : Fin m → X → ℕ)
    (A : ∀ i, Word input (a i) k) (Z : Rails input (fun _ => false) k)
    (hN : ∀ x, ∑ i, a i x < N) :
    Built input (fun x => decide ((∑ i, a i x)%p = τ%p))
      (((N*N+1)*(2*(N+1))) * ((2^18)^(Nat.clog 2 m)*k)) := by
  let g (i : ℕ) := if h : i < m then a ⟨i,h⟩ else fun _ => 0
  have G (i : ℕ) : Word input (g i) k := by
    unfold g
    split
    · exact A _
    · intro j
      simpa using Z
  obtain ⟨e,f,H,E,F⟩ := tree input (Nat.clog 2 m) 0 k g G Z
  have eqn (x : X) : e x + f x = ∑ i, a i x := by
    rw [H]
    simp only [Nat.zero_add]
    have hp := Nat.le_pow_clog (by decide : 1 < 2) m
    rw [show 2^Nat.clog 2 m = m + (2^Nat.clog 2 m-m) by omega,Finset.sum_range_add]
    have hz : (∑ i ∈ Finset.range (2^Nat.clog 2 m-m), g (m+i) x) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      simp [g]
    rw [hz,Nat.add_zero,← Fin.sum_univ_eq_sum_range (fun i => g i x)]
    simp [g]
  have W := wordTest input p τ E F (wider input Z (Nat.le_mul_of_pos_left _ (by positivity)))
    (fun x => by simpa only [eqn] using hN x)
  simpa only [eqn] using W

private def ix {m p : ℕ} (b : Fin m) (v : Fin p) : Fin (m*p) :=
  ⟨b.val*p+v.val, by
    have H := Nat.mul_le_mul_right p b.isLt
    rw [Nat.succ_mul] at H
    omega⟩

private theorem ix_inj {m p : ℕ} {b c : Fin m} {u v : Fin p} (h : ix b u = ix c v) :
    b = c ∧ u = v := by
  have e := congrArg Fin.val h
  change b.val*p+u.val = c.val*p+v.val at e
  have j := congrArg (· / p) e
  simp [Nat.add_comm _ (u : ℕ),Nat.add_comm _ (v : ℕ),Nat.add_mul_div_right,
    Nat.div_eq_of_lt u.isLt,Nat.div_eq_of_lt v.isLt,show 0 < p by omega] at j
  exact ⟨Fin.ext j, Fin.ext (by rw [j] at e; omega)⟩

private def raw {m p : ℕ} (z : Fin m → Fin p) (i : Fin (m*p)) : Bool :=
  decide (∃ b, ix b (z b) = i)

private theorem readRaw {m p : ℕ} (z : Fin m → Fin p) (b : Fin m) (v : Fin p) :
    raw z (ix b v) = decide (z b = v) := by
  unfold raw
  congr 1
  apply propext
  constructor
  · rintro ⟨c,e⟩
    obtain ⟨rfl,h⟩ := ix_inj e
    exact h
  · intro e
    exact ⟨b,by rw [e]⟩

private theorem monotoneEval {n : ℕ} (f : Formula n) {x y : Fin n → Bool}
    (h : ∀ i, x i = true → y i = true) : f.eval x = true → f.eval y = true := by
  induction f with
  | leaf i => exact h i
  | node o l r L R =>
    cases o <;> simp only [Formula.eval,Bool.and_eq_true,Bool.or_eq_true]
    · exact fun ⟨a,b⟩ => ⟨L a,R b⟩
    · exact Or.imp L R

private def replace {m n : ℕ} (f : Formula m) (g : Fin m → Formula n) : Formula n :=
  match f with
  | .leaf i => g i
  | .node o l r => .node o (replace l g) (replace r g)

private theorem replaced {m n : ℕ} (f : Formula m) (g : Fin m → Formula n) (y : Fin n → Bool) :
    (replace f g).eval y = f.eval (fun i => (g i).eval y) := by
  induction f with
  | leaf i => rfl
  | node o l r L R => cases o <;> simp [replace,Formula.eval,L,R]

private theorem replacedSize {m n k : ℕ} (f : Formula m) (g : Fin m → Formula n)
    (hg : ∀ i, (g i).leaves.length ≤ k) :
    (replace f g).leaves.length ≤ f.leaves.length*k := by
  induction f with
  | leaf i => simpa [replace,Formula.leaves] using hg i
  | node o l r L R =>
    simpa [replace,Formula.leaves,Nat.add_mul] using Nat.add_le_add L R

private def band {n : ℕ} (y : Fin n → Bool) := (∃ i, y i = true) ∧ ∃ i, y i = false

private theorem bandRails {n : ℕ} {X : Type} (u : X → Fin n → Bool) (hn : 0 < n)
    (hu : ∀ x, band (u x)) : Rails u (fun _ => false) (n+1) := by
  classical
  let i : Fin n := ⟨0,hn⟩
  have aux (op : Op) (l : List (Fin n)) :
      ∃ f : Formula n, f.leaves.length = l.length+1 ∧ ∀ y, f.eval y =
        l.foldr (fun j b => match op with | .and => y j && b | .or => y j || b) (y i) := by
    induction l with
    | nil => exact ⟨.leaf i,rfl,fun _ => rfl⟩
    | cons j l ih =>
      obtain ⟨f,H,V⟩ := ih
      exact ⟨.node op (.leaf j) f,by simp [Formula.leaves,H,Nat.add_comm],fun y => by
        cases op <;> simp [Formula.eval,V]⟩
  have A (y : Fin n → Bool) (l : List (Fin n)) (b : Bool) :
      l.foldr (fun j s => y j && s) b = true ↔ (∀ j ∈ l, y j = true) ∧ b = true := by
    induction l with | nil => simp | cons j l ih => simp [ih,and_assoc]
  have B (y : Fin n → Bool) (l : List (Fin n)) (b : Bool) :
      l.foldr (fun j s => y j || s) b = true ↔ (∃ j ∈ l, y j = true) ∨ b = true := by
    induction l with | nil => simp | cons j l ih => simp [ih,or_assoc]
  intro t
  cases t with
  | true =>
    obtain ⟨f,H,V⟩ := aux .and Finset.univ.toList
    refine ⟨f,by simp_all,fun x => ?_⟩
    obtain ⟨j,hj⟩ := (hu x).2
    apply Bool.eq_false_iff.mpr
    intro e
    rw [V] at e
    have H := (A (u x) Finset.univ.toList (u x i)).mp e
    have := H.1 j (by simp)
    simp_all
  | false =>
    obtain ⟨f,H,V⟩ := aux .or Finset.univ.toList
    refine ⟨f,by simp_all,fun x => ?_⟩
    change f.eval (u x) = true
    rw [V]
    apply (B (u x) Finset.univ.toList (u x i)).mpr
    simpa using Or.inl (b := u x i = true) (hu x).1

private def cost (m p n L : ℕ) := ((L*L+1)*(2*(L+1))) * ((2^18)^(Nat.clog 2 m)*((p+1)*(n+1)))

private def uniform {m p : ℕ} (y : Fin (m*p) → Bool) (a : Fin m → Fin p → ℕ)
    (z : Fin m → Fin p) := ∀ b, y (ix b (z b)) = true ∧
      ∀ v, y (ix b v) = true → a b v = a b (z b)

private theorem tester {m p : ℕ} (hn : 0 < m*p) (a : Fin m → Fin p → ℕ) (L q τ : ℕ)
    (hL : ∀ z : Fin m → Fin p, ∑ i, a i (z i) < L) :
    ∃ f : Formula (m*p), f.leaves.length ≤ cost m p (m*p) L ∧
    ∀ y z, band y → uniform y a z → f.eval y = decide ((∑ i, a i (z i))%q = τ%q) := by
  let X := {v : (Fin (m*p) → Bool) × (Fin m → Fin p) // band v.1 ∧ uniform v.1 a v.2}
  let u (x : X) := x.val.1
  have Z := bandRails u hn (fun x => x.property.1)
  have z : Built u (fun _ => false) (m*p+1) := by simpa using Z true
  have A (b : Fin m) : Word u (fun x => a b (x.val.2 b)) ((p+1)*(m*p+1)) := by
    intro i t
    let g (v : Fin p) (x : X) := decide ((a b v).testBit i = t) && u x (ix b v)
    have T (v : Fin p) : Built u (g v) (m*p+1) := by
      by_cases h : (a b v).testBit i = t
      · exact ⟨.leaf (ix b v),by simp [Formula.leaves],fun x => by simp [g,h,Formula.eval]⟩
      · simpa [g,h] using z
    have H := anyTest _ g _ z T
    have E (x : X) : (∃ v, g v x = true) ↔ (a b (x.val.2 b)).testBit i = t := by
      have sy := x.property.2 b
      simp only [g,Bool.and_eq_true,decide_eq_true_eq]
      constructor
      · rintro ⟨v,e,hv⟩
        rwa [sy.2 _ hv] at e
      · intro e
        exact ⟨_,e,sy.1⟩
    simpa only [E,Fintype.card_fin] using H
  obtain ⟨f,H,V⟩ := totalTest u q τ _ A (wider _ Z (Nat.le_mul_of_pos_left _ (by omega)))
    (fun x => hL x.val.2)
  exact ⟨f,H,fun y s hy hs => V ⟨(y,s),hy,hs⟩⟩

private theorem ixAll {m p : ℕ} (i : Fin (m*p)) : ∃ b v, i = ix b v := by
  obtain ⟨⟨b,v⟩,rfl⟩ := finProdFinEquiv.surjective i
  exact ⟨b,v,Fin.ext (by simp [finProdFinEquiv,ix,Nat.add_comm,Nat.mul_comm])⟩

private theorem rawBand {m p : ℕ} (hm : 0 < m) (hp : 1 < p) (z : Fin m → Fin p) :
    band (raw z) := by
  let b : Fin m := ⟨0,hm⟩
  let v : Fin p := if z b = (⟨0,by omega⟩ : Fin p) then ⟨1,hp⟩ else ⟨0,by omega⟩
  have hv : z b ≠ v := by dsimp [v]; split <;> grind [Fin.ext_iff]
  exact ⟨⟨ix b (z b),by simp [readRaw]⟩,⟨ix b v,by simp [readRaw,hv]⟩⟩

private theorem rawUniform {m p : ℕ} (a : Fin m → Fin p → ℕ) (z : Fin m → Fin p) :
    uniform (raw z) a z := by simp [uniform,readRaw]

private def indicator {m p : ℕ} {C : Type} [DecidableEq C]
    (h : Fin (m*p) → C) (c : C) (b : Fin m) (v : Fin p) (j : Fin m) (u : Fin p) : ℕ :=
  if h (ix j (if j = b then v else u)) = c then 1 else 0

private theorem flipSum {m p : ℕ} {C : Type} [DecidableEq C]
    (h : Fin (m*p) → C) (b : Fin m) (v u : Fin p) (z : Fin m → Fin p)
    (hne : h (ix b v) ≠ h (ix b u)) :
    (∑ j, indicator h (h (ix b v)) b v j (z j)) % 2 ≠
      (∑ j, indicator h (h (ix b v)) b u j (z j)) % 2 := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b),
    ← Finset.add_sum_erase _ (fun j => indicator h _ b u j (z j)) (Finset.mem_univ b)]
  have e : (∑ j ∈ Finset.univ.erase b, indicator h (h (ix b v)) b v j (z j)) =
      ∑ j ∈ Finset.univ.erase b, indicator h (h (ix b v)) b u j (z j) := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [indicator,(Finset.mem_erase.mp hj).1]
  rw [e]
  simp [indicator,hne.symm]
  omega



private theorem manyEmb (d t : ℕ) (h : t ≤ d) :
    (d+1)^t ≤ Fintype.card (Fin t ↪ Fin (2*(d+1))) := by
  classical
  induction t with
  | zero =>
    simp
  | succ t ih =>
    let C := Fin (2*(d+1))
    let free (f : Fin t ↪ C) := (Finset.univ.image f)ᶜ
    have big (f : Fin t ↪ C) : d+1 ≤ (free f).card := by
      rw [show (free f).card = _ from Finset.card_compl _, Finset.card_image_of_injective _ f.injective]
      simp [C]
      omega
    let pick (f : Fin t ↪ C) (j : Fin (d+1)) :=
      (free f).orderEmbOfFin rfl (Fin.castLE (big f) j)
    have good (f : Fin t ↪ C) (j : Fin (d+1)) : pick f j ∈ free f := by
      exact Finset.orderEmbOfFin_mem _ _ _
    let F (v : (Fin t ↪ C) × Fin (d+1)) : Fin (t+1) ↪ C :=
      ⟨Fin.cons (pick v.1 v.2) v.1, by
        intro i j
        refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
        · simp
        · simp only [Fin.cons_zero, Fin.cons_succ]
          intro e
          have H := good v.1 v.2
          simp [free,e] at H
        · simp only [Fin.cons_zero, Fin.cons_succ]
          intro e
          have H := good v.1 v.2
          simp [free,← e] at H
        · simp⟩
    have inj : Function.Injective F := by
      rintro ⟨f,i⟩ ⟨g,j⟩ eqn
      have e : f = g := by
        apply DFunLike.ext
        intro x
        exact DFunLike.congr_fun eqn x.succ
      subst g
      have e0 : pick f i = pick f j := DFunLike.congr_fun eqn 0
      have u := (Finset.orderEmbOfFin (free f) rfl).injective e0
      have := Fin.castLE_injective (big f) u
      simp [this]
    have bound := Fintype.card_le_of_injective F inj
    rw [Fintype.card_prod,Fintype.card_fin] at bound
    rw [pow_succ]
    exact (Nat.mul_le_mul_right _ (ih (by omega))).trans bound

private theorem goodCount {n d : ℕ} (s : Finset (Fin n)) (h : s.card ≤ d) :
    (2*(d+1))^n ≤ 2^d *
      (Finset.univ.filter (fun f : Fin n → Fin (2*(d+1)) => Set.InjOn f s)).card := by
  classical
  let C := Fin (2*(d+1))
  let G := Finset.univ.filter (fun f : Fin n → C => Set.InjOn f s)
  let join (v : (Fin s.card ↪ C) × (↥(sᶜ) → C)) (i : Fin n) :=
    if hi : i ∈ s then v.1 ((s.orderIsoOfFin rfl).symm ⟨i,hi⟩) else v.2 ⟨i,Finset.mem_compl.mpr hi⟩
  have mem (v) : join v ∈ G := by
    simp only [G,Finset.mem_filter,Finset.mem_univ,true_and]
    intro a ha b hb e
    change a ∈ s at ha
    change b ∈ s at hb
    simp only [join,ha,hb,↓reduceDIte] at e
    exact congrArg Subtype.val ((s.orderIsoOfFin rfl).symm.injective (v.1.injective e))
  have inj : Function.Injective join := by
    rintro ⟨f,g⟩ ⟨u,v⟩ eqn
    apply Prod.ext
    · apply DFunLike.ext
      intro x
      have e := congrFun eqn ((s.orderIsoOfFin rfl) x).val
      simp only [join,((s.orderIsoOfFin rfl) x).property,↓reduceDIte] at e
      change f ((s.orderIsoOfFin rfl).symm ((s.orderIsoOfFin rfl) x)) = u ((s.orderIsoOfFin rfl).symm ((s.orderIsoOfFin rfl) x)) at e
      simpa only [OrderIso.symm_apply_apply] using e
    · funext x
      have e := congrFun eqn x.val
      simpa [join,Finset.mem_compl.mp x.property] using e
  have H := Fintype.card_le_of_injective (fun v => (⟨join v,mem v⟩ : G))
    (fun _ _ e => inj (congrArg Subtype.val e))
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,Finset.card_compl,
    Fintype.card_fin,C] at H
  have J := Nat.mul_le_mul_right ((2*(d+1))^(n-s.card)) (manyEmb d s.card h)
  have K := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) h) (J.trans H)
  have hn : s.card ≤ n := by simpa using s.card_le_univ
  calc
    _ = (2*(d+1))^s.card * (2*(d+1))^(n-s.card) := by rw [← pow_add]; congr 1; omega
    _ = _ := by rw [mul_pow]; ring
    _ ≤ _ := K

private theorem colors (n d : ℕ) :
    ∃ F : Fin ((n+1)*2^d) → Fin n → Fin (2*(d+1)),
      ∀ s : Finset (Fin n), s.card ≤ d → ∃ i, Set.InjOn (F i) s := by
  classical
  let C := Fin (2*(d+1))
  let A := Fin n → C
  let M := Fintype.card A
  let k := 2^d
  let B (s : Finset (Fin n)) := Finset.univ.filter (fun f : A => ¬ Set.InjOn f s)
  have pos : 0 < M := by dsimp [M,A,C]; simp
  have bnd (s : Finset (Fin n)) (hs : s.card ≤ d) : 2*(B s).card^k ≤ M^k := by
    let a := (B s).card
    let b := (Finset.univ.filter (fun f : A => Set.InjOn f s)).card
    have sum : b+a = M := (Finset.card_filter_add_card_filter_not ..).trans Finset.card_univ
    have H : M ≤ k*b := by simpa [M,A,C,k,b] using goodCount s hs
    have step (t : ℕ) : a^(t+1) + (t+1)*a^t*b ≤ (a+b)^(t+1) := by
      induction t with
      | zero => simp
      | succ t ih =>
        have j := Nat.mul_le_mul_right (a+b) ih
        rw [pow_succ (a+b) (t+1)]
        apply le_trans _ j
        rw [pow_succ a (t+1),pow_succ a t]
        ring_nf
        omega
    have hk : k = (k-1)+1 := by have : 0 < k := by dsimp [k]; positivity
                                omega
    have J := step (k-1)
    rw [← hk, Nat.add_comm a b, sum] at J
    have V := Nat.mul_le_mul_left (a^(k-1)) (show a ≤ k*b by omega)
    change 2*a^k ≤ M^k
    have E : a^k = a^(k-1)*a := by conv_lhs => rw [hk, pow_succ]
    rw [← E] at V
    rw [show a^(k-1)*(k*b) = k*a^(k-1)*b by ring] at V
    omega
  let I := Fin ((n+1)*k)
  let S := Finset.univ.filter (fun s : Finset (Fin n) => s.card ≤ d)
  let bad (s : Finset (Fin n)) := Fintype.piFinset (fun _ : I => B s)
  have small (s) (hs : s ∈ S) : 2^(n+1)*(bad s).card ≤ M^((n+1)*k) := by
    have H := Nat.pow_le_pow_left (bnd s (Finset.mem_filter.mp hs).2) (n+1)
    simpa only [bad,Fintype.card_piFinset,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
      I,mul_pow,← pow_mul,Nat.mul_comm k (n+1)] using H
  have bound := Finset.sum_le_sum small
  rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at bound
  have hS : S.card ≤ 2^n := by simpa using S.card_le_univ
  have non : (S.biUnion bad).card < Fintype.card (I → A) := by
    simp only [Fintype.card_fun,Fintype.card_fin,I]
    change _ < M^((n+1)*k)
    have h := Nat.mul_le_mul_left (2^(n+1)) (Finset.card_biUnion_le (s := S) (t := bad))
    have j := (h.trans bound).trans (Nat.mul_le_mul_right _ hS)
    have plus : 0 < M^((n+1)*k) := pow_pos pos _
    rw [pow_succ] at j
    by_contra! e
    have E := Nat.mul_le_mul_left (2^n*2) e
    have tight := E.trans j
    have h2 : 0 < 2^n := by positivity
    nlinarith only [tight, Nat.mul_pos h2 plus]
  obtain ⟨F,_,hF⟩ := Finset.exists_mem_notMem_of_card_lt_card (non.trans_eq Finset.card_univ.symm)
  refine ⟨F,fun s hs => ?_⟩
  by_contra! hh
  apply hF
  exact Finset.mem_biUnion.mpr ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩,
    Fintype.mem_piFinset.mpr (fun i => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh i⟩)⟩

private theorem ambiguous {m p w : ℕ} (y : Fin (m*p) → Bool) (z : Fin m → Fin p)
    (hz : ∀ b, y (ix b (z b)) = true)
    (hw : (Finset.univ.filter (fun i => y i = true)).card ≤ m+w) :
    ∃ s : Finset (Fin (m*p)), s.card ≤ 2*w ∧ ∀ b v u, y (ix b v) = true →
      y (ix b u) = true → v ≠ u → ix b v ∈ s := by
  classical
  let Y := Finset.univ.filter (fun i => y i = true)
  let base (b : Fin m) := ix b (z b)
  let Z := Finset.univ.image base
  let R := Y \ Z
  have sub : Z ⊆ Y := by
    intro i hi
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz _⟩
  have sz : Z.card = m := by
    dsimp only [Z]
    rw [Finset.card_image_of_injective _ (fun _ _ h => (ix_inj h).1)]
    simp
  have hr : R.card ≤ w := by dsimp only [R]; rw [Finset.card_sdiff_of_subset sub,sz]; change Y.card ≤ m+w at hw; omega
  let row (i : Fin (m*p)) := (ixAll i).choose
  have rowEq b v : row (ix b v) = b := by
    obtain ⟨u,e⟩ := (ixAll (ix b v)).choose_spec
    exact (ix_inj e.symm).1
  let extra (b : Fin m) (v : Fin p) (hy : y (ix b v) = true) (ne : v ≠ z b) :
      ix b v ∈ R := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩,?_⟩
    intro H
    obtain ⟨c,_,e⟩ := Finset.mem_image.mp H
    obtain ⟨rfl,j⟩ := ix_inj e
    exact ne j.symm
  refine ⟨R ∪ R.image (fun i => base (row i)),?_,?_⟩
  · have H := Finset.card_union_le R (R.image (fun i => base (row i)))
    have J : (R.image (fun i => base (row i))).card ≤ R.card := Finset.card_image_le
    omega
  · intro b v u hv hu ne
    by_cases e : v = z b
    · subst v
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨ix b u,extra b u hu ne.symm,by simp [rowEq,base]⟩)
    · exact Finset.mem_union_left _ (extra b v hv e)

private def totalCost (m p w k : ℕ) :=
  (((m*p+1)*2^(2*w)+1)*(2^(2*(2*w+1))+1)) *
  ((m+1)*((p+1)*(m*p+1)) + k*((2*(2*w+1)+1)*(cost m p (m*p) (m+1))+(m*p+1)))

set_option maxHeartbeats 1200000 in
private theorem liftFormula {m p w k : ℕ} (hm : 0 < m) (hp : 1 < p)
    (ok : (Fin m → Fin p) → Prop) [DecidablePred ok]
    (f : Formula (m*p)) (fs : f.leaves.length ≤ k)
    (fe : ∀ z, f.eval (raw z) = decide (ok z)) :
    ∃ g : Formula (m*p), g.leaves.length ≤ totalCost m p w k ∧
      ∀ y, band y → (Finset.univ.filter (fun i => y i = true)).card ≤ m+w →
      (g.eval y = true ↔ ∃ z, ok z ∧ ∀ b, y (ix b (z b)) = true) := by
  classical
  let n := m*p
  let d := 2*w
  let C := Fin (2*(d+1))
  let I := Fin ((n+1)*2^d)
  obtain ⟨F,cover⟩ := colors n d
  have hn : 0 < n := Nat.mul_pos hm (by omega)
  let X := {y : Fin (m*p) → Bool // band y}
  let inp (x : X) := x.val
  have Z := bandRails inp hn (fun x => x.property)
  have ff : Built inp (fun _ => false) (n+1) := by simpa using Z true
  have tt : Built inp (fun _ => true) (n+1) := by simpa using Z false
  let L := cost m p n (m+1)
  have large : n+1 ≤ L := by
    dsimp [L,cost]
    apply le_trans (Nat.le_mul_of_pos_left _ (show 0 < p+1 by omega))
    apply le_trans (Nat.le_mul_of_pos_left _ (show 0 < (2^18)^(Nat.clog 2 m) by positivity))
    exact Nat.le_mul_of_pos_left _ (by positivity)
  let sig (i : I) (b : Fin m) (v : Fin p) (c : C) := indicator (F i) c b v
  have Q (i : I) (b : Fin m) (v : Fin p) (c : C) (t : Bool) :=
    tester hn (sig i b v c) (m+1) 2 t.toNat (fun z => by
      have H := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin m))
        (fun j => sig i b v c j (z j)) 1 (fun j _ => by unfold sig indicator; grind)
      simp at H
      omega)
  let test i b v c t := (Q i b v c t).choose
  have ts i b v c t : (test i b v c t).leaves.length ≤ L := (Q i b v c t).choose_spec.1
  have te i b v c t := (Q i b v c t).choose_spec.2
  let S := C → Bool
  let K := (2*(d+1)+1)*L+(n+1)
  have refineOne (i : I) (s : S) (b : Fin m) (v : Fin p) :
      Built inp (fun x => x.val (ix b v) && decide (∀ c, (test i b v c (s c)).eval x.val = true)) K := by
    have h := allTests inp (fun c x => (test i b v c (s c)).eval x.val) L
      (weaken _ tt large) (fun c => ⟨_,ts ..,fun _ => rfl⟩)
    have leaf : Built inp (fun x => x.val (ix b v)) (n+1) :=
      ⟨.leaf _,by simp [Formula.leaves],fun _ => rfl⟩
    convert gate inp .and leaf h using 1
    · funext x
      congr 2
    · simp [K,C,Nat.add_comm]
  let pair (i : I) (s : S) (t : Fin m × Fin p) := (refineOne i s t.1 t.2).choose
  let g (i : I) (s : S) (j : Fin n) := pair i s (finProdFinEquiv.symm j)
  have gs i s j : (g i s j).leaves.length ≤ K := (refineOne ..).choose_spec.1
  have ge (i : I) (s : S) (b : Fin m) (v : Fin p) (x : X) :
      (g i s (ix b v)).eval x.val = true ↔
      x.val (ix b v) = true ∧ ∀ c, (test i b v c (s c)).eval x.val = true := by
    have e : ix b v = finProdFinEquiv (b,v) := Fin.ext (by
      simp [ix,finProdFinEquiv,Nat.add_comm,Nat.mul_comm])
    have eqp : finProdFinEquiv.symm (ix b v) = (b,v) := by rw [e,Equiv.symm_apply_apply]
    dsimp only [g]
    rw [eqp]
    change (refineOne i s b v).choose.eval x.val = true ↔ _
    have V := (refineOne i s b v).choose_spec.2 x
    change (refineOne i s b v).choose.eval x.val = _ at V
    rw [V]
    simp
  let guardF (x : X) := decide (∀ b : Fin m, ∃ v : Fin p, x.val (ix b v) = true)
  have guardB : Built inp guardF ((m+1)*((p+1)*(n+1))) := by
    have A (b : Fin m) := anyTest inp (fun (v : Fin p) x => x.val (ix b v)) (n+1)
      ff (fun v => ⟨.leaf (ix b v),by simp [Formula.leaves],fun _ => rfl⟩)
    convert allTests inp _ ((p+1)*(n+1))
      (weaken _ tt (Nat.le_mul_of_pos_left _ (by omega))) (fun b => by simpa using A b) using 1
    · funext x
      apply Bool.eq_iff_iff.mpr
      simp [guardF]
    · simp
  let h (i : I) (s : S) (x : X) := guardF x && (replace f (g i s)).eval x.val
  let B := (m+1)*((p+1)*(n+1)) + k*K
  have hb (i : I) (s : S) : Built inp (h i s) B := gate inp .and guardB
    ⟨_,(replacedSize f _ (gs i s)).trans (Nat.mul_le_mul_right K fs),fun _ => rfl⟩
  have nb : n+1 ≤ B := by
    have H := Nat.le_mul_of_pos_left (n+1) (show 0 < p+1 by omega)
    have J := Nat.le_mul_of_pos_left ((p+1)*(n+1)) (show 0 < m+1 by omega)
    dsimp [B]
    omega
  have Ors (i : I) := anyTest inp (h i) B (weaken _ ff nb) (hb i)
  obtain ⟨res,sz,V⟩ := allTests inp _ ((Fintype.card S+1)*B)
    (weaken _ tt (nb.trans (Nat.le_mul_of_pos_left _ (by omega)))) Ors
  refine ⟨res,?_,fun y bys hw => ?_⟩
  · simpa [S,C,I,n,d,B,K,L,totalCost,Nat.mul_assoc] using sz
  let x : X := ⟨y,bys⟩
  have H := V x
  change res.eval y = _ at H
  rw [H]
  simp only [decide_eq_true_eq]
  constructor
  · intro yes
    obtain ⟨s0,guard0,_⟩ : ∃ s : S, guardF x = true ∧
        (replace f (g ⟨0,by dsimp [n,d]; positivity⟩ s)).eval y = true := by
      simpa only [h,Bool.and_eq_true] using yes ⟨0,by positivity⟩
    have non : ∀ b, ∃ v, y (ix b v) = true := of_decide_eq_true guard0
    choose z hz using non
    obtain ⟨E,Es,amb⟩ := ambiguous y z hz hw
    obtain ⟨i,good⟩ := cover E Es
    obtain ⟨s,hs⟩ := yes i
    have pass := (Bool.and_eq_true_iff.mp hs).2
    rw [replaced] at pass
    have unique (b : Fin m) (v u : Fin p) (hv : (g i s (ix b v)).eval y = true)
        (hu : (g i s (ix b u)).eval y = true) : v = u := by
      by_contra ne
      obtain ⟨av,tv⟩ := (ge i s b v x).mp hv
      obtain ⟨au,tu⟩ := (ge i s b u x).mp hu
      have bv := amb b v u av au ne
      have bu := amb b u v au av (Ne.symm ne)
      let c := F i (ix b v)
      have diff : c ≠ F i (ix b u) := fun e => ne (ix_inj (good bv bu e)).2
      have unif (l : Fin p) : uniform y (sig i b l c) z := by
        intro j
        refine ⟨hz j,fun a ha => ?_⟩
        by_cases e : j = b
        · simp [sig,indicator,e]
        by_cases e2 : a = z j
        · rw [e2]
        have ba := amb j a (z j) ha (hz j) e2
        have bz := amb j (z j) a (hz j) ha (Ne.symm e2)
        have n1 : F i (ix j a) ≠ c := fun eqn => e (ix_inj (good ba bv eqn)).1
        have n2 : F i (ix j (z j)) ≠ c := fun eqn => e (ix_inj (good bz bv eqn)).1
        simp [sig,indicator,e,n1,n2]
      have ev (l : Fin p) := te i b l c (s c) y z bys (unif l)
      have e1 := tv c
      have e2 := tu c
      change (test i b v c (s c)).eval y = true at e1
      change (test i b u c (s c)).eval y = true at e2
      rw [show (test i b v c (s c)).eval y = _ from ev v] at e1
      rw [show (test i b u c (s c)).eval y = _ from ev u] at e2
      exact flipSum (F i) b v u z diff ((of_decide_eq_true e1).trans (of_decide_eq_true e2).symm)
    let pick (b : Fin m) := if h : ∃ v, (g i s (ix b v)).eval y = true then h.choose else z b
    have got (b v) (hv : (g i s (ix b v)).eval y = true) : pick b = v := by
      have ex : ∃ u, (g i s (ix b u)).eval y = true := ⟨v,hv⟩
      simpa [pick,ex] using unique b (Classical.choose ex) v (Classical.choose_spec ex) hv
    have ans := monotoneEval f (y := raw pick) (fun j hj => by
      obtain ⟨b,v,rfl⟩ := ixAll j
      simp [readRaw,got b v hj]) pass
    refine ⟨pick,of_decide_eq_true ((fe pick) ▸ ans),fun b => ?_⟩
    dsimp only [pick]
    split
    next ex => exact ((ge i s b _ x).mp ex.choose_spec).1
    next => exact hz b
  · rintro ⟨z,okz,hz⟩ i
    let s (c : C) := decide ((∑ j : Fin m, if F i (ix j (z j)) = c then 1 else 0 : ℕ)%2 = 1)
    refine ⟨s,Bool.and_eq_true_iff.mpr ⟨?_,?_⟩⟩
    · exact decide_eq_true (fun b => ⟨z b,hz b⟩)
    rw [replaced]
    have mono : ∀ j, raw z j = true → y j = true := by
      intro j hj
      obtain ⟨b,v,rfl⟩ := ixAll j
      have e := of_decide_eq_true ((readRaw z b v) ▸ hj)
      simpa [← e] using hz b
    apply monotoneEval f (x := raw z) _ ((fe z).trans (decide_eq_true okz))
    intro j hj
    obtain ⟨b,v,rfl⟩ := ixAll j
    have e := of_decide_eq_true ((readRaw z b v) ▸ hj)
    subst v
    apply (ge i s b (z b) x).mpr
    refine ⟨hz b,fun c => monotoneEval _ mono ?_⟩
    rw [show (test i b (z b) c (s c)).eval (raw z) = _ from
      te i b (z b) c (s c) _ z (rawBand hm hp _) (rawUniform _ _)]
    apply decide_eq_true
    have J (j : Fin m) : sig i b (z b) c j (z j) =
        if F i (ix j (z j)) = c then 1 else 0 := by
      by_cases e : j = b <;> simp [sig,indicator,e]
    simp only [J,s]
    generalize (∑ j : Fin m, if F i (ix j (z j)) = c then 1 else 0 : ℕ) = t
    by_cases H : t%2 = 1 <;> simp [H]; omega

private theorem up {N x y a : ℕ} (hn : 2 ≤ N) (hx : x ≤ N^a) (hy : y ≤ N^a) :
    x+y ≤ N^(a+1) := by
  rw [pow_succ]
  exact (Nat.add_le_add hx hy).trans ((by omega : N^a+N^a ≤ N^a*2).trans (Nat.mul_le_mul_left _ hn))

private theorem cBound {m p n L N : ℕ} (hn : 2 ≤ N) (hm : m ≤ N) (hp : p+1 ≤ N)
    (hs : n+1 ≤ N) (hl : L+1 ≤ N) : cost m p n L ≤ N^44 := by
  have mono {i j : ℕ} (h : i ≤ j) : N^i ≤ N^j := Nat.pow_le_pow_right (by omega) h
  have le2 : N ≤ N^2 := by simpa using mono (by decide : 1 ≤ 2)
  have ha : L*L+1 ≤ N^3 := up hn (by rw [pow_two]; gcongr <;> omega)
    (by have := Nat.one_le_pow 2 N (by omega); omega)
  have hb : 2*(L+1) ≤ N^2 := by rw [pow_two]; gcongr
  have hd : 2^Nat.clog 2 m ≤ N^2 := by
    by_cases h : 1 < m
    · have H := Nat.pow_pred_clog_lt_self 2 h
      have J := Nat.clog_pos (by decide : 1 < 2) h
      have E : Nat.clog 2 m = (Nat.clog 2 m).pred + 1 := (Nat.succ_pred_eq_of_pos J).symm
      conv_lhs => rw [E, pow_succ]
      rw [pow_two]
      gcongr; omega
    · have H := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (show m ≤ 2^0 by omega)
      rw [show Nat.clog 2 m = 0 by omega,pow_zero]
      omega
  have hc : (2^18)^(Nat.clog 2 m) ≤ N^36 := by
    rw [← pow_mul,Nat.mul_comm 18,pow_mul,show 36 = 2*18 by decide,pow_mul]
    exact Nat.pow_le_pow_left hd _
  dsimp [cost]
  calc
    _ ≤ (N^3*N^2)*(N^36*(N*N)) := Nat.mul_le_mul (Nat.mul_le_mul ha hb) (Nat.mul_le_mul hc (Nat.mul_le_mul hp hs))
    _ = N^43 := by ring
    _ ≤ _ := mono (by decide)

private theorem sizeBound {m p w k N : ℕ} (hn : 2 ≤ N) (hm : m+2 ≤ N)
    (hp : p+1 ≤ N) (hs : m*p+1 ≤ N) (hw : w ≤ m*p) (hk : k ≤ N^50) :
    totalCost m p w k ≤ 2^(6*w)*N^106 := by
  have mono {i j : ℕ} (h : i ≤ j) : N^i ≤ N^j := Nat.pow_le_pow_right (by omega) h
  have pos (i : ℕ) : 0 < N^i := pow_pos (by omega) _
  have cm := cBound hn (show m ≤ N by omega) hp hs (show (m+1)+1 ≤ N by omega)
  have NN : N ≤ N^2 := by simpa using mono (by decide : 1 ≤ 2)
  have H (j : ℕ) : 0 < 2^j := by positivity
  have a : (m*p+1)*2^(2*w)+1 ≤ 2^(2*w)*N^2 := by
    have U := Nat.mul_le_mul_right (2^(2*w)) hs
    rw [pow_two]
    nlinarith only [U,H (2*w),Nat.mul_le_mul_left (2^(2*w)*N) hn, pos 1,hn]
  have b : 2^(2*(2*w+1))+1 ≤ 2^(4*w)*N^3 := by
    rw [show 2*(2*w+1) = 4*w+2 by omega,pow_add]
    have j : 5 ≤ N^3 := by exact le_trans (by decide : 5 ≤ 2^3) (Nat.pow_le_pow_left hn _)
    have u := Nat.mul_le_mul_left (2^(4*w)) j
    norm_num at u ⊢
    omega
  have col : 2*(2*w+1)+1 ≤ N^4 := by
    have j : 4 ≤ N^3 := (by decide : 4 ≤ 2^3).trans (Nat.pow_le_pow_left hn 3)
    rw [pow_succ]
    have := Nat.mul_le_mul_right N j
    omega
  have cap : (2*(2*w+1)+1)*cost m p (m*p) (m+1)+(m*p+1) ≤ N^49 := by
    apply up hn
    · exact (Nat.mul_le_mul col cm).trans_eq (by ring)
    · exact hs.trans (by simpa using mono (by decide : 1 ≤ 48))
  have G : (m+1)*((p+1)*(m*p+1)) ≤ N^99 :=
    (Nat.mul_le_mul (show m+1 ≤ N by omega) (Nat.mul_le_mul hp hs)).trans
      ((by ring : N*(N*N) = N^3).le.trans (mono (by decide)))
  have B := up hn G ((Nat.mul_le_mul hk cap).trans_eq (by ring : N^50*N^49 = N^99))
  unfold totalCost
  calc
    _ ≤ (2^(2*w)*N^2*(2^(4*w)*N^3))*N^100 := Nat.mul_le_mul (Nat.mul_le_mul a b) B
    _ = (2^(2*w)*2^(4*w))*N^105 := by ring
    _ ≤ _ := by rw [← pow_add,show 2*w+4*w = 6*w by omega]; exact Nat.mul_le_mul_left _ (mono (by decide))

private theorem inBand {n : ℕ} (y : Fin n → Bool)
    (hl : 0 < (Finset.univ.filter (fun i => y i = true)).card)
    (hu : (Finset.univ.filter (fun i => y i = true)).card < n) : band y := by
  classical
  obtain ⟨i,hi⟩ := Finset.card_pos.mp hl
  refine ⟨⟨i,(Finset.mem_filter.mp hi).2⟩,?_⟩
  by_contra! h
  have H : ∀ i, y i = true := fun i => by simpa using h i
  simp [H] at hu

private theorem getIx {m p : ℕ} (y : Fin (m*p) → Bool) (b : Fin m) (v : Fin p) :
    (List.ofFn y).getD (b.val*p+v.val) false = y (ix b v) := by
  rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact (ix b v).isLt),List.getElem_ofFn]
  rfl

theorem solve840 {m p w : ℕ} (τ : ℕ) (a : Fin m → ℕ) (hm : 1 ≤ m) (hw : m+w < m*p) :
    ∃ f : Formula (m*p), f.leaves.length ≤ 2^(106*w)*(m*p+2)^106 ∧
      ∀ y, m ≤ (Finset.univ.filter (fun i => y i = true)).card →
      (Finset.univ.filter (fun i => y i = true)).card ≤ m+w →
      (f.eval y = true ↔ ∃ z : Fin m → Fin p, (∑ b, a b*(z b : ℕ))%p = τ%p ∧
        ∀ b, (List.ofFn y).getD (b.val*p+(z b).val) false = true) := by
  classical
  have hp : 1 < p := by by_contra! h; have := Nat.mul_le_mul_left m h; omega
  let t (b : Fin m) (v : Fin p) := (a b*v.val)%p
  have lim (z : Fin m → Fin p) : ∑ b, t b (z b) < m*p+1 := by
    have H := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin m))
      (fun b => t b (z b)) p (fun b _ => (Nat.mod_lt _ (by omega)).le)
    simpa using Nat.lt_succ_of_le H
  obtain ⟨f,fs,fe⟩ := tester (Nat.mul_pos hm (by omega : 0 < p)) t _ p τ lim
  let ok (z : Fin m → Fin p) := (∑ b, a b*(z b : ℕ))%p = τ%p
  have eqn (z) : f.eval (raw z) = decide (ok z) := by
    rw [fe _ z (rawBand hm hp z) (rawUniform t z)]
    unfold ok t
    rw [← Finset.sum_nat_mod]
  obtain ⟨g,gs,ge⟩ := liftFormula (w := w) hm hp ok f fs eqn
  have pbound := Nat.le_mul_of_pos_left p hm
  have sz := cBound (N := m*p+2) (by omega) (show m ≤ m*p+2 by omega)
    (show p+1 ≤ m*p+2 by omega) (show m*p+1 ≤ m*p+2 by omega) (show m*p+1+1 ≤ m*p+2 by omega)
  have sb := sizeBound (m := m) (p := p) (w := w) (N := m*p+2) (by omega)
    (by omega) (by omega) (by omega) (by omega) (sz.trans (Nat.pow_le_pow_right (by omega) (by decide)))
  refine ⟨g,gs.trans (sb.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))),?_⟩
  intro y hl hu
  simpa only [getIx,ok] using ge y (inBand y (by omega) (by omega)) hu

end PEqualNP.Outside.L_clb_840


theorem PEqualNP.Outside.L_clb_840 : ∃ C : ℕ, ∀ (m p w τ : ℕ) (a : Fin m → ℕ),
  1 ≤ m → m + w < m * p →
  ∃ φ : PEqualNP.ReadOnceFormula.Formula (m * p),
    φ.leaves.length ≤ 2 ^ (C * w) * (m * p + 2) ^ C ∧
    ∀ y : Fin (m * p) → Bool,
      m ≤ (Finset.univ.filter (fun i : Fin (m * p) => y i = true)).card →
      (Finset.univ.filter (fun i : Fin (m * p) => y i = true)).card ≤ m + w →
      (φ.eval y = true ↔
        ∃ z : Fin m → Fin p,
          (Finset.univ.sum (fun b : Fin m => a b * (z b : ℕ))) % p = τ % p ∧
          ∀ b : Fin m, (List.ofFn y).getD ((b : ℕ) * p + (z b : ℕ)) false = true) := by
  exact ⟨106,fun _ _ _ τ a hm hw => L_clb_840.solve840 τ a hm hw⟩
