import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25752

abbrev C := BitVec 2

def enc (t : Fin 3) : C := if t = 0 then 0 else if t = 1 then 1 else 2

theorem inj {x y : Fin 3} : enc x = enc y ↔ x = y := by
  fin_cases x <;> fin_cases y <;> decide

theorem valid (x : Fin 3) : enc x ≠ 3 := by
  fin_cases x <;> decide

def p (t : C) : C := if t = 0 then 1 else 0
def q (t : C) : C := if t = 2 then 1 else 2

def missing (x y : C) : C :=
  if x ≠ 0 ∧ y ≠ 0 then 0 else if x ≠ 1 ∧ y ≠ 1 then 1 else 2

def lit (t : C) (s a : Bool) : C := if s = a then p t else q t

def extra (t : C) (s r a b : Bool) : C :=
  if s ^^ r ^^ a ^^ b then t else if s = a then q t else p t

abbrev Block := Bool → Bool → Bool → C

def Good (l g : Block) (ch : Bool) : Prop :=
  (∀ k h, l k h false ≠ l k h true) ∧
  (∀ k a b, l k false a ≠ g k a b ∧ l k true b ≠ g k a b) ∧
  (∀ k b, g k false b ≠ g k true b) ∧
  (∀ a b d e, (a ^^ b ^^ d ^^ e ^^ ch) = true → g false a b ≠ g true d e)

def sign (t x : C) : Bool := decide (x ≠ p t)

def Fits (l g : Block) (ch : Bool) (t : C) (s : Bool → Bool → Bool) : Prop :=
  (s false false ^^ s false true ^^ s true false ^^ s true true) = ch ∧
  (∀ k h a, l k h a = lit t (s k h) a) ∧
  (∀ k a b, g k a b = extra t (s k false) (s k true) a b)

def eachColor (f : C → Bool) : Bool := f 0 && f 1 && f 2

theorem eachAt {f : C → Bool} (h : eachColor f = true) (x : C) (hx : x ≠ 3) : f x = true := by
  have hc : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  obtain ⟨i⟩ := x
  rcases hc i with rfl | rfl | rfl | rfl
  · exact ((Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1)
  · exact ((Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2)
  · exact (Bool.and_eq_true_iff.mp h).2
  · exact (hx rfl).elim

def recovered (l g : Block) (ch : Bool) : Prop :=
  let t := missing (l false false false) (l false false true)
  (∀ k h, missing (l k h false) (l k h true) = t) ∧
    Fits l g ch t (fun k h => sign t (l k h false))

def checkColors (l g : Block) (ch : Bool) : Bool :=
  @decide (recovered l g ch) (by unfold recovered Fits; dsimp only; infer_instance)

def table (a b c d e f g h : C) : Block := fun i j k =>
  if i then (if j then (if k then h else g) else (if k then f else e))
  else (if j then (if k then d else c) else (if k then b else a))

theorem tableEta (f : Block) :
    table (f false false false) (f false false true) (f false true false) (f false true true)
      (f true false false) (f true false true) (f true true false) (f true true true) = f := by
  funext i j k
  cases i <;> cases j <;> cases k <;> rfl

def stage0_15 (g000 g010 l010 g100 g110 l110 g001 g011 l011 g101 g111 l111 l000 l001 l100 : C) : Bool :=
  eachColor fun l101 => if l100 ≠ l101 ∧ l101 ≠ g110 ∧ l101 ≠ g111 then
      checkColors (table l000 l001 l010 l011 l100 l101 l110 l111) (table g000 g001 g010 g011 g100 g101 g110 g111) false else true

def stage0_14 (g000 g010 l010 g100 g110 l110 g001 g011 l011 g101 g111 l111 l000 l001 : C) : Bool :=
  eachColor fun l100 => if l100 ≠ g100 ∧ l100 ≠ g101 then
      stage0_15 g000 g010 l010 g100 g110 l110 g001 g011 l011 g101 g111 l111 l000 l001 l100 else true

def stage0_13 (g000 g010 l010 g100 g110 l110 g001 g011 l011 g101 g111 l111 l000 : C) : Bool :=
  eachColor fun l001 => if l000 ≠ l001 ∧ l001 ≠ g010 ∧ l001 ≠ g011 then
      stage0_14 g000 g010 l010 g100 g110 l110 g001 g011 l011 g101 g111 l111 l000 l001 else true

def stage0_12 (g000 g010 l010 g100 g110 l110 g001 g011 l011 g101 g111 l111 : C) : Bool :=
  eachColor fun l000 => if l000 ≠ g000 ∧ l000 ≠ g001 then
      stage0_13 g000 g010 l010 g100 g110 l110 g001 g011 l011 g101 g111 l111 l000 else true

def stage0_11 (g000 g010 l010 g100 g110 l110 g001 g011 l011 g101 g111 : C) : Bool :=
  eachColor fun l111 => if l110 ≠ l111 ∧ l111 ≠ g101 ∧ l111 ≠ g111 then
      stage0_12 g000 g010 l010 g100 g110 l110 g001 g011 l011 g101 g111 l111 else true

def stage0_10 (g000 g010 l010 g100 g110 l110 g001 g011 l011 g101 : C) : Bool :=
  eachColor fun g111 => if g101 ≠ g111 ∧ g001 ≠ g111 ∧ g010 ≠ g111 then
      stage0_11 g000 g010 l010 g100 g110 l110 g001 g011 l011 g101 g111 else true

def stage0_9 (g000 g010 l010 g100 g110 l110 g001 g011 l011 : C) : Bool :=
  eachColor fun g101 => if g000 ≠ g101 ∧ g011 ≠ g101 then
      stage0_10 g000 g010 l010 g100 g110 l110 g001 g011 l011 g101 else true

def stage0_8 (g000 g010 l010 g100 g110 l110 g001 g011 : C) : Bool :=
  eachColor fun l011 => if l010 ≠ l011 ∧ l011 ≠ g001 ∧ l011 ≠ g011 then
      stage0_9 g000 g010 l010 g100 g110 l110 g001 g011 l011 else true

def stage0_7 (g000 g010 l010 g100 g110 l110 g001 : C) : Bool :=
  eachColor fun g011 => if g001 ≠ g011 ∧ g011 ≠ g110 then
      stage0_8 g000 g010 l010 g100 g110 l110 g001 g011 else true

def stage0_6 (g000 g010 l010 g100 g110 l110 : C) : Bool :=
  eachColor fun g001 => if g001 ≠ g100 then
      stage0_7 g000 g010 l010 g100 g110 l110 g001 else true

def stage0_5 (g000 g010 l010 g100 g110 : C) : Bool :=
  eachColor fun l110 => if l110 ≠ g100 ∧ l110 ≠ g110 then
      stage0_6 g000 g010 l010 g100 g110 l110 else true

def stage0_4 (g000 g010 l010 g100 : C) : Bool :=
  eachColor fun g110 => if g100 ≠ g110 ∧ g000 ≠ g110 then
      stage0_5 g000 g010 l010 g100 g110 else true

def stage0_3 (g000 g010 l010 : C) : Bool :=
  eachColor fun g100 => if g010 ≠ g100 then
      stage0_4 g000 g010 l010 g100 else true

def stage0_2 (g000 g010 : C) : Bool :=
  eachColor fun l010 => if l010 ≠ g000 ∧ l010 ≠ g010 then
      stage0_3 g000 g010 l010 else true

def stage0_1 (g000 : C) : Bool :=
  eachColor fun g010 => if g000 ≠ g010 then
      stage0_2 g000 g010 else true

def stage0_0 : Bool :=
  eachColor fun g000 => stage0_1 g000

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem check0 : stage0_0 = true := by decide +kernel

theorem recover0 (l g : Block) (hl : ∀ k h a, l k h a ≠ 3)
    (hg : ∀ k a b, g k a b ≠ 3) (H : Good l g false) : recovered l g false := by
  have h0 := check0
  unfold stage0_0 at h0
  have h1 := eachAt h0 (g false false false) (hg false false false)
  unfold stage0_1 at h1
  have h2 := eachAt h1 (g false true false) (hg false true false)
  rw [ite_eq_left (H.2.2.1 false false)] at h2
  unfold stage0_2 at h2
  have h3 := eachAt h2 (l false true false) (hl false true false)
  rw [ite_eq_left (⟨(H.2.1 false false false).2, (H.2.1 false true false).2⟩)] at h3
  unfold stage0_3 at h3
  have h4 := eachAt h3 (g true false false) (hg true false false)
  rw [ite_eq_left (H.2.2.2 true false false false rfl)] at h4
  unfold stage0_4 at h4
  have h5 := eachAt h4 (g true true false) (hg true true false)
  rw [ite_eq_left (⟨H.2.2.1 true false, H.2.2.2 false false true false rfl⟩)] at h5
  unfold stage0_5 at h5
  have h6 := eachAt h5 (l true true false) (hl true true false)
  rw [ite_eq_left (⟨(H.2.1 true false false).2, (H.2.1 true true false).2⟩)] at h6
  unfold stage0_6 at h6
  have h7 := eachAt h6 (g false false true) (hg false false true)
  rw [ite_eq_left (H.2.2.2 false true false false rfl)] at h7
  unfold stage0_7 at h7
  have h8 := eachAt h7 (g false true true) (hg false true true)
  rw [ite_eq_left (⟨H.2.2.1 false true, H.2.2.2 true true true false rfl⟩)] at h8
  unfold stage0_8 at h8
  have h9 := eachAt h8 (l false true true) (hl false true true)
  rw [ite_eq_left (⟨H.1 false true, (H.2.1 false false true).2, (H.2.1 false true true).2⟩)] at h9
  unfold stage0_9 at h9
  have h10 := eachAt h9 (g true false true) (hg true false true)
  rw [ite_eq_left (⟨H.2.2.2 false false false true rfl, H.2.2.2 true true false true rfl⟩)] at h10
  unfold stage0_10 at h10
  have h11 := eachAt h10 (g true true true) (hg true true true)
  rw [ite_eq_left (⟨H.2.2.1 true true, H.2.2.2 false true true true rfl, H.2.2.2 true false true true rfl⟩)] at h11
  unfold stage0_11 at h11
  have h12 := eachAt h11 (l true true true) (hl true true true)
  rw [ite_eq_left (⟨H.1 true true, (H.2.1 true false true).2, (H.2.1 true true true).2⟩)] at h12
  unfold stage0_12 at h12
  have h13 := eachAt h12 (l false false false) (hl false false false)
  rw [ite_eq_left (⟨(H.2.1 false false false).1, (H.2.1 false false true).1⟩)] at h13
  unfold stage0_13 at h13
  have h14 := eachAt h13 (l false false true) (hl false false true)
  rw [ite_eq_left (⟨H.1 false false, (H.2.1 false true false).1, (H.2.1 false true true).1⟩)] at h14
  unfold stage0_14 at h14
  have h15 := eachAt h14 (l true false false) (hl true false false)
  rw [ite_eq_left (⟨(H.2.1 true false false).1, (H.2.1 true false true).1⟩)] at h15
  unfold stage0_15 at h15
  have h16 := eachAt h15 (l true false true) (hl true false true)
  rw [ite_eq_left (⟨H.1 true false, (H.2.1 true true false).1, (H.2.1 true true true).1⟩)] at h16
  rw [tableEta, tableEta] at h16
  unfold recovered Fits
  dsimp only
  exact of_decide_eq_true h16

def stage1_15 (g000 g010 l010 g100 g110 l110 g001 g011 l011 g101 g111 l111 l000 l001 l100 : C) : Bool :=
  eachColor fun l101 => if l100 ≠ l101 ∧ l101 ≠ g110 ∧ l101 ≠ g111 then
      checkColors (table l000 l001 l010 l011 l100 l101 l110 l111) (table g000 g001 g010 g011 g100 g101 g110 g111) true else true

def stage1_14 (g000 g010 l010 g100 g110 l110 g001 g011 l011 g101 g111 l111 l000 l001 : C) : Bool :=
  eachColor fun l100 => if l100 ≠ g100 ∧ l100 ≠ g101 then
      stage1_15 g000 g010 l010 g100 g110 l110 g001 g011 l011 g101 g111 l111 l000 l001 l100 else true

def stage1_13 (g000 g010 l010 g100 g110 l110 g001 g011 l011 g101 g111 l111 l000 : C) : Bool :=
  eachColor fun l001 => if l000 ≠ l001 ∧ l001 ≠ g010 ∧ l001 ≠ g011 then
      stage1_14 g000 g010 l010 g100 g110 l110 g001 g011 l011 g101 g111 l111 l000 l001 else true

def stage1_12 (g000 g010 l010 g100 g110 l110 g001 g011 l011 g101 g111 l111 : C) : Bool :=
  eachColor fun l000 => if l000 ≠ g000 ∧ l000 ≠ g001 then
      stage1_13 g000 g010 l010 g100 g110 l110 g001 g011 l011 g101 g111 l111 l000 else true

def stage1_11 (g000 g010 l010 g100 g110 l110 g001 g011 l011 g101 g111 : C) : Bool :=
  eachColor fun l111 => if l110 ≠ l111 ∧ l111 ≠ g101 ∧ l111 ≠ g111 then
      stage1_12 g000 g010 l010 g100 g110 l110 g001 g011 l011 g101 g111 l111 else true

def stage1_10 (g000 g010 l010 g100 g110 l110 g001 g011 l011 g101 : C) : Bool :=
  eachColor fun g111 => if g101 ≠ g111 ∧ g000 ≠ g111 ∧ g011 ≠ g111 then
      stage1_11 g000 g010 l010 g100 g110 l110 g001 g011 l011 g101 g111 else true

def stage1_9 (g000 g010 l010 g100 g110 l110 g001 g011 l011 : C) : Bool :=
  eachColor fun g101 => if g001 ≠ g101 ∧ g010 ≠ g101 then
      stage1_10 g000 g010 l010 g100 g110 l110 g001 g011 l011 g101 else true

def stage1_8 (g000 g010 l010 g100 g110 l110 g001 g011 : C) : Bool :=
  eachColor fun l011 => if l010 ≠ l011 ∧ l011 ≠ g001 ∧ l011 ≠ g011 then
      stage1_9 g000 g010 l010 g100 g110 l110 g001 g011 l011 else true

def stage1_7 (g000 g010 l010 g100 g110 l110 g001 : C) : Bool :=
  eachColor fun g011 => if g001 ≠ g011 ∧ g011 ≠ g100 then
      stage1_8 g000 g010 l010 g100 g110 l110 g001 g011 else true

def stage1_6 (g000 g010 l010 g100 g110 l110 : C) : Bool :=
  eachColor fun g001 => if g001 ≠ g110 then
      stage1_7 g000 g010 l010 g100 g110 l110 g001 else true

def stage1_5 (g000 g010 l010 g100 g110 : C) : Bool :=
  eachColor fun l110 => if l110 ≠ g100 ∧ l110 ≠ g110 then
      stage1_6 g000 g010 l010 g100 g110 l110 else true

def stage1_4 (g000 g010 l010 g100 : C) : Bool :=
  eachColor fun g110 => if g100 ≠ g110 ∧ g010 ≠ g110 then
      stage1_5 g000 g010 l010 g100 g110 else true

def stage1_3 (g000 g010 l010 : C) : Bool :=
  eachColor fun g100 => if g000 ≠ g100 then
      stage1_4 g000 g010 l010 g100 else true

def stage1_2 (g000 g010 : C) : Bool :=
  eachColor fun l010 => if l010 ≠ g000 ∧ l010 ≠ g010 then
      stage1_3 g000 g010 l010 else true

def stage1_1 (g000 : C) : Bool :=
  eachColor fun g010 => if g000 ≠ g010 then
      stage1_2 g000 g010 else true

def stage1_0 : Bool :=
  eachColor fun g000 => stage1_1 g000

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem check1 : stage1_0 = true := by decide +kernel

theorem recover1 (l g : Block) (hl : ∀ k h a, l k h a ≠ 3)
    (hg : ∀ k a b, g k a b ≠ 3) (H : Good l g true) : recovered l g true := by
  have h0 := check1
  unfold stage1_0 at h0
  have h1 := eachAt h0 (g false false false) (hg false false false)
  unfold stage1_1 at h1
  have h2 := eachAt h1 (g false true false) (hg false true false)
  rw [ite_eq_left (H.2.2.1 false false)] at h2
  unfold stage1_2 at h2
  have h3 := eachAt h2 (l false true false) (hl false true false)
  rw [ite_eq_left (⟨(H.2.1 false false false).2, (H.2.1 false true false).2⟩)] at h3
  unfold stage1_3 at h3
  have h4 := eachAt h3 (g true false false) (hg true false false)
  rw [ite_eq_left (H.2.2.2 false false false false rfl)] at h4
  unfold stage1_4 at h4
  have h5 := eachAt h4 (g true true false) (hg true true false)
  rw [ite_eq_left (⟨H.2.2.1 true false, H.2.2.2 true false true false rfl⟩)] at h5
  unfold stage1_5 at h5
  have h6 := eachAt h5 (l true true false) (hl true true false)
  rw [ite_eq_left (⟨(H.2.1 true false false).2, (H.2.1 true true false).2⟩)] at h6
  unfold stage1_6 at h6
  have h7 := eachAt h6 (g false false true) (hg false false true)
  rw [ite_eq_left (H.2.2.2 false true true false rfl)] at h7
  unfold stage1_7 at h7
  have h8 := eachAt h7 (g false true true) (hg false true true)
  rw [ite_eq_left (⟨H.2.2.1 false true, H.2.2.2 true true false false rfl⟩)] at h8
  unfold stage1_8 at h8
  have h9 := eachAt h8 (l false true true) (hl false true true)
  rw [ite_eq_left (⟨H.1 false true, (H.2.1 false false true).2, (H.2.1 false true true).2⟩)] at h9
  unfold stage1_9 at h9
  have h10 := eachAt h9 (g true false true) (hg true false true)
  rw [ite_eq_left (⟨H.2.2.2 false true false true rfl, H.2.2.2 true false false true rfl⟩)] at h10
  unfold stage1_10 at h10
  have h11 := eachAt h10 (g true true true) (hg true true true)
  rw [ite_eq_left (⟨H.2.2.1 true true, H.2.2.2 false false true true rfl, H.2.2.2 true true true true rfl⟩)] at h11
  unfold stage1_11 at h11
  have h12 := eachAt h11 (l true true true) (hl true true true)
  rw [ite_eq_left (⟨H.1 true true, (H.2.1 true false true).2, (H.2.1 true true true).2⟩)] at h12
  unfold stage1_12 at h12
  have h13 := eachAt h12 (l false false false) (hl false false false)
  rw [ite_eq_left (⟨(H.2.1 false false false).1, (H.2.1 false false true).1⟩)] at h13
  unfold stage1_13 at h13
  have h14 := eachAt h13 (l false false true) (hl false false true)
  rw [ite_eq_left (⟨H.1 false false, (H.2.1 false true false).1, (H.2.1 false true true).1⟩)] at h14
  unfold stage1_14 at h14
  have h15 := eachAt h14 (l true false false) (hl true false false)
  rw [ite_eq_left (⟨(H.2.1 true false false).1, (H.2.1 true false true).1⟩)] at h15
  unfold stage1_15 at h15
  have h16 := eachAt h15 (l true false true) (hl true false true)
  rw [ite_eq_left (⟨H.1 true false, (H.2.1 true true false).1, (H.2.1 true true true).1⟩)] at h16
  rw [tableEta, tableEta] at h16
  unfold recovered Fits
  dsimp only
  exact of_decide_eq_true h16

set_option maxHeartbeats 2000000 in
theorem recover (l g : Block) (ch : Bool) (hl : ∀ k h a, l k h a ≠ 3)
    (hg : ∀ k a b, g k a b ≠ 3) (H : Good l g ch) :
    let t := missing (l false false false) (l false false true)
    (∀ k h, missing (l k h false) (l k h true) = t) ∧
    Fits l g ch t (fun k h => sign t (l k h false)) := by
  cases ch
  · exact recover0 l g hl hg H
  · exact recover1 l g hl hg H

def signTable (a b d e k h : Bool) :=
  if k then (if h then e else d) else (if h then b else a)

theorem goodForm : ∀ (a b d e : Bool), ∀ t : Fin 4, (BitVec.ofFin t : C) ≠ 3 →
    let s := signTable a b d e
    Good (fun k h i => lit (.ofFin t) (s k h) i)
      (fun k i j => extra (.ofFin t) (s k false) (s k true) i j) (a ^^ b ^^ d ^^ e) := by
  unfold Good
  decide +kernel

theorem proper (l g : Block) (ch : Bool) (t : C) (s : Bool → Bool → Bool)
    (ht : t ≠ 3) (H : Fits l g ch t s) : Good l g ch := by
  rcases H with ⟨rfl, hl, hg⟩
  have hs : signTable (s false false) (s false true) (s true false) (s true true) = s := by
    funext k h
    cases k <;> cases h <;> rfl
  have hf := goodForm (s false false) (s false true) (s true false) (s true true) t.toFin ht
  dsimp only at hf
  rw [hs] at hf
  unfold Good at *
  simpa only [hl, hg] using hf

def Adj (nb L : ℕ) (inc : ℕ → ℕ → ℕ) (c : ℕ → ℕ) (x y : ℕ) : Prop :=
    (x < L ∧ y < L ∧ x / 2 = y / 2 ∧ x ≠ y) ∨
    (x < L ∧ L ≤ y ∧ (y - L) / 8 < nb ∧ ((inc ((y - L) / 8) (2 * ((y - L) / 4 % 2)) = x / 2 ∧ x % 2 = (y - L) / 2 % 2) ∨ (inc ((y - L) / 8) (2 * ((y - L) / 4 % 2) + 1) = x / 2 ∧ x % 2 = (y - L) % 2))) ∨
    (y < L ∧ L ≤ x ∧ (x - L) / 8 < nb ∧ ((inc ((x - L) / 8) (2 * ((x - L) / 4 % 2)) = y / 2 ∧ y % 2 = (x - L) / 2 % 2) ∨ (inc ((x - L) / 8) (2 * ((x - L) / 4 % 2) + 1) = y / 2 ∧ y % 2 = (x - L) % 2))) ∨
    (L ≤ x ∧ L ≤ y ∧ (x - L) / 8 = (y - L) / 8 ∧ (x - L) / 8 < nb ∧
      (((x - L) / 4 % 2 = (y - L) / 4 % 2 ∧ (x - L) % 2 = (y - L) % 2 ∧ (x - L) / 2 % 2 ≠ (y - L) / 2 % 2) ∨
       ((x - L) / 4 % 2 ≠ (y - L) / 4 % 2 ∧ ((x - L) / 2 % 2 + (x - L) % 2 + (y - L) / 2 % 2 + (y - L) % 2 + c ((x - L) / 8)) % 2 = 1)))

theorem bn_eq {a b : Bool} : a.toNat = b.toNat ↔ a = b := by cases a <;> cases b <;> decide

def bit (x : ℕ) : Bool := decide (x % 2 = 1)

theorem bit_nat (x : ℕ) : (bit x).toNat = x % 2 := by
  unfold bit
  by_cases h : x % 2 = 1 <;> simp [h] ; omega

@[simp] theorem bit_bn (a : Bool) : bit a.toNat = a := by cases a <;> rfl

theorem xor_nat (a b : Bool) : (a ^^ b).toNat = (a.toNat + b.toNat) % 2 := by
  cases a <;> cases b <;> rfl

theorem parity (x y z w : ℕ) :
    bit (x + y + z + w) = (bit x ^^ bit y ^^ bit z ^^ bit w) := by
  apply bn_eq.mp
  simp only [xor_nat, bit_nat]
  omega

def slot (k h : Bool) := 2 * k.toNat + h.toNat
def el (j : ℕ) (a : Bool) := 2 * j + a.toNat
def ax (L v : ℕ) (k a b : Bool) := L + 8 * v + 4 * k.toNat + 2 * a.toNat + b.toNat

theorem sb (k h : Bool) : slot k h < 4 := by cases k <;> cases h <;> decide
theorem bn (a : Bool) : a.toNat < 2 := by cases a <;> decide

theorem esplit (x : ℕ) : el (x / 2) (bit x) = x := by simp only [el, bit_nat]; omega

theorem asplit (L x : ℕ) (hx : L ≤ x) :
    ax L ((x-L)/8) (bit ((x-L)/4)) (bit ((x-L)/2)) (bit (x-L)) = x := by
  simp only [ax, bit_nat]
  omega

theorem ssplit (i : ℕ) (hi : i < 4) : slot (bit (i / 2)) (bit i) = i := by
  simp only [slot, bit_nat]
  omega

@[simp] theorem ed (j : ℕ) (t : Bool) : el j t / 2 = j := by
  have := bn t
  unfold el
  omega

@[simp] theorem em (j : ℕ) (t : Bool) : el j t % 2 = t.toNat := by
  have := bn t
  unfold el
  omega

theorem eb {j ne : ℕ} (hj : j < ne) (t : Bool) : el j t < 2 * ne := by
  have := bn t
  unfold el
  omega

theorem axbound {v nb : ℕ} (hv : v < nb) (L : ℕ) (k a b : Bool) :
    ax L v k a b < L + 8 * nb := by
  have := bn k
  have := bn a
  have := bn b
  unfold ax
  omega

@[simp] theorem al (L v : ℕ) (k a b : Bool) : L ≤ ax L v k a b := by unfold ax; omega

@[simp] theorem av (L v : ℕ) (k a b : Bool) : (ax L v k a b - L) / 8 = v := by
  have := bn k
  have := bn a
  have := bn b
  unfold ax
  omega

@[simp] theorem ak (L v : ℕ) (k a b : Bool) : (ax L v k a b - L) / 4 % 2 = k.toNat := by
  have := bn k
  have := bn a
  have := bn b
  unfold ax
  omega

@[simp] theorem aa (L v : ℕ) (k a b : Bool) : (ax L v k a b - L) / 2 % 2 = a.toNat := by
  have := bn k
  have := bn a
  have := bn b
  unfold ax
  omega

@[simp] theorem ab (L v : ℕ) (k a b : Bool) : (ax L v k a b - L) % 2 = b.toNat := by
  have := bn k
  have := bn a
  have := bn b
  unfold ax
  omega

def localL (col : ℕ → Fin 3) (inc : ℕ → ℕ → ℕ) (v : ℕ) : Block :=
  fun k h a => enc (col (el (inc v (slot k h)) a))

def localG (col : ℕ → Fin 3) (L v : ℕ) : Block := fun k a b => enc (col (ax L v k a b))

def Proper (nb ne : ℕ) (inc : ℕ → ℕ → ℕ) (c : ℕ → ℕ) (col : ℕ → Fin 3) : Prop :=
  ∀ x y, x < 2 * ne + 8 * nb → y < 2 * ne + 8 * nb → Adj nb (2 * ne) inc c x y → col x ≠ col y

theorem mix (a b d e ch : Bool) (n : ℕ) (hn : ch = bit n) :
    ((a ^^ b ^^ d ^^ e ^^ ch) = true) ↔
    (a.toNat + b.toNat + d.toNat + e.toNat + n) % 2 = 1 := by
  subst ch
  rw [← bn_eq]
  simp only [xor_nat, bit_nat, Bool.toNat_true]
  omega

theorem localGood {nb ne : ℕ} {inc : ℕ → ℕ → ℕ} {c : ℕ → ℕ} {col : ℕ → Fin 3}
    (hi : ∀ v i, v < nb → i < 4 → inc v i < ne) (H : Proper nb ne inc c col)
    (v : ℕ) (hv : v < nb) : Good (localL col inc v) (localG col (2 * ne) v) (bit (c v)) := by
  have he (k h a) := eb (hi v (slot k h) hv (sb k h)) a
  have he' (k h a) : el (inc v (slot k h)) a < 2 * ne + 8 * nb := by
    have := he k h a
    omega
  have ha := axbound hv (2 * ne)
  unfold Good localL localG
  simp only [ne_eq, inj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k h
    apply H _ _ (he' ..) (he' ..)
    exact Or.inl ⟨he .., he .., by simp, by simp [el]⟩
  · intro k a b
    constructor
    · apply H _ _ (he' ..) (ha ..)
      exact Or.inr (Or.inl ⟨he .., al .., by simpa using hv, Or.inl (by simp [slot])⟩)
    · apply H _ _ (he' ..) (ha ..)
      exact Or.inr (Or.inl ⟨he .., al .., by simpa using hv, Or.inr (by simp [slot])⟩)
  · intro k b
    apply H _ _ (ha ..) (ha ..)
    exact Or.inr (Or.inr (Or.inr ⟨al .., al .., by simp, by simpa using hv, Or.inl (by simp)⟩))
  · intro a b d e h
    apply H _ _ (ha ..) (ha ..)
    refine Or.inr (Or.inr (Or.inr ⟨al .., al .., by simp, by simpa using hv, Or.inr ?_⟩))
    simpa using (mix a b d e _ (c v) rfl).mp h

theorem hasAx {L x : ℕ} (hx : L ≤ x) : ∃ v k a b, x = ax L v k a b :=
  ⟨_, _, _, _, (asplit L x hx).symm⟩

theorem hasEl (x : ℕ) : ∃ j a, x = el j a := ⟨_, _, (esplit x).symm⟩

theorem globalGood {nb ne : ℕ} {inc : ℕ → ℕ → ℕ} {c : ℕ → ℕ} {col : ℕ → Fin 3}
    (E : ∀ j, j < ne → col (el j false) ≠ col (el j true))
    (G : ∀ v, v < nb → Good (localL col inc v) (localG col (2 * ne) v) (bit (c v))) :
    Proper nb ne inc c col := by
  have mixed (x y : ℕ) (hy : 2 * ne ≤ y) (hv : (y - 2 * ne) / 8 < nb)
      (H : (inc ((y - 2 * ne) / 8) (2 * ((y - 2 * ne) / 4 % 2)) = x / 2 ∧
        x % 2 = (y - 2 * ne) / 2 % 2) ∨
        (inc ((y - 2 * ne) / 8) (2 * ((y - 2 * ne) / 4 % 2) + 1) = x / 2 ∧
        x % 2 = (y - 2 * ne) % 2)) : col x ≠ col y := by
    obtain ⟨v,k,a,b,rfl⟩ := hasAx hy
    obtain ⟨j,t,rfl⟩ := hasEl x
    simp only [av, ak, aa, ab, ed, em, bn_eq] at H hv
    rcases H with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · simpa [localL, localG, slot, inj] using ((G v hv).2.1 k t b).1
    · simpa [localL, localG, slot, inj] using ((G v hv).2.1 k a t).2
  intro x y _ _ H
  rcases H with ⟨hx,_,h,hn⟩ | ⟨_,hy,hv,h⟩ | ⟨_,hx,hv,h⟩ | ⟨hx,hy,hv,hb,h⟩
  · obtain ⟨i,a,rfl⟩ := hasEl x
    obtain ⟨j,b,rfl⟩ := hasEl y
    simp only [ed] at h
    subst j
    have hi : i < ne := by unfold el at hx; omega
    cases a <;> cases b <;> first | exact False.elim (hn rfl) | exact E i hi | exact (E i hi).symm
  · exact mixed _ _ hy hv h
  · exact (mixed _ _ hx hv h).symm
  · obtain ⟨v,k,a,b,rfl⟩ := hasAx hx
    obtain ⟨w,m,d,e,rfl⟩ := hasAx hy
    simp only [av, ak, aa, ab, bn_eq] at hv hb h
    subst w
    have gg := G v hb
    simp only [Good, localG, ne_eq, inj] at gg
    rcases h with ⟨rfl,rfl,h⟩ | ⟨h,hp⟩
    · cases a <;> cases d <;> first | contradiction | exact gg.2.2.1 _ _ | exact Ne.symm (gg.2.2.1 _ _)
    · cases k <;> cases m <;> try contradiction
      · exact gg.2.2.2 _ _ _ _ ((mix _ _ _ _ _ _ rfl).mpr hp)
      · exact Ne.symm (gg.2.2.2 d e a b ((mix _ _ _ _ _ _ rfl).mpr (by omega)))


def form (inc : ℕ → ℕ → ℕ) (L : ℕ) (T : Fin 3) (s : ℕ → ℕ) (y : ℕ) : Fin 3 :=
  if y < L then (if s (y / 2) % 2 = y % 2 then (if T = 0 then 1 else 0) else (if T = 2 then 1 else 2))
           else if (s (inc ((y - L) / 8) (2 * ((y - L) / 4 % 2))) + s (inc ((y - L) / 8) (2 * ((y - L) / 4 % 2) + 1)) + (y - L) / 2 % 2 + (y - L) % 2) % 2 = 1 then T
           else if s (inc ((y - L) / 8) (2 * ((y - L) / 4 % 2))) % 2 = (y - L) / 2 % 2 then (if T = 2 then 1 else 2)
           else (if T = 0 then 1 else 0)

theorem ep (T : Fin 3) : enc (if T = 0 then 1 else 0) = p (enc T) := by
  fin_cases T <;> decide

theorem eqc (T : Fin 3) : enc (if T = 2 then 1 else 2) = q (enc T) := by
  fin_cases T <;> decide

theorem btest (n : ℕ) (a : Bool) : (n % 2 = a.toNat) ↔ bit n = a := by
  rw [← bit_nat, bn_eq]

theorem btrue (n : ℕ) : bit n = true ↔ n % 2 = 1 := by simp [bit]

theorem formEl (inc : ℕ → ℕ → ℕ) (ne : ℕ) (T : Fin 3) (s : ℕ → ℕ) (j : ℕ)
    (hj : j < ne) (a : Bool) :
    enc (form inc (2 * ne) T s (el j a)) = lit (enc T) (bit (s j)) a := by
  simp only [form, eb hj a, ↓reduceIte, ed, em, lit, btest]
  split <;> first | exact ep T | exact eqc T

def signs (s : ℕ → ℕ) (inc : ℕ → ℕ → ℕ) (v : ℕ) (k h : Bool) := bit (s (inc v (slot k h)))

theorem formAx (inc : ℕ → ℕ → ℕ) (L : ℕ) (T : Fin 3) (s : ℕ → ℕ) (v : ℕ) (k a b : Bool) :
    enc (form inc L T s (ax L v k a b)) =
    extra (enc T) (signs s inc v k false) (signs s inc v k true) a b := by
  simp only [form, not_lt.mpr (al ..), ↓reduceIte, av, ak, aa, ab, ← btrue, parity, bit_bn,
    btest, extra, signs, slot, Bool.toNat_false, Bool.toNat_true, Nat.add_zero]
  split <;> rename_i h
  · simp only [h, ↓reduceIte]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    by_cases he : bit (s (inc v (2 * k.toNat))) = a
    · simpa only [he, ↓reduceIte] using eqc T
    · simpa only [he, ↓reduceIte] using ep T

def Charge (nb : ℕ) (inc : ℕ → ℕ → ℕ) (c s : ℕ → ℕ) :=
  ∀ v, v < nb → (s (inc v 0) + s (inc v 1) + s (inc v 2) + s (inc v 3)) % 2 = c v % 2

theorem chargeAt (inc : ℕ → ℕ → ℕ) (c s : ℕ → ℕ) (v : ℕ) :
    (s (inc v 0) + s (inc v 1) + s (inc v 2) + s (inc v 3)) % 2 = c v % 2 ↔
    (signs s inc v false false ^^ signs s inc v false true ^^
      signs s inc v true false ^^ signs s inc v true true) = bit (c v) := by
  change _ ↔ (bit _ ^^ bit _ ^^ bit _ ^^ bit _) = _
  rw [← parity, ← bn_eq, bit_nat, bit_nat]
  rfl

def Match (nb ne : ℕ) (inc : ℕ → ℕ → ℕ) (col : ℕ → Fin 3) (T : Fin 3) (s : ℕ → ℕ) :=
  ∀ y, y < 2 * ne + 8 * nb → col y = form inc (2 * ne) T s y

theorem distinct (T : Fin 3) (a : Bool) : lit (enc T) a false ≠ lit (enc T) a true := by
  fin_cases T <;> cases a <;> decide

theorem backward {nb ne : ℕ} {inc : ℕ → ℕ → ℕ} {c : ℕ → ℕ} {col : ℕ → Fin 3}
    (hi : ∀ v i, v < nb → i < 4 → inc v i < ne)
    (T : Fin 3) (s : ℕ → ℕ) (hc : Charge nb inc c s) (hm : Match nb ne inc col T s) :
    Proper nb ne inc c col := by
  have hl (j : ℕ) (hj : j < ne) (a : Bool) :
      enc (col (el j a)) = lit (enc T) (bit (s j)) a := by
    rw [hm _ (by have := eb hj a; omega), formEl _ _ _ _ _ hj]
  apply globalGood
  · intro j hj h
    exact distinct T (bit (s j)) (by rw [← hl j hj false, ← hl j hj true, h])
  · intro v hv
    apply proper _ _ _ (enc T) (signs s inc v) (valid T)
    refine ⟨(chargeAt inc c s v).mp (hc v hv), ?_, ?_⟩
    · intro k h a
      exact hl _ (hi v _ hv (sb k h)) a
    · intro k a b
      unfold localG
      rw [hm _ (axbound hv _ _ _ _), formAx]

theorem missingEnc (x y : C) : ∃ t : Fin 3, enc t = missing x y := by
  unfold missing
  split
  · exact ⟨0, rfl⟩
  · split
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

theorem main (nb ne : ℕ) (inc : ℕ → ℕ → ℕ) (c : ℕ → ℕ)
    (hi : ∀ v i : ℕ, v < nb → i < 4 → inc v i < ne)
    (hh : ∀ j : ℕ, j < ne → ((Finset.range nb ×ˢ Finset.range 4).filter (fun p => inc p.1 p.2 = j)).card = 2)
    (conn : ∀ u v : ℕ, u < nb → v < nb →
      Relation.ReflTransGen (fun a b : ℕ => a < nb ∧ b < nb ∧ ∃ i : ℕ, i < 4 ∧ ∃ i' : ℕ, i' < 4 ∧ inc a i = inc b i') u v)
    (col : ℕ → Fin 3) : Proper nb ne inc c col ↔
      ∃ T s, Charge nb inc c s ∧ Match nb ne inc col T s := by
  constructor
  · intro H
    let m j := missing (enc (col (el j false))) (enc (col (el j true)))
    let t v := m (inc v 0)
    have blocks (v : ℕ) (hv : v < nb) :
        (∀ k h, m (inc v (slot k h)) = t v) ∧
        Fits (localL col inc v) (localG col (2 * ne) v) (bit (c v)) (t v)
          (fun k h => sign (t v) (localL col inc v k h false)) :=
      recover _ _ _ (fun _ _ _ => valid _) (fun _ _ _ => valid _) (localGood hi H v hv)
    have shared (v i : ℕ) (hv : v < nb) (hj : i < 4) : m (inc v i) = t v := by
      simpa only [ssplit i hj] using (blocks v hv).1 (bit (i/2)) (bit i)
    have common (v : ℕ) (hv : v < nb) : t 0 = t v := by
      have path := conn 0 v (by omega) hv
      clear hv
      induction path with
      | refl => rfl
      | tail _ edge ih =>
        obtain ⟨hu,hw,i,hi',j,hj,he⟩ := edge
        rw [← shared _ j hw hj, ← he, shared _ i hu hi']
        exact ih
    obtain ⟨T,hT⟩ : ∃ T, enc T = t 0 := missingEnc _ _
    let s j := (sign (t 0) (enc (col (el j false)))).toNat
    have fits (v : ℕ) (hv : v < nb) :
        Fits (localL col inc v) (localG col (2 * ne) v) (bit (c v)) (enc T) (signs s inc v) := by
      have hs : signs s inc v = fun k h => sign (t 0) (localL col inc v k h false) := by
        funext k h
        exact bit_bn _
      rw [hs, hT, common v hv]
      exact (blocks v hv).2
    refine ⟨T, s, fun v hv => (chargeAt inc c s v).mpr (fits v hv).1, ?_⟩
    intro y hy
    apply inj.mp
    by_cases h : y < 2 * ne
    · obtain ⟨j,a,rfl⟩ := hasEl y
      have hj : j < ne := by unfold el at h; omega
      have pos := Finset.card_pos.mp (lt_of_lt_of_eq (by decide : 0 < 2) (hh j hj).symm)
      obtain ⟨⟨v,i⟩,mem⟩ := pos
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at mem
      obtain ⟨⟨hv,hh'⟩,rfl⟩ := mem
      rw [formEl _ _ _ _ _ hj]
      simpa only [localL, signs, ssplit i hh'] using (fits v hv).2.1 (bit (i/2)) (bit i) a
    · obtain ⟨v,k,a,b,rfl⟩ := hasAx (Nat.le_of_not_gt h)
      have hv : v < nb := by unfold ax at hy; omega
      rw [formAx]
      exact (fits v hv).2.2 k a b
  · rintro ⟨T,s,hc,hm⟩
    exact backward hi T s hc hm

end PEqualNP.Outside.L_lib_25752

theorem PEqualNP.Outside.L_lib_25752 : ∀ (nb ne : ℕ) (inc : ℕ → ℕ → ℕ) (c : ℕ → ℕ),
  (∀ v i : ℕ, v < nb → i < 4 → inc v i < ne) →
  (∀ j : ℕ, j < ne → ((Finset.range nb ×ˢ Finset.range 4).filter (fun p => inc p.1 p.2 = j)).card = 2) →
  (∀ u v : ℕ, u < nb → v < nb →
    Relation.ReflTransGen (fun a b : ℕ => a < nb ∧ b < nb ∧ ∃ i : ℕ, i < 4 ∧ ∃ i' : ℕ, i' < 4 ∧ inc a i = inc b i') u v) →
  let L := 2 * ne
  let A : (ℕ → ℕ) → ℕ → ℕ → Prop := fun c x y =>
    (x < L ∧ y < L ∧ x / 2 = y / 2 ∧ x ≠ y) ∨
    (x < L ∧ L ≤ y ∧ (y - L) / 8 < nb ∧ ((inc ((y - L) / 8) (2 * ((y - L) / 4 % 2)) = x / 2 ∧ x % 2 = (y - L) / 2 % 2) ∨ (inc ((y - L) / 8) (2 * ((y - L) / 4 % 2) + 1) = x / 2 ∧ x % 2 = (y - L) % 2))) ∨
    (y < L ∧ L ≤ x ∧ (x - L) / 8 < nb ∧ ((inc ((x - L) / 8) (2 * ((x - L) / 4 % 2)) = y / 2 ∧ y % 2 = (x - L) / 2 % 2) ∨ (inc ((x - L) / 8) (2 * ((x - L) / 4 % 2) + 1) = y / 2 ∧ y % 2 = (x - L) % 2))) ∨
    (L ≤ x ∧ L ≤ y ∧ (x - L) / 8 = (y - L) / 8 ∧ (x - L) / 8 < nb ∧
      (((x - L) / 4 % 2 = (y - L) / 4 % 2 ∧ (x - L) % 2 = (y - L) % 2 ∧ (x - L) / 2 % 2 ≠ (y - L) / 2 % 2) ∨
       ((x - L) / 4 % 2 ≠ (y - L) / 4 % 2 ∧ ((x - L) / 2 % 2 + (x - L) % 2 + (y - L) / 2 % 2 + (y - L) % 2 + c ((x - L) / 8)) % 2 = 1)))
  ∀ col : ℕ → Fin 3,
    ((∀ x y : ℕ, x < L + 8 * nb → y < L + 8 * nb → A c x y → col x ≠ col y) ↔
     (∃ (T : Fin 3) (s : ℕ → ℕ),
        (∀ v : ℕ, v < nb → (s (inc v 0) + s (inc v 1) + s (inc v 2) + s (inc v 3)) % 2 = c v % 2) ∧
        (∀ y : ℕ, y < L + 8 * nb → col y =
          (if y < L then (if s (y / 2) % 2 = y % 2 then (if T = 0 then 1 else 0) else (if T = 2 then 1 else 2))
           else if (s (inc ((y - L) / 8) (2 * ((y - L) / 4 % 2))) + s (inc ((y - L) / 8) (2 * ((y - L) / 4 % 2) + 1)) + (y - L) / 2 % 2 + (y - L) % 2) % 2 = 1 then T
           else if s (inc ((y - L) / 8) (2 * ((y - L) / 4 % 2))) % 2 = (y - L) / 2 % 2 then (if T = 2 then 1 else 2)
           else (if T = 0 then 1 else 0))))) := by
  exact PEqualNP.Outside.L_lib_25752.main
