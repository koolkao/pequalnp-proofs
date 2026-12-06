import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_576

open PEqualNP.MetaComplexity

abbrev M := BitVec 10
abbrev R := M × M

def sub (a b : M) := a &&& b = a

theorem transSub {a b c : M} (h : sub a b) (j : sub b c) : sub a c := by
  unfold sub at *
  calc
    a &&& c = (a &&& b) &&& c := by rw [h]
    _ = a := by rw [BitVec.and_assoc, j, h]

def fits (r v : R) := sub r.1 v.1 ∧ sub r.2 v.2

def col : Fin 5 → M := ![75, 149, 294, 568, 960]

def value : DMFormula 5 → R
  | .lit i b => let c := if b then ~~~(col i) else col i; (c,c)
  | .and f g => ((value f).1 ||| (value g).1, (value f).2 &&& (value g).2)
  | .or f g => ((value f).1 &&& (value g).1, (value f).2 ||| (value g).2)

def Bound (r : R) (k : Nat) := ∀ f : DMFormula 5, fits r (value f) → k ≤ f.leaves

theorem positive (f : DMFormula 5) : 1 ≤ f.leaves := by
  induction f <;> simp_all [DMFormula.leaves] <;> omega

def dual : DMFormula 5 → DMFormula 5
  | .lit i b => .lit i b
  | .and f g => .or (dual f) (dual g)
  | .or f g => .and (dual f) (dual g)

theorem dualSpec (f : DMFormula 5) :
    value (dual f) = (value f).swap ∧ (dual f).leaves = f.leaves := by
  induction f <;> simp_all [dual, value, DMFormula.leaves, Prod.swap]

theorem swapBound {r : R} {k} (h : Bound r k) : Bound r.swap k := by
  intro f hf
  have e := dualSpec f
  rw [← e.2]
  apply h
  rw [e.1]
  exact ⟨hf.2,hf.1⟩

def permF (p : Fin 5 → Fin 5) : DMFormula 5 → DMFormula 5
  | .lit i b => .lit (p i) b
  | .and f g => .and (permF p f) (permF p g)
  | .or f g => .or (permF p f) (permF p g)

def both (t : M → M) (r : R) : R := (t r.1,t r.2)

theorem permBound (t : M → M) (p : Fin 5 → Fin 5)
    (ht : ∀ x, t (t x) = x) (hc : ∀ i, t (col i) = col (p i))
    (hn : ∀ x, t (~~~x) = ~~~(t x))
    (ha : ∀ x y, t (x &&& y) = t x &&& t y)
    (ho : ∀ x y, t (x ||| y) = t x ||| t y)
    {r k} (h : Bound r k) : Bound (both t r) k := by
  have spec (f : DMFormula 5) : value (permF p f) = both t (value f) ∧
      (permF p f).leaves = f.leaves := by
    induction f with
    | lit i b => cases b <;> simp [permF, value, both, hc, hn, DMFormula.leaves]
    | and f g ih jh => simp [permF, value, ih, jh, both, ha, ho, DMFormula.leaves]
    | or f g ih jh => simp [permF, value, ih, jh, both, ha, ho, DMFormula.leaves]
  intro f hf
  rw [← (spec f).2]
  apply h
  rw [(spec f).1]
  have tr {a b} (z : sub (t a) b) : sub a (t b) := by
    have := congrArg t z
    simpa [sub, ha, ht] using this
  exact ⟨tr hf.1, tr hf.2⟩

def pack (f : Fin 10 → Bool) : M := .ofNat 10 (Nat.ofBits f)

@[simp] theorem packBit (f : Fin 10 → Bool) (i : Fin 10) :
    (pack f)[i.val] = f i := by
  change (BitVec.ofNat 10 (Nat.ofBits f)).getLsbD i.val = _
  rw [BitVec.getLsbD_ofNat, Nat.testBit_ofBits_lt _ _ i.isLt, decide_eq_true i.isLt, Bool.true_and]

def changeBits (q : Fin 10 → Fin 10) (x : M) := pack (fun i => x[(q i).val])

theorem reBound (q : Fin 10 → Fin 10) (p : Fin 5 → Fin 5)
    (hq : ∀ i, q (q i) = i) (hp : ∀ i, changeBits q (col i) = col (p i))
    {r k} (h : Bound r k) : Bound (both (changeBits q) r) k := by
  apply permBound _ p _ hp _ _ _ h
  all_goals intros; apply BitVec.eq_of_getElem_eq; intro i hi
  all_goals let j : Fin 10 := ⟨i,hi⟩
  all_goals change (_ : M)[j.val] = (_ : M)[j.val]
  all_goals simp [changeBits, hq]

def t0 (x : M) : M := (x &&& 801) ||| ((x &&& 74) <<< 1) ||| ((x &&& 148) >>> 1)
theorem t0eq (x : M) : t0 x = changeBits ![0, 2, 1, 4, 3, 5, 7, 6, 8, 9] x := by
  suffices hh : ∀ z : Fin 10, (t0 x)[z.val] = (changeBits ![0, 2, 1, 4, 3, 5, 7, 6, 8, 9] x)[z.val] from
    BitVec.eq_of_getElem_eq (fun j hj => hh ⟨j,hj⟩)
  intro z
  simp only [changeBits, packBit]
  fin_cases z <;> simp +decide [t0, BitVec.getElem_shiftLeft, BitVec.getElem_ushiftRight]
theorem t0Bound {r k} (h : Bound r k) : Bound (both t0 r) k := by
  rw [show t0 = _ from funext t0eq]
  exact reBound _ ![1, 0, 2, 3, 4] (by decide) (by decide) h

def t1 (x : M) : M := ((x &&& 145) <<< 1) ||| ((x &&& 290) >>> 1) ||| (x &&& 588)
theorem t1eq (x : M) : t1 x = changeBits ![1, 0, 2, 3, 5, 4, 6, 8, 7, 9] x := by
  suffices hh : ∀ z : Fin 10, (t1 x)[z.val] = (changeBits ![1, 0, 2, 3, 5, 4, 6, 8, 7, 9] x)[z.val] from
    BitVec.eq_of_getElem_eq (fun j hj => hh ⟨j,hj⟩)
  intro z
  simp only [changeBits, packBit]
  fin_cases z <;> simp +decide [t1, BitVec.getElem_shiftLeft, BitVec.getElem_ushiftRight]
theorem t1Bound {r k} (h : Bound r k) : Bound (both t1 r) k := by
  rw [show t1 = _ from funext t1eq]
  exact reBound _ ![0, 2, 1, 3, 4] (by decide) (by decide) h

def t2 (x : M) : M := (x &&& 225) ||| ((x &&& 6) <<< 2) ||| ((x &&& 24) >>> 2) ||| ((x &&& 256) <<< 1) ||| ((x &&& 512) >>> 1)
theorem t2eq (x : M) : t2 x = changeBits ![0, 3, 4, 1, 2, 5, 6, 7, 9, 8] x := by
  suffices hh : ∀ z : Fin 10, (t2 x)[z.val] = (changeBits ![0, 3, 4, 1, 2, 5, 6, 7, 9, 8] x)[z.val] from
    BitVec.eq_of_getElem_eq (fun j hj => hh ⟨j,hj⟩)
  intro z
  simp only [changeBits, packBit]
  fin_cases z <;> simp +decide [t2, BitVec.getElem_shiftLeft, BitVec.getElem_ushiftRight]
theorem t2Bound {r k} (h : Bound r k) : Bound (both t2 r) k := by
  rw [show t2 = _ from funext t2eq]
  exact reBound _ ![0, 1, 3, 2, 4] (by decide) (by decide) h

def t3 (x : M) : M := (x &&& 519) ||| ((x &&& 56) <<< 3) ||| ((x &&& 448) >>> 3)
theorem t3eq (x : M) : t3 x = changeBits ![0, 1, 2, 6, 7, 8, 3, 4, 5, 9] x := by
  suffices hh : ∀ z : Fin 10, (t3 x)[z.val] = (changeBits ![0, 1, 2, 6, 7, 8, 3, 4, 5, 9] x)[z.val] from
    BitVec.eq_of_getElem_eq (fun j hj => hh ⟨j,hj⟩)
  intro z
  simp only [changeBits, packBit]
  fin_cases z <;> simp +decide [t3, BitVec.getElem_shiftLeft, BitVec.getElem_ushiftRight]
theorem t3Bound {r k} (h : Bound r k) : Bound (both t3 r) k := by
  rw [show t3 = _ from funext t3eq]
  exact reBound _ ![0, 1, 2, 4, 3] (by decide) (by decide) h

abbrev Item := R × Nat

def sound (e : Item) := Bound e.1 e.2

def one : Item := ((0,0),1)

theorem oneGood : sound one := fun f _ => positive f

def allowed (e : Item) (r : R) : Bool :=
  e.1.1 &&& r.1 == e.1.1 && e.1.2 &&& r.2 == e.1.2

theorem usable {e r} (h : sound e) (c : allowed e r = true)
    {f} (m : fits r (value f)) : e.2 ≤ f.leaves := by
  simp only [allowed, Bool.and_eq_true, beq_iff_eq] at c
  exact h f ⟨transSub c.1 m.1, transSub c.2 m.2⟩

def point (i : Nat) : M := pack (fun j => decide (j.val = i))

def total : List Nat → M
  | [] => 0
  | i :: is => point i ||| total is

def walk (f : Nat → M → M → Bool) : List Nat → Nat → M → M → Bool
  | [], n, a, b => f n a b
  | i :: is, n, a, b => walk f is (2*n) (a ||| point i) b &&
      walk f is (2*n+1) a (b ||| point i)

theorem bitSub {a b : M} : sub a b ↔ ∀ j : Fin 10, a[j.val] = true → b[j.val] = true := by
  constructor
  · intro h j hj
    have hh := congrArg (fun x : M => x[j.val]) h
    simpa [sub, hj] using hh
  · intro h
    apply BitVec.eq_of_getElem_eq
    intro i hi
    have := h ⟨i,hi⟩
    simp only [BitVec.getElem_and]
    cases e : a[i] <;> simp_all

theorem walkUse (f : Nat → M → M → Bool) (u v : M) (ls : List Nat) (n : Nat) (a b : M)
    (h : walk f ls n a b = true) (hl : sub a u) (hr : sub b v) (hs : sub (total ls) (u ||| v)) :
    ∃ j x y, f j x y = true ∧ sub x u ∧ sub y v := by
  induction ls generalizing n a b with
  | nil => exact ⟨n,a,b,h,hl,hr⟩
  | cons i ls ih =>
    have hu (c d z : M) : sub (c ||| d) z ↔ sub c z ∧ sub d z := by
      simp only [bitSub, BitVec.getElem_or, Bool.or_eq_true]
      grind
    have ht := (hu _ _ _).1 hs
    have pp : sub (point i) u ∨ sub (point i) v := by
      have hb (j : Fin 10) : (point i)[j.val] = decide (j.val = i) := by
        exact packBit _ j
      simp only [bitSub, hb, decide_eq_true_eq]
      by_cases hi : i < 10
      · have hh := ht.1
        have hh' := (bitSub.mp hh) ⟨i,hi⟩ (by rw [hb]; simp)
        simp only [BitVec.getElem_or, Bool.or_eq_true] at hh'
        rcases hh' with h1 | h2
        · left; intro j hj; simpa [← hj] using h1
        · right; intro j hj; simpa [← hj] using h2
      · left; intro j hj; omega
    change (_ && _) = true at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨h1,h2⟩ := h
    rcases pp with h3 | h3
    · exact ih _ _ _ h1 ((hu _ _ _).2 ⟨hl,h3⟩) hr ht.2
    · exact ih _ _ _ h2 hl ((hu _ _ _).2 ⟨hr,h3⟩) ht.2

def chooser (r : R) (k : Nat) (db : Nat → Item) (i : Nat) : Item :=
  if i = 0 then (r,k) else if i = 1 then one else db (i-2)

def verifySide (r : R) (k : Nat) (db : Nat → Item) (side : Bool)
    (ls : List Nat) (cert : Nat) : Bool :=
  let s := if side then r.swap else r
  let e := chooser r k db
  total ls == s.1 && walk (fun n a b =>
    let code := (cert >>> (30*n)) % 1073741824
    let x := e (code % 32768)
    let y := e (code / 32768)
    allowed x (if side then (s.2,a) else (a,s.2)) &&
      allowed y (if side then (s.2,b) else (b,s.2)) && decide (k ≤ x.2+y.2)) ls 0 0 0

theorem checkedSide {r : R} {k db side ls cert}
    (h : verifySide r k db side ls cert = true)
    (good : ∀ i, sound (db i)) (f g : DMFormula 5)
    (ih : fits r (value f) → k ≤ f.leaves) (jh : fits r (value g) → k ≤ g.leaves)
    (z : fits r (if side then value (.or f g) else value (.and f g))) :
    k ≤ f.leaves + g.leaves := by
  have usable' (i : Nat) (w : DMFormula 5) (hw : fits r (value w) → k ≤ w.leaves)
      (v : R) (hv : allowed (chooser r k db i) v = true) (hh : fits v (value w)) :
      (chooser r k db i).2 ≤ w.leaves := by
    by_cases h0 : i = 0
    · simp only [chooser, h0, ↓reduceIte, allowed, Bool.and_eq_true, beq_iff_eq] at hv ⊢
      exact hw ⟨transSub hv.1 hh.1, transSub hv.2 hh.2⟩
    · by_cases h1 : i = 1
      · simp only [chooser, h1, ↓reduceIte, one]; exact positive w
      · simp only [chooser, h0, h1, ↓reduceIte] at hv ⊢
        exact usable (good _) hv hh
  have meet {c d e : M} (hh : sub c (d &&& e)) : sub c d ∧ sub c e := by
    simp only [bitSub, BitVec.getElem_and, Bool.and_eq_true] at *
    grind
  have zero (v : M) : sub 0 v := by simp [sub]
  cases side <;> simp only [verifySide, Bool.false_eq_true, ite_false, ite_true,
    Prod.swap, Bool.and_eq_true, beq_iff_eq] at h <;>
    obtain ⟨eqt,hw⟩ := h
  · change sub r.1 ((value f).1 ||| (value g).1) ∧ sub r.2 ((value f).2 &&& (value g).2) at z
    obtain ⟨_,_,_,hc,hx,hy⟩ := walkUse _ _ _ _ _ _ _ hw (zero _) (zero _) (eqt ▸ z.1)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have h1 := usable' _ f ih _ hc.1.1 ⟨hx,(meet z.2).1⟩
    have h2 := usable' _ g jh _ hc.1.2 ⟨hy,(meet z.2).2⟩
    omega
  · change sub r.1 ((value f).1 &&& (value g).1) ∧ sub r.2 ((value f).2 ||| (value g).2) at z
    obtain ⟨_,_,_,hc,hx,hy⟩ := walkUse _ _ _ _ _ _ _ hw (zero _) (zero _) (eqt ▸ z.2)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have h1 := usable' _ f ih _ hc.1.1 ⟨(meet z.1).1,hx⟩
    have h2 := usable' _ g jh _ hc.1.2 ⟨(meet z.1).2,hy⟩
    omega

theorem derive {r : R} {k db l u c d}
    (gdb : ∀ i, sound (db i))
    (h : ∀ (i : Fin 5) (b : Bool), ¬ fits r (value (.lit i b)))
    (h1 : verifySide r k db false l c = true) (h2 : verifySide r k db true u d = true) :
    Bound r k := by
  intro f
  induction f with
  | lit i b => exact fun hf => (h i b hf).elim
  | and f g ih jh => exact checkedSide h1 gdb f g ih jh
  | or f g ih jh => exact checkedSide h2 gdb f g ih jh


abbrev Cert := {e : Item // sound e}

def plain : Cert := ⟨one,oneGood⟩

def moved (i : Nat) (e : Cert) : Cert :=
  match i with
  | 0 => ⟨(both t0 e.val.1,e.val.2),t0Bound e.property⟩
  | 1 => ⟨(both t1 e.val.1,e.val.2),t1Bound e.property⟩
  | 2 => ⟨(both t2 e.val.1,e.val.2),t2Bound e.property⟩
  | 3 => ⟨(both t3 e.val.1,e.val.2),t3Bound e.property⟩
  | _ => ⟨(e.val.1.swap,e.val.2),swapBound e.property⟩

def orbAt (e : Cert) (i : Nat) : Cert := (if i < 60 then (if i < 30 then (if i < 15 then (if i < 7 then (if i < 3 then (if i < 1 then e else (if i < 2 then moved 0 (e) else moved 1 (e))) else (if i < 5 then (if i < 4 then moved 2 (e) else moved 3 (e)) else (if i < 6 then moved 1 (moved 0 (e)) else moved 2 (moved 0 (e))))) else (if i < 11 then (if i < 9 then (if i < 8 then moved 3 (moved 0 (e)) else moved 0 (moved 1 (e))) else (if i < 10 then moved 2 (moved 1 (e)) else moved 3 (moved 1 (e)))) else (if i < 13 then (if i < 12 then moved 1 (moved 2 (e)) else moved 3 (moved 2 (e))) else (if i < 14 then moved 2 (moved 3 (e)) else moved 0 (moved 1 (moved 0 (e))))))) else (if i < 22 then (if i < 18 then (if i < 16 then moved 2 (moved 1 (moved 0 (e))) else (if i < 17 then moved 3 (moved 1 (moved 0 (e))) else moved 1 (moved 2 (moved 0 (e))))) else (if i < 20 then (if i < 19 then moved 3 (moved 2 (moved 0 (e))) else moved 2 (moved 3 (moved 0 (e)))) else (if i < 21 then moved 2 (moved 0 (moved 1 (e))) else moved 3 (moved 0 (moved 1 (e)))))) else (if i < 26 then (if i < 24 then (if i < 23 then moved 1 (moved 2 (moved 1 (e))) else moved 3 (moved 2 (moved 1 (e)))) else (if i < 25 then moved 2 (moved 3 (moved 1 (e))) else moved 0 (moved 1 (moved 2 (e))))) else (if i < 28 then (if i < 27 then moved 3 (moved 1 (moved 2 (e))) else moved 2 (moved 3 (moved 2 (e)))) else (if i < 29 then moved 1 (moved 2 (moved 3 (e))) else moved 2 (moved 0 (moved 1 (moved 0 (e))))))))) else (if i < 45 then (if i < 37 then (if i < 33 then (if i < 31 then moved 3 (moved 0 (moved 1 (moved 0 (e)))) else (if i < 32 then moved 1 (moved 2 (moved 1 (moved 0 (e)))) else moved 3 (moved 2 (moved 1 (moved 0 (e)))))) else (if i < 35 then (if i < 34 then moved 2 (moved 3 (moved 1 (moved 0 (e)))) else moved 0 (moved 1 (moved 2 (moved 0 (e))))) else (if i < 36 then moved 3 (moved 1 (moved 2 (moved 0 (e)))) else moved 2 (moved 3 (moved 2 (moved 0 (e))))))) else (if i < 41 then (if i < 39 then (if i < 38 then moved 1 (moved 2 (moved 3 (moved 0 (e)))) else moved 1 (moved 2 (moved 0 (moved 1 (e))))) else (if i < 40 then moved 3 (moved 2 (moved 0 (moved 1 (e)))) else moved 2 (moved 3 (moved 0 (moved 1 (e)))))) else (if i < 43 then (if i < 42 then moved 0 (moved 1 (moved 2 (moved 1 (e)))) else moved 3 (moved 1 (moved 2 (moved 1 (e))))) else (if i < 44 then moved 2 (moved 3 (moved 2 (moved 1 (e)))) else moved 1 (moved 2 (moved 3 (moved 1 (e)))))))) else (if i < 52 then (if i < 48 then (if i < 46 then moved 3 (moved 0 (moved 1 (moved 2 (e)))) else (if i < 47 then moved 2 (moved 3 (moved 1 (moved 2 (e)))) else moved 1 (moved 2 (moved 3 (moved 2 (e)))))) else (if i < 50 then (if i < 49 then moved 0 (moved 1 (moved 2 (moved 3 (e)))) else moved 1 (moved 2 (moved 0 (moved 1 (moved 0 (e)))))) else (if i < 51 then moved 3 (moved 2 (moved 0 (moved 1 (moved 0 (e))))) else moved 2 (moved 3 (moved 0 (moved 1 (moved 0 (e)))))))) else (if i < 56 then (if i < 54 then (if i < 53 then moved 0 (moved 1 (moved 2 (moved 1 (moved 0 (e))))) else moved 3 (moved 1 (moved 2 (moved 1 (moved 0 (e)))))) else (if i < 55 then moved 2 (moved 3 (moved 2 (moved 1 (moved 0 (e))))) else moved 1 (moved 2 (moved 3 (moved 1 (moved 0 (e))))))) else (if i < 58 then (if i < 57 then moved 3 (moved 0 (moved 1 (moved 2 (moved 0 (e))))) else moved 2 (moved 3 (moved 1 (moved 2 (moved 0 (e)))))) else (if i < 59 then moved 1 (moved 2 (moved 3 (moved 2 (moved 0 (e))))) else moved 0 (moved 1 (moved 2 (moved 3 (moved 0 (e))))))))))) else (if i < 90 then (if i < 75 then (if i < 67 then (if i < 63 then (if i < 61 then moved 0 (moved 1 (moved 2 (moved 0 (moved 1 (e))))) else (if i < 62 then moved 3 (moved 1 (moved 2 (moved 0 (moved 1 (e))))) else moved 2 (moved 3 (moved 2 (moved 0 (moved 1 (e))))))) else (if i < 65 then (if i < 64 then moved 1 (moved 2 (moved 3 (moved 0 (moved 1 (e))))) else moved 3 (moved 0 (moved 1 (moved 2 (moved 1 (e)))))) else (if i < 66 then moved 2 (moved 3 (moved 1 (moved 2 (moved 1 (e))))) else moved 1 (moved 2 (moved 3 (moved 2 (moved 1 (e)))))))) else (if i < 71 then (if i < 69 then (if i < 68 then moved 0 (moved 1 (moved 2 (moved 3 (moved 1 (e))))) else moved 2 (moved 3 (moved 0 (moved 1 (moved 2 (e)))))) else (if i < 70 then moved 1 (moved 2 (moved 3 (moved 1 (moved 2 (e))))) else moved 0 (moved 1 (moved 2 (moved 3 (moved 2 (e))))))) else (if i < 73 then (if i < 72 then moved 0 (moved 1 (moved 2 (moved 0 (moved 1 (moved 0 (e)))))) else moved 3 (moved 1 (moved 2 (moved 0 (moved 1 (moved 0 (e))))))) else (if i < 74 then moved 2 (moved 3 (moved 2 (moved 0 (moved 1 (moved 0 (e)))))) else moved 1 (moved 2 (moved 3 (moved 0 (moved 1 (moved 0 (e)))))))))) else (if i < 82 then (if i < 78 then (if i < 76 then moved 3 (moved 0 (moved 1 (moved 2 (moved 1 (moved 0 (e)))))) else (if i < 77 then moved 2 (moved 3 (moved 1 (moved 2 (moved 1 (moved 0 (e)))))) else moved 1 (moved 2 (moved 3 (moved 2 (moved 1 (moved 0 (e)))))))) else (if i < 80 then (if i < 79 then moved 0 (moved 1 (moved 2 (moved 3 (moved 1 (moved 0 (e)))))) else moved 2 (moved 3 (moved 0 (moved 1 (moved 2 (moved 0 (e))))))) else (if i < 81 then moved 1 (moved 2 (moved 3 (moved 1 (moved 2 (moved 0 (e)))))) else moved 0 (moved 1 (moved 2 (moved 3 (moved 2 (moved 0 (e))))))))) else (if i < 86 then (if i < 84 then (if i < 83 then moved 3 (moved 0 (moved 1 (moved 2 (moved 0 (moved 1 (e)))))) else moved 2 (moved 3 (moved 1 (moved 2 (moved 0 (moved 1 (e))))))) else (if i < 85 then moved 1 (moved 2 (moved 3 (moved 2 (moved 0 (moved 1 (e)))))) else moved 0 (moved 1 (moved 2 (moved 3 (moved 0 (moved 1 (e)))))))) else (if i < 88 then (if i < 87 then moved 2 (moved 3 (moved 0 (moved 1 (moved 2 (moved 1 (e)))))) else moved 1 (moved 2 (moved 3 (moved 1 (moved 2 (moved 1 (e))))))) else (if i < 89 then moved 0 (moved 1 (moved 2 (moved 3 (moved 2 (moved 1 (e)))))) else moved 1 (moved 2 (moved 3 (moved 0 (moved 1 (moved 2 (e))))))))))) else (if i < 105 then (if i < 97 then (if i < 93 then (if i < 91 then moved 0 (moved 1 (moved 2 (moved 3 (moved 1 (moved 2 (e)))))) else (if i < 92 then moved 3 (moved 0 (moved 1 (moved 2 (moved 0 (moved 1 (moved 0 (e))))))) else moved 2 (moved 3 (moved 1 (moved 2 (moved 0 (moved 1 (moved 0 (e))))))))) else (if i < 95 then (if i < 94 then moved 1 (moved 2 (moved 3 (moved 2 (moved 0 (moved 1 (moved 0 (e))))))) else moved 0 (moved 1 (moved 2 (moved 3 (moved 0 (moved 1 (moved 0 (e)))))))) else (if i < 96 then moved 2 (moved 3 (moved 0 (moved 1 (moved 2 (moved 1 (moved 0 (e))))))) else moved 1 (moved 2 (moved 3 (moved 1 (moved 2 (moved 1 (moved 0 (e)))))))))) else (if i < 101 then (if i < 99 then (if i < 98 then moved 0 (moved 1 (moved 2 (moved 3 (moved 2 (moved 1 (moved 0 (e))))))) else moved 1 (moved 2 (moved 3 (moved 0 (moved 1 (moved 2 (moved 0 (e)))))))) else (if i < 100 then moved 0 (moved 1 (moved 2 (moved 3 (moved 1 (moved 2 (moved 0 (e))))))) else moved 2 (moved 3 (moved 0 (moved 1 (moved 2 (moved 0 (moved 1 (e))))))))) else (if i < 103 then (if i < 102 then moved 1 (moved 2 (moved 3 (moved 1 (moved 2 (moved 0 (moved 1 (e))))))) else moved 0 (moved 1 (moved 2 (moved 3 (moved 2 (moved 0 (moved 1 (e)))))))) else (if i < 104 then moved 1 (moved 2 (moved 3 (moved 0 (moved 1 (moved 2 (moved 1 (e))))))) else moved 0 (moved 1 (moved 2 (moved 3 (moved 1 (moved 2 (moved 1 (e))))))))))) else (if i < 112 then (if i < 108 then (if i < 106 then moved 0 (moved 1 (moved 2 (moved 3 (moved 0 (moved 1 (moved 2 (e))))))) else (if i < 107 then moved 2 (moved 3 (moved 0 (moved 1 (moved 2 (moved 0 (moved 1 (moved 0 (e)))))))) else moved 1 (moved 2 (moved 3 (moved 1 (moved 2 (moved 0 (moved 1 (moved 0 (e)))))))))) else (if i < 110 then (if i < 109 then moved 0 (moved 1 (moved 2 (moved 3 (moved 2 (moved 0 (moved 1 (moved 0 (e)))))))) else moved 1 (moved 2 (moved 3 (moved 0 (moved 1 (moved 2 (moved 1 (moved 0 (e))))))))) else (if i < 111 then moved 0 (moved 1 (moved 2 (moved 3 (moved 1 (moved 2 (moved 1 (moved 0 (e)))))))) else moved 0 (moved 1 (moved 2 (moved 3 (moved 0 (moved 1 (moved 2 (moved 0 (e))))))))))) else (if i < 116 then (if i < 114 then (if i < 113 then moved 1 (moved 2 (moved 3 (moved 0 (moved 1 (moved 2 (moved 0 (moved 1 (e)))))))) else moved 0 (moved 1 (moved 2 (moved 3 (moved 1 (moved 2 (moved 0 (moved 1 (e))))))))) else (if i < 115 then moved 0 (moved 1 (moved 2 (moved 3 (moved 0 (moved 1 (moved 2 (moved 1 (e)))))))) else moved 1 (moved 2 (moved 3 (moved 0 (moved 1 (moved 2 (moved 0 (moved 1 (moved 0 (e))))))))))) else (if i < 118 then (if i < 117 then moved 0 (moved 1 (moved 2 (moved 3 (moved 1 (moved 2 (moved 0 (moved 1 (moved 0 (e))))))))) else moved 0 (moved 1 (moved 2 (moved 3 (moved 0 (moved 1 (moved 2 (moved 1 (moved 0 (e)))))))))) else (if i < 119 then moved 0 (moved 1 (moved 2 (moved 3 (moved 0 (moved 1 (moved 2 (moved 0 (moved 1 (e))))))))) else moved 0 (moved 1 (moved 2 (moved 3 (moved 0 (moved 1 (moved 2 (moved 0 (moved 1 (moved 0 (e)))))))))))))))))

def getCert (db : Array (Array Cert)) (n : Nat) : Cert :=
  let z := ((db.getD (n / 240) #[]).getD (n % 120) plain)
  if n % 240 < 120 then z else moved 4 z


def stored (a b k i : Nat) : Item :=
  ((.ofNat 10 (a >>> (10*i)), .ofNat 10 (b >>> (10*i))), k)

def readRow (e : Cert) (a b k : Nat)
    (h : ∀ i : Fin 120, (orbAt e i.val).val = stored a b k i.val)
    (i : Nat) : Cert :=
  if hi : i < 120 then ⟨stored a b k i, by
    rw [← h ⟨i,hi⟩]
    exact (orbAt e i).property⟩ else plain

def getRow (db : Array (Nat → Cert)) (n : Nat) : Cert :=
  let z := (db.getD (n / 240) (fun _ => plain)) (n % 120)
  if n % 240 < 120 then z else moved 4 z

def db0 : Array (Nat → Cert) := #[]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row0 : Cert := ⟨((1,76),2), by
  apply derive (db := fun i => (getRow db0 i).val) (l := [0]) (u := [2, 3, 6])
    (c := 0x40008000) (d := 0x40008001000200040008001000200040008001000200040008000)
  · exact fun i => (getRow db0 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block0 := readRow row0 0x802004020080100802000808040100802000808040100802000402020040200204020040010080801008008100801000100804010100402002020100080040201004040100800808040020010020200402040100100408008004008080100810040040102002000801008040204002004040020040201008100080101000401008020200400401008020200400401008010040200401 0x3811838150382062a11846150382446215081a05818a21c0a82a118911885420ca0988912058191180e05448641c0a2288702a20ca098891212c06828311180e052850980d114305419112448641c0a284b01a0a0c88701848a14260344461229092848c1510c43054191128870184921884612290928452228612488c2305443121885211488a1844c148922488c4844c1484c2484c 2 (by decide +kernel)
def db1 := db0.push block0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row1 : Cert := ⟨((1,96),2), by
  apply derive (db := fun i => (getRow db1 i).val) (l := [0]) (u := [5, 6])
    (c := 0x40008000) (d := 0x40008001000200040008000)
  · exact fun i => (getRow db1 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block1 := readRow row1 0x802004020080100802000808040100802000808040100802000402020040200204020040010080801008008100801000100804010100402002020100080040201004040100800808040020010020200402040100100408008004008080100810040040102002000801008040204002004040020040201008100080101000401008020200400401008020200400401008010040200401 0x1100c14044208120301222060220502090120821030120482142050180a0420882210180501110210840c2080c084218091018108281108085042201806014044440421048121100c0850180a04280604411081202182028060180482141010480c20844049018120428108282048106080a018088822082030441408281110440a081108809081408811088440a0441081805028060 2 (by decide +kernel)
def db2 := db1.push block1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row2 : Cert := ⟨((1,288),2), by
  apply derive (db := fun i => (getRow db2 i).val) (l := [0]) (u := [5, 8])
    (c := 0x40008000) (d := 0x40008001000200040008000)
  · exact fun i => (getRow db2 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block2 := readRow row2 0x802004020080100802000808040100802000808040100802000402020040200204020040010080801008008100801000100804010100402002020100080040201004040100800808040020010020200402040100100408008004008080100810040040102002000801008040204002004040020040201008100080101000401008020200400401008020200400401008010040200401 0x1806060050181801406300280601100c05300280601100c05500c0088300a0810240304540300220c0282040900c1190180501020903008841028092064060140408240c0221040a02481822806024041014091021080a10608a01809010405024408420284184300a0208210144104810a10c028082084051041204288300840902104888300840902104848220241208809048120 2 (by decide +kernel)
def db3 := db2.push block2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row3 : Cert := ⟨((1,800),3), by
  apply derive (db := fun i => (getRow db3 i).val) (l := [0]) (u := [5, 8, 9])
    (c := 0x40008000) (d := 0x40f4800103ea00040008206040c000400081f5000207a40008000)
  · exact fun i => (getRow db3 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block3 := readRow row3 0x802004020080100802000808040100802000808040100802000402020040200204020040010080801008008100801000100804010100402002020100080040201004040100800808040020010020200402040100100408008004008080100810040040102002000801008040204002004040020040201008100080101000401008020200400401008020200400401008010040200401 0x1c070640701c1901c073042a0641901c073042a0641901c07508c10a8340a8c106407065423042a0d02a3041901c1992184509420d0340a8c10a8193064861142508340d02a3042a064c19229061248610340d1425082a30648a4184921840d034509420a8c1a4320a4248610346124850a90c8290921840d18492142c8320a429061248c8320a429061248c8320a4320c8290c8320 3 (by decide +kernel)
def db4 := db3.push block3

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row4 : Cert := ⟨((3,513),3), by
  apply derive (db := fun i => (getRow db4 i).val) (l := [0, 1]) (u := [0, 9])
    (c := 0x40008121024200040008000) (d := 0x400082c5058a00040008000)
  · exact fun i => (getRow db4 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block4 := readRow row4 0xc0220c0280c01208422088280c0180902804809048104822108422060240a003050240600904808412090091028210441208840305024060028301400c084120900504212084088814082409102821040a0c050030060c00a014108482100a1044205011204220888140824060c00a0060600a10442050091040a0141104481088060600602441028030240501411018030240301403 0x80601406028050180a010848240508812020848240508812020482122044208604420442012084881108218110811080300c0485014044220a0281101800c030121405011088280a044060110120300c2206014050440a0280440480c030881805014110280a02082104844420602220444082084121110818088811104042120a02422044042120a02422048050180a014060280601 3 (by decide +kernel)
def db5 := db4.push block4

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row5 : Cert := ⟨((3,516),3), by
  apply derive (db := fun i => (getRow db5 i).val) (l := [0, 1]) (u := [2, 9])
    (c := 0x408b0001000204580008000) (d := 0x400082c5058a00040008000)
  · exact fun i => (getRow db5 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block5 := readRow row5 0xc0220c0280c01208422088280c0180902804809048104822108422060240a003050240600904808412090091028210441208840305024060028301400c084120900504212084088814082409102821040a0c050030060c00a014108482100a1044205011204220888140824060c00a0060600a10442050091040a0141104481088060600602441028030240501411018030240301403 0x8501084120860120901404120840c03012806028048811082209010300c048440480c032028050881202140501108822044208440480c030820841211108812021811081108220601405014050110882082104844404212086044204420a028110181081808822060140504042120a01404a02811018110280a080908420602220140601440a0282044420280908806044420480a04 3 (by decide +kernel)
def db6 := db5.push block5

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row6 : Cert := ⟨((3,528),3), by
  apply derive (db := fun i => (getRow db6 i).val) (l := [0, 1]) (u := [4, 9])
    (c := 0x40008207040e00040008000) (d := 0x400082c5058a00040008000)
  · exact fun i => (getRow db6 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block6 := readRow row6 0xc0220c0280c01208422088280c0180902804809048104822108422060240a003050240600904808412090091028210441208840305024060028301400c084120900504212084088814082409102821040a0c050030060c00a014108482100a1044205011204220888140824060c00a0060600a10442050091040a0141104481088060600602441028030240501411018030240301403 0x44810142202481408410140600c280900a045021060841042018030600600d400c01402822026084104290210210480600600cc006005025800c014108280900a9021021048a0220240483001801409300280444160024211400c01402a8088090123004809030028044415002220680411800c01410b0048090c0120500222064040a1060024213004822090102822804122082210 3 (by decide +kernel)
def db7 := db6.push block6

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row7 : Cert := ⟨((12,68),3), by
  apply derive (db := fun i => (getRow db7 i).val) (l := [2, 3]) (u := [2, 6])
    (c := 0x40008108021000040008000) (d := 0x40008194032800040008000)
  · exact fun i => (getRow db7 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block7 := readRow row7 0x2811028110182042810844110182044205081204808a01808828108811081420480888112048091080a01440601408228060222048088811202804820311080a0128108805014205011012440601408280a012080c80501048a0422014046022101084881100c42050110128050104901084602210108450208212080c2204403101084211408208444048122080c084440480c0480c 0x1810818050282022211042050280442211080a0181082140a022110110884400c2090881201811018060404844180a0208502800c20908810124060281101806040850180910030441811004844180a00490180a0408601808214060244021209082800c14108030441811008601808218042120908280122206004888030504202180501048881800c14082048884040c1404420844 3 (by decide +kernel)
def db8 := db7.push block7

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row8 : Cert := ⟨((12,80),3), by
  apply derive (db := fun i => (getRow db8 i).val) (l := [2, 3]) (u := [4, 6])
    (c := 0x408f80010002047c0008000) (d := 0x40008194032800040008000)
  · exact fun i => (getRow db8 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block8 := readRow row8 0x2811028110182042810844110182044205081204808a01808828108811081420480888112048091080a01440601408228060222048088811202804820311080a0128108805014205011012440601408280a012080c80501048a0422014046022101084881100c42050110128050104901084602210108450208212080c2204403101084211408208444048122080c084440480c0480c 0x140881106022082420500304420860281080490111202440600301214082405082811080821032014044480a04280600481208488221018051044204808210840c806012085081204281082080c08421141088060128204811010841204a018088822204441101100c0850118202804a0811010480c20a0242050440a01101240460809102080c11108180a014082420881106022050 3 (by decide +kernel)
def db9 := db8.push block8

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row9 : Cert := ⟨((3,656),4), by
  apply derive (db := fun i => (getRow db9 i).val) (l := [0, 1]) (u := [4, 7, 9])
    (c := 0x4000830c061800040008000) (d := 0x40f902c50cd2000400086790cf200040008669058a07c80008000)
  · exact fun i => (getRow db9 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block9 := readRow row9 0xc0220c0280c01208422088280c0180902804809048104822108422060240a003050240600904808412090091028210441208840305024060028301400c084120900504212084088814082409102821040a0c050030060c00a014108482100a1044205011204220888140824060c00a0060600a10442050091040a0141104481088060600602441028030240501411018030240301403 0x64c101c2a064c1508c101c0701c2a0d02a06542306486114201c070640701d420d0340a82a066486114292290612480640701cc106407065840d0345082a0d02a9229061248a4320a42483041901c193042a064c161034611420d0340aa90c829092320c82903042a064c15082a30690611840d03450b20c8290c83205082a3064850a906103461320c832092142922906132092290 4 (by decide +kernel)
def db10 := db9.push block9

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row10 : Cert := ⟨((3,672),4), by
  apply derive (db := fun i => (getRow db10 i).val) (l := [0, 1]) (u := [5, 7, 9])
    (c := 0x40fa821c043807d40008000) (d := 0x408a82c50cf8000400086790cf20004000867c058a04540008000)
  · exact fun i => (getRow db10 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block10 := readRow row10 0xc0220c0280c01208422088280c0180902804809048104822108422060240a003050240600904808412090091028210441208840305024060028301400c084120900504212084088814082409102821040a0c050030060c00a014108482100a1044205011204220888140824060c00a0060600a10442050091040a0141104481088060600602441028030240501411018030240301403 0x344504c0e04c511188320c230341a0582322462224582190340c450a425038c2070250a50a144682910a320984160982505119410c416068c40b0315060a45062520b04520a3412884641906112185860432070c25103260642850a41a1904c2149096088a81a0622260c86082c3125060a84890b0521a08928498302c09283428851288c1130642a0c1308c21609431068310982a0 4 (by decide +kernel)
def db11 := db10.push block10

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row11 : Cert := ⟨((7,513),4), by
  apply derive (db := fun i => (getRow db11 i).val) (l := [0, 1, 2]) (u := [0, 9])
    (c := 0x41e300010270048400084d009a00004090813800020f180008000) (d := 0x400083c1078200040008000)
  · exact fun i => (getRow db11 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block11 := readRow row11 0xc8320c8290c8320a4320c8290c818492290c8290c818492290a432061248a403450a4861290c8184922900d1429218461248a403450a486102a305420d184922900d142921840a8c1508340d142921840a8c150834064c10a83450a486102a305420d0193042a0a8c150834064c10a8070642a305420d0193042a01c19064c10a80706407064c10a8070640701c1901c070640701c07 0x80601406028050180a010848240508812020848240508812020482122044208604420442012084881108218110811080300c0485014044220a0281101800c030121405011088280a044060110120300c2206014050440a0280440480c030881805014110280a02082104844420602220444082084121110818088811104042120a02422044042120a02422048050180a014060280601 4 (by decide +kernel)
def db12 := db11.push block11

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row12 : Cert := ⟨((11,392),4), by
  apply derive (db := fun i => (getRow db12 i).val) (l := [0, 1, 3]) (u := [3, 7, 8])
    (c := 0x408602320464043007f0232046403f80860232046404300008000) (d := 0x41f70001056e0a8c00086750cea000415182b700020fb80008000)
  · exact fun i => (getRow db12 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block12 := readRow row12 0xe0230e0380d01248c2288c380d0380d02c049094489248a2188c228e0340b0230d02c070094488941289149122861064922886230d02c070228b01c00e094128912504a12485488914182649122861068a2c070038861c00e094128492144a1244305491214264889141826861c00e1060e04a124430544910c0b2141524485099060e0261244302c4302c15214150984302c0b0540b 0x22852229091504c1848c1490915203444641304c248612850c1848c80d1119203814a21c04c2485224921424a144a12184a143203814a21c205818a862052249212288c486214451283282424a144a12816062a188819185408a231218845443221c04a283244445128328281918541183805443221c046484b012a24428a0c91118380e019212c0470a09502a24438070a098854188 4 (by decide +kernel)
def db13 := db12.push block12

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row13 : Cert := ⟨((11,896),4), by
  apply derive (db := fun i => (getRow db13 i).val) (l := [0, 1, 3]) (u := [7, 8, 9])
    (c := 0x434380010464087010302320464081810e023200021a1c0008000) (d := 0x433a800104380adc1518206040c0a8c15b821c000219d40008000)
  · exact fun i => (getRow db13 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block13 := readRow row13 0xe0230e0380d01248c2288c380d0380d02c049094489248a2188c228e0340b0230d02c070094488941289149122861064922886230d02c070228b01c00e094128912504a12485488914182649122861068a2c070038861c00e094128492144a1244305491214264889141826861c00e1060e04a124430544910c0b2141524485099060e0261244302c4302c15214150984302c0b0540b 0x2c4302c0b0544910c8510c0b0540b054261244a244492150610c8502c1509843054260e04a2444a251221249141a181248541843054260e085098387004a25122128944922824522862c01249141a18214260e1c0418387004a251248a09449230d01228a2c024522862c041838702187009449230d01248c3808a34048a28b0218702c049230e0230e03408a340b0230e0380d0380 4 (by decide +kernel)
def db14 := db13.push block13

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row14 : Cert := ⟨((12,392),4), by
  apply derive (db := fun i => (getRow db14 i).val) (l := [2, 3]) (u := [3, 7, 8])
    (c := 0x408a0232046404500008000) (d := 0x4399000103a2070000085960b2c00040e001d100021cc80008000)
  · exact fun i => (getRow db14 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block14 := readRow row14 0x2811028110182042810844110182044205081204808a01808828108811081420480888112048091080a01440601408228060222048088811202804820311080a0128108805014205011012440601408280a012080c80501048a0422014046022101084881100c42050110128050104901084602210108450208212080c2204403101084211408208444048122080c084440480c0480c 0x22852229091504c1848c1490915203444641304c248612850c1848c80d1119203814a21c04c2485224921424a144a12184a143203814a21c205818a862052249212288c486214451283282424a144a12816062a188819185408a231218845443221c04a283244445128328281918541183805443221c046484b012a24428a0c91118380e019212c0470a09502a24438070a098854188 4 (by decide +kernel)
def db15 := db14.push block14

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row15 : Cert := ⟨((12,401),4), by
  apply derive (db := fun i => (getRow db15 i).val) (l := [2, 3]) (u := [0, 4, 7, 8])
    (c := 0x40240232046401200008000) (d := 0x40e001d10284070000085960b2c00040e0014203a2070000085960b2c00040e001d10284070000085960b2c00040e0014203a207000008000)
  · exact fun i => (getRow db15 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block15 := readRow row15 0x2811028110182042810844110182044205081204808a01808828108811081420480888112048091080a01440601408228060222048088811202804820311080a0128108805014205011012440601408280a012080c80501048a0422014046022101084881100c42050110128050104901084602210108450208212080c2204403101084211408208444048122080c084440480c0480c 0x86ac243a29871c8d06c41988d459238c62c1e1c874341e0744154a624c5329523496324c8782e2c2741e08a781e0b501548b45493134632c5252592c688662e13886ac4782e08c782e22a82348b42e151344e1a5912589c5910e2993889a1cd12e0c6232e227014d0b82e851385a5249c3511645626c1a2cd43184b27018e0b90c5a328d429615c1932aa1641a643328b1a15a252591 4 (by decide +kernel)
def db16 := db15.push block15

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row16 : Cert := ⟨((12,402),4), by
  apply derive (db := fun i => (getRow db16 i).val) (l := [2, 3]) (u := [1, 4, 7, 8])
    (c := 0x401e8232046400f40008000) (d := 0x440300010284070000085960b2c0004403000103a2070000085960b2c00040e001d10002201800085960b2c00040e00142000220180008000)
  · exact fun i => (getRow db16 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block16 := readRow row16 0x2811028110182042810844110182044205081204808a01808828108811081420480888112048091080a01440601408228060222048088811202804820311080a0128108805014205011012440601408280a012080c80501048a0422014046022101084881100c42050110128050104901084602210108450208212080c2204403101084211408208444048122080c084440480c0480c 0x468e2838a9470e8544e491a0d858a31c4ac561583c245625549168644e1389513194722c8e866246661708368362a5454683c14a3436234c50d1586c648e23c1a883a866a26484f03a2a8c2a589c0f111948e4a5a12385c5311a39170a8a16c16a2c3223c26521c58ac26a11589a5849a3311c55264c4a25c47124a6611ca8a9845c348d22b254c3131a85611b252330b2a31a153192 4 (by decide +kernel)
def db17 := db16.push block16

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row17 : Cert := ⟨((12,464),4), by
  apply derive (db := fun i => (getRow db17 i).val) (l := [2, 3]) (u := [4, 6, 7, 8])
    (c := 0x408f82320464047c0008000) (d := 0x440f00010284070040f0001046406500e001d10284070000085960b2c00040e0014203a207000ca0232000220780e00142000220780008000)
  · exact fun i => (getRow db17 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block17 := readRow row17 0x2811028110182042810844110182044205081204808a01808828108811081420480888112048091080a01440601408228060222048088811202804820311080a0128108805014205011012440601408280a012080c80501048a0422014046022101084881100c42050110128050104901084602210108450208212080c2204403101084211408208444048122080c084440480c0480c 0x168ca13869270ca524d41384d258632c52c1694935243645641349614c934950b295328c869272436456482e8568a7014c934948b235238c51545a2ce08632c52c82e8568a7085706aa38822c8d48e311550e8a78129a1cd110b295328ca15c1aa8e2226c63501550e8a78119a1ad04b8b111545a2ce0a26c63504e2e019a1ad0478b09d029a1cd1138b81e01e2c2720b8b11e0721d0 4 (by decide +kernel)
def db18 := db17.push block17

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row18 : Cert := ⟨((12,960),4), by
  apply derive (db := fun i => (getRow db18 i).val) (l := [2, 3]) (u := [6, 7, 8, 9])
    (c := 0x41198232046408cc0008000) (d := 0x42cb0001046607440e001e0046607000e881e0000216580ca0232046406502cb000103c007440e0023303c007000e88233000216580008000)
  · exact fun i => (getRow db18 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block18 := readRow row18 0x2811028110182042810844110182044205081204808a01808828108811081420480888112048091080a01440601408228060222048088811202804820311080a0128108805014205011012440601408280a012080c80501048a0422014046022101084881100c42050110128050104901084602210108450208212080c2204403101084211408208444048122080c084440480c0480c 0x12c4b12c4b2544b12c9512c4b2544b2552612c4b2544b2552612c9512c954984b255268e04b2544b2552612c9549a3812c954984b255268e09549a38f004b2552612c9549a38255268e3c012c9549a38255268e3c049a38f004b255268e09549a38f01268e3c0255268e3c049a38f0238f009549a38f01268e3c08e3c049a38f0238f03c049a38f0238f03c08e3c0f0238f03c0f03c0 4 (by decide +kernel)
def db19 := db18.push block18

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row19 : Cert := ⟨((13,400),4), by
  apply derive (db := fun i => (getRow db19 i).val) (l := [0, 2, 3]) (u := [4, 7, 8])
    (c := 0x408202320cca00040820232046404100008665046404100008000) (d := 0x40e001d10284070000085960b2c00040e0014203a207000008000)
  · exact fun i => (getRow db19 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block19 := readRow row19 0xa83106831098304a83084c19058304c225089284c09a0982882c128a114834224c0a88512148899090a814c160941822906826214908c831222a05820b11482a112c148905814a0d051032450621608682a413081c845810c8a442a0941468321410c4983102c428511181682541069050c4622250309458308292181c22445039030a4251448308c460681620c0d08c4504c0e04c0d 0x68c203829070c8504c41180d058230c42c1614834241605441148604c1309503094320c86826242641608268160a501448341483034230c5050582c608622c12882a846826084702a22882248940e111140e0a5812181c5110a2913088a14c12a0c2222c22501450a826811181a504983111445224c0a24c43104a26018a0a90458308d029214c1130a81601a242320b0a11a052190 4 (by decide +kernel)
def db20 := db19.push block19

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row20 : Cert := ⟨((76,76),4), by
  apply derive (db := fun i => (getRow db20 i).val) (l := [2, 3, 6]) (u := [2, 3, 6])
    (c := 0x423f800102380420100011c02380800084011c000211fc0008000) (d := 0x420380010328060013c0194032809e00c001940002101c0008000)
  · exact fun i => (getRow db20 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block20 := readRow row20 0x3811838150382062a11846150382446215081a05818a21c0a82a118911885420ca0988912058191180e05448641c0a2288702a20ca098891212c06828311180e052850980d114305419112448641c0a284b01a0a0c88701848a14260344461229092848c1510c43054191128870184921884612290928452228612488c2305443121885211488a1844c148922488c4844c1484c2484c 0x3811838150382062a11846150382446215081a05818a21c0a82a118911885420ca0988912058191180e05448641c0a2288702a20ca098891212c06828311180e052850980d114305419112448641c0a284b01a0a0c88701848a14260344461229092848c1510c43054191128870184921884612290928452228612488c2305443121885211488a1844c148922488c4844c1484c2484c 4 (by decide +kernel)
def db21 := db20.push block20

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row21 : Cert := ⟨((76,82),4), by
  apply derive (db := fun i => (getRow db21 i).val) (l := [2, 3, 6]) (u := [1, 4, 6])
    (c := 0x440f0001023e006808f81330266047c00d011f000220780008000) (d := 0x43ca0001032806b804201ae035c02100d7019400021e500008000)
  · exact fun i => (getRow db21 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block21 := readRow row21 0x3811838150382062a11846150382446215081a05818a21c0a82a118911885420ca0988912058191180e05448641c0a2288702a20ca098891212c06828311180e052850980d114305419112448641c0a284b01a0a0c88701848a14260344461229092848c1510c43054191128870184921884612290928452228612488c2305443121885211488a1844c148922488c4844c1484c2484c 0x540a8910e0620a24607083244a08e0381884491119206460708321254282c051838150a08a1432054245481a062a06444a12884a862301c051854244848a11848c816032285481a052890c2890c885211c188c06212a244831111845224a0380c8a23205445121908c485211c282884a2831091484c24a0342452444a11509248464849122284c13109184a1150924308a1306123052 4 (by decide +kernel)
def db22 := db21.push block21

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row22 : Cert := ⟨((76,84),4), by
  apply derive (db := fun i => (getRow db22 i).val) (l := [2, 3, 6]) (u := [2, 4, 6])
    (c := 0x440f00010430042008f82180430047c0840218000220780008000) (d := 0x42e80001032806b813c01ae035c09e00d70194000217400008000)
  · exact fun i => (getRow db22 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block22 := readRow row22 0x3811838150382062a11846150382446215081a05818a21c0a82a118911885420ca0988912058191180e05448641c0a2288702a20ca098891212c06828311180e052850980d114305419112448641c0a284b01a0a0c88701848a14260344461229092848c1510c43054191128870184921884612290928452228612488c2305443121885211488a1844c148922488c4844c1484c2484c 0x1c188190702a2826215043054288642a11884b0191282540e0231121508a4450c2891881a2183301c064484a44380e0248522848c229098151244606819218860c88701a095083244381182484c184a11490980e0528605819214861244a21a09882a20c541181304c185111860380ca1815212490c28a1262070448a8130524246180d112488c1910c1c0a21488a4248c1506422854 4 (by decide +kernel)
def db23 := db22.push block22

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row23 : Cert := ⟨((76,146),4), by
  apply derive (db := fun i => (getRow db23 i).val) (l := [2, 3, 6]) (u := [1, 4, 7])
    (c := 0x44030001035c048000b81330266005c09001ae000220180008000) (d := 0x43ca0001038006b804201ae035c02100d701c000021e500008000)
  · exact fun i => (getRow db23 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block23 := readRow row23 0x3811838150382062a11846150382446215081a05818a21c0a82a118911885420ca0988912058191180e05448641c0a2288702a20ca098891212c06828311180e052850980d114305419112448641c0a284b01a0a0c88701848a14260344461229092848c1510c43054191128870184921884612290928452228612488c2305443121885211488a1844c148922488c4844c1484c2484c 0x460e0818a8460e0540e081a05818a21c0a846150382446215081606446038151219070288a84624462150832826224444603814a1426034450c15064448a21c0a8832826224484b01a0a0c2850980d111848a424a123054431121907028a12c068283221c06121848a424a11488a184922310c1506444a21c0612486211488a1844c1489223054431218852113052130922312113092 4 (by decide +kernel)
def db24 := db23.push block23

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row24 : Cert := ⟨((76,161),4), by
  apply derive (db := fun i => (getRow db24 i).val) (l := [2, 3, 6]) (u := [0, 5, 7])
    (c := 0x442e800102a404ac019015202a400c80958152000221740008000) (d := 0x43d280010380070c03f015202a401f80e181c000021e940008000)
  · exact fun i => (getRow db24 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block24 := readRow row24 0x3811838150382062a11846150382446215081a05818a21c0a82a118911885420ca0988912058191180e05448641c0a2288702a20ca098891212c06828311180e052850980d114305419112448641c0a284b01a0a0c88701848a14260344461229092848c1510c43054191128870184921884612290928452228612488c2305443121885211488a1844c148922488c4844c1484c2484c 0x8324444a0c8495091282288a14311284a212a0e062150a0b014446428461230a243221485181c0e0381882a188c070181509151111845224864231214860646070460e0542821c188c0621816032285442452130921509248606818a8191185424484870a0a2180e032288c2284c1305424a06814a2430a89120c1921280d091488a1308c81511448a28310c424611491128512184a1 4 (by decide +kernel)
def db25 := db24.push block24

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row25 : Cert := ⟨((76,168),4), by
  apply derive (db := fun i => (getRow db25 i).val) (l := [2, 3, 6]) (u := [3, 5, 7])
    (c := 0x442e800102a404ac085815202a4042c0958152000221740008000) (d := 0x40e181c00380070c0c0015202a406000e181c00380070c0008000)
  · exact fun i => (getRow db25 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block25 := readRow row25 0x3811838150382062a11846150382446215081a05818a21c0a82a118911885420ca0988912058191180e05448641c0a2288702a20ca098891212c06828311180e052850980d114305419112448641c0a284b01a0a0c88701848a14260344461229092848c1510c43054191128870184921884612290928452228612488c2305443121885211488a1844c148922488c4844c1484c2484c 0x230542490c148541908a2492113212448612306422870289094844c8852113282830a11850c1487028909620a84460388521133018849214a44830a14261244861620a8446035411881603c062124852c06122308a9111244682830a1185504620580ce081a05c06122308aa090c1515028a44830a1424e081a0538206a090c15188190a891112444e081918620641c150289181c0a8 4 (by decide +kernel)
def db26 := db25.push block25

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row26 : Cert := ⟨((76,515),4), by
  apply derive (db := fun i => (getRow db26 i).val) (l := [2, 3, 6]) (u := [0, 1, 9])
    (c := 0x4429800103c2011c0a1805900b2050c02381e10002214c0008000) (d := 0x404201e103c2021003f01e103c201f804201e103c202100008000)
  · exact fun i => (getRow db26 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block26 := readRow row26 0x3811838150382062a11846150382446215081a05818a21c0a82a118911885420ca0988912058191180e05448641c0a2288702a20ca098891212c06828311180e052850980d114305419112448641c0a284b01a0a0c88701848a14260344461229092848c1510c43054191128870184921884612290928452228612488c2305443121885211488a1844c148922488c4844c1484c2484c 0xc0621c0682c052184a2188682c058891282484924850c8321284a2162244a087054244620924848c13092191128310c4320c8487054244620a8381501c08c13092150521308c288a144864191128310c2a0e054070460e02a0541484c2308a1845215111284a2288a144864460e02a2064608a18452151091848a81511444a128a06462064246122a03426058151181a034260381603 4 (by decide +kernel)
def db27 := db26.push block26

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row27 : Cert := ⟨((7,584),5), by
  apply derive (db := fun i => (getRow db27 i).val) (l := [0, 1, 2]) (u := [3, 6, 9])
    (c := 0x4162832310f20004000888211040004000887906460b140008000) (d := 0x410003c112740004000894a12940004000893a078208000008000)
  · exact fun i => (getRow db27 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block27 := readRow row27 0xc8320c8290c8320a4320c8290c818492290c8290c818492290a432061248a403450a4861290c8184922900d1429218461248a403450a486102a305420d184922900d142921840a8c1508340d142921840a8c150834064c10a83450a486102a305420d0193042a0a8c150834064c10a8070642a305420d0193042a01c19064c10a80706407064c10a8070640701c1901c070640701c07 0x3041930542304070a81906542306486114201c0701c2a0d02a0a8199218450a48a41849200701c1901c07508340d02a0a8340aa48a418492290c82909201901c073041901c19610340d142508340d02aa4320a4248c8320a40c106407064c10a819305840d184610340d142c8320a4320c80c10a819305420a8c1a41846103461320c83205082a3064850a90a4184c824850a48a4248 5 (by decide +kernel)
def db28 := db27.push block27

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row28 : Cert := ⟨((7,592),5), by
  apply derive (db := fun i => (getRow db28 i).val) (l := [0, 1, 2]) (u := [4, 6, 9])
    (c := 0x433482330ccc081c0008980130000041038666046619a40008000) (d := 0x408f83c1129a0004000894a12940004000894d0782047c0008000)
  · exact fun i => (getRow db28 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block28 := readRow row28 0xc8320c8290c8320a4320c8290c818492290c8290c818492290a432061248a403450a4861290c8184922900d1429218461248a403450a486102a305420d184922900d142921840a8c1508340d142921840a8c150834064c10a83450a486102a305420d0193042a0a8c150834064c10a8070642a305420d0193042a01c19064c10a80706407064c10a8070640701c1901c070640701c07 0x144891146222483428510344620c682910a04d031160a45062038131608640d482c11482823036094144690a14290680681608cc826105825904c214908290940e9061121858a12242c1483081c09429341288464168224a11410c41606a8188898323044c1903102c0c54158222a06a0c11810c81c30b024a0d0c41a05103260660c0b106082c31308582a094182c228851260a2250 5 (by decide +kernel)
def db29 := db28.push block28

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row29 : Cert := ⟨((11,896),5), by
  apply derive (db := fun i => (getRow db29 i).val) (l := [0, 1, 3]) (u := [7, 8, 9])
    (c := 0x434382320d1a087010306840d08081810e068d04641a1c0008000) (d := 0x433a82c50d080adc151868d0d1a0a8c15b8684058a19d40008000)
  · exact fun i => (getRow db29 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block29 := readRow row29 0xe0230e0380d01248c2288c380d0380d02c049094489248a2188c228e0340b0230d02c070094488941289149122861064922886230d02c070228b01c00e094128912504a12485488914182649122861068a2c070038861c00e094128492144a1244305491214264889141826861c00e1060e04a124430544910c0b2141524485099060e0261244302c4302c15214150984302c0b0540b 0x2c4302c0b0544910c8510c0b0540b054261244a244492150610c8502c1509843054260e04a2444a251221249141a181248541843054260e085098387004a25122128944922824522862c01249141a18214260e1c0418387004a251248a09449230d01228a2c024522862c041838702187009449230d01248c3808a34048a28b0218702c049230e0230e03408a340b0230e0380d0380 5 (by decide +kernel)
def db30 := db29.push block29

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row30 : Cert := ⟨((12,964),5), by
  apply derive (db := fun i => (getRow db30 i).val) (l := [2, 3]) (u := [2, 6, 7, 8, 9])
    (c := 0x41198322064408cc0008000) (d := 0x458d80010b2a074424001e00b2a070024581e00466165838a02320b2c065058d80010ed0074424002330ed00700245823303c016580009129225200042cb01e00466122c0e00768046612000e8876800022c6c0ca059604641c502cb023303c0122c0e0059503c012000e8859500022c6c0008000)
  · exact fun i => (getRow db30 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block30 := readRow row30 0x2811028110182042810844110182044205081204808a01808828108811081420480888112048091080a01440601408228060222048088811202804820311080a0128108805014205011012440601408280a012080c80501048a0422014046022101084881100c42050110128050104901084602210108450208212080c2204403101084211408208444048122080c084440480c0480c 0x1ad4b1ac5b2d64b32d9552c5b2d44f2753692e4ba54cb355a632d9513c9d4d84f25d2e8f24ba554ba572616cd559ab832cd56984f25d2e8f09749e3af114ba57261ad95c9b38275669e3d016cd559ab825d278ebc449e39f086b65726ce0b569b38f812e9e3c8275669e3d049e39f0a39f04b569b38f8136ae3e08ebc84ba78f2239f07c14dab8f823cf43c28ebc8f063cf43c4f0bc4 5 (by decide +kernel)
def db31 := db30.push block30

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row31 : Cert := ⟨((13,769),5), by
  apply derive (db := fun i => (getRow db31 i).val) (l := [0, 2, 3]) (u := [0, 8, 9])
    (c := 0x434781370d1a04e0103083e107c081809c068d026e1a3c0008000) (d := 0x440a01e0107c07440008a5114a200040e8883e03c020500008000)
  · exact fun i => (getRow db31 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block31 := readRow row31 0xa83106831098304a83084c19058304c225089284c09a0982882c128a114834224c0a88512148899090a814c160941822906826214908c831222a05820b11482a112c148905814a0d051032450621608682a413081c845810c8a442a0941468321410c4983102c428511181682541069050c4622250309458308292181c22445039030a4251448308c460681620c0d08c4504c0e04c0d 0x80e03426038150980e051848a44509816061848a4450981606148a1228542886144606460522848a150a218511819181308c44852150642a0a1289183804c2311214854190a8284a2460e0130924320c230641c150448a83804c2490c8308c19070541122a0e02492184a44430706220c54092486129110c1c1888315048621a0a126224448621a0a126224488701a0a21c0682c0701 5 (by decide +kernel)
def db32 := db31.push block31

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row32 : Cert := ⟨((13,772),5), by
  apply derive (db := fun i => (getRow db32 i).val) (l := [0, 2, 3]) (u := [2, 8, 9])
    (c := 0x4347811112de000410307680ed00818000896f02221a3c0008000) (d := 0x424581e00ed007440008a5114a200040e8876803c0122c0008000)
  · exact fun i => (getRow db32 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block32 := readRow row32 0xa83106831098304a83084c19058304c225089284c09a0982882c128a114834224c0a88512148899090a814c160941822906826214908c831222a05820b11482a112c148905814a0d051032450621608682a413081c845810c8a442a0941468321410c4983102c428511181682541069050c4622250309458308292181c22445039030a4251448308c460681620c0d08c4504c0e04c0d 0x8d030a4130960920d055041a0c40d034169060a8448911486309810381c0c84504c0e07242a050a852221445111898320c4608460582c0b08308c1a31148a1302189148912822462160d0160d051288218250c94440c293086864304c20a4291305810a1a0c826160942504143160a09504b068310981142c1a0829484a260a2211606414c2a0a82146424288b08a0624c4284c0b04 5 (by decide +kernel)
def db33 := db32.push block32

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row33 : Cert := ⟨((15,579),5), by
  apply derive (db := fun i => (getRow db33 i).val) (l := [0, 1, 2, 3]) (u := [0, 1, 6, 9])
    (c := 0x44a50001079808cc1e602330b2a04843330047008e19e808685950b2a043433d0047008e1998090859504660f3011983cc000225280008000) (d := 0x40ca03c110a60650000894a129400040ca085307820650000894a129400040ca03c110a60650000894a129400040ca0853078206500008000)
  · exact fun i => (getRow db33 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block33 := readRow row33 0xe8330e8390d8324ac328cc390d8384d22d0c9294c89a49a298ac328e1348b4234d0ac871294c899492a914d1629618669268a6234d0ac87122ab05c20f19492a912d14a925854a8d1518364d162961868aac17083c865c10e8b452a496146a325430d4993142e4a8d151836865c10e9070e46a325430d45930c2b21c1d264c50b9070e427164c30ac4706c1721c1d09c4706c0f05c0f 0xd0629d06c2e052386a318a6c2e05c8b138248c934950e8723286a31722c4e087874344e20934948d13496199168b12c43a1c8c87874344e20b8783509c08d13496154531389c298a54c964199168b12c2e1e0d42704e2e0aa05514c4e2708b18c5a351152c5a2298a54c9644e2e0aa226c608b18c5a3510b1a4ca85591454b168a26c630642c6932a0b5268585591c1a0b52643a1643 5 (by decide +kernel)
def db34 := db33.push block33

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row34 : Cert := ⟨((15,580),5), by
  apply derive (db := fun i => (getRow db34 i).val) (l := [0, 1, 2, 3]) (u := [2, 6, 9])
    (c := 0x44a50001097808cc25e01110b2a04b03330111022219e808b05950b2a045833d0111022219980960595022212f011984bc000225280008000) (d := 0x438a01e00ed00650000894a129400040ca076803c01c500008000)
  · exact fun i => (getRow db34 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block34 := readRow row34 0xe8330e8390d8324ac328cc390d8384d22d0c9294c89a49a298ac328e1348b4234d0ac871294c899492a914d1629618669268a6234d0ac87122ab05c20f19492a912d14a925854a8d1518364d162961868aac17083c865c10e8b452a496146a325430d4993142e4a8d151836865c10e9070e46a325430d45930c2b21c1d264c50b9070e427164c30ac4706c1721c1d09c4706c0f05c0f 0x18509184522860322911424522844c2311280e038148a150a2229111308c4484c2490c83203815098160614854190a8228542884c2490c830924861291109816061851181918230641c15014854190a82492184a4448621a086144606460a1289183810c1c188230641c15048621a0a21c04a128918381122a0e0849884307062221c0701448a83820c5428284988c060c54244a0a44 5 (by decide +kernel)
def db35 := db34.push block34

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row35 : Cert := ⟨((75,116),5), by
  apply derive (db := fun i => (getRow db35 i).val) (l := [0, 1, 3, 6]) (u := [2, 4, 5, 6])
    (c := 0x402903320664014807e8332066403f402903320664014807a8332066403d402903320664014807e8332066403f40290332066401480008000) (d := 0x445b800108320a902e802a408320a342f3828d04f0198413c0404080809e03308278051a179c1468419054817401520419000222dc0008000)
  · exact fun i => (getRow db35 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block35 := readRow row35 0xf0238f03c0f01268e2388e3c0f03c0f03c049895499268e2388e238f03c0f0238f03c0f00954989512c95499268e12649a388e238f03c0f0238f03c08e09512c952544b12c954989549926499268e1268e3c0f02388e3c08e09512c4b2544b12c4b254952552649895499268e3c08e1268e04b12c4b2544b12c4b2549525495499268e12612c4b12c4b12c95254954984b12c4b2544b 0x1d18c1d0742aa9263152630742a8742a919a4b2193292548e1631521d0aa4658c2a91981f2193321c864ca4a4c384e1a49523858c2a91981d524660781f21c864cc8721a49529324c38519a4a4c384e15491981e073860781f21c869254b21a498c2aa4c549199324c385193860781ce181f21a498c2aa9263074548aa93152464e181d19a498c1d18c1d0aa548aa4658c1d0742a874 5 (by decide +kernel)
def db36 := db35.push block35

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row36 : Cert := ⟨((76,76),5), by
  apply derive (db := fun i => (getRow db36 i).val) (l := [2, 3, 6]) (u := [2, 3, 6])
    (c := 0x423f811c092204201000419083208000840491023811fc0008000) (d := 0x420381940832060013c0491092209e00c004190328101c0008000)
  · exact fun i => (getRow db36 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block36 := readRow row36 0x3811838150382062a11846150382446215081a05818a21c0a82a118911885420ca0988912058191180e05448641c0a2288702a20ca098891212c06828311180e052850980d114305419112448641c0a284b01a0a0c88701848a14260344461229092848c1510c43054191128870184921884612290928452228612488c2305443121885211488a1844c148922488c4844c1484c2484c 0x3811838150382062a11846150382446215081a05818a21c0a82a118911885420ca0988912058191180e05448641c0a2288702a20ca098891212c06828311180e052850980d114305419112448641c0a284b01a0a0c88701848a14260344461229092848c1510c43054191128870184921884612290928452228612488c2305443121885211488a1844c148922488c4844c1484c2484c 5 (by decide +kernel)
def db37 := db36.push block36

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row37 : Cert := ⟨((76,84),5), by
  apply derive (db := fun i => (getRow db37 i).val) (l := [2, 3, 6]) (u := [2, 4, 6])
    (c := 0x440f02180e90042008f84190832047c0840748043020780008000) (d := 0x42e80194083206b813c07480e9009e00d70419032817400008000)
  · exact fun i => (getRow db37 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block37 := readRow row37 0x3811838150382062a11846150382446215081a05818a21c0a82a118911885420ca0988912058191180e05448641c0a2288702a20ca098891212c06828311180e052850980d114305419112448641c0a284b01a0a0c88701848a14260344461229092848c1510c43054191128870184921884612290928452228612488c2305443121885211488a1844c148922488c4844c1484c2484c 0x1c188190702a2826215043054288642a11884b0191282540e0231121508a4450c2891881a2183301c064484a44380e0248522848c229098151244606819218860c88701a095083244381182484c184a11490980e0528605819214861244a21a09882a20c541181304c185111860380ca1815212490c28a1262070448a8130524246180d112488c1910c1c0a21488a4248c1506422854 5 (by decide +kernel)
def db38 := db37.push block37

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row38 : Cert := ⟨((76,524),5), by
  apply derive (db := fun i => (getRow db38 i).val) (l := [2, 3, 6]) (u := [2, 3, 9])
    (c := 0x424501270b1e044410e85090a120874088858f024e12280008000) (d := 0x420381e10a12060013c058f0b1e09e00c0050903c2101c0008000)
  · exact fun i => (getRow db38 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block38 := readRow row38 0x3811838150382062a11846150382446215081a05818a21c0a82a118911885420ca0988912058191180e05448641c0a2288702a20ca098891212c06828311180e052850980d114305419112448641c0a284b01a0a0c88701848a14260344461229092848c1510c43054191128870184921884612290928452228612488c2305443121885211488a1844c148922488c4844c1484c2484c 0x28511285121860528909445121860c430528160680ca81908a289098310c14a448488c1320680d1881a03540701508a2a06422a448488c13282884921311881a0338118815096207015052540701508aa0a212484cc0521248e046205424e02a111185881908c6207015052c052124b01484e02a11118550288a1a090c620642330148621540a22864444a12a090c8864444a0c84a0c 5 (by decide +kernel)
def db39 := db38.push block38

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row39 : Cert := ⟨((76,587),5), by
  apply derive (db := fun i => (getRow db39 i).val) (l := [2, 3, 6]) (u := [0, 1, 3, 6, 9])
    (c := 0x458d00010934011c191805900b20c8c023849a00022c680008000) (d := 0x424881e10b1e06500c0049a093406000ca058f03c21244042049a0934021024881e10b1e06500c0049a093406000ca058f03c2124403f049a093401f824881e10b1e06500c0049a093406000ca058f03c21244042049a0934021024881e10b1e06500c0049a093406000ca058f03c212440008000)
  · exact fun i => (getRow db39 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block39 := readRow row39 0x3811838150382062a11846150382446215081a05818a21c0a82a118911885420ca0988912058191180e05448641c0a2288702a20ca098891212c06828311180e052850980d114305419112448641c0a284b01a0a0c88701848a14260344461229092848c1510c43054191128870184921884612290928452228612488c2305443121885211488a1844c148922488c4844c1484c2484c 0xf0639f07c2f05278ea398e7c2f07c8f13c249c9749d2e8f23a8ea39f23c4f0a78f43c4f209749c9d13c97599368f12e4ba3c8ea78f43c4f22b8f83d09e09d13c973545b13c9d698b54d966599368f12eae3e0f4278ce3e0ae0d516c4f274cb1ac5b355952d5a6698b54d966ce3e0ae326ce0cb1ac5b3554b1accba5595654b569b26ce32652c6b32e4b52e95a5595c9a4b52e4ba564b 5 (by decide +kernel)
def db40 := db39.push block39

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row40 : Cert := ⟨((76,602),5), by
  apply derive (db := fun i => (getRow db40 i).val) (l := [2, 3, 6]) (u := [1, 3, 4, 6, 9])
    (c := 0x458d0001093400e4191813302660c8c01c849a00022c680008000) (d := 0x4a1680010b1e06503ca01e1093406b824881e103c21d200c0049a09340600a16800103c212443ca01e1093406b80ca058f03c21d20042049a093402103a401e10b1e06500d7049a03c21e5024881e1000250b40c0049a093406003a401e103c212440d7049a03c21e500ca058f000250b40008000)
  · exact fun i => (getRow db40 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block40 := readRow row40 0x3811838150382062a11846150382446215081a05818a21c0a82a118911885420ca0988912058191180e05448641c0a2288702a20ca098891212c06828311180e052850980d114305419112448641c0a284b01a0a0c88701848a14260344461229092848c1510c43054191128870184921884612290928452228612488c2305443121885211488a1844c148922488c4844c1484c2484c 0x744b9b15e2724a74e87987746b0ee8791ca45d1719e2e4f07a8ba1bd6386d0f58bc1d4b28a743e1d43c57d1a362f06e4ea368aee8e6385d2798dc2d4968b919c8fb161b23c5de1a352d94e7893c8d52bbc3a8e4669ea364a71d11e45726ec38ac9b337854d596790bc4d563dc3a2ac7a2cb1c91e85d34f434acd3e45a5750b669764ccb327286e3374958eb1b5196cb2ca53a69a725a 5 (by decide +kernel)
def db41 := db40.push block40

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row41 : Cert := ⟨((76,744),5), by
  apply derive (db := fun i => (getRow db41 i).val) (l := [2, 3, 6]) (u := [3, 5, 6, 7, 9])
    (c := 0x48030001093404ac191815202a40c8c095849a000240180008000) (d := 0x4c2b8001093407003af01e110de0650c1c80010b1e07000e1849a0934070c40681e103c221bc248815203c21d7840681e10002615c0c0049a09340600c2b800103c220343af01e102a4124443781e103c220340e1849a0934070c0e0058f000260e40ca086f03c21d780e0049a0002615c0008000)
  · exact fun i => (getRow db41 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block41 := readRow row41 0x3811838150382062a11846150382446215081a05818a21c0a82a118911885420ca0988912058191180e05448641c0a2288702a20ca098891212c06828311180e052850980d114305419112448641c0a284b01a0a0c88701848a14260344461229092848c1510c43054191128870184921884612290928452228612488c2305443121885211488a1844c148922488c4844c1484c2484c 0x3345d34d4e34c571b89b26d633365a6596323c6723c7a2d92b4ac5d9a5a553acaa71a59a50f15c7929d0f728bc4d62b8ad351bb49ac59696ad4cb2b1d261b45c67724b945e1b7513c8d743d0e352d87ae4732a72cad9332e46c3874a71e5d14ea1db0de48db85e16362f1cae8b2cb5370e8ac58b8b9725e28bac5bc386e193c753a8d93a8d193a746e8d1b98e61e4dc35878b58bc2e8 5 (by decide +kernel)
def db42 := db41.push block41

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row42 : Cert := ⟨((11,900),6), by
  apply derive (db := fun i => (getRow db42 i).val) (l := [0, 1, 3]) (u := [2, 7, 8, 9])
    (c := 0x4343832212de0870103097e12fc081810e096f06441a1c0008000) (d := 0x444702c512fc0adc323868d12de0a8c3290684097819d40009c213842000433a84bc0d081948151896f0d1a191c15b897e058a22380008000)
  · exact fun i => (getRow db42 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block42 := readRow row42 0xe0230e0380d01248c2288c380d0380d02c049094489248a2188c228e0340b0230d02c070094488941289149122861064922886230d02c070228b01c00e094128912504a12485488914182649122861068a2c070038861c00e094128492144a1244305491214264889141826861c00e1060e04a124430544910c0b2141524485099060e0261244302c4302c15214150984302c0b0540b 0xad430ac1b0d64930d8550c1b0d40f074369264aa44c93158630d8503c1d0d84705c2e0f24aa454aa5322164d151a98324c56184705c2e0f08709c3a7114aa53221a994c932826562962d0164d151a9821c270e9c441c397086a65324ca0b469330d812a9a2c826562962d041c3970a19704b469330d8134ac3a08ab484aa68b2219706c14d2b0e8234e43428ab48b0634e4384d0b84 6 (by decide +kernel)
def db43 := db42.push block42

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row43 : Cert := ⟨((76,116),6), by
  apply derive (db := fun i => (getRow db43 i).val) (l := [2, 3, 6]) (u := [2, 4, 5, 6])
    (c := 0x441a03321afa014809508b7116e04a80290d7d066420d00008000) (d := 0x445b81942a7c070c2e8075e2aa806b82f387480832162013c0d7d1afa09e02c404190e90179c0d715540ebc17400e1953e032822dc0008000)
  · exact fun i => (getRow db43 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block43 := readRow row43 0x3811838150382062a11846150382446215081a05818a21c0a82a118911885420ca0988912058191180e05448641c0a2288702a20ca098891212c06828311180e052850980d114305419112448641c0a284b01a0a0c88701848a14260344461229092848c1510c43054191128870184921884612290928452228612488c2305443121885211488a1844c148922488c4844c1484c2484c 0x1d18c1d0742aa9263152630742a8742a919a4b2193292548e1631521d0aa4658c2a91981f2193321c864ca4a4c384e1a49523858c2a91981d524660781f21c864cc8721a49529324c38519a4a4c384e15491981e073860781f21c869254b21a498c2aa4c549199324c385193860781ce181f21a498c2aa9263074548aa93152464e181d19a498c1d18c1d0aa548aa4658c1d0742a874 6 (by decide +kernel)
def db44 := db43.push block43

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row44 : Cert := ⟨((76,588),6), by
  apply derive (db := fun i => (getRow db44 i).val) (l := [2, 3, 6]) (u := [2, 3, 6, 9])
    (c := 0x458d01271654044419185090a120c8c0888b2a024e2c680008000) (d := 0x512200011c180650203849a1c18060020c858f0a12124413c0b2a165409e024885090b1e10640c00e0c0934101c0ca0e0c000289100008000)
  · exact fun i => (getRow db44 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block44 := readRow row44 0x3811838150382062a11846150382446215081a05818a21c0a82a118911885420ca0988912058191180e05448641c0a2288702a20ca098891212c06828311180e052850980d114305419112448641c0a284b01a0a0c88701848a14260344461229092848c1510c43054191128870184921884612290928452228612488c2305443121885211488a1844c148922488c4844c1484c2484c 0x3851938552386072a919465523864c6315281e0781caa1d0aa2a9199318c54a4ca498c9320781d1981e07548741d0aa2a8742aa4ca498c93292c86929311981e073851981d19630741d152548741d0aaa4b21a4a4cc8721a48e146607464e12a9193858c1d18c630741d152c8721a4b21c84e12a919385522a8e1a498c6307463321c8721548aa3864c54a92a498cc864c54a4ca4a4c 6 (by decide +kernel)
def db45 := db44.push block44

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row45 : Cert := ⟨((77,801),6), by
  apply derive (db := fun i => (getRow db45 i).val) (l := [0, 2, 3, 6]) (u := [0, 5, 8, 9])
    (c := 0x4d948001113a04dc4438038113a04e044501e105ec20f817b085010a00bd841f02f603c2222809c089d0070221c09b889d00026ca40008000) (d := 0x4b0d01e114a007443d2868d14a2070c40a068a10a01a0403f089d113a01f834088500d1420500e18a510d1a1e940e88a5003c258680008000)
  · exact fun i => (getRow db45 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block45 := readRow row45 0xb831878350b8306aa3184e1d078344e235089a85c19a29c2a82e138b11c87422ce0b88d12158999190e854c9649c1a2298782e21cb09c8b1232e07828b11582e152c54990d914b0d459132458661e0a686b41b0a1c8c7818c8a542e0b45469329492c49c3512c43855199168a741869258c46322d0b2945a328692589c23455439238a52514c8b18c4e1689624c8d48c4d14c4e24c4d 0x81e074660781d1981e07384aa4651981e07384aa4651981e07548e12a8742a8e14660746552384aa1d0aa3851981d199318c549521d0742a8e12a9193864c63152548741d0aa384aa464e1932926324c630741d152548aa3864ca498c9318c1d074549522a8e1a4b21a4a4c630746324c54a92c86929318c1d18c93152c8721a4a926324cc8721a4a926324cc8721a4b21c8692c8721 6 (by decide +kernel)
def db46 := db45.push block45

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row46 : Cert := ⟨((79,744),6), by
  apply derive (db := fun i => (getRow db46 i).val) (l := [0, 1, 2, 3, 6]) (u := [3, 5, 6, 7, 9])
    (c := 0x4f6b0001165404acd3000010d080c8c4b6015202a440184b6015216540870803015209341a104bb815202a425c80958b2a00027b580fa8b2a165407d4f6b0001165404ac4b9015202a425dc342049a02a4401810e0b2a02a425b0803015202a425b01918684000269800958b2a00027b580008000) (d := 0x4c2b81e1165407003af0684205e0650c1c81e114a007000e18a4e1654070c406868a03c2437c248886f0b1e1d78406849a03c2615c0c01006200c0600c2b81e1093420343af058f10de124486f81e10d1420340e18b2a149c070c0e00a5003c260e40ca102f0d081d780e00b2a03c2615c0008000)
  · exact fun i => (getRow db46 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block46 := readRow row46 0xf8338f83d0f8326ae338ce3d0f83c4f23d0c9a95c99a69e2b8ae338f13c8f423cf0bc8f1295c999592e954d9669e1a669a78ae23cf0bc8f123af07c28f19592e952d54b92d954b8d5599364d9669e1a68ebc1f0a3c8e7c18e8b552e4b6546b32d4b2d49d3552e4b8d5599368e7c18e9278e46b32d4b2d45b32c6b25c9d274d54b9278e52716ccb1ac4f16c9725c9d49c4f16c4f25c4f 0x3345d34d4e34c571b89b26d633365a6596323c6723c7a2d92b4ac5d9a5a553acaa71a59a50f15c7929d0f728bc4d62b8ad351bb49ac59696ad4cb2b1d261b45c67724b945e1b7513c8d743d0e352d87ae4732a72cad9332e46c3874a71e5d14ea1db0de48db85e16362f1cae8b2cb5370e8ac58b8b9725e28bac5bc386e193c753a8d93a8d193a746e8d1b98e61e4dc35878b58bc2e8 6 (by decide +kernel)
def db47 := db46.push block46

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row47 : Cert := ⟨((86,594),6), by
  apply derive (db := fun i => (getRow db47 i).val) (l := [1, 2, 4, 6]) (u := [1, 4, 6, 9])
    (c := 0x4f720001130004984c001332aa208cc24e849a0266264810389921324081c4c9013309341274119955102662600093098000027b900008000) (d := 0x5162000114960a40355049a148a06b823e067e10621d200ba8a45148a05d43a408310cfc11f00d70a4509341aa81480a4b00028b100008000)
  · exact fun i => (getRow db47 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block47 := readRow row47 0x5c1a8990f06a2a266170c3254a88e43a198c4b1199286560f0a33125528ac451c38958a1aa1c3305c265485a463a0e464a52a84ac62b09c151a54646859a19868c89703a295483a453891c2c94c985a11c989c0e252a645839315865264a23a0d8a2b20d5451a1b0cc585311c68388ca3835293494c2ca136247244ca9170d24a46584d13268cc1b10d1c4a31589a4348e1706523856 0x544a9914e2624a34687183646a0ce83918a44d131960e4707283a1356286c0d583c154a28a34360d4345691a162b06c46a1688ce866305c25985c254948a91948e916132385ca1a252c94c3891c895293c1a8c46616a264a31511c45626a8388c9a333054c592390ac4c5615c2a2a86a2c31891c85c34b034a4d2c45a1550b268664c4b126286c33309586a195192c328a53261a3252 6 (by decide +kernel)
def db48 := db47.push block47

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row48 : Cert := ⟨((15,900),7), by
  apply derive (db := fun i => (getRow db48 i).val) (l := [0, 1, 2, 3]) (u := [2, 7, 8, 9])
    (c := 0x44af83224ec800043438b1b3dcc0870347897e12de1a201031edb3db60818344096f12fc1a3c10e1ee616361a1c000a7640644257c0008000) (d := 0x458d83c13db607442400a513dcc07002458a4e14e01658000a846508c00042cb0a70149c122c0e01ee614a212000e89edb07822c6c0008000)
  · exact fun i => (getRow db48 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block48 := readRow row48 0xe8330e8390d8324ac328cc390d8384d22d0c9294c89a49a298ac328e1348b4234d0ac871294c899492a914d1629618669268a6234d0ac87122ab05c20f19492a912d14a925854a8d1518364d162961868aac17083c865c10e8b452a496146a325430d4993142e4a8d151836865c10e9070e46a325430d45930c2b21c1d264c50b9070e427164c30ac4706c1721c1d09c4706c0f05c0f 0xad430ac1b0d64930d8550c1b0d40f074369264aa44c93158630d8503c1d0d84705c2e0f24aa454aa5322164d151a98324c56184705c2e0f08709c3a7114aa53221a994c932826562962d0164d151a9821c270e9c441c397086a65324ca0b469330d812a9a2c826562962d041c3970a19704b469330d8134ac3a08ab484aa68b2219706c14d2b0e8234e43428ab48b0634e4384d0b84 7 (by decide +kernel)
def db49 := db48.push block48

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row49 : Cert := ⟨((15,904),7), by
  apply derive (db := fun i => (getRow db49 i).val) (l := [0, 1, 2, 3]) (u := [3, 7, 8, 9])
    (c := 0x4d260232384208743438d693dca08704b506840d1a25c81031ed63dac08184b9068d0d0825a810e1ee51ad21a1c10e9c21046469300008000) (d := 0x46b483c13dac07443990a513dca07003a48a4e12741658000a846508c00042cb093a149c1d240e01ee514a21cc80e89ed6078235a40008000)
  · exact fun i => (getRow db49 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block49 := readRow row49 0xe8330e8390d8324ac328cc390d8384d22d0c9294c89a49a298ac328e1348b4234d0ac871294c899492a914d1629618669268a6234d0ac87122ab05c20f19492a912d14a925854a8d1518364d162961868aac17083c865c10e8b452a496146a325430d4993142e4a8d151836865c10e9070e46a325430d45930c2b21c1d264c50b9070e427164c30ac4706c1721c1d09c4706c0f05c0f 0x22c5322d0b1544d18c8d14d0b1560b454661344e24c692950e18c8d82d1519a43854a61e04e24c5a25923524b145a1a1a4a543a43854a61e285898b87205a259233289c4962964532872c2524b145a1aa16262e1c8c1938740ca271258a4d44b231d05a28b2c464532872c2c193874318780d44b231d05648cb81aa34468a2cb1318782e059232e0670e0b50aa344b8270e0b88d4388 7 (by decide +kernel)
def db50 := db49.push block49

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row50 : Cert := ⟨((15,912),7), by
  apply derive (db := fun i => (getRow db50 i).val) (l := [0, 1, 2, 3]) (u := [4, 7, 8, 9])
    (c := 0x4d2b82324ed600044b3059614a20c30347889e0d1a22401031b1d363a0818448068d113c1a3c1860a510b2c2598000a76b0464695c0008000) (d := 0x44c703c1363a074432f0a5134ae07004348a4e129a1658000a846508c00042cb094d149c21a40e01a5714a219780e89b1d078226380008000)
  · exact fun i => (getRow db50 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block50 := readRow row50 0xe8330e8390d8324ac328cc390d8384d22d0c9294c89a49a298ac328e1348b4234d0ac871294c899492a914d1629618669268a6234d0ac87122ab05c20f19492a912d14a925854a8d1518364d162961868aac17083c865c10e8b452a496146a325430d4993142e4a8d151836865c10e9070e46a325430d45930c2b21c1d264c50b9070e427164c30ac4706c1721c1d09c4706c0f05c0f 0x6cc303c2b074c950cc511c0f05c2b0d42e1654a346496154611c8706c1709d430d4360e86a2664a651629269161a581648741cc3074270e5850d83c7086a2d12a92a9469268a4722a62c83249941e193142e0e5c16183c7114a2d1348aa94c92b0d2322ca2d03452a866c15183a70698711944d234d0b24cc390ca36058a2ab065870ad069234e1330e83609a342b22b0e13a0d2390 7 (by decide +kernel)
def db51 := db50.push block50

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row51 : Cert := ⟨((63,960),7), by
  apply derive (db := fun i => (getRow db51 i).val) (l := [0, 1, 2, 3, 4, 5]) (u := [6, 7, 8, 9])
    (c := 0x54228001382809154230001382808c941b80011a2819ec4af8600380a08cd427000112bc19d8e1082510c0044a488f06860d1c44a43438d05380a087142280010d0c4478894860012aa1a10e0e82510d0a44783478d051a0a1a204b086850d0c447834689550c0044a434891290b4244a41031c05380a081889485a122521a44894860012aa1a3488f06860d0a25843440d051a0a1a3c88f068504a2707434209550c0044a488f06860002a11410e1c051a0a1a1c894868e0d0c4478894860004a2708433b095e0002a1381199c050c00257c33d8d140002a0dc1191c140002a1181229c140002a1140008000) (d := 0x541a800112aa0efc49985a112aa0ee04a3868e0d0a25581d5095e12bc0ea84ab06850d1c251c1dc09550b4224cc1df89550002a0d40008000)
  · exact fun i => (getRow db51 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block51 := readRow row51 0xed3b4ed3b4dabb4ed36aed3b4dabb4daad9ed3b4dabb4daad9ed36aed36ab67b4daad971fb4dabb4daad9ed36ab65c7ed36ab67b4daad971f6ab65c70ffb4daad9ed36ab65c7daad971c3fed36ab65c7daad971c3fb65c70ffb4daad971f6ab65c70fed971c3fdaad971c3fb65c70fdc70ff6ab65c70fed971c3f71c3fb65c70fdc70fc3fb65c70fdc70fc3f71c3f0fdc70fc3f0fc3f 0x12c4b12c4b2544b12c9512c4b2544b2552612c4b2544b2552612c9512c954984b255268e04b2544b2552612c9549a3812c954984b255268e09549a38f004b2552612c9549a38255268e3c012c9549a38255268e3c049a38f004b255268e09549a38f01268e3c0255268e3c049a38f0238f009549a38f01268e3c08e3c049a38f0238f03c049a38f0238f03c08e3c0f0238f03c0f03c0 7 (by decide +kernel)
def db52 := db51.push block51

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row52 : Cert := ⟨((76,1020),7), by
  apply derive (db := fun i => (getRow db52 i).val) (l := [2, 3, 6]) (u := [2, 3, 4, 5, 6, 7, 8, 9])
    (c := 0x4e2401521afa0c8819188c911920c8c1910d7d02a471200008000) (d := 0x542a000138be074542a000138be070142a00011afa165942a0001418c065142e00013bb60744eed81e13ba00700ee801e1227a165845b849a3890070d42e000148ea070d1a701e1203021bcee80152165421bd1a701521c9e1d7942e00011c181d7919e81e110d0615cee801520b1e3fd02e81129389006b942e0001200c21a0eed813e48ea06b91b201e1165421a11b2013e1c9e1d2142e000110de6124eed813e1c181d211a781e10b1e3fc82f391292252162142e0001165421a119e813e165421bd1a78152165421bd12201520b2c35f542e00010b1e35f519e813e0b1e35f51a781520b1e35f42038d7d418c060142a00011afa207d42a00011afa203542a0001093435a542a000111921244eed81e11372207ceed81e1134e2034ee801e10b1035a445b849a418c070cee801e11c18207d1a701e1093460e4ee80152093435a51a7015211921d78ee801e11c181d78611049a10d0615cee801520a123fd02e81129418c06b8eed81e109346130eed813e1c1820351b201e1093435a51b2013e11921d20eed81e110de6124eed813e1c181d20616049a0a123fc82f3912922521620464858809343ff02f1901909343fd82fc902f09343ff020c8e4f0b2c35f4464849a0a1235f42f18d7d0a1235f42fc8d7d0a1235f413c1c5f38be09e06be85091afa17e46be85091afa178c6be8509093423246be85961c9e10647fe049a205e17e47fb049a2032178c7fe049a0b1023242c411292252179c7f90509093430b03a40e0c027c776cc24886f03c2776c3a408c9027c8d906b4849a03c28d904068e0c027c776cc26049a03c2776c0d720c6225217407fa050902a47740c2b8868093430883af0e0c03c277403af08c902a48d386b4849a02a47740c1c849a03c28d3840f8e0c03c277400e1a0c6093422dc6b4858803c2774040689a703c2776c40f89b903c2776c24888c90002a1506b4849a0002a1504068d7d0002a15040f8d7d0002a1500c020c61afa101c6be858f02a48d3c6be858f027c8cf46be858f0002a1706be859602a489104378b2a02a48d3c4378b2a027c8cf44340b2a0002a1702c411292252179c7f9058f03c28d3c3a40e0c027c776cc24886f0002a1703a40e4f027c8d904340b2a03c28d900d72475027c776c43410060002a1700d71c48225217407fa058f02a47740c2b886803c28cf43af0e0c0002a1703af0e4f02a48d384378b2a02a47740437901803c28d380e1a4750002a1700e19c48093422dc2cb113d03c277400e01dd003c2776c0e89ddb0002a1700ca20c60002a1502cb0d7d0002a1500e01c5f0002a1500e89c5f0002a1500008000)
  · exact fun i => (getRow db52 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block52 := readRow row52 0x3811838150382062a11846150382446215081a05818a21c0a82a118911885420ca0988912058191180e05448641c0a2288702a20ca098891212c06828311180e052850980d114305419112448641c0a284b01a0a0c88701848a14260344461229092848c1510c43054191128870184921884612290928452228612488c2305443121885211488a1844c148922488c4844c1484c2484c 0x3fddf3fd7f3fedf7bddf77d7f3fe7f6fd7fb7f6fb7efb7ddef7bddf9fdbf5ffcfafdbf9ff6fb7f7bedf6ff6efd7defbbedf77bfcfafdbf9ffd7cfebff3f7bedf6ffafbdedf7bf777ebf7dbf6efd7defbf5f3faffcff9f3ff5febef7b7deff5efbbdfafeedfbddf777ebf7dbf9f3ff5ff9f9ff5efbbdfaff6efbf5febeefbb7ef77f9f9ff9fdbbefd7fcfdbfafebeefe7fcfdbfcfebfc 7 (by decide +kernel)
def db53 := db52.push block52

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row53 : Cert := ⟨((86,606),7), by
  apply derive (db := fun i => (getRow db53 i).val) (l := [1, 2, 4, 6]) (u := [1, 2, 3, 4, 6, 9])
    (c := 0x4f7201273d9a04d84c0085b13220c8c24e8b2a0cfc22d4103a38b4716081c45a867e16541274191899110b6260009b1ecd024e7b900008000) (d := 0x513c01e13bc80a4023e8a45471606b916b01e11abe1d203d30a454716060113c01e11496124423e8b2a471606b83680a4b30b81d200cb9ecd3d9a065d16201e114961b40355157b165411f45f3085b03c289e00c0238b148a1e9916201e103c28b583550b2a148a11f423e0d5f03c289e00baa38b471605d513c01e11abe11f023e8a4516541aa916b01e103c28b103d30a454716060113c01e110b62f9823e8b2a2af61aa83680a4b03c28b100cb9ecd3d9a065c3a4185c14961b400d7238b165411f42488a4b03c289e00c0238b148a1e983a40d5f03c28b580d7238b148a11f41481de403c289e00008000)
  · exact fun i => (getRow db53 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block53 := readRow row53 0x5c1a8990f06a2a266170c3254a88e43a198c4b1199286560f0a33125528ac451c38958a1aa1c3305c265485a463a0e464a52a84ac62b09c151a54646859a19868c89703a295483a453891c2c94c985a11c989c0e252a645839315865264a23a0d8a2b20d5451a1b0cc585311c68388ca3835293494c2ca136247244ca9170d24a46584d13268cc1b10d1c4a31589a4348e1706523856 0x7c5b9b95f27a6a76e979c7756b8eec7b1dac5f1799eae5f0faabb1bd738ed4f5cbc9dcb3aa7c3f1dc3e57d5a763f0ee6ea76aaeece6b8dd379adc6d6979b999e8fb971ba3d5de3a753d95e7c97c9d5abbcba9e4e6dea765a79f15e65766ee3aad9b3b78d5d59e7b0fc5d573dc7a3acfa3cb5e93e95d3cf536acf3e4dad770f66b765ccf33768ee3b74d5ceb3b599ecb6ce57a6da7a5e 7 (by decide +kernel)
def db54 := db53.push block53

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row54 : Cert := ⟨((86,630),7), by
  apply derive (db := fun i => (getRow db54 i).val) (l := [1, 2, 4, 6]) (u := [1, 2, 4, 5, 6, 9])
    (c := 0x4f7202423d9a05044c0076f46f408cc4250d7d06642648103a46d48da081c4c903321afa2128119a37a0ede26000a09ecd04847b900008000) (d := 0x54c000013bc80a4058c049a4716073113c01cc10b6383423e8e0d471606b922b81e120141d202bf8a452af612203680c3003c291b40cba46d48da065d23681e118601b40244157b148a15fd16201cc03c2915c3550e0d1c1a11f4706885b039889e00e6238b09342c6023e0b180002a6000baa46d48da05d54c00001163011f058c049a4716073113c01cc10b6383423e8e0d1c1a1aa922b81e103988b102bf8a452af612203680c3003c291b40cba46d48da065d23681e118601b40244157b148a15fc3a4100a03c2915c0d7238b1c1a11f4706885b039889e00e6238b09342c601481de40002a6000008000)
  · exact fun i => (getRow db54 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block54 := readRow row54 0x5c1a8990f06a2a266170c3254a88e43a198c4b1199286560f0a33125528ac451c38958a1aa1c3305c265485a463a0e464a52a84ac62b09c151a54646859a19868c89703a295483a453891c2c94c985a11c989c0e252a645839315865264a23a0d8a2b20d5451a1b0cc585311c68388ca3835293494c2ca136247244ca9170d24a46584d13268cc1b10d1c4a31589a4348e1706523856 0x5d5ad9d4f66aeb367973e3676aacfc3b99be4f339b69e578f3e3b535f2aec6ddc3e95da3fa3d372dcb65eb5a5e3b4ede6b56b8dec6eb1dc3dda5e65795fa9d96ced9733a795eb3a6d3cd5dbcb5cb95e97c9b9c5e677a667a3f71dc6d676ba3acd9e3bb4d5cd9bbb2ec7c5797c6a7a9ee3c3fa9bc9dc3eb936b4f6d4dabd71f26e6e5c5f1be69ec3f38d5d6abd59bac778e5f275aba76 7 (by decide +kernel)
def db55 := db54.push block54

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row55 : Cert := ⟨((87,602),7), by
  apply derive (db := fun i => (getRow db55 i).val) (l := [0, 1, 2, 4, 6]) (u := [1, 3, 4, 6, 9])
    (c := 0x4f7201333d9a0498d2481332aa20c8c24e8b2a0cfc22d43348b2a3bc2081c45a867e1654127443c8831106226000931ecd02667b900869de13bc20434f7201333d9a04984c00831106221e424e8b2a0cfc22d41039de1165419a445a867e165412741919551026669240931ecd02667b900008000) (d := 0x516201e146c20a403550a45361406b85f3067e12741d200c01ecd3d9a060116201e1149612443550b2a3bc206b823e0a4b21421d200ba9ecd3d9a05d43a410a1149611f00d71de116541aa82488a4b03c28b100c01ecd3d9a06003a4093a0cfc2f980d71b0a148a1aa8148236103c28b100008000)
  · exact fun i => (getRow db55 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block55 := readRow row55 0xdc3a8d92f0ea3a2e6370cb2d4e89e4ba398ccb91d9386d62f0a7332752cae453c78b58e1ab1cb385d26d48db46ba1e465a5aac4bc72b49e153a747468d9a59a69c8d743b29d48bac57893c2d94e9a5a51e9c9d0e352e6c58b93558e5a65a2bb0dca2f21d7453a1b8cd58d351e6c38aca78752b34d4e2da1b7247a45cb9174d34ac6786d1726ccd1b90f1e4a715c9b43c8f1746723c57 0x744b9b15e2724a74e87987746b0ee8791ca45d1719e2e4f07a8ba1bd6386d0f58bc1d4b28a743e1d43c57d1a362f06e4ea368aee8e6385d2798dc2d4968b919c8fb161b23c5de1a352d94e7893c8d52bbc3a8e4669ea364a71d11e45726ec38ac9b337854d596790bc4d563dc3a2ac7a2cb1c91e85d34f434acd3e45a5750b669764ccb327286e3374958eb1b5196cb2ca53a69a725a 7 (by decide +kernel)
def db56 := db55.push block55

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row56 : Cert := ⟨((87,604),7), by
  apply derive (db := fun i => (getRow db56 i).val) (l := [0, 1, 2, 4, 6]) (u := [2, 3, 4, 6, 9])
    (c := 0x4f7201273d9a04d8d24812713220c8c24e8b2a0cfc22d43348b2a4716081c45a867e1654127443c885b10b6260009b1ecd024e7b9008b238b47160458f7201273d9a04d84c0085b10b621e424e8b2a0cfc22d4103a38b165419a445a867e165412741918991024e692409b1ecd024e7b900008000) (d := 0x513c01e13bc80a4023e8a45471606b916b01e11abe1d203d30a454716060113c01e11496124423e8b2a471606b83680a4b21961d200cb9ecd3d9a065c3a410cb14961b400d7238b165411f42488a4b03c289e00c0238b148a1e983a40d5f03c28b580d7238b148a11f41481de403c289e00008000)
  · exact fun i => (getRow db56 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block56 := readRow row56 0xdc3a8d92f0ea3a2e6370cb2d4e89e4ba398ccb91d9386d62f0a7332752cae453c78b58e1ab1cb385d26d48db46ba1e465a5aac4bc72b49e153a747468d9a59a69c8d743b29d48bac57893c2d94e9a5a51e9c9d0e352e6c58b93558e5a65a2bb0dca2f21d7453a1b8cd58d351e6c38aca78752b34d4e2da1b7247a45cb9174d34ac6786d1726ccd1b90f1e4a715c9b43c8f1746723c57 0x3c599395723a6876a9594755638e6c6b15a85f0791eaa5d0ea2b91b9718e54f4cac99c93a2783f19c1e47d4a743d0ea2e8762aecca698d93792cc6969393989e0fb8719a1d59e32743d15a7487c1d4abb4b29a4e4de8725a59e14e61746ee1aa9993a78c5d19c7307c1d553d8723a4fa1c95e12e91d38f526a8f1e49ac7307663761c8f31748ae3974c5cab2b498eca6cc55a6ca6a5c 7 (by decide +kernel)
def db57 := db56.push block56

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row57 : Cert := ⟨((94,342),7), by
  apply derive (db := fun i => (getRow db57 i).val) (l := [1, 2, 3, 4, 6]) (u := [1, 2, 4, 6, 8])
    (c := 0x4ea3013e134e0cd44348b174730050845105f910d0265408f9eb73d6e047c4ca88680bf222880a12398162e21a46a985f9027c75180819eb73d6e040cea3013e0bf2354c4348b174730050845105f910d0265408f9eb73d6e047c4ca88680bf222880a12398162e21a419a89a7027c75180008000) (d := 0x513c01df3d6a0a4023e8a373d6e06b83680e1014801d200cba3984730065d16201df1c201b403550a37146e11f423e0a4003be89e00baa398473005d513c01df148011f023e8a37146e1aa83680e1003be8b100cba3984730065c3a40a401c201b400d71eb7146e11f41481eb503be89e00008000)
  · exact fun i => (getRow db57 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block57 := readRow row57 0x7c1b8b91f07a2a66e178c7354b8ae47a1d8c5b1599aa65e0f8ab31ad538ad471cb89d8b1aa5c3b15c2e55c5a663e0e66ca72aa6ace2b89d171ad46c6879b198e8da970ba2d55c3a553991e6c96c9c5a39cb89e0e2daa745879b15a65364e63a2d8b2b68d5551e5b0dc595339c7838cda38b5693694d2ce5362c7364cad370d64b5658cd33368ce1b54d1ccb33589e4b4ce1786d2785e 0x5c9aa9b0f16b2aa66574d325cac8e53a59cd4b199d287564f4b339255a9acc51d38d5aa5ae1e3307c667485e473a8f474ad2e84ae63b29c951b54e4ea59e1b878c89f07aa97483e473a99c2e9ccd87a11d98dc8f252ae4d9393978752e4a27a1daa6b20f5655a1f1ccd87311d693c8cab9353974b4caca176657246ce91f2d2ca475a4d532eacc9b11d3c4e31da9a634ae970e563956 7 (by decide +kernel)
def db58 := db57.push block57

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row58 : Cert := ⟨((94,372),7), by
  apply derive (db := fun i => (getRow db58 i).val) (l := [1, 2, 3, 4, 6]) (u := [2, 4, 5, 6, 8])
    (c := 0x4ea3013e46c8091441a0d8c473005086a98332066426540951eb73d6e04a84ca8332134e19880a123981b1820d06a98332027c75180819eb73d6e040cea3013e0664354c41a0d8c4730050833109a7066426540951eb73d6e04a84ca83320664354c0a123981b1820d0122a364027c75180008000) (d := 0x54c000013d6a0a4058c04874730073113c01df0efc383423e8e0d3d6e06b922b81df14801d202bf9588146e12203680e1003be91b40cba3984730065d23681df1c201b402440a372b1015fc3a40a4003be915c0d71eb71c1a11f4706877e03be89e00e62398090e2c601481eb50002a6000008000)
  · exact fun i => (getRow db58 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block58 := readRow row58 0x7c1b8b91f07a2a66e178c7354b8ae47a1d8c5b1599aa65e0f8ab31ad538ad471cb89d8b1aa5c3b15c2e55c5a663e0e66ca72aa6ace2b89d171ad46c6879b198e8da970ba2d55c3a553991e6c96c9c5a39cb89e0e2daa745879b15a65364e63a2d8b2b68d5551e5b0dc595339c7838cda38b5693694d2ce5362c7364cad370d64b5658cd33368ce1b54d1ccb33589e4b4ce1786d2785e 0x1d98e1f0752ba9a635567307c2e8752ad1db4b299729354ce5731d21d8ba4e58d2ad1b85f61b3323cc66ca4e4d38cf1b49d27858e2b93989d5346e0fa1f61e874cc8f25ac9729364e3a599a6acc786e15591d89f0738e0f91f29e8792d4b25a59ac6aa4e569599734cb871939617c1ce991f31e4b8caaa9667174568ea9b352c64f1a1d59acb8c9d19c3d0ea5caaa665ac9d0f46a974 7 (by decide +kernel)
def db59 := db58.push block58

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row59 : Cert := ⟨((94,852),7), by
  apply derive (db := fun i => (getRow db59 i).val) (l := [1, 2, 3, 4, 6]) (u := [2, 4, 6, 8, 9])
    (c := 0x4ea3013e48ea091480c048747300508f72013e093426544c004873d6e08cc4ca849a134e19d80a12398090e40606a98509027c75181039eb73d6e081cea3013e0a12354c80c04874730050833b09a7093426541199eb7090e26004ca849a027c7b900a12398090e4060122a475027c75180008000) (d := 0x566500014716077d13c01df3d6a0a40f5a81e110b628dc23e8c2d3d6e06b8f5b81e1093438403680e1014801d20520049a03c28e600cba3984730065d1cc01e1093429003a40a401c201b40708049a03c27adc0d71eb7185a11f451b885b03c27ad41481eb503be89e00efa38b0002b3280008000)
  · exact fun i => (getRow db59 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block59 := readRow row59 0x7c1b8b91f07a2a66e178c7354b8ae47a1d8c5b1599aa65e0f8ab31ad538ad471cb89d8b1aa5c3b15c2e55c5a663e0e66ca72aa6ace2b89d171ad46c6879b198e8da970ba2d55c3a553991e6c96c9c5a39cb89e0e2daa745879b15a65364e63a2d8b2b68d5551e5b0dc595339c7838cda38b5693694d2ce5362c7364cad370d64b5658cd33368ce1b54d1ccb33589e4b4ce1786d2785e 0x1cd8b1b4732b68b62d555345e2cc6d2b51e94f0b9568b554e6339931789e4cd4d2cd1e87a63a370bc566694e55398f8368d668cce2792d8b5934ce1eb1969a970e98f15a9978a36663e1d8368dc596a93592d8cf4568e2db19696c716c6aa5a99b87a30e5e1d83716c9c75159633e0ea9d15b16cb1cb8b166e1f0c69e85b272e2671e0f516caacb931c7c2e29cb8ae26acd52e4e2b54 7 (by decide +kernel)
def db60 := db59.push block59

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row60 : Cert := ⟨((116,116),7), by
  apply derive (db := fun i => (getRow db60 i).val) (l := [2, 4, 5, 6]) (u := [2, 4, 5, 6])
    (c := 0x4558033248da055027a8d9548fe050420b8d8c1afa1080095229f453e04a82100d7d1b18105c0a0a47f1b2a13d40aa246d06642ac00008000) (d := 0x459403aa47ea07302b68e0d480e06e42478e041bea12600d1229f453e068824c0df51c08123c0dca4071c1a15b40e623f507542ca00008000)
  · exact fun i => (getRow db60 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block60 := readRow row60 0x1d18c1d0742aa9263152630742a8742a919a4b2193292548e1631521d0aa4658c2a91981f2193321c864ca4a4c384e1a49523858c2a91981d524660781f21c864cc8721a49529324c38519a4a4c384e15491981e073860781f21c869254b21a498c2aa4c549199324c385193860781ce181f21a498c2aa9263074548aa93152464e181d19a498c1d18c1d0aa548aa4658c1d0742a874 0x1d18c1d0742aa9263152630742a8742a919a4b2193292548e1631521d0aa4658c2a91981f2193321c864ca4a4c384e1a49523858c2a91981d524660781f21c864cc8721a49529324c38519a4a4c384e15491981e073860781f21c869254b21a498c2aa4c549199324c385193860781ce181f21a498c2aa9263074548aa93152464e181d19a498c1d18c1d0aa548aa4658c1d0742a874 7 (by decide +kernel)
def db61 := db60.push block60

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row61 : Cert := ⟨((116,222),7), by
  apply derive (db := fun i => (getRow db61 i).val) (l := [2, 4, 5, 6]) (u := [1, 2, 3, 4, 6, 7])
    (c := 0x4d48021844f009442028d953bac04d84db86d00e90270008fa3f547ea047c4e007480da026dc09b1dd61b2a1014128a27804306a400008000) (d := 0x54fc00012e440ea82b689333bac06e546600010fea38103de093347ea03294fc00010ada24bc2b689333b7e06e46fa87f50fde38100d11dd63bac068946980010fea37d43e90933126615b4497856d0002a7e006523f512661ef146980010002a3303e90933126615b448c87f50002a7e00ba9dd63bac05d54fc00010fea24642b6893312661f4946600010002a34c3de093347ea03294fc00010ada24bc2b6893312661f486fa87f50002a34c0d11dd63bac068870207ef0fea37d40dc9dbf126615b4497856d0002a7e006523f512661ef070207f50002a3300dc9dd6126615b41d517220002a7e00008000)
  · exact fun i => (getRow db61 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block61 := readRow row61 0x1d18c1d0742aa9263152630742a8742a919a4b2193292548e1631521d0aa4658c2a91981f2193321c864ca4a4c384e1a49523858c2a91981d524660781f21c864cc8721a49529324c38519a4a4c384e15491981e073860781f21c869254b21a498c2aa4c549199324c385193860781ce181f21a498c2aa9263074548aa93152464e181d19a498c1d18c1d0aa548aa4658c1d0742a874 0x7e1f8b99f87e2e67e1f8c7b55b9ae67e1f8c7b55b9ae67e1f8ab71ed578bd571eb99f8b9aadc7b55e2f55c7ae67e2e66ce73ab6ade2f8bd571ed56e6c79b39ceadab78be2f55c7b55b9b1e6cd6d9cdb39cf8be2eadab755c79b35b6736ce73e2f8bab6add571e5b4de5b5b39cf8b9cdb3ab56d3796d6ce73e2e736cead378de5b56d9cdb3378de5b56d9cdb3378de5b4de3796d378de 7 (by decide +kernel)
def db62 := db61.push block61

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row62 : Cert := ⟨((116,225),7), by
  apply derive (db := fun i => (getRow db62 i).val) (l := [2, 4, 5, 6]) (u := [0, 5, 6, 7])
    (c := 0x4cca81521c1a0d0427a8b00473e0504456887110de230009523a1474204a8460086f10e222b40a0a39f160013d41a08e0d02a466540008000) (d := 0x547000011b0e0ea835f0933332a073048287810ad038340b6a3a1474205b470685680f0224140e6199512661af81d50d870002a3800008000)
  · exact fun i => (getRow db62 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block62 := readRow row62 0x1d18c1d0742aa9263152630742a8742a919a4b2193292548e1631521d0aa4658c2a91981f2193321c864ca4a4c384e1a49523858c2a91981d524660781f21c864cc8721a49529324c38519a4a4c384e15491981e073860781f21c869254b21a498c2aa4c549199324c385193860781ce181f21a498c2aa9263074548aa93152464e181d19a498c1d18c1d0aa548aa4658c1d0742a874 0x9324c54a4ca4952932922a8e163152a4b212a8e163152a4b2146474384e1630aa63321c85191d0e13858c2a98cc872181d191d11938552a487463321c860746474464e154a921d18cc872181e072a87446552932921d292c860781caa1d11954a4ca4874a4b2181e072a98c2aa4c93074a4a0781caa630aa9324c1d29281d19548aa9318c81d19548aa9318c464e15491938552384e1 7 (by decide +kernel)
def db63 := db62.push block62

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row63 : Cert := ⟨((236,236),7), by
  apply derive (db := fun i => (getRow db63 i).val) (l := [2, 3, 5, 6, 7]) (u := [2, 3, 5, 6, 7])
    (c := 0x566e0001473a0548eac81603d960944eed8160137411c042e93b1456204ad1cf8160090626e44db840b081626b0437958d02c0794809522b1456204a8f2901602b1a21bc4d6040b081626dc4dc848302c08e7c095a2b12762217423809ba02c0776c1289ecb02c075640a9239d0002b3700008000) (d := 0x56320001464a0728ee881d83ca60b24eb181d814640fe03f293b14562068d19381d8081628c45178483090628903fb951503b07b280d122b145620688f6501d82a2a1fdc5120483090628bc518840b03b08c9c0d1a2b127621f941fc0a3203b0758c1649e5303b077440e523250002b1900008000)
  · exact fun i => (getRow db63 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block63 := readRow row63 0x3b15c3c95c3ca563b19a669713b25666971a3a65a38f23c9a96a55c995a95728ea39a99970d95971a8f0d668ec5c6a3a8d713b30da8d9a95a56c36a3c3713c4e656a5a9c4f135715c99713c4e653c8f2c4f13a3a8e99713c4ea3c36a35c57166b0da8cec95b0dc36563b19aa8f0d95971a8e65a39a96a4f2a3a653ca8ea395c571a9995a99599a5c4ec9599a668ec5c55c3c95c3c8ec 0x3b15c3c95c3ca563b19a669713b25666971a3a65a38f23c9a96a55c995a95728ea39a99970d95971a8f0d668ec5c6a3a8d713b30da8d9a95a56c36a3c3713c4e656a5a9c4f135715c99713c4e653c8f2c4f13a3a8e99713c4ea3c36a35c57166b0da8cec95b0dc36563b19aa8f0d95971a8e65a39a96a4f2a3a653ca8ea395c571a9995a99599a5c4ec9599a668ec5c55c3c95c3c8ec 7 (by decide +kernel)
def db64 := db63.push block63

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row64 : Cert := ⟨((63,960),8), by
  apply derive (db := fun i => (getRow db64 i).val) (l := [0, 1, 2, 3, 4, 5]) (u := [6, 7, 8, 9])
    (c := 0x54228251506c09154230251508808c941b8251382819ec4af8d05504408cd4270251384219d8e108600223c44a488f1129221644a43439c05506a0871422825122524478894911e383a1a10e0e8686221644783479c05380a1a204b08d14221644783469c14221644a43489c14221644a41032835506a0818894910b38281a44894910b38281a3488f110b1a2825843441c05380a1a3c88f110b0d0c70743421c1d223c44a488f112904a2a11410e2835380a1a1c894910b22524478894911e0c00708433b1c2104a2a138119a8221a0a257c33d9c1404a2a0dc119284404a2a118122a83604a2a1140008000) (d := 0x541a81e038280efc4998961383a0ee04a3895e12aa25581d51c2138420ea84ab095512bc251c1dc1c1d12c224cc1df9c1403c0a0d40008000)
  · exact fun i => (getRow db64 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block64 := readRow row64 0xed3b4ed3b4dabb4ed36aed3b4dabb4daad9ed3b4dabb4daad9ed36aed36ab67b4daad971fb4dabb4daad9ed36ab65c7ed36ab67b4daad971f6ab65c70ffb4daad9ed36ab65c7daad971c3fed36ab65c7daad971c3fb65c70ffb4daad971f6ab65c70fed971c3fdaad971c3fb65c70fdc70ff6ab65c70fed971c3f71c3fb65c70fdc70fc3fb65c70fdc70fc3f71c3f0fdc70fc3f0fc3f 0x12c4b12c4b2544b12c9512c4b2544b2552612c4b2544b2552612c9512c954984b255268e04b2544b2552612c9549a3812c954984b255268e09549a38f004b2552612c9549a38255268e3c012c9549a38255268e3c049a38f004b255268e09549a38f01268e3c0255268e3c049a38f0238f009549a38f01268e3c08e3c049a38f0238f03c049a38f0238f03c08e3c0f0238f03c0f03c0 8 (by decide +kernel)
def db65 := db64.push block64

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row65 : Cert := ⟨((87,880),8), by
  apply derive (db := fun i => (getRow db65 i).val) (l := [0, 1, 2, 4, 6]) (u := [4, 5, 6, 8, 9])
    (c := 0x57e380014f180914d1e04874f1808ccd91849a384019d843e0d7d4f16081d3c5813e1afa354c4438d53113a260044d0d7d05ec7b9017b239847300bd8f7202f61afa22684c0089d1aa6221c6a98d7d027c9e2c103a78b1afa21f033b1c2009346c8c119a78c090e68f0122a78c0002bf1c0008000) (d := 0x51cc03c15070077d23686914f180a40f67849a3840121c2441c1d506e07311cc068a148a29303a41b311c2038347080e0d0cfc7b380d7278b4f1606b8f67067e1c1a38407068e1036621d205260a450d148e600e62837383a12202439c2009347b3c148278c0d2291b40efa83807828e600008000)
  · exact fun i => (getRow db65 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block65 := readRow row65 0xdc3a8d92f0ea3a2e6370cb2d4e89e4ba398ccb91d9386d62f0a7332752cae453c78b58e1ab1cb385d26d48db46ba1e465a5aac4bc72b49e153a747468d9a59a69c8d743b29d48bac57893c2d94e9a5a51e9c9d0e352e6c58b93558e5a65a2bb0dca2f21d7453a1b8cd58d351e6c38aca78752b34d4e2da1b7247a45cb9174d34ac6786d1726ccd1b90f1e4a715c9b43c8f1746723c57 0x15c8f1746723c9b43c573346e26c7929d0f34d2b1761b45c67538d31e8b64adc92e51786d633362b4d46eb0e1d29c799699658dca2f1358add14ea1db0e696954ed0e352d87ab162e2e5c9b2a9c696697513c8d74378a2eb1749ac59696b858d8bc72b464e9d1b532cac74979236e16e8d1b91cca9cb2b864f1d4d61e2d9332e46f0e1b58e8b2cb5398792e8dc3a2e63a8d92f0ea370 8 (by decide +kernel)
def db66 := db65.push block65

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row66 : Cert := ⟨((116,1023),8), by
  apply derive (db := fun i => (getRow db66 i).val) (l := [2, 4, 5, 6]) (u := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])
    (c := 0x4d17833247300d0445a8d95473e0cd44638d8c1afa2340191a3a147420c8c4680d7d1b18231c19aa39f1b2a22d41a0a398066468bc0008000) (d := 0x5cd480015282077dc988001527c0761c988001543e0761c98800149ee0ea92f3849a291c251d2ea8487293424cd2f38470227a30545940c15527c0731d4b8001526c077dc9a8001473c1e05d4b8001345e1e054fc01d82cea3834b3a8955318e251cb910c2d03bea504a4d159101bea5042b6a3a1528206e5d480001474221b9d480001526c0761c9e8001345e21b950701d82cea3810b3a895503b0a4f8a47158e318e24ccb9c8c2401bea4f8247a39e4382126158500df3bac21b946601df3bd41e0546601d8345e1e0546601d803b0a87cb3a939f03b0a4f8b91158e03bea504b9c959101bea5043de23a152820329c988001474221a9c988001473c1fd5c988001273e59d5c988001165024bce46049a0f0277a936b848710dc7758e46047001beac285940c15527c0731d4b800147ea21a94fc01df2b1c5239d4b800112aa59d54fc01d81cca38346ba895510cc77a8bd58c2d03bea5046ba959101bea5042b6a3a1528206e5d4800012b225269d480001480e1fd550701d812aa59d550701d81cca3810822895503b0a4f8c28158e10cc77588a60c2401bea4f8247a39e43821260edf849818485268edf886e185a5238cd3878112aa59d46fa967503b0a87c3f7a29f03b0a4f83f7a39e03bea5042bf23a10002e6a40d1294152820689cd480015282077dd480001527c0761d4b8001543e076150f81d82cea37d4b3a8955291c251ca470c2d293424cca4d0c24227a305424c21c1473c123dd4b80013bac123d46981df473c1e05d4b8001345e1e0546981d803b0a838b3a895503b0a838bd58c2d03bea504a4d159101bea5043e923a1474215b5d480001474221b9d4800013bd415b547001d8345e21b947001d803b0a7e0b3a895503b0a4f8a47158e03bea7e0be10c2401bea4f835f239e182a2ca158500df18482ca156a81df185a2ca157601d812aa2ca10b007810002e4c4b3a939f0002e4c4b5d958e0002e4c4b6915910002e4c4065294147421ef1d4b80012b225ce5d4800012b1c5c89d4b8001273e59d550f81d803b0a330822895503b0a330c280c2d03bea3306ba8c2401beac2824c21c1473c123dd4b800118485ce546981df2b1c5239d4b800112aa59d546981d803b0a8386ba895503b0a838bd58c2d03bea5046ba959101bea5043e923a1474215b5d4800012b225269d480001185a5c8947001d812aa59d547001d803b0a7e0822895503b0a4f8c28158e03bea7e0be10c2401bea4f835f239e182a2ca0edf849808e0979cedf886e090e9754cd387810934979c48c96750002e4c43f7a29f0002e4c43f7a39e0002e4c42bf23a10002e6a40baa941528205d5cd48001474215f9c988001473c1fbdc988001453e1fbdc9880012cea24652f3849a0f02669d2ea848710dc76fd2f38470093076fc5940c15527c073149f00df3bac15f94fc01df2b1c614149f01d812aa41154fc01d82cea3834b3a89550fea669cb910c2d03bea504a4d159101bea5042b6a3a147421f49d4800012b2235d5d480001185a5eadc9e800112aa35d550701d803b0a34cb3a89550002ea5ca47158e03bea34cb9c8c240002ea5c247a39e4382126158500df184835d546601df185a614146601d812aa411546601d803b0a87cb3a939f0002ea5cb91158e03bea504b9c95910002ea5c3de23a152820329c988001474221a9c9880012b1c5aedc988001273e59d5c988001165024bce4a849a0f0277a8e4a848703beab55362847001beac285940c15527c073149f00df47ea21a94fc01df2b1c523949f01d812aa59d54fc01d81cee383482b895510cc77a88aa8c2d03bea504c21159101bea5042b6a3a147421f49d4800012b225269d480001185a5ead50701d812aa59d550701d803b0a34c6c389550002ea5c6c3958e03bea34cbe10c240002ea5c247a39e43821260eda049818485268cca886e185a5238eda078112aa59d46fa967503b0a87c3cf229f0002ea5c2b4239e03bea5043cf23a10002e6a40d1294152820689cd48001474215f9d480001473c1fbd49f01d8453e1fbd50f81d82cea37d4b3a89550f02669ca470c2d10dc76fca4d0c24093076fc24c21c1473c123d49f00df18484530eeb08662b1c614149f01d812aa41147020e6503b0a838b3a895503b0a8383faa40703bea504a4d159101bea5040dca941474215b5d4800012b2235d5d480001185a5ead47001d812aa35d547001d803b0a7e0b3a89550002ea5ca47158e03bea7e0be10c240002ea5c35f239e182a2ca158500df08e07230eeb086e090e9b5d57601d8093472304978b280002e4c4b3a939f0002e4c43faa39e0002e4c4b6915910002e4c4065294147421ef1d4800012b225ce5d4800012b1c5c8949f01d8273e59d550f81d803b0a3306c3895503b0a3306c38c2d03bea330be10c2401beac2824c21c1473c123d49f00df18485ce4cca886a2b1c523949f01d812aa59d4702167503b0a83882b895503b0a8382b41dea03bea504c21159101bea5040dca941474215b5d4800012b225269d480001185a5c8947001d812aa59d547001d803b0a7e06c389550002ea5c6c3958e0002e4d4be10c240002ea5c35f239e182a2ca0eda049808e0979ccca886e090e9754eda07810934979c48296750002e4c43cf229f0002e4c42b4239e0002e4c43cf23a10002e6a40b6a941528205b5cd4800147421e79c988001473c15a1c988001453e1e79c9880012cea24152f3849a0f0276d12ea848710dc66552f38470093076d05940c15473c1af9d4b800118485f09c9a80012b1c361dd4b800112aa361d4fc01d803b0a380b3a895503b0a380b910c2d0002ea40a4d15910002ea402b6a3a1528206e54a080df2b2261094a081df3bd415a150701d812aa415d50701d82cea3810b3a895503b0a4f8a47158e10d46654b9c8c2401bea4f8247a39e4382126158500df18485f0946601df185a361d46601d812aa361d46601d803b0a87cb3a939f03b0a4f8b91158e0002ea40b9c95910002ea403de23a152820329c9880012b225b49c988001473c1fd5c988001273e59d5c988001165024bce46049a03b0abb136b848710dc7758e46047001beac285940c15473c1af9d4b800118485f094fc01df2b1c5239d4b800112aa59d54fc01d803b0a3806ba895503b0a380bd58c2d0002ea406ba95910002ea402b6a3a1528206e54a080df2b2252694a081df480e1fd550701d812aa59d550701d81cca3810822895503b0a4f8c28158e10cc77588a60c2401bea4f8247a39e43821260edf849818485268edf886e185a5238cd3878112aa59d46fa967503b0a87c3f7a29f03b0a4f83f7a39e0002ea402bf23a10002e6a40d1294152820689cd4800147421e794a081df473c15a1d4b8001453e1e7950f81d82cea37d4b3a89550f0276d0a470c2d10dc6654a4d0c24093076d024c21c1473c123dd4b800118485f0946981df2b1c361dd4b800112aa361d46981d803b0a838b3a895503b0a838bd58c2d0002ea40a4d15910002ea403e923a1474215b54a080df2b2261094a081df185a4554ef5086612aa415c7068e7703b0a7e0b3a895503b0a4f8a47158e03bea7e043523f501bea4f80e6293e182a2ca158500df08e09b1556a81df090e7254ef50781093472544978b280002e4c4b3a939f0002e4c4b5d958e0002e4c443523a10002e4c4065294147421ef1d4b80012b225ce54a081df2b1c5c89d4b8001273e59d550f81d803b0a330822895503b0a330c280c2d03bea3306ba8c2401beac2824c21c1473c123dd4b800118485ce546981df2b1c5239d4b800112aa59d546981d803b0a8386ba89550002e4f4bd58c2d0002ea406ba95910002ea403e923a1474215b54a080df2b2252694a081df185a5c88cd387f512aa59d4706967503b0a7e0822895503b0a4f8c28158e03bea7e02bf1dd601bea4f80e6293e182a2ca0edf849808e0979cedf886e090e9754cd387810934979c48c96750002e4c43f7a29f0002e4c43f7a39e0002e4c42bf23a10002e6a40baa941528205d5cd48001474215f9c988001473c1fbdc988001453e1fbdc9880012cea24652f3849a0f02669d2ea848710dc76fd2f38470093076fc5940c15473c1af949f00df18485f094fc01df2b1c614149f01d812aa41154fc01d803b0a380b3a895503b0a380b910c2d0002ea40a4d15910002ea402b6a3a147421f494a080df2b2235d54a081df185a5ead50701d812aa35d550701d803b0a34cb3a89550002ea5ca47158e03bea34cb9c8c240002ea5c247a39e4382126158500df184835d546601df185a614146601d812aa411546601d803b0a87cb3a939f0002ea5cb91158e0002ea40b9c95910002ea5c3de23a152820329c9880012b225b49c9880012b1c5aedc988001273e59d5c9880010f028580594095503b0abb05940c2d03beab545940c2401beac285940c15473c1af949f00df18485f094fc01df2b1c523949f01d812aa59d54fc01d803b0a3804371a2f03b0a3802b69dea0002ea4043723a10002ea402b6a3a147421f494a080df2b2252694a081df185a5ead50701d812aa59d550701d803b0a34c3c09a2f0002ea5c3c0a39e03bea34c2479dd60002ea5c247a39e4382126060a913d18485268499949a185a52384a3948e12aa59d46fa967503b0a87c0ec2a1f0002ea5c0ec293e0002ea400efa9410002e6a40d1294152820689cd48001474215f94a081df473c1fbd49f01d8453e1fbd50f81d82cea37d4b3a89550f02669ca470c2d10dc76fca4d0c24093076fc24c21c1473c123d49f00df18484530eeb08662b1c614149f01d812aa41147020e6503b0a838b3a895503b0a8383faa4070002ea40a4d15910002ea400dca941474215b54a080df2b2235d54a081df185a5eacef5086612aa35d47068e6503b0a7e0b3a89550002ea5ca47158e03bea7e043523f50002ea5c0e6293e182a2ca158500df08e07230eeb086e090e9b5cef50781093472304978b280002e4c4b3a939f0002e4c43faa39e0002e4c443523a10002e4c4065294147421ef14a080df2b225ce54a081df2b1c5c8949f01d8273e59d550f81d803b0a3303c09a2f03b0a3303c09dea03bea3304371dd601beac2824c21c1473c123d49f00df18485ce449998c72b1c523949f01d812aa59d4702167503b0a8384371a2f0002e4f40ec29360002ea4043723a10002ea400dca941474215b54a080df2b2252694a081df185a5c884a398c712aa59d4706967503b0a7e03c09a2f0002ea5c3c0a39e0002e4d40efa9360002ea5c0e6293e182a2ca060a913d08e0979c499949a090e97544a3948e0934979c1d524f70002e4c40ec2a1f0002e4c40ec293e0002e4c40efa9410002e6a40008000)
  · exact fun i => (getRow db66 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block66 := readRow row66 0x1d18c1d0742aa9263152630742a8742a919a4b2193292548e1631521d0aa4658c2a91981f2193321c864ca4a4c384e1a49523858c2a91981d524660781f21c864cc8721a49529324c38519a4a4c384e15491981e073860781f21c869254b21a498c2aa4c549199324c385193860781ce181f21a498c2aa9263074548aa93152464e181d19a498c1d18c1d0aa548aa4658c1d0742a874 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8 (by decide +kernel)
def db67 := db66.push block66

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row67 : Cert := ⟨((117,865),8), by
  apply derive (db := fun i => (getRow db67 i).val) (l := [0, 2, 4, 5, 6]) (u := [0, 5, 6, 8, 9])
    (c := 0x56f680014f1604e53c5803850fc0914f768487113a26c044389b050fc08ccf73849a113a267844d099e45bc19d859c8c2d05ec6a1417b1db43b680bd8d4282f6185a2ce433b22de133c22684cf089d09347b9c119a87e1360221c4d8089d090e7bb4122a87e00709e2c09ca78b0002b7b40008000) (d := 0x547000df51c0077d47001df36620ea9167049a14a0251c35f1c1d509a0730eda068a12aa2930482889d2daa38343cf1edf0f5c7b380b6a84d509a05b4f6707ae3dbe1e7870696d5113a241452609550d1476d00e6284d383a1af84a38a5009348b381d51b3103bea3800efa8e001bea3800008000)
  · exact fun i => (getRow db67 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block67 := readRow row67 0x9d38c5d274aab92e33526b0f46a974aab19acba1d3392d4ae1671723d0ea665ac6ab19c1f319b3a1d86ccacb4cb85e1a595a3c59c3a959a1d726670789f25ca65ccc761b49d29b2cc78539a5a4e3a4e55695991e173c68789f25c8e9a55b29b49cc2ea5c7493993a4d38d1d3a64783ce585f23a4d8e2ba9a7307c558ba9355346ce383d1da4d8d1d98e1f0ae54cab46d8d1d4762ac75 0x91e0f56647a1d1b83e173a4ea66559a1f0738cab4751b85e27568f13a8f46a8e966707c6553394ab1d4ae38d1d89d399399c5c95a3d174aa8f16ab19b864d6355654c751d8ba394ae4e5e193a966b26c671749d3525caaab864da4d8e9718d1d87c749562e9e1a5b25acb4c6b274e326cd4a93c8e9ab318e1f1cc971d2c9731e4ab2e334cc8f29b4a9a732cccc7a1e4b29d86d2e8761 8 (by decide +kernel)
def db68 := db67.push block67

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row68 : Cert := ⟨((119,636),8), by
  apply derive (db := fun i => (getRow db68 i).val) (l := [0, 1, 2, 4, 5, 6]) (u := [2, 3, 4, 5, 6, 9])
    (c := 0x4d17833253000550f7206f7532c0504f76876f38be1080d2906f7453e0c8c2101c5f1b18231c425247f1b2a22d4254a46d066468bc33e229f534e081cd1783325300055045a8d9548fe2128f76876f38be10804bb939f273e26002101c5f1b18231c0a0a9960dee7b90254a46d066468bc0faa9a7534e07d4d17833248da12a4f7206f7532c05044638d8c38be10804c0139f273e25dc2101c5f0ede7bb4425247f1b2a22d40aa2980066468bc103a9a7453e19f0d17833248da12a445a8d9548fe21284638d8c38be1080191a29f0dee69482101c5f0ede7bb40a0a9960dee7b900aa2980066468bc0008000) (d := 0x5c98800149ee0ea85940955526c07314fc00df318e38342b69edf526c06e550700df318e38102479ecd345e126146600df01bea87c3de229f543e0329c988001165024bc5940955526c07314fc00df149638342b69a2f526c06e550700df14a038102479a2f472c12606fa913d01bea87c0d12a1f543e068950f80df227a37d424c2396345e123c7020a5001bea8380dca936345e15b47068a4b01bea7e00e6293612aa2ca04978b280002e4c40652a1f453e1ef150f80df01bea33024c1a2f3d9a123c70218c701bea8380dca9363dbe15b470698c701bea7e00e6293612aa2ca01d524f70002e4c40008000)
  · exact fun i => (getRow db68 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block68 := readRow row68 0xdd3acdd2f4eabb2e7372eb2f4ea9f4bab99ecbb1db396d6af1e73727d2eae65bc7ab59e1fb1db3a5da6dcadb4eba5e5e5b5abc5bc7ab59e1d7a767478dfa5da6dccd763b69d69bacd78d3dadb4eba5e55e9d9d1e373e6c78bf35d8eda75b2bb4dce2fa5d74d3b9bacd78d3d3e6c78bce787f2bb4dce2fa9b7347e55cbb975d34ece787d1fa6dcd1f98f1f4af55cbb47d8f1f4772bc77 0x3d59d3d5763ae976b95b675763ae7c6b95ba5f2793eba5d8eb6b95b9f1ae56fccae99d93f2793f39c9e4ff4a7c3d4ebae9763afccae99d93fd2ce69793f39c9e4ff8739a5d5bf327c3d55bf4a7c3d4ebf4b39a5e4ff8727a5fe1ce69756fe1ae99d3afcc5d99df327c3d55bf8727a5fe1c9fe1ae99d3afd26b8f5f49aef3176677e1c9f39f49ae3d7cc5dabaf49aece7cc5da7caea7c 8 (by decide +kernel)
def db69 := db68.push block68

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row69 : Cert := ⟨((236,236),8), by
  apply derive (db := fun i => (getRow db69 i).val) (l := [2, 3, 5, 6, 7]) (u := [2, 3, 5, 6, 7])
    (c := 0x566e016059ba0548eac840b59660944eed8483471a11c042ea2b158fc04ad1cf877b137426e44db89ab135626b0437a39d083479480952cf659ec04a8f29041a473a21bc4d609ab135626dc4dc89ba0ef68e7c095ac7e45622174238238d0906776c128acb3081675640a92cdd02c0b3700008000) (d := 0x563201d858ca0728ee8848358760b24eb1840b462a0fe03f2a2b159ec068d1938703146428c45178a23144628903fba32509247b280d12c7e58fc0688f650492464a1fdc5120a23144628bc5188a320e068c9c0d1acf645621f941fc23150816758c164ac3b090677440e52c6503b0b1900008000)
  · exact fun i => (getRow db69 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block69 := readRow row69 0x3b15c3c95c3ca563b19a669713b25666971a3a65a38f23c9a96a55c995a95728ea39a99970d95971a8f0d668ec5c6a3a8d713b30da8d9a95a56c36a3c3713c4e656a5a9c4f135715c99713c4e653c8f2c4f13a3a8e99713c4ea3c36a35c57166b0da8cec95b0dc36563b19aa8f0d95971a8e65a39a96a4f2a3a653ca8ea395c571a9995a99599a5c4ec9599a668ec5c55c3c95c3c8ec 0x3b15c3c95c3ca563b19a669713b25666971a3a65a38f23c9a96a55c995a95728ea39a99970d95971a8f0d668ec5c6a3a8d713b30da8d9a95a56c36a3c3713c4e656a5a9c4f135715c99713c4e653c8f2c4f13a3a8e99713c4ea3c36a35c57166b0da8cec95b0dc36563b19aa8f0d95971a8e65a39a96a4f2a3a653ca8ea395c571a9995a99599a5c4ec9599a668ec5c55c3c95c3c8ec 8 (by decide +kernel)
def db70 := db69.push block69

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row70 : Cert := ⟨((63,961),9), by
  apply derive (db := fun i => (getRow db70 i).val) (l := [0, 1, 2, 3, 4, 5]) (u := [0, 6, 7, 8, 9])
    (c := 0x542283415f20091542306005f4608c941b86864ee019ec4af9c055ef408cd427068550a219d8e10895535aa44a4e8a9129387e44a4343a8355e2c0871422868e35bc4478e8c111e509a1a10e0e895e387e4478347a8224efe1a204b09c14387e4478346a844387e44a4348a836387e44a41032f165e2c08188949c3f506c1a448949c3f50881a3488f1c3f38282584344277f50441a3c88f1c3f12bc7074342284d223c746088f1ade0d1ca11410e2f16506a1a1c8949c3f225274548949ad512aa708433b28510d0aa138119af7a380a257c33da7700d0ca0dc1192fa30c00a118122af900682a1140008000) (d := 0x578b01e050880efccca8961509a0ee0d39095e350a25584829c2150a20ea8d2f095534dc251c4871c1d3ffe24cc5329c140782a0d4000bc497892000541a83c1382829944999fff383a24384a39a6e12aa69781d52851384224144ab1a8512bc69c81dc284d12c266541dfa84403c0bc580008000)
  · exact fun i => (getRow db70 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block70 := readRow row70 0xed3b4ed3b4dabb4ed36aed3b4dabb4daad9ed3b4dabb4daad9ed36aed36ab67b4daad971fb4dabb4daad9ed36ab65c7ed36ab67b4daad971f6ab65c70ffb4daad9ed36ab65c7daad971c3fed36ab65c7daad971c3fb65c70ffb4daad971f6ab65c70fed971c3fdaad971c3fb65c70fdc70ff6ab65c70fed971c3f71c3fb65c70fdc70fc3fb65c70fdc70fc3f71c3f0fdc70fc3f0fc3f 0x92e4b52e4ba554b92e951accb6554ba57261accb6554ba572616cb532cd56986b65726ce05b2d4cb355a61ad95c9b3813c9d4d85b35566ae0b569b38f804f2753616cd559ab82d5a6ce3e013c974ba3c275669e3d04dab8f804f25d2e8f09d59a78f4136ae3e025d278ebc44ba78f223cf409749e3af112e9e3c88f3d049e39f0a3af23c449e39f0a3af23c48e7c1f0a39f07c2f07c1 9 (by decide +kernel)
def db71 := db70.push block70

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row71 : Cert := ⟨((87,886),9), by
  apply derive (db := fun i => (getRow db71 i).val) (l := [0, 1, 2, 4, 6]) (u := [1, 2, 4, 5, 6, 8, 9])
    (c := 0x57e3813e4f180cd4d1e0d8c5dc008ccd918d7d3840264843e23985dba081d3c58332365e354c4439c7538ea260044d1ecd113a7b9017b298053000bd8f72089d3d9a22684c01c7538ea221c6a99b2f06649e2c103aedd473021f04c91c201afa6c8c119aee01b1868f019aa78c027cbf1c0008000) (d := 0x54c003c16544077d4c006915dc00a410578a455070121c58c1c1d6552073143c868a4716293113c089d3bc8383522b0e0d14967b3823ea78b5dba06b922b8a4b4716384122b8e1058181d208a61ecd20148e602bfa837506e122058b9c202af67b3c368278c206091b42bf283830b88e600cbaedd5dba065d43c885b5bf8077d2368a4f4f181b4122b157b5070121c244283750f215fd43c885b3d9a2931162089d1c20915d22b0e0d1496915c355278b4f1611f50570a4b3bc238407069de4113a89e0526238b14a08e600e62dfa3bc22c6058b9de4148a82bc23e278c1062a6002bf29801062a6000baaedd5dba05d54c00831530015f94c008314f1811f10578a453bc82c5c58c1de15bf407311cc0a504716293113c089d3bc838347081de1149682b823ea78b4f161aa922b8a4b1c1a915922b8e10113a8b105261ecd10b6a1e42bfa879506e1220243a8382af69158368278c149e91b40efadfc10b6a1e40cbaedd5dba065d1cc185c507015f923690304f181b40f67957b38402c5c2442837506e15fd1cc100a3d9a45303a42c0c1c20915c708238b1496915c0d72edd4f1611f4f670a4b1c1a91587069de4113a89e0526238b0d14a1e40e632a9383a2c60243a838148a82bc1482ee00d22a6000efb2a20782a6000008000)
  · exact fun i => (getRow db71 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block71 := readRow row71 0xdc3a8d92f0ea3a2e6370cb2d4e89e4ba398ccb91d9386d62f0a7332752cae453c78b58e1ab1cb385d26d48db46ba1e465a5aac4bc72b49e153a747468d9a59a69c8d743b29d48bac57893c2d94e9a5a51e9c9d0e352e6c58b93558e5a65a2bb0dca2f21d7453a1b8cd58d351e6c38aca78752b34d4e2da1b7247a45cb9174d34ac6786d1726ccd1b90f1e4a715c9b43c8f1746723c57 0x5ddaf9f4f76bebb67d77f367eaecfd3bd9ff4f3b9f69f57cf7f3bd35fabeceddd3ed5fa7fe3f372fcf67eb5e5f3bcfdf6bd6f8dee6fb3dcbddb5ee5fb5fe9f97ced9f37af97eb3e6f3edddbebdcf97e97d9bdcdf677ae6fb3f79fc7d6f6ba7addbe7bb4f5eddbbf3ecfc7797d6b7e9eebd3fb9fcbdcbeb976f5f6d6debdf3f2ee6f5e5f5beebecbf39d7d6ebddbbae77aedf2f5ebb76 9 (by decide +kernel)
def db72 := db71.push block71

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row72 : Cert := ⟨((95,884),9), by
  apply derive (db := fun i => (getRow db72 i).val) (l := [0, 1, 2, 3, 4, 6]) (u := [2, 4, 5, 6, 8, 9])
    (c := 0x57e6813e5db80914d948d8c5dba05097e3813e3d9a2654d1e0d8c5f8608ccd200d7d4f4619d8445239849084060d9189a71322751843e1eb75f86081d7e6813e48ea354cd948d8c5dba05093c58332365e26544439eb73d6e2600d200d7d134e7b9044523983662406044d2475113a751817b298053000bd8ea3089d48ea226880c1b3147302228f7209a71afa69004c01eb73d6e221c4ca9b2f06649e2c0a12edd1b186ca46a9a475027cbf34103afc33d6e21f0ea30991134e6c8c80c24844730222833b27a31afa6900119afc31b1868f04ca9ecd027cbf1c0a12edd1b186ca4122aedc027cbf340008000) (d := 0x5b3101e153000efd4c006915f860a416e781e1417028dc58c1c1d70700731665068a4716293113c089d3d6a3834f5a8e0d1c187b3823ea78b5dba06b970501e11c1a743922b8e104f461d21417849a25668e602bfa845508a1220f5b8c302af67b3c368278c148091b4520246d1c188e600cbaedd5dba065d1cc0e0c48da29012368a404f181b40f67957b18607adc2442845508a15fd1cc12b30934a0bc3a427a31c20915ce870e0d03c2b8280d72edd4f1611f4f670e0c1c1a7ad47069eb5113a89e0526238b0d14b3280e63838383a2c6051ba0b803c2b73c1482fc30d22a6001dfa98003c2d9880008000)
  · exact fun i => (getRow db72 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block72 := readRow row72 0xfc3b8f93f0fa3a6ee378cf3d4f8be4fa3d8cdb95d9ba6de2f8af33af53caf473cf8bd8f1ab5cbb95d2ed5cdb66be1e66da7aae6bcf2bc9f173af47c68f9b59ae9dad74bb2dd5cbad57993e6d96e9e5a79ebc9f0e3dae7c58f9b55ae5b65e6bb2dcb2f69d7553e5b8dd59d379e7c38eda78f56b36d4f2de5b72c7b65cbd374d74bd678ed3736ccf1bd4f1ecb735c9f4bccf17c6f27c5f 0x1dd8f1f4772be9b63d577347e2ec7d2bd1fb4f2b9769b55ce7739d31f8be4edcd2ed1f87f63b372bcd66eb4e5d39cf9b69d678dce2f93d8bdd34ee1fb1f69e974ed8f35ad97ab366e3e5d9b6adc796e97593d8df4778e2fb1f69ec796d6ba5ad9bc7ab4e5e9d9b736cbc75979637e1ee9d1fb1ecb9cbab966f1f4d69eadb372e66f1e1f59ecbacbd39c7d2eadcbaae67acdd2f4eab74 9 (by decide +kernel)
def db73 := db72.push block72

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row73 : Cert := ⟨((119,753),9), by
  apply derive (db := fun i => (getRow db73 i).val) (l := [0, 1, 2, 4, 5, 6]) (u := [0, 4, 5, 6, 7, 9])
    (c := 0x56f201524ef20d04f720b005da80505700015236502300d3015915db608ccea70d7d3bda26787fda39f4ef219d8f788d7d11686a144b623a152820c30d4288b448da22c44bb9b2e473e3fecf7688b41afa75384bba3a1474222404601b2810e29e780a0aed416007b9069fa46d02a4b7900faaed45da807d56f2015248da34fcf720b005da805053cf08713650230044823a1474225dcea70d7d11687bb47fda39f365c25dc458a46d11686a141862941474225b0d4288b41afa7bc433b2779473e3fec4cf1ded1afa7538119aedb2b2269804601b2802a4b8000a0aed416007b901a0a77902a4b7900008000) (d := 0x5d4800df5bf8076150f868e4ef20ea8f5e8955384024cc24c28445da80730f5c0a503d9a382c7021ef1365c38345211edf0cfca5040dcae005c0006e5d4800df3dbe2909470068e3de23811221895514a07ae035f284450881260cca8c3012aa7af44829b2e0d1ca87c2b42a1f0782a5040b6aed45da805b54a083c1543e15a150f868e365c2414f5e89551860665424c284450881af8f5c0a5012aa910c7021ef10d1ca3805211edf01beea400dcae005c0006e54a0867e3dbe29087069b2e3de238107059ecd14a07ae00e62ed4508812604999c2012aa7af41d527790d1ca87c0ec2dfc01beea400008000)
  · exact fun i => (getRow db73 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block73 := readRow row73 0xdd3acdd2f4eabb2e7372eb2f4ea9f4bab99ecbb1db396d6af1e73727d2eae65bc7ab59e1fb1db3a5da6dcadb4eba5e5e5b5abc5bc7ab59e1d7a767478dfa5da6dccd763b69d69bacd78d3dadb4eba5e55e9d9d1e373e6c78bf35d8eda75b2bb4dce2fa5d74d3b9bacd78d3d3e6c78bce787f2bb4dce2fa9b7347e55cbb975d34ece787d1fa6dcd1f98f1f4af55cbb47d8f1f4772bc77 0x976cd55e6ea6dd3d3ad32bce763d7aadb2b2ede37375ae5b6347c773e4e763dea6f335cad3b1f6e9795cebab9ce976987d1f1ddd93e557a6df46f335d8e2f4f47ed66f175adabd3acec769b1e1f2bc7d7657a976d37d2b6e97478dcbe1fb99dcadcb6b74ecbb1b1e2f2edcd7aa6eb36f4e5b878dcbe73baadb2dcdd3b2d1d3b74eead3b9ce1d3d75baadb3acd65e3d6b9979772ba6f1 9 (by decide +kernel)
def db74 := db73.push block73

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row74 : Cert := ⟨((119,756),9), by
  apply derive (db := fun i => (getRow db74 i).val) (l := [0, 1, 2, 4, 5, 6]) (u := [2, 4, 5, 6, 7, 9])
    (c := 0x56f201525f7a0944f720d955da8050570001524ef217c0d3015915db608ccea70d7d50b61a147fda39f50d019d8f788d8c384025544b623a1534e0c30f7688b448da22c44bb9b2e473e3fecf768d8c1afa75384bba3a14742224069f9b2810e29e780a0aed41b2a7b9069fa46d02a4b7900fab931726207d56f2015248da34fcf720d955da805053cf0871365034fc44823a1474225dcea70d7d1b187bb47fda39f365c25dc458a46d11687bb418629a7474225b04aa9c201b187bc433b2868473e3fec342a85b1afa7538119aedb2b2269802f8277902a4b8000a0aed41b2a7b90128afbd02a4b7900008000) (d := 0x5c9880df72620761c9881d84ef20ea8f5e89553bc824cc5941c145da807314fc068a47ea382d4fc0781365c38345211edf10cca5042b6a9416e8c06e54a0867e480e2909507068e3be638107059ecd14a07ae0247a844526c12604999c2012aa7af46fa9b2e10cca87c0ec2dfc10cca5040d12ed45da806894a088665bf8076150f8866365c37d4f5e8955384024cc24c29365088123cf5c0a503d9a382c7021df30d1ca83852124070cfca5040dcb746528215b54a088663dbe29087069b2e0f02a7e0705a3f50d14a7e00e62ed438282ca04999de412aa7af41d5277903b0e4c40ec393101bee4c40008000)
  · exact fun i => (getRow db74 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block74 := readRow row74 0xdd3acdd2f4eabb2e7372eb2f4ea9f4bab99ecbb1db396d6af1e73727d2eae65bc7ab59e1fb1db3a5da6dcadb4eba5e5e5b5abc5bc7ab59e1d7a767478dfa5da6dccd763b69d69bacd78d3dadb4eba5e55e9d9d1e373e6c78bf35d8eda75b2bb4dce2fa5d74d3b9bacd78d3d3e6c78bce787f2bb4dce2fa9b7347e55cbb975d34ece787d1fa6dcd1f98f1f4af55cbb47d8f1f4772bc77 0x1f5cd1dc7e2eed3739d363c772bc7e2f93ba6f63b36da759e363d571f4af47dce2f93d8bf2b97769e974eb6adc796e9a6d5739dcd2ed1f87dd64f637d1f2bcd66eda7b1e5b5ab736cbc759b4e5d39cf974d3b87ec779637e1f63cd6b65ebb1ecb9cbab6cdcb99b366e3e5d978e2fb1ef1e1fa5ad9bc7abb2eb2f4dcbaad397a766e9d1f99e59bc7d3acdd3aad69ead679c7d374baaf4 9 (by decide +kernel)
def db75 := db74.push block74

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row75 : Cert := ⟨((235,254),9), by
  apply derive (db := fun i => (getRow db75 i).val) (l := [0, 1, 3, 5, 6, 7]) (u := [1, 2, 3, 4, 5, 6, 7])
    (c := 0x570f016053660cc8d3c88bb5d5a09453c7048348fc365426f28c965fe04ad434077b472e26e44d09ecb3dba26b04d2239d1ad4794808ab205640a04554340340473a26904d61edd3d9626844dca3971afc7ae0095b2ff51921379434077b09069e3869f9ecb117669e4446a39d02c0b87807c3205640a03e170f0160473a2234d3c88bb3d9634fd3c704830ef6a1a026f28c965fe04acf5c0d7e472e26e44d09ecb3dba26b04d2239d0680a1a008ab205640a0454f290d6a473a26904d61edd3d9626844dca3970ef6a1a0095b2ff519213786caa47e09069e38128aead117669e419929b302c0b8780008000) (d := 0x5d8401d85d5a0728d840920503a0ee46ca9d0b462a2a202b6a93d661a06e548384a258ca1fe4ee88a423baa28e0bef9edd0e06a4743f2acfe5c3c068dd8401d85d5a0728d8409203baa24846caa32538242a202b6a93d6c4e06e5483870354401fe45179de93baa2f5c3fbaa2b0924a4740d1363d6c7a068948e849254561fdcee30a323bd228bcbf29ecb0e06a41c3e9acf6527a15b4cfb0a32464a3654cfb0d9512406c202ab281d03b0ec202ab28c959fc1f9548e87033dba5f7cee30a3214847744bf2a3250944a41c3e9acf6527a15b45442315463e36544879dd512406c200e52ead03b0ec200c6b205640a0635d8401d85d5a0728d8409203baa243c6caa31f462a2a202b6a93d59ec1f4d48384a2464a5f94ee88a4214647718bef9edd0e06a4743f2acfe51921559d8401d8503a1558d8409201b2a67d86caa325146467d82b6a93d59ec1f4d48387033d965f945179de9146477183fbaa2b0924a4740d1363d6c7a068948e849254561fdc5eb9dd53bd228bc3fcaa200e06a41c0dcb627527a15b45441c12464a36544909dd512406c200e52ead03b0ec200d1ae1e59fc1f9548e87033dba5f7c51c1dd5148477443fcac650944a41c0dcb30d527a15b454423153a1636541dca81d12406c200e52ead03b0ec200008000)
  · exact fun i => (getRow db75 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block75 := readRow row75 0xf327cf4bccf49769f2baaebe1f33d2f4be16b8f56b976aeb39ce67cf87e1f32baf33e1f859d5d8f53ad9d6b9aece727c9f399f339f87d2f4a7cf33e1ce69756cf5674eb56e975d99dc9f27c9f27ae976ce7d2f32ba9f3d2ce69793ceb3d55b56e4fa5cf5a5f27c9e976b9aeaebcc9f176aea4f93ceb674eb93e4f3d697a5d9d5d9ae9f1ae93d5b56ceb93d9d674f55d95b3ad5b3d4eb 0x7f1fcbd9fc7eaf67f1fae7b75bbaf67e9f9e7b75bbaf67e9f9eb75edd7abd779ebb9f9b9fadd7b75eaf5de7aee7e6e7ecf73bb7adeaf9bd5f5ed76e7c7fb3dceedeb7abe6f57d7b5db9f1fecf6dbcdf3dcf9be3eafbb757c7fb3db6f37cf73e6f8fabeedd5f1fdb6de7b5bbbcf8f9ddf3abf6db79ed6eef3e3e777ceafb79de5f5ed9ddbbb79de5f5ed9ddbb778fe5f5de3f97d3f8fe 9 (by decide +kernel)
def db76 := db75.push block75

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row76 : Cert := ⟨((237,237),9), by
  apply derive (db := fun i => (getRow db76 i).val) (l := [0, 2, 3, 5, 6, 7]) (u := [0, 2, 3, 5, 6, 7])
    (c := 0x58de816063b60548eac89ab59660d04eed8b13471a2c0042ea9b965e804ad447877b3ca626e44db9ecb3aba26b0437a8b61374794809532f565ea04a94b7041a516c21bc4d61d5d3d9626dc4dc9e530ef6a23c095b2f4537221754b7077b1626776c69f9ecb1356756426eacdd02c0c6f407c3c01780203e18de816059ba1374eac89ab3d9634fceed8b130ef6a5b842ea9b965e804ad447877b3ca626e44db9ecb3aba26b0437a8b60834a5b809532f565ea04a8f2909ba516c21bc4d61d5d3d9626dc4dc9e530ef6a23c095b2f453722174580238d1626776c1a0acb3135675640a931db02c0c6f40008000) (d := 0x591a81d864a60728ee88a2358760ee4eb18a9b462a2a203f2aa3166d8068d48387033d9628c45179e533baa28903fba92e14647b280d1336d66da06894f30492525c1fdc5121dd53ca628bc5189ecb0e06a41c0d1b36c54621f954f307031536758c6db9e53144677442aaac6503b0c8d40b83c01780205c191a81d858ca1554ee88a233ca636dceb18a9b0e06a7983f2aa3166d8068d48387033d9628c45179e533baa28903fba92e0924a7980d1336d66da0688f650a32525c1fdc5121dd53ca628bc5189ecb0e06a41c0d1b36c54621f9454423151536758c1dcac3b144677440e5325303b0c8d40008000)
  · exact fun i => (getRow db76 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block76 := readRow row76 0xbb35c7cb5cbcb56bb39a6e9f17b356e6b71abae5e39f2bcba96e57cb95e9772aee3ba9d971d9d9f1b8f8d6e9ecdc7a3a9d793f31db8ddab5a76e37a3cb717c6e756e5e9d4f935f1dcd9733c5e673e8f6c6f53b3a9e9d793ccea7c3eab5d57976b4daccfcb5b2dc3e573b99eaaf4d97975ace67a3dab6b4fab3a6d3da9ea3d5d579ab9b5ad95d9b5ccee9799e66ced5cd5d3cd5e3cced 0xbb35c7cb5cbcb56bb39a6e9f17b356e6b71abae5e39f2bcba96e57cb95e9772aee3ba9d971d9d9f1b8f8d6e9ecdc7a3a9d793f31db8ddab5a76e37a3cb717c6e756e5e9d4f935f1dcd9733c5e673e8f6c6f53b3a9e9d793ccea7c3eab5d57976b4daccfcb5b2dc3e573b99eaaf4d97975ace67a3dab6b4fab3a6d3da9ea3d5d579ab9b5ad95d9b5ccee9799e66ced5cd5d3cd5e3cced 9 (by decide +kernel)
def db77 := db76.push block76

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row77 : Cert := ⟨((237,238),9), by
  apply derive (db := fun i => (getRow db77 i).val) (l := [0, 2, 3, 5, 6, 7]) (u := [1, 2, 3, 5, 6, 7])
    (c := 0x566e034065960548eac89ab637c0944eed8d9950cc11c042ea8c5640804ad1cf8d7e3ca626e44db9ecb3aba26b0437a9b313747948095330d661a04a8f2909ba536621bc4d61d5d3d9626dc4dc9e531afc8e7c095b204518a217524689ba1b32776c69f9ecb1356756426eacdd0680b37007c3c01780203e166e034059ba1374eac89ab3d9634fceed8d991374923442ea8c5640804ad1cf8d7e3ca626e44db9ecb3aba26b0437a9b313747948095330d661a04a8f2909ba536621bc4d61d5d3d9626dc4dc9e531afc8e7c095b204518a217423828661b32776c128b1be135675640a932cb0680b3700008000) (d := 0x591a81d864a60728ee88a2358760ee4eb18a9b462a2a203f2aa3166d8068d48387033d9628c45179e533baa28903fba92e14647b280d1336d66da0688f650a32518a1fdcd6f8a233ca628bc5189ecb0e06a41c2ab2cf654621f9454423152a1e758c4879e53144677440e5325303b0c8d40c6bc017802063591a81d864a60728ee88a233ca6243ceb1950f462a2a203f2aa3159ec155948387033d9628c45179e5314466b7c3fba8c514647b280d1336d66da0688f650a32525c1fdc5121dd53ca628bc5189ecb0e06a41c0d1b36c54621f9454423151536758c1dcac3b144677440e5325303b0c8d40008000)
  · exact fun i => (getRow db77 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block77 := readRow row77 0xbb35c7cb5cbcb56bb39a6e9f17b356e6b71abae5e39f2bcba96e57cb95e9772aee3ba9d971d9d9f1b8f8d6e9ecdc7a3a9d793f31db8ddab5a76e37a3cb717c6e756e5e9d4f935f1dcd9733c5e673e8f6c6f53b3a9e9d793ccea7c3eab5d57976b4daccfcb5b2dc3e573b99eaaf4d97975ace67a3dab6b4fab3a6d3da9ea3d5d579ab9b5ad95d9b5ccee9799e66ced5cd5d3cd5e3cced 0x7b17cbc9dc7ca763f1bae6b71bb2d6769f1e3a75ab8f63e9b9ea75cd97a9d729eb39e9b978dd5975aaf1d678ee5e6a7e8f71bb32de8f9ad5a5ed36e3c7793d4ee56b5abc6f175795d99f17ccf65bc9f2ccf93e3aae9b753c6eb3d36e37c57366f0fa9ced95f0fcb6d67b1baacf8d9d973aae6db39e96e4f3a3e673ce8fa79dc5f1ad9d5ab979da5e4ed95d9b678fc5d55e3e95d3d8ee 9 (by decide +kernel)
def db78 := db77.push block77

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row78 : Cert := ⟨((237,492),9), by
  apply derive (db := fun i => (getRow db78 i).val) (l := [0, 2, 3, 5, 6, 7]) (u := [2, 3, 5, 6, 7, 8])
    (c := 0x58eb816065e00548eac89ab655c094542e048352d411c07fa22b158fc0c891cf8b2b3ca623244db9ecb3aba22f0437a8c313746c98095321d643a04a97680160518621bcf7789ab3d9626dd3c6848316568e7c4bd22b145623fd12468b2b0906a17069f9ecb13567564340a8c302c0c75c0f4b21d643a07a58eb816051861a04eac89ab3d9634fd42e0483165692347fa22b1456225e91cf8b2b09069e344db9ecb13567bbc437a8c302c0bb40095321d643a04a8d9309ba518621bc45e1d5d3d9626dc4649e5316568e7c1912c7e45623fd0238296a0906a170128b2ae135675640a932f002c0c75c0008000) (d := 0x60d080015c3a076191a80ef5bc0072992980ef3ba2288cee88c0251860ee561d868c3ac62a6ceb1895c46462a2118a895c0fe6a8c43f2aa315bc0068d9b600ef520e1c0d483849b364c28c4f658fea145e794c517a323364c2890eea8fea0feea4b83fba92e16567b285191eca01decdb40d136556caa06899b680ef3d9428c8f650b2b525c1fdd49707f71fd477545121b26464628bcf298a2f1fd47b2c5189b260936a41c381a90701decdb00d1ade054621f9551887f312b88c54544232312b8758c54d9d630d18b0ec1dca8c3180477445119dd101dec94c0e52de001dec8d40ec2e1d000306840008000)
  · exact fun i => (getRow db78 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block78 := readRow row78 0xbb35c7cb5cbcb56bb39a6e9f17b356e6b71abae5e39f2bcba96e57cb95e9772aee3ba9d971d9d9f1b8f8d6e9ecdc7a3a9d793f31db8ddab5a76e37a3cb717c6e756e5e9d4f935f1dcd9733c5e673e8f6c6f53b3a9e9d793ccea7c3eab5d57976b4daccfcb5b2dc3e573b99eaaf4d97975ace67a3dab6b4fab3a6d3da9ea3d5d579ab9b5ad95d9b5ccee9799e66ced5cd5d3cd5e3cced 0x3b95e3e95d3da5e3b59e769793f25766d75b3a6da78f33cdad7a5dc99db95f28fa3dab9d74db5973acf2d66ced5ceb3b8df17b30fa9dba9da57c3eabe3753e4f656adadccf335755e9b793c6ee57caf2c5f17abb8e99f1bd4eabe37a3dc57567b2de8cee97b4dc7756bb39aa9f1dd5979b8e75e3ba9ea4f6a7b653eaceabb5cd71b9b95e99db9adc4fcb59da6eaec7c57cbc9dc7c9ec 9 (by decide +kernel)
def db79 := db78.push block78

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row79 : Cert := ⟨((127,1012),10), by
  apply derive (db := fun i => (getRow db79 i).val) (l := [0, 1, 2, 3, 4, 5, 6]) (u := [2, 4, 5, 6, 7, 8, 9])
    (c := 0x60f480017bbe09457e684707bb009157e204875da418017e7847072620c896f20332530022f17e38470532c229570004871afa9ea4d1e23a17b9608cd71183325d841a157e884705f6819d96f884874f7225553bc0c15474271a4ea71c6938bc7564e2f1b26365c7518e259b1b0664b75443e29a75d8a0c316ea8332530022c57e68470364c7178eac9c5e38d27538e34a3a1534e22796f68332473068ed3c58d95473e7178e259b1b0664b88c443a9a7534e224170783321b189e78d20239f364c7178e25a3980664b79044529a7474271a4e259c69090ebf1044d299638967518e259b1b0664b75417b2ec55d8a0bd96ea83323636712cea31c4b532c22697e2048738d2712ce34a3a1534e22296f203324730712ce2f1b26473e69013cf0d8c0664b83c44829a7534e221d71183323636712ce2f239f1b2a9e2cd1da3980664b7b444f29a7474271a4ea71c6938bc7564e2f1b2608e0bf34458a9800664b7541862ec5534e21f16ea83323636712cea31b2e364c7178eac9c5e38d27538e34a3a1182a9de04aaa7b9090eb7c433b2fb408e0bf44342aec20664b88c119bdcb474268f13d48d7d090eb800452a99608e0bf1c45e29800664b790191393108e0bf3c3002ed2090ebf10122bdd808e0bf34128bddf000307a40008000) (d := 0x6323000172620efdc9885a172620ee1c98868e543e2559c9886865f680ea97d0049a4f72251d6de84874f4624cd6e784701650a0d459428357b960731ee580df526c293170f05a1473c744549f095e47ea7bbd4fc095e4f7238357d0076f365c7b3940e8c2d1480a504f5aa3a110ccb83c2b6ae0f7bac06e5eeb00df474274394a08e10526c2909705068e480e6a3150708b44f46381176806f71464a4f8f55239e36627ae14178c2410ccb88c247ae235d8a126176284983ca477e4f291b313d6e7af4f5b9b2e472c7af46faa78c1192a87cd93229f1464a4f8519293e1480a504520294110ccb88c0d13dde7bbc06897118866528229014a08a40527c28c949f0a32453e6c9950f88c94f1837d4f5ea396365c7adcf5e9eb736627948efc9e520930bb1424c2ec55c46123d71188661848a0bcf5c1b31473c7aa949f0a320deebb4070227a31168a838d4624070d1cb82852129361c20a504e8723a101bef7580dcbdd65c1e15b5707886647427ad54a08a40185aa074f671b2e0edebe80706a7b912bca7e0f77a3f512bca4f8e88a39e0b42b878526293601bef72c0e63dcb506a2ca141a8b2808e0b73c499a7a3090eb6f44a3a7b90934be801d52fb40d0ce4c44ab2a1f0d1ce4c41dc39310b42e4c41dfb931000319180008000)
  · exact fun i => (getRow db79 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block79 := readRow row79 0xfd3bcfd3f4fabb6ef37aef3f4fabf4fabd9edbb5dbbb6deaf9ef37afd3eaf67bcfabd9f1fb5dbbb5daeddedb6ebe5e7edb7abe7bcfabd9f1f7af67c78ffb5daedded76bb6dd7dbadd79d3fedb6ebe5e7debd9f1e3fbe7c78ffb5daedb75f6bb6dcf2fedd75d3fdbadd79d3fbe7c78fde78ff6bb6dcf2fedb73c7f75cbfb75d74fde78fd3fb6dcf1fdcf1fcbf75cbf4fdcf1fc7f2fc7f 0x1fdcf1fc7f2fedb73dd773c7f2fc7f2fd3fb6f6bb76db75de773dd71fcbf4fdcf2fd3f8ff6bb776bed76eb6edd79ef9b6dd779dcf2fd3f8fdd74fe3ff1f6bed76edafb5edb7ab776ebe7d9b6edd79ef975d3f8ffc779e3ff1f6bed7b6debb5edbbcfab6edebd9b776ebe7d979e3ff1ef9f1fb5edbbcfabb6ef3f4debeadbb7af66f9f1fd9edbbcfd3bcfd3eadebeaf67bcfd3f4fabf4 10 (by decide +kernel)
def db80 := db79.push block79

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row80 : Cert := ⟨((223,894),10), by
  apply derive (db := fun i => (getRow db80 i).val) (l := [0, 1, 2, 3, 4, 6, 7]) (u := [1, 2, 3, 4, 5, 6, 8, 9])
    (c := 0x615280015d580cc97e683f85f980cd576e051a418a71d4d949e4079da050a14c80014f94269d7e383f84f4426557e4886d36347adcd1e1d5e5f980c8d7e185fa360e717cd201eca54ba22d53d188ca10dac400445298050b64061770086d11b4a150d919d5e3a8e75193c60e760680cad443e29807bbe081e152800150f426457e683f850a8354d76e051a1ceca16cd949e4079da0509880086d4f94269d3c588bb4f442654e2f9b071194a16c443a85b4f4626017e185fa360e717cd201eca3abc7b913d188ca10dac40044529804f704060e3aa0c511b4a15044d28543482751844ea87a0680cad417b36866d0c0bd995a834050f42274ea31a4150a8226942a08da418a71d480c27b853002229880086d11949e8cf721d5e3d946900e2f9b070bf4bf0c4c027a350b6221d42d88ca360e717c4caa7a211769e2c4d3a7ca10dac4000a13ced3c806ca542d8e760a34bb706a9a85407f0bf344c8a87a00030a94103bddf530021f195a83401cec9e30ea31d473abc6c8d42a08da10dabb8080c285b53002229880086d11949e8c45aaa5d3d946900e2f9b070bf4bf0c191afcc3abc68f0f5b9b1a10dabf244caa7a207f0bf1c4d3a7ca00030a640a13ced3c806ca4e3aa0c50a34bb7019aafcc07f0bf341992eac00030a940008000) (d := 0x5c0203c16cea0efdac286917bb20a417ca849a507e28dcd841c1d6d0c0ee575606905120257113c1a413d6a73fcf5a9edf46f07b3823eaedd7bbe06b9c02059b3d94743974b077e5f941d2170e849a3c9c8e60f272398512028e1756066847166a2d16b1a413a9691b4ea5a46d46f08e603d32edd7bbe09edb3105fa48da7415cd6886a5f98196d7ca849a361077a8d841dea59942891cde0651471669e113c1a413d6a7b28f5a9eca3bc87b2823eaedd7bbe06b970505fa3abc7414eaf1ee55f981d2142008ca35008e60517a845508a2890f5b9c1a47166a2c3682fca34d491b4520283f3a0c8e600cbbde17bc2065d74b085b4f94290174b085b5f941b41718049a3cc27adcf309eb750f228bd75606551194a1011621a413ac27578eb09d5e0bf4b82820e2edd5d2c11f574b085b3d947ad574b077e35e289e17bf849a1448b328d78a3983bd46c2175606680934be54dcd1b0810d4e6b4f15246d0bf4d9882f338386ce81e99b3485fa48da752d61692ba3cc28b59718049a1470b290f309dea47307939cde06510934b8751621e4e2580b078eb09eca0b36e01020e36865dba11f56e705fa3c807ad4f201eb5348289e141708ca1432b32850cacca360e6c20d839b080934be542fc2fca0a34d61451729800a34e0101353ddf7bbe09a9c02051a530028b9ac2851a5f9417e17ca849a36106c1cd841b07599428656650a191194a0b913c1a413d6a7900f5a9e400bf4b73823eaedd6d0c1071c02059b3d94758560f12c03c9c8b1170e849a0ca2e6f0f2723983bd479856520a380934b8c116b1e612574b0b4ea5a46d0bf4d9a43d3367470701799b3105fa48da78a9cd6886a36106e697ca849a0cd0bab0d841dea47306bc56650a240934bdfd13c1af10efcba58f5a9eca10b6ba5823eae965dba107170505fa3abc7584eaf1d6134828b1142008ca0caabab0517a8793d6e7984f5b9e610934b8c03682fca10b6ba5852027ca10b6ba580cbbde17bc2065d1cc1d06507e29012369a6a5f941b40d45a38b38347adc5122845508a28bd1cc1a801194a1003a42fcc3dca7578e829d5e0bf4b8280d73ddf5dba11f4f651de43d947ad4f651eb5348289e0d3c238b0ca2e6f05122cca3bd46c20ef51b080934be5432dafcc10d4e6b4e82a46d0bf4d98813dbddf5dba1e991cc237848da752d2369d4b34828b58d45a38b0cd0bab051c2890473079391cc1e4e0934b8743a42fca0efcba58e871eca0b36e0100d73ddf5dba11f4f6723783dbe7ad4e7f9eb5348289e04ae28900d20bab01dcb686383a6c2051ba83f0934be541483dd90d22d6141dfb6750782e0100008000)
  · exact fun i => (getRow db80 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block80 := readRow row80 0xfe3f8f9bf8fe3e6fe3f8cfbd5f9be6fe3f8cfbd5f9be6fe3f8af73ef57cbf573ef9bf8f9abdcfbd5f2fd5cfbe6fe3e66de7baf6bdf2fcbf573ef57e6cf9b79eebdaf7cbf2fd5cfbd5f9b3e6dd6f9edb79efcbf2ebdaf7d5cf9b75be7b6de7bf2fcbaf6bdf573e5bcdf5bdb79efcb9edb7af56f37d6f6de7bf2e7b6debd37cdf5bd6f9edb737cdf5bd6f9edb737cdf5bcdf37d6f37cdf 0x7ddbfbf5f77bebf6fd7ff777ebeefd7bddff5f3f9febf5fcfffbbdbdfbbedefddbeddfb7fe7f3f3fcfe7ff5e7f3fcfffebf6fafeeefbbddbfdbdeedfb7ff9f9fcff9f3fafd7ff3e7f3fddffebfcfd7ebfdbbdedf6ffaf6fb7ff9fe7d7f6fe7afdbf7bfcf5fddfff3fcfd77bfd7b7edfebdbff9febddbefd76fdf7f6defff3f6ef7f5edf7bfebeebf7dd7defbfdbbeef7eedfafdefb7e 10 (by decide +kernel)
def db81 := db80.push block80

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row81 : Cert := ⟨((127,1012),11), by
  apply derive (db := fun i => (getRow db81 i).val) (l := [0, 1, 2, 3, 4, 5, 6]) (u := [2, 4, 5, 6, 7, 8, 9])
    (c := 0x60f4815284fa09457e68d95851209157e20d8c79e218017e78c157bbc0c896f208c95dba22f17e38d955da822957000d8c36509ea4d1e29a7851208cd7118d7d79e21a157e88d9579e219d96f88d8c618225553bc23a1534e71a4ea7285450b67564e2f299650d07518e25a9801168b75443e2ec57bac0c316ea88b45f8622c57e68d95532c7178eaca85b50a87538e34a9a7726222796f688c9530068ed3c59b26532c7178e25a85b1afab88c443aec55d8a22417078d7d36369e78d20299650d07178e25a9801192b7904453931534e71a4e25a8541b18bf1044d2fb450d07518e25a980113ab75417b3dcb7b960bd96ea889d5300712cea328685f6822697e20d8c50a8712ce34a9a7726222296f208c95300712ce2f2868532c69013cf1b1b1afab83c4482ec55d8a221d7118d7d50b6712ce2f2996364c9e2cd1da9801192b7b444f3931534e71a4ea7285450b67564e2f29961b2abf34458afc31168b7541863dd65d8a21f16ea88b45300712cea32868532c7178eaca85b50a87538e34a9a747429de04aab0c11b18b7c433b3cf11b2abf44342bcf11afab88c119c289534e68f13d49b281b18b800452aed41b2abf1c45e2edd1192b7901913dde182abf3c3003cf11b18bf10122c2891b2abf34128c27d02a507a40008000) (d := 0x632300df7bb00efdc9889617bbe0ee1c98895e72622559c98895e79e20ea97d009555f68251d6de8c2d5f8624cd6e78c243f90a0d4594301988d00731ee5868a5da8293170f089d527c744549f1ef1526c7bbd4fc20d15f6838357d009554f727b3940e9b313d6aa504f5aa9411de6b83c2b6bc4988de06e5eeb067e528274394a09eee5dba290970508b4526c6a315071b2e5da0381176809553d54a4f8f55293e4f467ae14179b2e1de6b88c247bc49789212617628c30526c77e4f29278c526c7af4f5ba779526c7af46faaedb364ca87cd932a1f3502a4f8519347a34d4a504520346e1de6b88c0d1447188e206897118ef368dc29014a09a6a68f428c949f1a81543e6c9950f9b265db637d4f5ea9364ef27adcf5ea9364f187948efca9361860bb1424c3c497892123d7118ef3365ca0bcf5c27a3527c7aa949f1eaa12aabb407022ed0365ca838d4629361168b8285212edd3ddca504e8729410cfcf7580dcc46f789215b57078ef352827ad54a09eb53662a074f6727b912aabe80706afb441a2a7e0f77a9363de2a4f8e88a93e113ab8785262ed40d14f72c0e6446860322ca141a9fc81848b73c499afc3185ab6f44a3afb412aabe801d53cf112bce4c44ab393112bce4c41dc3ddf12c2e4c41dfbdd801bf19180008000)
  · exact fun i => (getRow db81 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block81 := readRow row81 0xfd3bcfd3f4fabb6ef37aef3f4fabf4fabd9edbb5dbbb6deaf9ef37afd3eaf67bcfabd9f1fb5dbbb5daeddedb6ebe5e7edb7abe7bcfabd9f1f7af67c78ffb5daedded76bb6dd7dbadd79d3fedb6ebe5e7debd9f1e3fbe7c78ffb5daedb75f6bb6dcf2fedd75d3fdbadd79d3fbe7c78fde78ff6bb6dcf2fedb73c7f75cbfb75d74fde78fd3fb6dcf1fdcf1fcbf75cbf4fdcf1fc7f2fc7f 0x1fdcf1fc7f2fedb73dd773c7f2fc7f2fd3fb6f6bb76db75de773dd71fcbf4fdcf2fd3f8ff6bb776bed76eb6edd79ef9b6dd779dcf2fd3f8fdd74fe3ff1f6bed76edafb5edb7ab776ebe7d9b6edd79ef975d3f8ffc779e3ff1f6bed7b6debb5edbbcfab6edebd9b776ebe7d979e3ff1ef9f1fb5edbbcfabb6ef3f4debeadbb7af66f9f1fd9edbbcfd3bcfd3eadebeaf67bcfd3f4fabf4 11 (by decide +kernel)
def db82 := db81.push block81

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row82 : Cert := ⟨((255,1022),12), by
  apply derive (db := fun i => (getRow db82 i).val) (l := [0, 1, 2, 3, 4, 5, 6, 7]) (u := [1, 2, 3, 4, 5, 6, 7, 8, 9])
    (c := 0x6670800185c00cca0f4840b964c0946152848379da36557e6a2b194220cd615b851a640071d57e21d717bb22342135848352d4a69d7e7a2b1941a0c8a238849b7b9423256f21ecb79da22f214c848361ae6c997e3a2b17f462295eef0b2b5d8c6c6d7001ecb4f449ea57e4a39d38e8bb14d1e2ec5921e0c8e16485fa5d64717d7119d5d79e2231e13e848350d2a6597e8a2b17f7022d61448676473ac4016f8a3985d5a68bde788955390ce6a53bc28c9644c71218f4a476362ec330ea732c6657a756586d239d38bccb1ce2f321d641e751976d9d46472ec330e25b2c63dbab8e53c627a91670fdd043e41a192360c3223783407a8022d171c9edd7bbe22c615284835d586cb97e6a2b1643a71799639c5e473ac368eacb2bd658c75398661b1748ecc7a4e2432267e802279cd49c864f949ee56f69ecb5d2c68ed880239d3734bed13c5a8c9643c71794cb2869364abb08e25aead3abab88ce2faeb20bf50b24443bfb87bac2241eeb08ca5d64717d7079d5d4f469e797e19b253d98bb50d20321e643a71797681b9a473ac400e25ae963d96b7913d1a7ca1656fe2c4453f40644c71214d3a96a362ec330e25b2c63ae2bf10e3ab2000a350adc44d41a1732c7519434296a3896c330e25b2c63482b8e444ebd40068111a017b491b92360bda23403407a80227571c9a41658c712d8661c4b52d4a1a0ea339968342226a15b851a640071d57e21d71658c712d8661b1752d4a69ce2432267e802229fc58b2b4f949e8d6f21ecb5d2c712d880239d3734bb40e2f321d643c690176a1ecc364abf0d3cf27a33abab83ce2faeb21194f7584483dd67f70221e16485fa5d64717d7119d5d5d5a712d7611b2550d2a658e2f321e51929e2d7da1b9a473ac400d1dae963d96b7b53dca7ca390ce6a444f3f40644c71218f4a476362ec330ea732c6657a756586d239d38bccb1ce2f321d4562bf34d972eac09070a94458bddf3dbab8e445a3d40068111bc186491b834221f1fba0b384f529e3171c9edd658c712d86623973a8cbb6cea3320f643a71799639c5e473ac368eacb2bd658c75398661b1748ecc7a4e24322651929de1cd49c8612aaf3c4d17aead4730b7c5880239d0ced0a2445abfb84562bf454cb2869090709f4463bcf13abab88ce2faeb20bf50b24191c90f5d8a68f17629c74473abf253d4a7a23d96b800d8daec61656f778452bfa34562bf1cd9330d709070a6445e3ced3d96b790464bdca093711c41914a0d4562bf3d4d3a96a090709ac4683dd93ae2bf10e3ab2000a350adc19aca114562bf346cabced09070a94128cb26081707a419942e0000333840008000) (d := 0x650383c192360efe40485a18ca20ee1fd6095e7f46255a0280c3185100ea9fdc89557f66251e0318c2d7bb224cd7ca9c14507ea0d4d84301988d00ee628b86907bb025719271a416e90742dd4b9eeb75327b814fc28515f6873fd7d01edf5f687b3940ea84d3d6ac6c4f5aae0046f0b83c2b6c1e995fa06e6503859b6a9a743a4a5086e7bbe2909c021b2e753277e19929b2e7f723811fdc895558caa4f99a1a39e5f9477a570e9b2e3ba2b88cee8ae237ee828e2282066875326a2d9271a4175327b757891b2e75327b75466278c5186a87dd84a32951bca4f946f293e3a96ca38ea5b55e46f0b88c3f2c4719602068e32305fa6bac741649d07f3816237d9fd6095e543ea4d5c98a32379e228c57d01b255f6877a97569b255f98794d7ca9b253610b8e4d842e397b96289228b86515da869e170f1a41527ca8add4ba325526ca4d54fc29355f687b297d01b255f687b2940ea84d3d6ac9f4f5ab54d3bc8b8e42b6c1e9979806e61bb05fa6e9e99c19c31f0f7bbe29097051b2e526ca4d550729357bb838116f01b25524ea4f9510293e5f98794d42028443500b8e4517bc4978922f5d762a1ae526cac64eeaafca526ca8acf5badeb526ca4d46fabde0524ea87cd932ddf524ea4f85193de134d4d9385203dde3a0ce6a40d14bde97bc068a50788667e8029023f988667bc228c9fd60fec5f3e6c9974b1b267bc037d5c0da396752a7add9999eb75f9477557181dd53b8cbb14ee32ec57a8028bdea00fec5088a10171a9a41752e7b2dd4b9ecb364ab781469a7a3526aa83949aa936365cb82946929363ac2ce18eb0b74f0bf50dd83e9c46f88b415b631b88666a9a7ad5fa012bc4f94a0757891b2e364abe8174b1b26526aa7e1c96a3f55456a4f9c96a39e35e2b8797bfa3f51448f72cd78aec55c726c21ea008bb364abe5571a9b08364abab57891ecb364abe8140327b94646e4c549aaa1f3dbce4c54f2a93e2574fee0f1535d60bf519182ab4468921e1f9650785fa6abc752e0cf92ba527ca379fd60fec4652ec2599823235170a331c0d9b255170a3319999b253b8cc9397181b251470fdd0ee32e395c467745fc50a24365cb8759229dd1473ccd0dd4ba32512aafee5469a8c3365ccc954692936365ce011469293625810684eb0b54d0b37281c3e9c91b83d215b61b385fa6e8e7ad59bb9eb5509aa0756e723153c80be80f202fb4524ea7e170d1b25524ea4f9510293e3482c93941729361fc2fdd050cbf745d646c217591b083828be54f32afca362ebab4d8bafb412aafee450e3fb93d98e4c4f6639314630e4c46f140b10fd1202451741a10fd1281c0c6cbde97bc063650387e8834228ba40487e881623789c98a31872627b31c989ecc7f722871fdc89555f686c5d7569b175f9479957ca9c143610bac8d842eb27ee82865fba0fe1526ca0b99271a41527ca88149f2927364ab8694fc29275f6879017d01e40462ab73940ea84d3d6acddcf5ab7470bf50d9c2b6c1e992361f4e503859b6a9a75860d092c0526ca349c021b2e526ca3499929b2e5186a34dfdc8955464aea5d9a1a39e3ba2c91570e9b2e1448fe28ee8ae235c727719fba0a38364ab8c19271dc6364acccd46628b8364ae06d46628b84646ccc1d84a3291fd8feb146f293e2575067cea5b55e0bf5283c3f2c90f88d0155a32305fa6bac78a9fdc12ba527ca795c989ede543ea4d5c98a3234f72a0197d01b253d96bc497569b253610b8d57ca9b251176f500d842e395d8a6bc5ee58a2447eabdfd70f1af1473ce4b549f2a2b47eae4b54fc2935364cba597d01b25365cbc4940ea7ca2578fd00f5ab54d10cd18dc2b6c45a88de1f4e1bb05fa6e9e75859c31d61526ca3497051b2e526ca4d550729354f46a34d6f01b253d96ea5cf65ba973482b8d542028441fd8f500517bd405d8a77197629dc63baab8c0eeaafca3d6eccccf5bba95472ce06c6fabde0364cba58d932f9f1fd8feb05193de110cd1fcc5203f4010cd283c0d14bde97bc0689cd49d067bbc2901b271a6a7bc228c949f29275bbe6c9950fa9277bc037d549aa9365bd67add515a9365f94775558ca936435cbb145ebbc49789228bd71c9a805088a100f29afcc527ca88149f2927364ab7807023ddc526aa83949aa936365cb8285213ddf3e1ece19338374f0bf50dd80dccbcc83d215b571c9de46a9a7ad593e9eb5509aa074f652fb4364abe80f652fb4526aa7e149aa936464aea5d515a93e3482b878d3c2ed40ca3145c5123dcb5c726c2171c9b08364abe54f29afcc364abab4ef52fb4364abe80518bcf14646e4c549aaa1f12bcfeb06fb40b10fe724e8e82b5d60bf519180d1cb0188e21f95711a3786abc752d9471d4b527ca37949f28de4652ec2550fa8c34f18a330f6eba99365cbc48f6eba993482c938d45ba990cd1141051c3f745c4677457119dd1365cb874ef4afca473ccd0d49f2c6512aafee47023fb9365ccc94efc3a99365ce0105213ddf10dd2528e87354d0b37281c0dccafd83d215b5707a3785c007ad58d89eb5509aa074f672fb43dbebe80e7fafb450a2a7e0f703a993dd6ea5ce85b7483482c9384ae3dd80d21145c1dcc46860326c2141aa83f3828be54499bdd9185b018c4a3bfb312aafee41d54288186301404ab3fa312bcfeb01dc46510b4320241dfc91b0783281c0008000)
  · exact fun i => (getRow db82 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block82 := readRow row82 0xff3fcfdbfcfebf6ff3faefbf5fbbf6febf9efbf5fbbf6febf9ef77efd7ebf77befbbf9f9fbddfbf5fafddefbeefe7e7edf7bbf7bdfafdbf5f7ef77e7cffb7deefdef7ebf6fd7dfbddf9f3fedf6fbedf7defdbf3ebfbf7d7cffb7dbefb7df7bf6fcfafefdf5f3fdbedf7bdbfbefcf9fdf7aff6fb7def6fefbf3e7f7debfb7ddf5fdef9fdbfb7ddf5fdef9fdbf77cff5fddf3fd7f3fcff 0x7fdffbfdff7feff7fdfff7f7fbfeff7fdfff7f7fbfeff7fdfffbfdfdffbfdffdfbfdffbffeff7f7feff7ff7eff7fefffeff7fbfefeffbfdffdfdfefff7ffbfdfeffbfbfeff7ff7f7fbffdffeffdfdffbfdfbfeffeffbf7ff7ffbff7f7feff7effbffbfefdffdfff7feff7fbfdfbffdffbfbffdffbfdfeff7efff7fefefffbfeff7fdfdffbffbfeff7fdfdffbffbfeff7feffbfdffbfe 12 (by decide +kernel)
def db83 := db82.push block82

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def row83 : Cert := ⟨((1023,1023),14), by
  apply derive (db := fun i => (getRow db83 i).val) (l := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (u := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])
    (c := 0x66e8807999a20d1e674007998b20d0267980799602237a670842e98d00cca682007996ca233e66e841f96e222ee66a040b79aa9ef60f49b8d99a20d0667a007995e223925930ac99060724e1661d8985c4761e15299c989c6721e1719d8585ea75fe13519c96bc2c4e623222b15d4eba1d7e6ae8798b20cd66828079906272625089d8894f2236a59e0ac68abc796a15b99c6904271d635c9d7c6baac4da236a2ae860275c612999c65f88ba6d7e22e9b96002342670060085e479c615b19c98ab66c5e16619c685226c5e13599c67350c49e23823a1660ac8a614b23a15d9cc89a14e22b163e2d7a57e7b40698d20c8a68d007989cc724a5069d829058721a3621d767352c4b6238a2a5950823265a988dd8aaa7b021669a3685087b2e1349a365bc8bac56f22eb196e022f266d06868600799213d19c96bc0c4ce235239d6440c89614ca39d89b06c9a1719a36851a6c9a12a1a365d7ac876153a2b1640ed7957e3b47696ee2296667067b6bcec4e222f2322860e7b3213319c65da8c872151232285086c6e13c9a365d8cc83a15822ae85087b2e11f1a365d66bac5700346b79829ea60fe9c055d20ba717e52e9c5f7cbac97df2eb263f4bac97e4aeb25bbcbb156ef2ec5641abb157de2ec55d3abb1570834766268bb14d1e430998c40c8e2ab1c9497ce23624879e749504232a2ab1e6a85c466fa16499be9054717e48d24fe8d8475b6233a4fe84ea757616e24fe5c46b935711ae4d95f8231e48a9e6b7e269f5214419c98aa06c961479b255e6abd2213e99be67f8c45a502a39f5accba0a14fa39f6ba8c879fde28c9372d0bf97e8b3fe950a22d62a41e5c89ba6c7e1441b1f78ea9f2a14799c65bc4bcea14499be6ad6c4024fb2398734ac84df2aa8c65ae4ba5a157239834770bcd6f8ae4d85e468be16f9a2f5c9cbcde1441b1f5bc4be7e1479b255bc4bce9e78a7ca535af9658ffb9a950d2fd1d876b55f50f8fd0176f354d3dc513793bc402e905a71224539c48680cc406156a4856adcc3aa160a476534ef9618f4b9a86caec331b59bb116caecb7196ebb115af0cb197543b115318fbf0ea746c98d8a75662ae1d595cb8ba561569d597344c801f2928c350b6fd0586d35657258cb1d979b65f7258da7186bb65f5319068588bb47638bd2484e2f483184c2751a1779d466bbec841fd9a8c85ccabab21609d4650d0fcd576db9a85cd2c3317493b11533f0681894346b5ad2cb198703b113cb72478e25c6c95c74b8e571d2e3937390bc17e82e39347d0b816f82e393da913413c64020533efdd0eb246c849df2480e3a48303cd3246ce3148313913248443e4b7998d20c324909c8997de231a48d9e69906071d249024ef8d907592237a4ef951022d22681ed485ea68fa1701a3e86027b761781b9c5c72b8e971cae3a96e022c648f1e5b7ac09f2615b19c968d6c4a250723977622ba4a152a39789c66cba1439b2e5accbec21351a3e6bc2c83dfd8a8c93a8d0bbd7e6b47e9062717a4909c5e68ecc45e15b248e6cbec35db4e392c6cbecbcd963b92c6acac36a16c1d7c5186f94990039a25ae4caf574aae5c5160fc48eacc6c58d92753a3281d4e7622baa215b1d4e7622cb7596e36577622dacd86636577350c7a5f2c29a75160fcd1875356e5161067d880b4063891229ce24482d9512227a26f1ee289cc6cae13d1b2b6abec3b65021d767352c7fdf2ca9ad78f29ee61439a365ad4bf0a13e1a365ae8bab61611a36345f0b7d6f6aeb1860068ee1799a3b5cb8be7a13d1b2b518cf955909b9a5517cfcfd880356b5ad4bed21439a365ad4bf09e76a7b94f16fee176ab4763cb915213c5bfb8860e717a17f1b966bcec7f1fd1a8c85ccac35d7412d66517d066988b33fc5ae8bb0a16c1a364f44feb5767b46b5ae8bab58702e5c3cd72454e25c6c55c9ab88d726ae2349fd0b717e52e23517cfe28eb6c6c249fd2468e2fc82a337d0b256f52ec53cd515593d13dcb3ce9243ce31482d39291558443cb7996f222422a59df47acc9ed22a59df4861271d247e9e6a5d8ab77a15999be84ea717e48724fe5d64befa162a4fe84ea7575fce28be614ab935707ae4d79829e7a29c1c144f98f3917e62d7468d6bb19fdfa79e346d09e57e1aec667f8bb51fdba8be338d09997d9aed45d10c879f2628c9372d0bf8d20430784c2717a4491e5c68ecbaf5fdca7b45ccac35d7682d6a346d0b8d7682d6a680ac4020c728be5186fe39899b5e05ae4ba598702e5c37450bcce25c3005d62b7921641a2f346d09a57e62de4346d0b3575fad6a346d0b8d3d1c017535afe2d896b9a93aed1b10e43482c3b052835882354d3dd913784454a89861271224501c48680cbb39fd628b06812c3aa0cc28b0534efde1893b9a85af0c33175f3b11338d0b3175f3b115af0cb199693b113751192ce25c6c95d36bf1216d9d59338d094d7e0afc4518cfe8189b35d53af91ae4e3ac821338d0add754b65f338d0b313dc3dd83b11284588d34763dc3248444d4b7784c27519f9228b05cf0c841f2328c85ccabab1968ad663b0b0b8d87739a85cd2c3319743b113b130b31882b46b7244cb198703b1138972478e25c6c96122b8e57122e3937390bc0d20c301374b0b80f74c2f53dc7134044eca88375311a0f6e46c83da724804584be849b7246ce31483138f1248417b4c6998d20bda4909c789062718a48da4db97d022c24901ed38d907b722341ba9951022762681ee385ea7ba61701ba5860269061781b9c5c72b89171cb0918d92712e48f1c4b7622c381963392268d6c4161661d897622cba18662e697350c3ba1719d855acccb457562e655190f9199082e785160fc90ea3426196ee226a4909ee168ecc46a5089d887bb09ee216619c66cbebaa615b99c6904271d635c9d7c6baac4d9fd028c65f88bf0612999c63ab30b6d7e22e9b8d92712e3259ba87622cb499632d787622bafa16619c67622baf98662d787350c49dfbc29a75161066187534095160feb1767340638912280e2443099512222a26f1eec6a9ac4125069d829058721a3621d767352c4b5fc5a9ad802e9e8e1719a365ad4bafe1669a365bc8bf321349a36345f0b216f22eb18600712e1799ba25cb8c38174b2d726bc0c4cdfc728c3517d063988034055ad4bb421719a365ad4bb4186bae654f68fee575eb4763cb92248e2f4261860e690217f1b965192f93190f2e885da8bece13319c6517cfedd76a33fc5d8cbf0e13c9a364f3cfefd763346b5ae8bf31e7227cc382914e13cf3cc15c9ab83d726b0a5517cfe70eaec27549fd0b157df2eb249fd2438e2fc275337d0acd6ef2ec53cd523f4e3a43093be9152d3da3d663be9152c4484b7996f2221e2ab1c94905a718a4879e747b969e8a2ab1e6a5d8ab7aa16499be9054717e48d24fe8d8475b5fc528be5c46bf2a16e24fe5c46b935711ae4d8d8a712e48a9e6b5cb8c381756ad7468d6bb3dfd6a7a2346d0b617612d7467f8c45a0cd28be5accba0986bae655190fe8d8fe35e7372d0bf8e2f43077f709e2e2a41e5c68ecbb55fdc278b4f72f3b57e12d6a346d0a1d7da2d6a6ad6c401f9fa8be734ac84df2aa8c6365709e97cf2e5c34770bccd1dc3005d62b7b616f9a2f346d0b09756ad74346d09f17e12d6a346d0a1d3dcbc79535af9658ffb9a93aed2811876b55f365709e8d95c4e63dc5137844f4a89905a71224539c48680cc4060cfa8b06adcc3a9f9a28b0534ef9618f4b9a86caec331b59bb116caecb7196ebb113a9d0ad97543b113a9d1940ea746c98d8a7565f8928b05cb8ba5595ead727344c801f2928c33af90b6186d35657258cb1d979b65f7258da7186bb65f491d0ad988bb47638bd2484e2f483168fcbf361779d465192fec5907b5e1347d09a97d82d66365d0a1cd9744e3472f0a957493b11472f2839894346b33930ad93e4bd603cb72478458cb705c74b8e571d2e3937390bc0f6ec301347d0b80d1f42f53da9134045a4a8849df11bceb246c849df2480e3a48303cd3246c4634bef391324841864c6996f221f24909c899062718a48d9e69906071d249024ef8d907591fba299f80409e322681ed45c72b7c21701a3e5c72bf421781b9c5c72b8e971cae3a8d92712e48f1e5b7622c3819632d6968d6c4a20d0299f7622ba498662e697350bb6df9aa8683a8d0b057562e655190fecd90835df3a8d0bbcea342619062717a4909c5e68ecc45e0d0a98c6cbec35db4e392c6cbecbcd963b92c6acac369fa0a85b5186f94990039a23ab30ab574aae5c3ab31570eacc6c58d927539f7e298c7622baa19632d787622cb7596e36577622dacd86636577350c7a5f2c29a748ed0b05875356e490b0ab5880b4063891229ce24482d805c9de226f1ee26a9abb79fa0287c6abec3b5fa3a8697352c7fdf2ca9ad4f94f3c579d2de2364b0a3d7cfade2363f0a2179bae4e345f0b7cd17c2f25c9ab7c61799a3b47310ab974b2d72518cf955909b9a5473127d9880356b337d0a2579d2de2338d0a3d3e53c75363f0a20d8fc4dd3cb9152045aca8567fcbf4617f1b965192fef190f35d4473f0a7d7412d66473f281588b33fc337d09f57a42f35364b0a3cd92c55033930a213ea3f133cd72454463cafc5c9ab88d726ae2349fd0b70eaec27549fd119ceb6c6c249fd2468e2fc82a337d0b24cdf42e23cd515584654a823ce9243c46c4be739291558191cc62861268f1762b13468ecb841762ae9d5d8abef1762b20d5d8ab779762adde5d64bf2575931fa5d64bef97592fbe5d38bf2974e2e90380b07f53d4bcc168d6b801758aeb3346d08f8f65c284455d0ac19072ec6346d09e4d8dc28446450a8990e2ed4338d0998f6643074645117989c35e70cf73338452cb7768ecbf1daf2b20745630a9d90eaebd346d0950d93428d346d0b8cd9344d8473b0a65912b220473b11a9899b5e0339309e8f3243000d0d336845e4b705d62b791758ade4346d09a4f65c284346d0b34f60455511bb2d4c464ca84454b11c5896b9a93aed1b10e43482c3b052834e4944e600f334681914c69680cbf3daf4b1f145630a719132ece47430a59914b305474311c1893b9a8338d09acd8bc291338d0b30d8bc55b33930ad8f38c2f20c0133804684b005d36bf1174dafc4338d094ceb8c301455d11b589b35d53af91ae4e3ac821338d0adcf2d455e158d2cf046d4a793b112844e4c483100f3341419acc595d0ebf35743aea74563119189cb5e1339309a8ebfc2f53b0b0b8ce43c4e333930a94ec3c2e23b130b30e49c83015932c984724af100f333d01a0ccd1371b07a53debcd50817335045dcb71083f3374467cb6500f334101994c68085d338446f4b0100f333cc1a04c5900f333a01a3ccd100f337440008000) (d := 0x66ac80f198b20efe6b000f199a20ee26b580f19512255a63484a699c00eaa6be00f197ba251e632849797d224ce62e048378baa0d61309c0598b20ee66b600f194f225725cf0b419060742e1a21e0186b477fe18e9a418ab673fe1ad9dfd86da77de0f91a416cb2c6c61f622b15c5eb83d7aaae0f99a20eb66be80f1906274424cc9e0095e2254a5da0b3e89cc7b4a1979a3e904273b63989df46c9ac6ba1faa2ae86f277a60ed9a3e5e98b88d7a62e2395102522634067886d47ba61971a4189c66a7e1a21a3e84326a7e0f99a3e7440c67e1fc232966faca8618723295cacca7a18a22b164d2d9857abb47e99c20e6a6c900f18abc742a4ca9dfa905873fa39e1dee7442c6961fca2a595f825065e5895589ba79221a299be8418794e0f899be5ad8b8e56b62e3997d024d2631060e86f07b721011a416cb0c6ae1f923256530ca76188a3258aa06aba1ad99be842a6aba0ee19be5c8aca5618fa2b164fed9757a7b3fe97de247662b06036cbec6c21f3239a86fe79520f71a3e5cb8ca5218d239a84186a8e10099be5c9cca1a19422ae8418794e0e319be5c76b8e573c33f37892a08613a9b8d5c30b8917a92e245e8cb8e97a32e3a64e4b8e97a8ae3a5accb9356b32e4d650ab9357a22e4d5c4ab93574433fe6358b934ce2438199b40e6e26f1d0c96de254244b9eec95f4250a26f1ee286b468da1a09a369054735e45125768e7477961f7a57683fa77561aa25765d36bb1574daec5950824fe44e9ee37f16a1321081a4189b06ab610b9aad5f5abf021029a3668e8c63a4c6a3275bbcb82a18ba3276c98ca59fa22941381d0dd97acb47695fa24b62681ed48aaa6a9e1081aa779daa10a10b9a3e5ad4beca1089a3669e6c5e24bf2320743aca2df66a93e5bd4b87a193232033870dad6bcaec586d466de1ab99b75d8cbebe1081aa75ad4bc9e10b9aad5ad4bec9e3ca842544afb4593bba2151c2fefd8b2b4e751e8fee173334d53cd515593f840a6905a730248f9cc068fcc5e6192a40d69ecc58a19ca3fe543efb41930ba206bbec511b95ba996bbecd519aaba995be0ccf97183a995408fdd0ee347418e7a77462721dd15da8b8761929dd17434c9e1f65293b51a6fee58a934ed7258ccfd9b5b5e77258dc518a7b5e7540906858c7b3fe39ad22a4e6b483183d276fa1b39dbe6caeca21f9da9405dbab8d219c9dbe51c0feb5731ba205dc2c51170d3a99542f06818d033f35bc2ccf98ac3a993da72298e61c7415d64bac57592eb138290da17ac2eb1338d0d616bc2eb13cb915214024098542efbf0eee47404acf22a0e7648303dc3228ce6d48313a0322a447a4bf199c20e124549d0196ee24fa4519ee1906073b245425678e8077721fba567960024b22a41e5c86da671a1ac19c686f279961b41c145d62bac9758aeb297d024a64531ed37bb0a1061971a4167e6c6824cb231f7532b86a18ea31f8ab66ada1079ab65bbcbce20f919c66cb2ca1df9ca9413b7d0d9d7aab4069062735a4549cd667fcc63e19724166bcec53db8a392c6bcecdad99fb92c69dac54a1a81df45276fb2993c3a1a5bd4ccd570eaed45250fe28ee8c73d8e82771a2ec1dc67532b8c21971dc67532cd559aa35df7532dcad8a235df7440c985f682a1f5250feb18b134f65251067d8bcb47e3981247ce60482d9602245a2ab1e6a8abc6ace1011ab369cec5964c61dee7442c9ddf68aa2579e2a0c610799be5bc4bd2a10219be5bd8b8d619d19be336f0d5d6baae3986f0670e1b599c35da8bc9a1011ab3527cfb35945ba1d526cfedd8bc34f35bc4bcf210799be5bc4bd29e3aa8315006fd0172eb3fe3da91341401bf4086fe735a1bb1c0e6cbec9d1f95a9405dbac53d7052dde526d06698c734745bd8b92a1a819be5034fcd572bb3f35bd8b8d58ac2ed43dc72274e61c73d5d8aba6d762ae9b4aed0d517a92e9b526cfc48ef2c73a4aed2288e6bc82a346d0d056b92e4d3dc5137940d3d533dd9225ce6d482d3a19137847fcbf197e224222699d7c7bbca0b22699d7c870273b24429ee25c9ab59a1959a3683fa735e44b25765c74bd1a19ea57683fa7755f922936605abb15743aec57892a05a2601b9c5088f1b17aa2dec67e6b939fa3a816337d08057a5ae4e68e8b971f9fa936347d07b979dae5c5c20ca59f622941381d0dd8ce4437f83d2735a4851ed467fcb915fa0a82c5dbac53d72c2de2337d0d6d72c2de268fac5e20c729365276fc598d5b6585bd4b8798ac2ed438350dace61c3785c72b5b21a019b7337d07c57aa2d6c337d0d15723ade2337d0d6d40dc08f544afc4d8d2ba213bdd1cf0e7f482c3bf526558be34d53ce915584814b018702730248c1cc068fcb959f9a29286902c58a0cc2928543efc018cfba205be0c5117233a99347d0d117233a995be0ccf99a53a993841174ce61c7415c46bd321a99dd1347d076d7a4af4c527cfca18d7364d3be91cc4e76c821347d0cbd718b5e7347d0d114183d603c0126658c933fe3cd322a44894bef83d276f9fce29285c00ca21f5f29405dbab8d19a4adde3bfb0d6d8b33a205dc2c5119b03a993c030d118beb3f37244ccf98ac3a9939872298e61c7416032bac574e2eb138290da0ce4c379383b0d60f38c36d3cd7152048acb0038430fc0f3247403cb722a04944b704aa7228ce6d483139e122a41b74ce199c20dba4549cf09062736a451a55396e024a24541e5b8e8079921f81c21960024562a41e6b86da79c61ac1c1d86f267261b41c145d62ba71758b0198e82730e4531cc37532c56199f392267e6c5f61a21e017532cd818a22ee17440c59a1ad9dfd5bbccd2571a2edd5280faf99442e005250fe70edf41e997de244a4549e6967fcc64a4cc9e007ac0a0c21a21a3e6bceb8c61979a3e904273b63989df46c9ac6b9f94293e5e98bd260ed9a3e3ba30d4d7a62e238e82730e2e99c207532cd2999f2df07532b91a1a21a3e7532b9198a22df07440c67df802a1f525106618b134815250fcd172b347e39812460e6043819602240a2ab1e7469aac5f24ca9dfa905873fa39e1dee7442c695f89aa25811ea06e1ad99be5bc4b91e1a299be5ad8bd520f899be336f0d016b62e3986f0730e1b59c1a5da8c56170f2dea6cb0c6adf8b293b526d06398bc347d5bc4b9621ad99be5bc4b9618a7aedd5058fd05722b3fe3da92428e6b41e986fe67221bb1c0e5282fb1194b2e105cb8bcee0f71a3e526cfcfd72e34745c9cbd2e10099be502cfd1d72733f35bd8bd51e3628443739130140b3c495d8aba1d762b02d526cfc90eeac1fd4aed0cf57a32e3a4aed2258e6bc1fd346d0cad6b32e4d3dc52214e7643813af9134d4163dde3af9134c4844bf197e223fe26f1d0c905a736a44b9eec7aa6a06a26f1ee25c9ab5ca1a09a369054735e45125768e747795f8929365d36bd4a1aa25765d36bb1574daec58e7a730e44e9ee35da8c56171aadec67e6b95df9aa81a337d0d417252dec68e8c63a0cd29365bbcb8298a7aedd5280fcad93a365f381d0dd8e6b437f7e80a00e2681ed467fcb975fa028035062f1d57a52de2337d083d79e2de269e6c5e1fdba936743aca2df66a93e356708097932ed433870dacce1c3785c72b5d61ab99b7337d0ce971aadec337d08117a52de2337d083d418bcf1544afb4593bba213bdd26318b2b4e735670808d59c55e3cd5155848b4b01905a730248f9cc068fcc5e60cfa92869ecc589fd62928543efb41930ba206bbec511b95ba996bbecd519aaba993b8d0cb97183a993b8d1760ee347418e7a7745fc529285da8b87599aadea7434c9e1f65293b3be90d418a934ed7258ccfd9b5b5e77258dc518a7b5e7482d0cb98c7b3fe39ad22a4e6b4831680cbd561b39dbe5282fce5943b659338d07c979c2dde356d083cd5b455b463f0c7570d3a99463f26598d033f334830cb9420bdd83da72298494cbe85d64bac57592eb138290da0f32c379338d0d60ce3436d3cb915204964b004acf0fdceee47404acf22a0e7648303dc3228c49f4b773a0322a41c24ce197e223d24549d019062736a4519ee1906073b245425678e807771f7e2a178130a0122a41e5c5d62b5e21ac19c65d62bd621b41c145d62bac9758aeb28e82730e4531ed37532c56199f2de167e6c6820d02a177532b8698a22ee17440b98dfd6a8e03b7d0ce571a2edd5280fced94436573b7d0d9cedf41e99062735a4549cd667fcc63e0d0aa046bcec53db8a392c6bcecdad99fb92c69dac549fdca8d35276fb2993c3a1a3ba30c9570eaed43ba31390ee8c73d8e827719fba2a047532b8c199f2df07532cd559aa35df7532dcad8a235df7440c985f682a1f47fd0ce58b134f6481b0c958bcb47e3981247ce60482d814c9fc22ab1e6a69aab999fdc28f469cec595fdfa8e17442c9ddf68aa255084f1e57d92d6a355b085d793ad6a354f08417d7aec6336f0d5ccdbc36a5d8ab5e61b599c346410c9970f2dea527cfb35945ba1d464125f98bc34f3346d08457d92d6a347d085d4213ced354f0840d53c5553da91340496cafd68ecbd661bb1c0e5282fd1194b364c464f0c5d7052dde464f26358c73474346d08157e02fad355b085cd56c4d8348308414263f8b3dc7227449fca845d8aba6d762ae9b4aed0d50eeac1fd4aed0fbcef2c73a4aed2288e6bc82a346d0d04d1b435a3dc513784a14afa3dd9225c4a84b6f3a1913781cdccda87026711726b1ac67fcba21726ae255c9abd11726b2855c9ab599726ad665c74bd4571d32725c74bd1971d2f465c48bd497122e18371b09d5410bc4967e6b9e171cae3b337d0718f29c20c455d0ca19432e4e337d0804d51c20c47350c6994a2e5c347d07b8f2a437f47350f998d8365f0c07315848ecbef67fcbd3db2eb27f45630c7d94aae45337d0770d574215337d0d6cd574550464b0c4594eb298464b0fc98d5b65834830808f6e43780c1d318849a4be85c72b5b171cad6c337d07c4f29c20c337d0d14f2444dd12ab2f2c4a0cafc454b0fe58d2ba213bdd1cf0e7f482c3bf52654e85455e01e336481cd4ce168fcbd5db30b26945630c5194f2e5646530c39950b37d46530fe18cfba20347d07ccd4fc219347d0d10d4fc4e334830cb8f74c36a0cf131a04a44a885c46bd31711af4c347d076cef4c379455d0fd58d7364d3be91cc4e76c821347d0cbcf6944e6167d2ed04a94af13c012664e88483101e335f41d6ccd15c1ebd55707ae2f45630fb18d8b659348307c8efbc36d3bfb0d6ce7fc55b34830c74effc35a3c030d10e85c83016832e784ae4a7901e335b01dccc59380b098541abc5d09073170499cbe9092f31944a3cbdd01e335f01d54ce0094d31a44ab4a8901e335ac1dc4cd101e335801dfcc5901e335640008000)
  · exact fun i => (getRow db83 i).property
  · unfold fits sub; decide
  · decide +kernel
  · decide +kernel⟩
def block83 := readRow row83 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 14 (by decide +kernel)
def db84 := db83.push block83

def input (j : Fin 10) (i : Fin 5) : Bool := (col i)[j.val]

theorem correspondence (f : DMFormula 5) (j : Fin 10) :
    (value f).1[j.val] = !f.eval (input j) ∧
    (value f).2[j.val] = f.eval (fun i => !input j i) := by
  induction f with
  | lit i b => cases b <;> simp [value, DMFormula.eval, input]
  | and f g ih jh => simp [value, DMFormula.eval, ih, jh]
  | or f g ih jh => simp [value, DMFormula.eval, ih, jh]

theorem weight (j : Fin 10) :
    (Finset.univ.filter (fun i : Fin 5 => input j i = true)).card = 2 ∧
    (Finset.univ.filter (fun i : Fin 5 => (!input j i) = true)).card = 3 := by
  revert j
  decide

theorem finish (f : DMFormula 5)
    (h : ∀ j : Fin 10, f.eval (input j) = false ∧ f.eval (fun i => !input j i) = true) :
    14 ≤ f.leaves := by
  apply (show Bound (1023,1023) 14 from row83.property) f
  constructor <;> apply bitSub.mpr <;> intro j _
  · rw [(correspondence f j).1, (h j).1]; rfl
  · rw [(correspondence f j).2, (h j).2]

end PEqualNP.Outside.L_clb_576


theorem PEqualNP.Outside.L_clb_576 : ∀ φ : PEqualNP.MetaComplexity.DMFormula 5, φ.leaves ≤ 13 →
  ∃ x : Fin 5 → Bool, 1 ≤ (Finset.univ.filter (fun i : Fin 5 => x i = true)).card ∧
    (Finset.univ.filter (fun i : Fin 5 => x i = true)).card ≤ 3 ∧
    ¬ (φ.eval x = true ↔ 3 ≤ (Finset.univ.filter (fun i : Fin 5 => x i = true)).card) := by
  intro φ hφ
  by_contra! h
  have hbig := L_clb_576.finish φ (fun j => by
    obtain ⟨h2,h3⟩ := L_clb_576.weight j
    have ha := h (L_clb_576.input j) (by omega) (by omega)
    have hb := h (fun i => !L_clb_576.input j i) (by omega) (by omega)
    rw [h2] at ha
    rw [h3] at hb
    simp_all)
  omega
