import Mathlib.Data.Nat.Dist
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25763

private abbrev Col := Fin 3 × Fin 3 × Fin 3

private def upright (v : Col) : Bool :=
  v.1 != v.2.1 && v.2.1 != v.2.2

private def shape (v : Col) : Bool := v.1 != v.2.2

private def across (d e : ℕ) (l r : Col) : Bool :=
  l.1 != r.1 && l.2.1 != r.2.1 && l.2.2 != r.2.2 &&
  (d != 1 || l.1 != r.2.1) && (d != 2 || r.1 != l.2.1) &&
  (e != 1 || l.2.1 != r.2.2) && (e != 2 || r.2.1 != l.2.2)

private def fixedBits (d : ℕ) (m a : Bool) : Prop :=
  (d = 1 → m = true ∧ a = false) ∧ (d = 2 → m = false ∧ a = true)

private def usable (d e : ℕ) (p u q w : Bool) : Prop :=
  (d = 0 → e ≠ 0 → p = true ∨ u = true) ∧
  (e = 0 → d ≠ 0 → q = true ∨ w = true)

private def allowed (d e : ℕ) (l r : Bool) : Bool :=
  if d = 0 ∧ e = 0 then true
  else if d ≠ 0 ∧ e ≠ 0 then (l == r && r == (d == e))
  else if d = 1 ∨ e = 2 then l || !r else !l || r

private theorem tableBits : ∀ (d e : Fin 3) (p u q w : Bool),
    fixedBits d p u → fixedBits e q w → usable d e p u q w →
    allowed d e (u != q) (p != w) = true := by
  intro d e
  fin_cases d <;> fin_cases e <;> simp [Bool.forall_bool, fixedBits, usable, allowed]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem tableColors : ∀ (d e : Fin 3) (r : Col) (b : Bool),
    upright r = true → allowed d e b (shape r) = true →
    ∃ l : Col, upright l = true ∧ shape l = b ∧ across d e l r = true := by
  decide

private theorem swapBits : ∀ a b c d : Bool,
    (a != b) = (c != d) → (a != d) = (c != b) := by decide

private def valAt (C M i j : ℕ) := M.testBit (i*C+j)

private def lbit (C M A j : ℕ) := valAt C A 0 j != valAt C M 1 j

private def rbit (C M A j : ℕ) := valAt C M 0 j != valAt C A 1 j

private theorem uniqueBits {d : ℕ} {p u q w : Bool}
    (h : fixedBits d p u) (h' : fixedBits d q w) (hd : d = 1 ∨ d = 2) :
    p = q ∧ u = w := by
  rcases hd with hd | hd
  · obtain ⟨rfl,rfl⟩ := h.1 hd
    exact ⟨(h'.1 hd).1.symm,(h'.1 hd).2.symm⟩
  · obtain ⟨rfl,rfl⟩ := h.2 hd
    exact ⟨(h'.2 hd).1.symm,(h'.2 hd).2.symm⟩

private theorem selectMark {C : ℕ} {D : ℕ → ℕ → ℕ} {P : ℕ → ℕ → Prop}
    (limit : ∀ i j, i < 2 → j+1 < C → D i j ≤ 2)
    (fixed : ∀ M A, P M A → ∀ i j, i < 2 → j+1 < C →
      fixedBits (D i j) (valAt C M i j) (valAt C A i j))
    (repair : ∀ M A, P M A → ∀ i j, i < 2 → j+1 < C → D i j = 0 →
      valAt C M i j = false → valAt C A i j = false → ∀ b : Bool,
      ∃ N B, P N B ∧ valAt C N i j = b ∧ valAt C B i j = !b)
    (M A j : ℕ) (h : P M A) (hj : j+1 < C) :
    ∃ N B, P N B ∧ rbit C N B j = rbit C M A j ∧
        allowed (D 0 j) (D 1 j) (lbit C N B j) (rbit C N B j) = true := by
  have h₀ := limit 0 j (by decide) hj
  have h₁ := limit 1 j (by decide) hj
  have finish (N B : ℕ) (hn : P N B)
      (hu : usable (D 0 j) (D 1 j) (valAt C N 0 j) (valAt C B 0 j)
        (valAt C N 1 j) (valAt C B 1 j)) :
      allowed (D 0 j) (D 1 j) (lbit C N B j) (rbit C N B j) = true :=
    tableBits ⟨_,by omega⟩ ⟨_,by omega⟩ _ _ _ _
      (fixed N B hn 0 j (by decide) hj) (fixed N B hn 1 j (by decide) hj) hu
  by_cases bad₀ : D 0 j = 0 ∧ D 1 j ≠ 0 ∧
      valAt C M 0 j = false ∧ valAt C A 0 j = false
  · obtain ⟨d,e,p,u⟩ := bad₀
    obtain ⟨N,B,hn,p',u'⟩ := repair M A h 0 j (by decide) hj d p u false
    have he := uniqueBits (fixed N B hn 1 j (by decide) hj)
      (fixed M A h 1 j (by decide) hj) (by omega)
    refine ⟨N,B,hn,by simp only [rbit, p', p, he.2],finish N B hn ?_⟩
    exact ⟨fun _ _ => Or.inr u',fun hd _ => (e hd).elim⟩
  by_cases bad₁ : D 1 j = 0 ∧ D 0 j ≠ 0 ∧
      valAt C M 1 j = false ∧ valAt C A 1 j = false
  · obtain ⟨e,d,q,w⟩ := bad₁
    obtain ⟨N,B,hn,q',w'⟩ := repair M A h 1 j (by decide) hj e q w true
    have hd := uniqueBits (fixed N B hn 0 j (by decide) hj)
      (fixed M A h 0 j (by decide) hj) (by omega)
    refine ⟨N,B,hn,by simp only [rbit, w', w, hd.1, Bool.not_true],finish N B hn ?_⟩
    exact ⟨fun he _ => (d he).elim,fun _ _ => Or.inl q'⟩
  refine ⟨M,A,h,rfl,finish M A h ?_⟩
  unfold usable
  constructor
  · intro d e
    by_contra! hh
    exact bad₀ ⟨d,e,by simpa using hh.1,by simpa using hh.2⟩
  · intro e d
    by_contra! hh
    exact bad₁ ⟨e,d,by simpa using hh.1,by simpa using hh.2⟩

private def readRow (x : Col) : ℕ → Fin 3
  | 0 => x.1
  | 1 => x.2.1
  | _ => x.2.2

private theorem diffV {x : Col} (h : upright x = true) (i : ℕ) (hi : i+1 < 3) :
    readRow x i ≠ readRow x (i+1) := by
  simp [upright] at h
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  exacts [h.1,h.2]

private theorem diffH {d e : ℕ} {x y : Col} (h : across d e x y = true)
    (i : ℕ) (hi : i < 3) : readRow x i ≠ readRow y i := by
  simp [across] at h
  interval_cases i <;> simp only [readRow] <;> tauto

private theorem diffD {d e : ℕ} {x y : Col} (h : across d e x y = true)
    (i : ℕ) (hi : i+1 < 3) :
    ((if i = 0 then d else e) = 1 → readRow x i ≠ readRow y (i+1)) ∧
    ((if i = 0 then d else e) = 2 → readRow y i ≠ readRow x (i+1)) := by
  simp [across] at h
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  all_goals (simp [readRow]; tauto)

private theorem strip {C : ℕ} (hC : 2 ≤ C) (D : ℕ → ℕ → ℕ) (P : ℕ → ℕ → Prop)
    (first : ∃ M A, P M A)
    (limit : ∀ i j, i < 2 → j+1 < C → D i j ≤ 2)
    (fixed : ∀ M A, P M A → ∀ i j, i < 2 → j+1 < C →
      fixedBits (D i j) (valAt C M i j) (valAt C A i j))
    (repair : ∀ M A, P M A → ∀ i j, i < 2 → j+1 < C → D i j = 0 →
      valAt C M i j = false → valAt C A i j = false → ∀ b : Bool,
      ∃ N B, P N B ∧ valAt C N i j = b ∧ valAt C B i j = !b)
    (glue : ∀ M A, P M A → ∀ j, j+2 < C → rbit C M A j = lbit C M A (j+1)) :
    ∃ col : ℕ → ℕ → Fin 3,
      (∀ i j, i < 3 → j+1 < C → col i j ≠ col i (j+1)) ∧
      (∀ i j, i+1 < 3 → j < C → col i j ≠ col (i+1) j) ∧
      (∀ i j, i+1 < 3 → j+1 < C →
        (D i j = 1 → col i j ≠ col (i+1) (j+1)) ∧
        (D i j = 2 → col i (j+1) ≠ col (i+1) j)) := by
  let support (n : ℕ) (b : Bool) := ∀ k, n = k+1 →
    ∃ M A, P M A ∧ rbit C M A k = b
  have build (n : ℕ) (hn : n < C) (r : Col) (hr : upright r = true)
      (hs : support n (shape r)) : ∃ s : ℕ → Col, s n = r ∧
        (∀ j ≤ n, upright (s j) = true) ∧
        (∀ j < n, across (D 0 j) (D 1 j) (s j) (s (j+1)) = true) := by
    induction n generalizing r with
    | zero => exact ⟨fun _ => r,rfl,fun _ _ => hr,fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
    | succ n ih =>
      obtain ⟨M,A,h,hm⟩ := hs n rfl
      obtain ⟨N,B,hnB,he,ha⟩ := selectMark limit fixed repair M A n h hn
      rw [he,hm] at ha
      obtain ⟨l,hl,hlb,hlr⟩ := tableColors
        ⟨D 0 n,by have := limit 0 n (by decide) hn; omega⟩
        ⟨D 1 n,by have := limit 1 n (by decide) hn; omega⟩ r _ hr ha
      have hs' : support n (shape l) := by
        intro k hk
        subst n
        exact ⟨N,B,hnB,(glue N B hnB k hn).trans hlb.symm⟩
      obtain ⟨s,hsl,hv,hh⟩ := ih (by omega) l hl hs'
      refine ⟨fun t => if t = n+1 then r else s t,ite_eq_left rfl,?_,?_⟩
      · intro j hj
        dsimp only
        split
        · exact hr
        · exact hv j (by omega)
      · intro j hj
        dsimp only
        rw [ite_eq_right (by omega : j ≠ n+1)]
        by_cases heq : j = n
        · subst j
          simpa [hsl] using hlr
        · rw [ite_eq_right (by omega : j+1 ≠ n+1)]
          exact hh j (by omega)
  obtain ⟨M,A,hm⟩ := first
  let b := rbit C M A (C-2)
  let r : Col := if b then (0,1,2) else (0,1,0)
  have hr : upright r = true ∧ shape r = b := by
    cases hb : b <;> simp [r,hb,shape,upright]
  have hs : support (C-1) (shape r) := by
    intro k hk
    have he : k = C-2 := by omega
    exact ⟨M,A,hm,he ▸ hr.2.symm⟩
  obtain ⟨s,_,hv,hh⟩ := build (C-1) (by omega) r hr.1 hs
  refine ⟨fun i j => readRow (s j) i,?_,?_,?_⟩
  · intro i j hi hj
    exact diffH (hh j (by omega)) i hi
  · intro i j hi hj
    exact diffV (hv j (by omega)) i hi
  · intro i j hi hj
    have hd := diffD (hh j (by omega)) i hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact hd
    · exact hd

private def options (a : ℕ → Bool) (m w : Bool) : Prop :=
  (a 0 = true ∧ m = true ∧ w = false) ∨
  (a 1 = true ∧ m = false ∧ w = true) ∨
  (a 2 = true ∧ m = true ∧ w = true) ∨
  (a 0 = true ∧ a 1 = true ∧ a 2 = true ∧ m = false ∧ w = false)

private theorem enables {a : ℕ → Bool} {m w : Bool} (h : options a m w)
    (hm : m = false) (hw : w = false) : a 0 = true ∧ a 1 = true := by
  subst m w
  simp [options] at h
  exact ⟨h.1,h.2.1⟩

private theorem forced {t : ℕ} {m w : Bool} (ht : t = 0 ∨ t = 1)
    (h : options (fun s => decide (s = t)) m w) :
    m = decide (t = 0) ∧ w = !decide (t = 0) := by
  rcases ht with rfl | rfl <;> simpa [options] using h

private def step (a b : Fin 3) : ℤ :=
  if a = b then 0 else if (a.val + 1) % 3 = b.val then 1 else -1

private theorem residue : ∀ a b : Fin 3, ((a.val : ℤ) + step a b) % 3 = b.val := by
  decide

private theorem unitStep : ∀ a b : Fin 3, a ≠ b → |step a b| = 1 := by
  decide

private theorem square : ∀ a b c e : Fin 3, a ≠ b → a ≠ c → b ≠ e → c ≠ e →
    step a b + step b e = step a c + step c e := by
  decide

private def base (col : ℕ → ℕ → Fin 3) : ℕ → ℤ
  | 0 => (col 0 0).val
  | i + 1 => base col i + step (col i 0) (col (i + 1) 0)

private def height (col : ℕ → ℕ → Fin 3) (i : ℕ) : ℕ → ℤ
  | 0 => base col i
  | j + 1 => height col i j + step (col i j) (col i (j + 1))

private theorem advance {x : ℤ} {a b : Fin 3} (hx : x % 3 = a.val) :
    (x + step a b) % 3 = b.val := by
  have := residue a b
  omega

private theorem baseMod (col : ℕ → ℕ → Fin 3) (i : ℕ) :
    base col i % 3 = (col i 0).val := by
  induction i with
  | zero =>
    change ((col 0 0).val : ℤ) % 3 = (col 0 0).val
    have := (col 0 0).isLt
    omega
  | succ i ih => exact advance ih

private theorem heightMod (col : ℕ → ℕ → Fin 3) (i j : ℕ) :
    height col i j % 3 = (col i j).val := by
  induction j with
  | zero => exact baseMod col i
  | succ j ih => exact advance ih

private theorem vertical {R C : ℕ} {col : ℕ → ℕ → Fin 3}
    (hh : ∀ i j : ℕ, i < R → j + 1 < C → col i j ≠ col i (j + 1))
    (hv : ∀ i j : ℕ, i + 1 < R → j < C → col i j ≠ col (i + 1) j)
    (i j : ℕ) (hi : i + 1 < R) (hj : j < C) :
    height col (i + 1) j = height col i j + step (col i j) (col (i + 1) j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hs := square _ _ _ _ (hh i j (by omega) hj) (hv i j hi (by omega))
      (hv i (j + 1) hi hj) (hh (i + 1) j hi hj)
    simp only [height] at ⊢
    rw [ih (by omega)]
    omega

private theorem distinctHeight {col : ℕ → ℕ → Fin 3} {i j k l : ℕ}
    (hne : col i j ≠ col k l) : height col i j ≠ height col k l := by
  intro he
  apply hne
  apply Fin.ext
  have h₁ := heightMod col i j
  have h₂ := heightMod col k l
  omega

private theorem lineBound {N : ℕ} (g : ℕ → ℤ)
    (h : ∀ x, x + 1 < N → g (x + 1) - g x ≤ 1 ∧ g x - g (x + 1) ≤ 1)
    (a b : ℕ) (ha : a < N) (hb : b < N) :
    |g a - g b| ≤ (Nat.dist a b : ℤ) := by
  have aux (u v : ℕ) (huv : u ≤ v) (hv : v < N) :
      g u - g v ≤ (v : ℤ) - u ∧ g v - g u ≤ (v : ℤ) - u := by
    induction v with
    | zero => have hu : u = 0 := by omega
              simp [hu]
    | succ v ih =>
      by_cases he : u = v + 1
      · simp [he]
      · have hp := ih (by omega) (by omega)
        have hn := h v hv
        push_cast
        omega
  rw [abs_le]
  rcases le_total a b with hab | hba
  · have ht := aux a b hab hb
    simp [Nat.dist, Nat.sub_eq_zero_of_le hab]
    omega
  · have ht := aux b a hba ha
    simp [Nat.dist, Nat.sub_eq_zero_of_le hba]
    omega

private abbrev Field := ℕ → ℕ → ℤ

private def Fits (h f : Field) (i j : ℕ) (v : ℤ × ℤ) :=
  h i j = v.2 + v.1 * f i j ∧
  h i (j+1) = v.2 + v.1 * f i (j+1) ∧
  h (i+1) j = v.2 + v.1 * f (i+1) j ∧
  h (i+1) (j+1) = v.2 + v.1 * f (i+1) (j+1)

private theorem fitsAt {h f i j v} (hv : Fits h f i j v) {a b : ℕ}
    (ha : a ≤ 1) (hb : b ≤ 1) :
    h (i+a) (j+b) = v.2 + v.1 * f (i+a) (j+b) := by
  obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
  all_goals obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
  exacts [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2]

private def Form (d : ℕ) (a b c e : ℤ) :=
  (d = 1 → b = c ∧ a + e = 2*b ∧ |b-a| = 1) ∧
  (d = 2 → a = e ∧ b + c = 2*a ∧ |a-b| = 1)

private theorem cellFit {h f : Field} {i j : ℕ} {d : ℕ} (hd : d = 1 ∨ d = 2)
    (hf : Form d (f i j) (f i (j+1)) (f (i+1) j) (f (i+1) (j+1)))
    (ht : |h i (j+1) - h i j| = 1)
    (hl : |h (i+1) j - h i j| = 1)
    (hr : |h (i+1) (j+1) - h i (j+1)| = 1)
    (hb : |h (i+1) (j+1) - h (i+1) j| = 1)
    (hg : (d = 1 → h i j ≠ h (i+1) (j+1)) ∧ (d = 2 → h i (j+1) ≠ h (i+1) j)) :
    ∃ v : ℤ × ℤ, (v.1 = 1 ∨ v.1 = -1) ∧ Fits h f i j v := by
  rcases hd with hd' | hd'
  · obtain ⟨h₁,h₂,h₃⟩ := hf.1 hd'
    have hn := hg.1 hd'
    simp only [abs_eq_max_neg] at ht hl hr hb h₃
    by_cases hh : h i (j+1) - h i j = f i (j+1) - f i j
    · refine ⟨(1,h i j - f i j), Or.inl rfl, ?_⟩
      simp only [Fits, one_mul]; omega
    · refine ⟨(-1,h i j + f i j), Or.inr rfl, ?_⟩
      simp only [Fits, neg_one_mul]; omega
  · obtain ⟨h₁,h₂,h₃⟩ := hf.2 hd'
    have hn := hg.2 hd'
    simp only [abs_eq_max_neg] at ht hl hr hb h₃
    by_cases hh : h i (j+1) - h i j = f i (j+1) - f i j
    · refine ⟨(1,h i j - f i j), Or.inl rfl, ?_⟩
      simp only [Fits, one_mul]; omega
    · refine ⟨(-1,h i j + f i j), Or.inr rfl, ?_⟩
      simp only [Fits, neg_one_mul]; omega

private theorem agree {u v : ℤ × ℤ} {a b c d : ℤ} (hn : |b-a| = 1)
    (h₁ : a = u.2 + u.1*c) (h₂ : b = u.2 + u.1*d)
    (h₃ : a = v.2 + v.1*c) (h₄ : b = v.2 + v.1*d) : u = v := by
  have hcd : c ≠ d := by
    rintro rfl
    rw [h₁,h₂] at hn
    simp at hn
  have hz : (u.1-v.1)*(c-d) = 0 := by linarith only [h₁,h₂,h₃,h₄]
  have he := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hcd))
  exact Prod.ext he (by rw [he] at h₁; omega)

private def Adj (i j k l : ℕ) :=
  (k = i ∧ (l = j+1 ∨ j = l+1)) ∨ (l = j ∧ (k = i+1 ∨ i = k+1))

private theorem neighbors {h f : Field} {i j k l : ℕ} {u v : ℤ × ℤ}
    (hu : Fits h f i j u) (hv : Fits h f k l v) (adj : Adj i j k l)
    (ht : |h i (j+1) - h i j| = 1) (hl : |h (i+1) j - h i j| = 1)
    (hr : |h (i+1) (j+1) - h i (j+1)| = 1)
    (hb : |h (i+1) (j+1) - h (i+1) j| = 1) : u = v := by
  rcases adj with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
  · exact agree hr hu.2.1 hu.2.2.2 hv.1 hv.2.2.1
  · exact agree hl hu.1 hu.2.2.1 hv.2.1 hv.2.2.2
  · exact agree hb hu.2.2.1 hu.2.2.2 hv.1 hv.2.1
  · exact agree ht hu.1 hu.2.1 hv.2.2.1 hv.2.2.2

private theorem globalBound {R C : ℕ} (h : Field)
    (hor : ∀ i j, i < R → j+1 < C → |h i (j+1) - h i j| = 1)
    (ver : ∀ i j, i+1 < R → j < C → |h (i+1) j - h i j| = 1)
    (i j k l : ℕ) (hi : i < R) (hj : j < C) (hk : k < R) (hl : l < C) :
    |h i j - h k l| ≤ ((Nat.dist i k + Nat.dist j l : ℕ) : ℤ) := by
  have a := lineBound (fun x => h x j) (N := R) (fun x hx => by
    have := abs_le.mp (ver x j hx hj).le
    omega) i k hi hk
  have b := lineBound (h k) (N := C) (fun y hy => by
    have := abs_le.mp (hor k y hk hy).le
    omega) j l hj hl
  exact (abs_sub_le _ (h k j) _).trans (by push_cast; exact add_le_add a b)

def pack : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | n+1, b => Nat.bit (b 0) (pack n (fun j => b (j+1)))

theorem pack_lt (n : Nat) (b : Nat → Bool) : pack n b < 2^n := by
  induction n generalizing b with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.bit_lt_two_pow_succ_iff.mpr (ih _)

theorem pack_bit (n : Nat) (b : Nat → Bool) (j : Nat) (hj : j < n) :
    (pack n b).testBit j = b j := by
  induction n generalizing b j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => exact Nat.testBit_bit_zero _ _
    | succ j => exact (Nat.testBit_bit_succ _ _ _).trans (ih _ _ (by omega))

private def Pattern (d a b c e : ℕ) :=
  (d = 1 ∧ ((b = a+1 ∧ c = a+1 ∧ e = a+2) ∨
    (a = b+1 ∧ a = c+1 ∧ a = e+2))) ∨
  (d = 2 ∧ ((b = a+1 ∧ a = c+1 ∧ e = a) ∨
    (a = b+1 ∧ c = a+1 ∧ e = a)))

private theorem patternForm {d a b c e : ℕ} (hp : Pattern d a b c e) :
    (d = 1 ∨ d = 2) ∧ Form d a b c e := by
  simp only [Pattern] at hp
  simp only [Form, abs_eq_max_neg]
  omega

private theorem ring {n : ℕ} (u c : ℕ → ℕ) (z : ℕ → ℤ)
    (h : ∀ t < n, (u t : ℤ) + z ((t+1) % n) ≤ c t + z t) :
    ((List.range n).map u).sum ≤ ((List.range n).map c).sum := by
  have aux (m : ℕ) (hm : m ≤ n) :
      (((List.range m).map u).sum : ℤ) + z (m % n) ≤
      (((List.range m).map c).sum : ℤ) + z 0 := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hl : m < n := by omega
      have prev := ih hl.le
      rw [Nat.mod_eq_of_lt hl] at prev
      have next := h m hl
      simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil,
        List.sum_append, List.sum_cons, List.sum_nil, add_zero, Nat.cast_add]
      omega
  have full := aux n le_rfl
  rw [Nat.mod_self] at full
  omega

private theorem groupFits {R C N G : ℕ} (H : Field) (ff : ℕ → Field)
    (cg ci cj cp : ℕ → ℕ)
    (top : ∀ i j, i < R → j+1 < C → |H i (j+1) - H i j| = 1)
    (left : ∀ i j, i+1 < R → j < C → |H (i+1) j - H i j| = 1)
    (bounds : ∀ k < N, ci k + 1 < R ∧ cj k + 1 < C)
    (root : ∀ k < N, k < G → cg k = k)
    (par : ∀ k < N, G ≤ k → cp k < k ∧ cg (cp k) = cg k ∧
      Adj (ci k) (cj k) (ci (cp k)) (cj (cp k)))
    (cell : ∀ k < N, ∃ w : ℤ × ℤ, (w.1 = 1 ∨ w.1 = -1) ∧
      Fits H (ff (cg k)) (ci k) (cj k) w) :
    ∃ w : ℕ → ℤ × ℤ, ∀ k < N, cg k < G ∧
      ((w (cg k)).1 = 1 ∨ (w (cg k)).1 = -1) ∧
      Fits H (ff (cg k)) (ci k) (cj k) (w (cg k)) := by
  classical
  have allCells (k : ℕ) : ∃ w : ℤ × ℤ, (w.1 = 1 ∨ w.1 = -1) ∧
      (k < N → Fits H (ff (cg k)) (ci k) (cj k) w) := by
    by_cases hk : k < N
    · obtain ⟨w,hs,hw⟩ := cell k hk
      exact ⟨w,hs,fun _ => hw⟩
    · exact ⟨(1,0),Or.inl rfl,fun h => (hk h).elim⟩
  choose w sign fit using allCells
  have climb (k : ℕ) (hk : k < N) : cg k < G ∧ w k = w (cg k) := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases hkg : k < G
      · simp [root k hk hkg, hkg]
      · obtain ⟨hp,hg,ha⟩ := par k hk (by omega)
        have hpN := hp.trans hk
        obtain ⟨hlt,he⟩ := ih _ hp hpN
        rw [hg] at hlt he
        have pf := fit _ hpN
        rw [hg] at pf
        obtain ⟨hi,hj⟩ := bounds k hk
        have eq := neighbors (fit k hk) pf ha
          (top _ _ (by omega) hj) (left _ _ hi (by omega))
          (left _ _ hi hj) (top _ _ hi hj)
        exact ⟨hlt,eq.trans he⟩
  refine ⟨w,?_⟩
  intro k hk
  obtain ⟨hb,he⟩ := climb k hk
  exact ⟨hb,sign _,he ▸ fit k hk⟩

private theorem signedDiff {s o x y : ℤ} {a b : ℕ} {v : Bool}
    (hs : s = 1 ∨ s = -1) (hb : v = decide (s = -1))
    (hx : x = o + s * a) (hy : y = o + s * b) :
    ((if v = true then b else a : ℕ) : ℤ) - (if v = true then a else b : ℕ) = x-y := by
  rcases hs with rfl | rfl <;> subst v <;> norm_num at hx hy ⊢ <;> omega

private theorem linkBound {a b c d : ℕ} {x y z : ℤ}
    (diff : (a : ℤ) - b = x - y) (bound : -((c+d : ℕ) : ℤ) ≤ y-z) :
    (a : ℤ) + z ≤ ((b+c+d : ℕ) : ℤ) + x := by
  push_cast at *
  omega

end PEqualNP.Outside.L_lib_25763

set_option maxHeartbeats 1000000 in
open PEqualNP.Outside.L_lib_25763 in
theorem PEqualNP.Outside.L_lib_25763 : ¬ (∃ (R C : ℕ) (X : List (List ℕ)) (G : ℕ) (K : List (List ℕ)) (F : List (List (List ℕ))) (W : List (List (List ℕ))) (T1 : ℕ) (S0 : List ℕ) (S1 : List (List ℕ)),
  let D : ℕ → ℕ → ℕ := fun i j => (X.getD i []).getD j 0
  let cg : ℕ → ℕ := fun k => (K.getD k []).getD 0 0
  let ci : ℕ → ℕ := fun k => (K.getD k []).getD 1 0
  let cj : ℕ → ℕ := fun k => (K.getD k []).getD 2 0
  let cp : ℕ → ℕ := fun k => (K.getD k []).getD 3 0
  let f : ℕ → ℕ → ℕ → ℕ := fun g i j => ((F.getD g []).getD i []).getD j 0
  let hp : ℕ → ℕ → ℕ → ℕ := fun v t x => ((W.getD v []).getD t []).getD x 0
  let si : ℕ → ℕ → ℕ := fun v t => ci (hp v t 0) + hp v t 1 / 2
  let sj : ℕ → ℕ → ℕ := fun v t => cj (hp v t 0) + hp v t 1 % 2
  let ei : ℕ → ℕ → ℕ := fun v t => ci (hp v t 2) + hp v t 3 / 2
  let ej : ℕ → ℕ → ℕ := fun v t => cj (hp v t 2) + hp v t 3 % 2
  let up : ℕ → ℕ → ℕ := fun v t => if v.testBit (cg (hp v t 0)) = true then f (cg (hp v t 0)) (ei v t) (ej v t) else f (cg (hp v t 0)) (si v t) (sj v t)
  let dn : ℕ → ℕ → ℕ := fun v t => if v.testBit (cg (hp v t 0)) = true then f (cg (hp v t 0)) (si v t) (sj v t) else f (cg (hp v t 0)) (ei v t) (ej v t)
  let gap : ℕ → ℕ → ℕ := fun a b => (a - b) + (b - a)
  let al : ℕ → ℕ → ℕ → ℕ → Bool := fun T i j t => T.testBit (3 * (i * C + j) + t)
  let one : (ℕ → ℕ → ℕ → Bool) → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool := fun a i0 j0 t0 i j t => if i = i0 ∧ j = j0 then decide (t = t0) else a i j t
  let solok : (ℕ → ℕ → ℕ → Bool) → ℕ → ℕ → Prop := fun a M A =>
    (∀ i : ℕ, i < R → ∀ j : ℕ, j < C → i + 1 < R → j + 1 < C →
       (D i j = 1 → M.testBit (i * C + j) = true ∧ A.testBit (i * C + j) = false) ∧
       (D i j = 2 → M.testBit (i * C + j) = false ∧ A.testBit (i * C + j) = true) ∧
       (D i j = 0 →
          (a i j 0 = true ∧ M.testBit (i * C + j) = true ∧ A.testBit (i * C + j) = false) ∨
          (a i j 1 = true ∧ M.testBit (i * C + j) = false ∧ A.testBit (i * C + j) = true) ∨
          (a i j 2 = true ∧ M.testBit (i * C + j) = true ∧ A.testBit (i * C + j) = true) ∨
          (a i j 0 = true ∧ a i j 1 = true ∧ a i j 2 = true ∧ M.testBit (i * C + j) = false ∧ A.testBit (i * C + j) = false))) ∧
    (∀ i : ℕ, i < R → ∀ j : ℕ, j < C → i + 2 < R → j + 2 < C →
       (M.testBit (i * C + j) != M.testBit ((i + 1) * C + (j + 1))) = (A.testBit (i * C + (j + 1)) != A.testBit ((i + 1) * C + j)))
  let l1ok : (ℕ → ℕ → ℕ → Bool) → ℕ → List ℕ → List (List ℕ) → Prop := fun a0 T S0 S =>
    (∀ i : ℕ, i < R → ∀ j : ℕ, j < C → i + 1 < R → j + 1 < C → D i j = 0 →
       (al T i j 0 = true ∨ al T i j 1 = true ∨ al T i j 2 = true) ∧
       (∀ t : ℕ, t < 3 → al T i j t = true →
          a0 i j t = true ∧
          solok (one (al T) i j t) ((S.getD (3 * (i * C + j) + t) []).getD 0 0) ((S.getD (3 * (i * C + j) + t) []).getD 1 0))) ∧
    solok (al T) (S0.getD 0 0) (S0.getD 1 0)
  (R = 3 ∧ 2 ≤ C) ∧
  (∀ i : ℕ, i < R → ∀ j : ℕ, j < C → D i j ≤ 2) ∧
  (∀ k : ℕ, k < K.length →
     ci k + 1 < R ∧ cj k + 1 < C ∧
     (k < G → cg k = k) ∧
     (G ≤ k → cp k < k ∧ cg (cp k) = cg k ∧
        ((ci (cp k) = ci k ∧ (cj (cp k) = cj k + 1 ∨ cj (cp k) + 1 = cj k)) ∨
         (cj (cp k) = cj k ∧ (ci (cp k) = ci k + 1 ∨ ci (cp k) + 1 = ci k)))) ∧
     ((D (ci k) (cj k) = 1 ∧
        ((f (cg k) (ci k) (cj k + 1) = f (cg k) (ci k) (cj k) + 1 ∧ f (cg k) (ci k + 1) (cj k) = f (cg k) (ci k) (cj k) + 1 ∧ f (cg k) (ci k + 1) (cj k + 1) = f (cg k) (ci k) (cj k) + 2) ∨
         (f (cg k) (ci k) (cj k) = f (cg k) (ci k) (cj k + 1) + 1 ∧ f (cg k) (ci k) (cj k) = f (cg k) (ci k + 1) (cj k) + 1 ∧ f (cg k) (ci k) (cj k) = f (cg k) (ci k + 1) (cj k + 1) + 2))) ∨
      (D (ci k) (cj k) = 2 ∧
        ((f (cg k) (ci k) (cj k + 1) = f (cg k) (ci k) (cj k) + 1 ∧ f (cg k) (ci k) (cj k) = f (cg k) (ci k + 1) (cj k) + 1 ∧ f (cg k) (ci k + 1) (cj k + 1) = f (cg k) (ci k) (cj k)) ∨
         (f (cg k) (ci k) (cj k) = f (cg k) (ci k) (cj k + 1) + 1 ∧ f (cg k) (ci k + 1) (cj k) = f (cg k) (ci k) (cj k) + 1 ∧ f (cg k) (ci k + 1) (cj k + 1) = f (cg k) (ci k) (cj k)))))) ∧
  (∀ v : ℕ, v < 2 ^ G →
     (∀ t : ℕ, t < (W.getD v []).length →
        hp v t 0 < K.length ∧ hp v t 2 < K.length ∧ cg (hp v t 0) = cg (hp v t 2) ∧ hp v t 1 < 4 ∧ hp v t 3 < 4) ∧
     ((List.range (W.getD v []).length).map (fun t => dn v t + gap (ei v t) (si v ((t + 1) % (W.getD v []).length)) + gap (ej v t) (sj v ((t + 1) % (W.getD v []).length)))).sum
       < ((List.range (W.getD v []).length).map (fun t => up v t)).sum) ∧
  l1ok (fun _ _ _ => true) T1 S0 S1) := by
  classical
  rintro ⟨R,C,X,G,K,F,W,T1,S0,S1,cert⟩
  extract_lets D cg ci cj cp f hp si sj ei ej up dn gap al one solok l1ok at cert
  obtain ⟨⟨hR,hC⟩,limit,cells,rings,lev⟩ := cert
  let P (M A : ℕ) := ∃ a : ℕ → ℕ → ℕ → Bool,
    (∀ i j t, a i j t = true → al T1 i j t = true) ∧ solok a M A
  have first : ∃ M A, P M A :=
    ⟨_,_,al T1,fun _ _ _ h => h,lev.2⟩
  have fixed (M A : ℕ) (h : P M A) (i j : ℕ) (hi : i < 2) (hj : j+1 < C) :
      fixedBits (D i j) (valAt C M i j) (valAt C A i j) := by
    obtain ⟨a,_,ha⟩ := h
    have hc := ha.1 i (by omega) j (by omega) (by omega) hj
    exact ⟨hc.1,hc.2.1⟩
  have repair (M A : ℕ) (h : P M A) (i j : ℕ) (hi : i < 2) (hj : j+1 < C)
      (hd : D i j = 0) (hm : valAt C M i j = false) (hw : valAt C A i j = false)
      (b : Bool) : ∃ N B, P N B ∧ valAt C N i j = b ∧ valAt C B i j = !b := by
    obtain ⟨a,sub,ha⟩ := h
    have ho := (ha.1 i (by omega) j (by omega) (by omega) hj).2.2 hd
    have hboth := enables (a := a i j) (m := valAt C M i j) (w := valAt C A i j) ho hm hw
    let t : ℕ := if b then 0 else 1
    have ht : t = 0 ∨ t = 1 := by cases b <;> simp [t]
    have ht' : al T1 i j t = true := by
      apply sub
      rcases ht with ht | ht
      · simpa only [ht] using hboth.1
      · simpa only [ht] using hboth.2
    have cut := (((lev.1 i (by omega) j (by omega) (by omega) hj hd).2 t (by omega) ht').2)
    let N := (S1.getD (3 * (i * C + j) + t) []).getD 0 0
    let B := (S1.getD (3 * (i * C + j) + t) []).getD 1 0
    change solok (one (al T1) i j t) N B at cut
    have hP : P N B := by
      refine ⟨_,?_,cut⟩
      intro k l s hs
      by_cases hkl : k = i ∧ l = j
      · obtain ⟨rfl,rfl⟩ := hkl
        have he : s = t := by simpa [one] using hs
        exact he ▸ ht'
      · simpa [one,hkl] using hs
    have hop := (cut.1 i (by omega) j (by omega) (by omega) hj).2.2 hd
    have hx : options (fun s => decide (s = t)) (valAt C N i j) (valAt C B i j) := by
      simpa [options,valAt,one] using hop
    have hb : decide (t = 0) = b := by cases b <;> rfl
    exact ⟨N,B,hP,by simpa only [hb] using forced ht hx⟩
  have glue (M A : ℕ) (h : P M A) (j : ℕ) (hj : j+2 < C) :
      rbit C M A j = lbit C M A (j+1) := by
    obtain ⟨a,_,ha⟩ := h
    exact swapBits _ _ _ _ (ha.2 0 (by omega) j (by omega) (by omega) hj)
  obtain ⟨col,hor₃,ver₃,dia₃⟩ := strip hC D P first
    (fun i j hi hj => limit i (by omega) j (by omega)) fixed repair glue
  have hor (i j : ℕ) (hi : i < R) (hj : j+1 < C) := hor₃ i j (by omega) hj
  have ver (i j : ℕ) (hi : i+1 < R) (hj : j < C) := ver₃ i j (by omega) hj
  have dia (i j : ℕ) (hi : i+1 < R) (hj : j+1 < C) := dia₃ i j (by omega) hj
  let H := height col
  let ff (g : ℕ) : Field := fun i j => (f g i j : ℤ)
  have top (i j : ℕ) (hi : i < R) (hj : j+1 < C) : |H i (j+1) - H i j| = 1 := by
    simpa only [H,height,add_sub_cancel_left] using unitStep _ _ (hor i j hi hj)
  have left (i j : ℕ) (hi : i+1 < R) (hj : j < C) : |H (i+1) j - H i j| = 1 := by
    simp only [H,vertical hor ver i j hi hj,add_sub_cancel_left]
    exact unitStep _ _ (ver i j hi hj)
  have bounds (k : ℕ) (hk : k < K.length) : ci k + 1 < R ∧ cj k + 1 < C :=
    ⟨(cells k hk).1,(cells k hk).2.1⟩
  obtain ⟨w,hw⟩ := groupFits (N := K.length) (G := G) H ff cg ci cj cp top left bounds
    (fun k hk => (cells k hk).2.2.1) (by
      intro k hk hG
      obtain ⟨hl,hg,ha⟩ := (cells k hk).2.2.2.1 hG
      refine ⟨hl,hg,?_⟩
      rcases ha with ⟨h,h' | h'⟩ | ⟨h,h' | h'⟩
      · exact Or.inl ⟨h,Or.inl h'⟩
      · exact Or.inl ⟨h,Or.inr h'.symm⟩
      · exact Or.inr ⟨h,Or.inl h'⟩
      · exact Or.inr ⟨h,Or.inr h'.symm⟩) (by
      intro k hk
      obtain ⟨hi,hj⟩ := bounds k hk
      have pat : Pattern (D (ci k) (cj k)) (f (cg k) (ci k) (cj k))
          (f (cg k) (ci k) (cj k + 1)) (f (cg k) (ci k + 1) (cj k))
          (f (cg k) (ci k + 1) (cj k + 1)) := (cells k hk).2.2.2.2
      obtain ⟨hd,hf⟩ := patternForm pat
      exact cellFit (h := H) (f := ff (cg k)) hd hf (top _ _ (by omega) hj)
        (left _ _ hi (by omega)) (left _ _ hi hj) (top _ _ hi hj)
        ⟨fun hd => distinctHeight ((dia _ _ hi hj).1 hd),
         fun hd => distinctHeight ((dia _ _ hi hj).2 hd)⟩)
  let bits (g : ℕ) := decide ((w g).1 = -1)
  let v := pack G bits
  obtain ⟨links,strict⟩ := rings v (pack_lt G bits)
  let n := (W.getD v []).length
  have corner (k a : ℕ) (hk : k < K.length) (ha : a < 4) :
      H (ci k + a / 2) (cj k + a % 2) = (w (cg k)).2 +
        (w (cg k)).1 * (f (cg k) (ci k + a / 2) (cj k + a % 2) : ℤ) :=
    fitsAt (hw k hk).2.2 (by omega) (by omega)
  have inside (k a : ℕ) (hk : k < K.length) (ha : a < 4) :
      ci k + a / 2 < R ∧ cj k + a % 2 < C := by
    obtain ⟨hi,hj⟩ := bounds k hk
    omega
  have diff (t : ℕ) (ht : t < n) : (up v t : ℤ) - dn v t =
      H (si v t) (sj v t) - H (ei v t) (ej v t) := by
    obtain ⟨h₀,h₂,hg,h₁,h₃⟩ := links t ht
    have hs := corner _ _ h₀ h₁
    have he := corner _ _ h₂ h₃
    change H (si v t) (sj v t) = _ at hs
    change H (ei v t) (ej v t) = _ at he
    rw [← hg] at he
    have bit := pack_bit G bits _ (hw _ h₀).1
    change v.testBit (cg (hp v t 0)) = decide ((w (cg (hp v t 0))).1 = -1) at bit
    exact signedDiff (hw _ h₀).2.1 bit hs he
  apply (Nat.not_lt_of_ge ?_) strict
  apply ring (n := n) (z := fun t => H (si v t) (sj v t))
  intro t ht
  let p := (t+1) % n
  have hpt : p < n := Nat.mod_lt _ (by omega)
  obtain ⟨_,hk,_,_,ha⟩ := links t ht
  obtain ⟨hl,_,_,hb,_⟩ := links p hpt
  obtain ⟨hi,hj⟩ := inside _ _ hk ha
  obtain ⟨hi',hj'⟩ := inside _ _ hl hb
  have hdist := globalBound H top left (ei v t) (ej v t) (si v p) (sj v p) hi hj hi' hj'
  have lower := (abs_le.mp hdist).1
  change (up v t : ℤ) + H (si v p) (sj v p) ≤
    ((dn v t + gap (ei v t) (si v p) + gap (ej v t) (sj v p) : ℕ) : ℤ) +
    H (si v t) (sj v t)
  exact linkBound (diff t ht) lower
