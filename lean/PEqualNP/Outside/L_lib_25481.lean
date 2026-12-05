import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25481

structure Line (V : Type) where
  d : V → V → Bool
  p : V → V
  idem : ∀ x, p (p x) = p x

variable {V : Type} [DecidableEq V]

def plus (s : Line V) (a b : V) : Line V :=
  { s with
    d := fun u v =>
      if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then true else s.d u v }

def joinLine (s : Line V) (a b : V) : Line V where
  d := s.d
  p := fun u => if s.p u = s.p b then s.p a else s.p u
  idem := by
    intro u
    by_cases hu : s.p u = s.p b
    · by_cases hab : s.p a = s.p b <;> simp [hu, hab, s.idem]
    · simp [hu, s.idem]

def Arc (s : Line V) (a b : V) : Prop :=
  ∃ u v, s.p u = s.p a ∧ s.p v = s.p b ∧ s.d u v = true

def Both (s : Line V) (a b : V) : Prop :=
  Arc s a b ∧ Arc s b a

def Clique (s : Line V) : Prop :=
  ∃ f : Fin 4 → V, ∀ x y, x ≠ y →
    ∃ u v, s.p u = f x ∧ s.p v = f y ∧ s.d u v = true

def Maps (s t : Line V) : Prop :=
  ∃ ψ : V → V,
    (∀ u v, s.p u = s.p v → t.p (ψ u) = t.p (ψ v)) ∧
    (∀ u v, s.d u v = true →
      ∃ a b, t.p a = t.p (ψ u) ∧ t.p b = t.p (ψ v) ∧ t.d a b = true)

def Strong (s t : Line V) : Prop :=
  (∀ u v, s.p u = s.p v → t.p u = t.p v) ∧
  (∀ u v, s.d u v = true → t.d u v = true)

theorem strongRefl (s : Line V) : Strong s s :=
  ⟨fun _ _ h => h, fun _ _ h => h⟩

theorem strongTrans {s t w : Line V} (h : Strong s t) (k : Strong t w) :
    Strong s w :=
  ⟨fun u v e => k.1 u v (h.1 u v e),
   fun u v e => k.2 u v (h.2 u v e)⟩

theorem plusStrong (s : Line V) (a b : V) : Strong s (plus s a b) := by
  refine ⟨fun _ _ h => h, ?_⟩
  intro u v h
  change (if _ then true else s.d u v) = true
  split <;> simp_all

theorem joinStrong (s : Line V) (a b : V) : Strong s (joinLine s a b) := by
  refine ⟨?_, fun _ _ h => h⟩
  intro u v h
  simp only [joinLine, h]

theorem joinSame (s : Line V) (a b : V) :
    (joinLine s a b).p a = (joinLine s a b).p b := by
  by_cases h : s.p a = s.p b <;> simp [joinLine, h]

theorem plusBoth (s : Line V) (a b : V) : Both (plus s a b) a b := by
  constructor
  · exact ⟨a, b, rfl, rfl, by simp [plus]⟩
  · exact ⟨b, a, rfl, rfl, by simp [plus]⟩

theorem bothLift {s t : Line V} {a b : V} (h : Strong s t)
    (e : Both s a b) : Both t a b := by
  have liftArc : ∀ x y, Arc s x y → Arc t x y := by
    intro x y he
    obtain ⟨u, v, hu, hv, hd⟩ := he
    exact ⟨u, v, h.1 _ _ hu, h.1 _ _ hv, h.2 _ _ hd⟩
  exact ⟨liftArc a b e.1, liftArc b a e.2⟩

theorem bothCongr {s : Line V} {a b x y : V}
    (ha : s.p a = s.p x) (hb : s.p b = s.p y)
    (e : Both s a b) : Both s x y := by
  unfold Both Arc at *
  rwa [← ha, ← hb]

theorem bothSymm {s : Line V} {a b : V} (h : Both s a b) :
    Both s b a := ⟨h.2, h.1⟩

theorem cliqueFour (s : Line V) (a b c d : V)
    (hab : Both s a b) (hac : Both s a c) (had : Both s a d)
    (hbc : Both s b c) (hbd : Both s b d) (hcd : Both s c d) :
    Clique s := by
  let f : Fin 4 → V := ![a, b, c, d]
  refine ⟨fun i => s.p (f i), ?_⟩
  intro i j hij
  change Arc s (f i) (f j)
  fin_cases i <;> fin_cases j <;>
    first
    | exact False.elim (hij rfl)
    | exact hab.1 | exact hab.2 | exact hac.1 | exact hac.2
    | exact had.1 | exact had.2 | exact hbc.1 | exact hbc.2
    | exact hbd.1 | exact hbd.2 | exact hcd.1 | exact hcd.2

inductive Rule (past : Line V → Prop) : Line V → Prop where
  | cl {s} : Clique s → Rule past s
  | split {s} (a b : V) :
      past (plus s a b) → past (joinLine s a b) → Rule past s
  | copy {s t} : past s → Maps s t → Rule past t

theorem ruleMono {P Q : Line V → Prop} {s : Line V}
    (h : Rule P s) (inc : ∀ t, P t → Q t) : Rule Q s := by
  cases h with
  | cl hc => exact .cl hc
  | split a b hp hj => exact .split a b (inc _ hp) (inc _ hj)
  | copy hp hm => exact .copy (inc _ hp) hm

structure Book (V : Type) [DecidableEq V] where
  len : ℕ
  row : ℕ → Line V
  legal : ∀ i, i < len → Rule (fun s => ∃ j, j < i ∧ row j = s) (row i)

def Has (B : Book V) (s : Line V) := ∃ i, i < B.len ∧ B.row i = s
def Keeps (B C : Book V) := ∀ s, Has B s → Has C s

def Build (B : Book V) (s : Line V) (cost : ℕ) : Prop :=
  ∃ C : Book V, Keeps B C ∧ Has C s ∧ C.len ≤ B.len + cost

theorem keepTrans {B C H : Book V} (h : Keeps B C) (g : Keeps C H) :
    Keeps B H := fun s hs => g s (h s hs)

theorem push (B : Book V) (s : Line V) (h : Rule (Has B) s) : Build B s 1 := by
  let rows : ℕ → Line V := fun i => if i = B.len then s else B.row i
  have old (i : ℕ) (hi : i < B.len) : rows i = B.row i := by
    simp [rows, Nat.ne_of_lt hi]
  have last : rows B.len = s := by simp [rows]
  let C : Book V := {
    len := B.len + 1
    row := rows
    legal := by
      intro i hi
      by_cases he : i = B.len
      · subst i
        rw [last]
        apply ruleMono h
        intro t ht
        obtain ⟨j, hj, e⟩ := ht
        exact ⟨j, hj, (old j hj).trans e⟩
      · have hil : i < B.len := by omega
        rw [old i hil]
        apply ruleMono (B.legal i hil)
        intro t ht
        obtain ⟨j, hj, e⟩ := ht
        exact ⟨j, hj, (old j (lt_trans hj hil)).trans e⟩ }
  refine ⟨C, ?_, ⟨B.len, Nat.lt_succ_self _, last⟩, le_rfl⟩
  intro t ht
  obtain ⟨j, hj, e⟩ := ht
  exact ⟨j, Nat.lt_succ_of_lt hj, (old j hj).trans e⟩

theorem budget {B : Book V} {s : Line V} {a b : ℕ}
    (h : Build B s a) (hle : a ≤ b) : Build B s b := by
  obtain ⟨C, hk, hs, hc⟩ := h
  exact ⟨C, hk, hs, by omega⟩

theorem splitBuild (B : Book V) (s : Line V) (a b : V) (m n : ℕ)
    (left : Build B (plus s a b) m)
    (right : ∀ C, Keeps B C → Build C (joinLine s a b) n) :
    Build B s (m + n + 1) := by
  obtain ⟨C, hBC, hc, hlen⟩ := left
  obtain ⟨H, hCH, hh, hlen'⟩ := right C hBC
  obtain ⟨K, hHK, hk, hlen''⟩ :=
    push H s (.split a b (hCH _ hc) hh)
  exact ⟨K, keepTrans hBC (keepTrans hCH hHK), hk, by omega⟩

inductive Tree where
  | cl (a b c d : ℕ)
  | br (a b : ℕ) (added identified : Tree)

def Tree.cost : Tree → ℕ
  | .cl _ _ _ _ => 1
  | .br _ _ l r => l.cost + r.cost + 1

def addE (E : ℕ → ℕ → Bool) (a b x y : ℕ) : Bool :=
  E x y || decide ((x = a ∧ y = b) ∨ (x = b ∧ y = a))

def joinE (E : ℕ → ℕ → Bool) (a b x y : ℕ) : Bool :=
  E x y || (decide (x = a) && E b y) || (decide (y = a) && E x b)

def Tree.check (E : ℕ → ℕ → Bool) : Tree → Bool
  | .cl a b c d => E a b && E a c && E a d && E b c && E b d && E c d
  | .br a b l r => l.check (addE E a b) && r.check (joinE E a b)

theorem checkSound (T : Tree) (E : ℕ → ℕ → Bool) (s : Line V)
    (f : ℕ → V) (B : Book V) (hc : T.check E = true)
    (hf : ∀ x y, E x y = true → Both s (f x) (f y)) :
    Build B s T.cost := by
  induction T generalizing E s B with
  | cl a b c d =>
    simp only [Tree.check, Bool.and_eq_true] at hc
    apply push B s
    apply Rule.cl
    apply cliqueFour s (f a) (f b) (f c) (f d) <;> apply hf <;> tauto
  | br a b l r il ir =>
    simp only [Tree.check, Bool.and_eq_true] at hc
    apply splitBuild B s (f a) (f b) l.cost r.cost
    · apply il (addE E a b) (plus s (f a) (f b)) B hc.1
      intro x y he
      simp only [addE, Bool.or_eq_true, decide_eq_true_eq] at he
      rcases he with hold | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact bothLift (plusStrong s _ _) (hf x y hold)
      · exact plusBoth s _ _
      · exact bothSymm (plusBoth s _ _)
    · intro C hBC
      apply ir (joinE E a b) (joinLine s (f a) (f b)) C hc.2
      intro x y he
      simp only [joinE, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at he
      have eqab := joinSame s (f a) (f b)
      have liftOld (i j : ℕ) (hij : E i j = true) :=
        bothLift (joinStrong s (f a) (f b)) (hf i j hij)
      rcases he with (hold | ⟨rfl, hb⟩) | ⟨rfl, hb⟩
      · exact liftOld x y hold
      · exact bothCongr eqab.symm rfl (liftOld b y hb)
      · exact bothCongr rfl eqab.symm (liftOld x b hb)

open Tree

def cert (i j : ℕ) : Tree :=
  match i, j with
  | 0, 1 =>
    br 8 1 (cl 1 0 8 2)
      (br 14 13 (cl 11 8 14 13)
        (br 12 5 (cl 5 4 14 12)
          (br 14 9 (cl 12 9 15 14)
            (br 14 2 (cl 2 0 14 8) (cl 12 10 15 14)))))
  | 0, 2 =>
    br 8 4
      (br 8 1 (cl 1 0 8 4)
        (br 11 4 (cl 8 4 13 11) (br 12 8 (cl 11 8 14 12) (cl 9 0 12 11))))
      (br 8 6 (cl 8 6 14 12)
        (br 15 8 (cl 8 7 15 13) (br 9 1 (cl 1 0 15 9) (cl 10 9 15 12))))
  | 0, 3 =>
    br 8 6
      (br 12 8 (cl 8 6 14 12)
        (br 12 1 (cl 1 0 12 6)
          (br 12 3 (cl 9 3 12 11)
            (br 13 9 (cl 11 9 13 12)
              (br 13 6 (cl 6 0 13 12) (cl 12 11 14 13))))))
      (br 15 8 (cl 8 7 15 13) (br 9 1 (cl 1 0 15 9) (cl 10 9 15 12)))
  | 1, 0 =>
    br 10 0 (cl 2 0 10 8)
      (br 11 10 (cl 9 3 11 10) (br 11 6 (cl 11 6 14 12) (cl 11 7 15 13)))
  | 1, 2 =>
    br 8 4
      (br 10 4 (cl 4 2 10 8)
        (br 10 7 (cl 10 7 15 13)
          (br 14 10 (cl 10 6 14 12)
            (br 14 9 (cl 9 3 14 11) (br 11 8 (cl 11 8 14 13) (cl 1 0 14 11))))))
      (br 8 6 (cl 8 6 14 12)
        (br 15 8 (cl 8 7 15 13)
          (br 15 11 (cl 9 3 15 11) (br 10 9 (cl 10 9 15 12) (cl 1 0 15 10)))))
  | 1, 3 =>
    br 8 6
      (br 10 6 (cl 6 2 10 8)
        (br 13 10 (cl 10 7 15 13)
          (br 13 9 (cl 9 3 13 11)
            (br 14 4 (cl 12 4 14 13) (br 11 8 (cl 11 8 14 13) (cl 1 0 13 11))))))
      (br 15 8 (cl 8 7 15 13)
        (br 15 11 (cl 9 3 15 11)
          (br 12 5 (cl 12 5 15 14) (br 10 9 (cl 10 9 15 12) (cl 1 0 15 10)))))
  | _, _ => cl 0 1 2 3

abbrev limb (x y : ℕ) : Prop :=
  x < 8 ∧ 8 ≤ y ∧ y < 16 ∧
    (x = 4 * ((y-8)/4) + (y-8)/2 % 2 ∨
     x = 4 * ((y-8)/4) + 2 + (y-8) % 2)

def plain (c x y : ℕ) : Bool :=
  decide ((x < 8 ∧ y < 8 ∧ x/2 = y/2 ∧ x ≠ y) ∨
    limb x y ∨ limb y x ∨
    (8 ≤ x ∧ x < 16 ∧ 8 ≤ y ∧ y < 16 ∧
      ((x/4 % 2 = y/4 % 2 ∧ x % 2 = y % 2 ∧ x/2 % 2 ≠ y/2 % 2) ∨
       (x/4 % 2 ≠ y/4 % 2 ∧ (x/2 % 2+x % 2+y/2 % 2+y % 2+c) % 2 = 1))))

def mismatchE (c i j w x y : ℕ) : Bool :=
  plain c x y || decide
    ((x = 2*j+w ∧ y/2 = i) ∨ (y = 2*j+w ∧ x/2 = i))

def normalPort (i j : ℕ) := (j + 2*(i/2)) % 4

def relabel (c i j w x : ℕ) : ℕ :=
  let q := normalPort i j
  let flip := fun k : ℕ =>
    if k = q then w else if k = (q+1) % 4 then (c+w) % 2 else 0
  if x < 8 then
    2*((x/2+2*(i/2)) % 4) + (x % 2+flip (x/2)) % 2
  else
    let h := (x-8)/4
    8 + 4*((h+i/2) % 2) +
      2*((x/2 % 2+flip (2*h)) % 2) + (x % 2+flip (2*h+1)) % 2

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem certificateCheck :
    ∀ (c : Fin 2) (i j : Fin 4) (w : Fin 2), i ≠ j →
      let T := cert (i.val % 2) (normalPort i.val j.val)
      let f := relabel c.val i.val j.val w.val
      T.check (fun x y => mismatchE c.val i.val j.val w.val (f x) (f y)) = true ∧
        T.cost ≤ 27 := by
  decide

theorem mismatchBuild (s : Line V) (B : Book V) (f : ℕ → V)
    (c : Fin 2) (i j : Fin 4) (w : Fin 2) (hne : i ≠ j)
    (hg : ∀ x y, plain c.val x y = true → Both s (f x) (f y))
    (hb : ∀ b, b < 2 → Both s (f (2*j.val+w.val)) (f (2*i.val+b))) :
    Build B s 27 := by
  let g := relabel c.val i.val j.val w.val
  let E := fun x y => mismatchE c.val i.val j.val w.val (g x) (g y)
  let T := cert (i.val % 2) (normalPort i.val j.val)
  obtain ⟨hc, hk⟩ := certificateCheck c i j w hne
  apply budget (checkSound T E s (fun x => f (g x)) B hc ?_) hk
  intro x y he
  change mismatchE _ _ _ _ (g x) (g y) = true at he
  simp only [mismatchE, Bool.or_eq_true, decide_eq_true_eq] at he
  rcases he with hp | ⟨hx, hy⟩ | ⟨hy, hx⟩
  · exact hg _ _ hp
  · have ey : g y = 2*i.val + g y % 2 := by omega
    rw [hx, ey]
    exact hb _ (Nat.mod_lt _ (by decide))
  · have ex : g x = 2*i.val + g x % 2 := by omega
    rw [hy, ex]
    exact bothSymm (hb _ (Nat.mod_lt _ (by decide)))

theorem orientations (B : Book V) (s : Line V) (a b x y : V)
    (hxy : Both s x y)
    (bad : ∀ (C : Book V) t, Strong s t →
      ((Both t x a ∧ Both t x b) ∨ (Both t y a ∧ Both t y b)) → Build C t 27)
    (good : ∀ (C : Book V) t, Keeps B C → Strong s t →
      ((t.p x = t.p a ∧ t.p y = t.p b) ∨
       (t.p x = t.p b ∧ t.p y = t.p a)) → Build C t 1) :
    Build B s 87 := by
  let u := plus s a x
  let v := joinLine s a x
  have hu : Strong s u := plusStrong s a x
  have hv : Strong s v := joinStrong s a x
  have keepB : Keeps B B := fun _ h => h
  apply splitBuild B s a x 57 29
  · apply splitBuild B u b x 27 29
    · apply bad B _ (strongTrans hu (plusStrong u b x))
      exact Or.inl ⟨bothLift (plusStrong u b x) (bothSymm (plusBoth s a x)),
        bothSymm (plusBoth u b x)⟩
    · intro C hBC
      let t := joinLine u b x
      have ht : Strong s t := strongTrans hu (joinStrong u b x)
      have ex : t.p x = t.p b := (joinSame u b x).symm
      apply splitBuild C t a y 27 1
      · let z := plus t a y
        have hz : Strong s z := strongTrans ht (plusStrong t a y)
        apply bad C _ hz
        refine Or.inr ⟨bothSymm (plusBoth t a y), ?_⟩
        exact bothCongr rfl ex (bothSymm (bothLift hz hxy))
      · intro H hCH
        have hj := joinStrong t a y
        apply good H _ (keepTrans hBC hCH) (strongTrans ht hj)
        exact Or.inr ⟨hj.1 _ _ ex, (joinSame t a y).symm⟩
  · intro C hBC
    have ex : v.p x = v.p a := (joinSame s a x).symm
    apply splitBuild C v b y 27 1
    · have hz := strongTrans hv (plusStrong v b y)
      apply bad C _ hz
      refine Or.inr ⟨?_, bothSymm (plusBoth v b y)⟩
      exact bothCongr rfl ex (bothSymm (bothLift hz hxy))
    · intro H hCH
      have hj := joinStrong v b y
      apply good H _ (keepTrans hBC hCH) (strongTrans hv hj)
      exact Or.inl ⟨hj.1 _ _ ex, (joinSame v b y).symm⟩

structure Net where
  nb : ℕ
  ne : ℕ
  inc : ℕ → ℕ → ℕ
  c : ℕ → ℕ
  pos : 0 < nb
  bound : ∀ v i, v < nb → i < 4 → inc v i < ne
  twice : ∀ j, j < ne →
    ((Finset.range nb ×ˢ Finset.range 4).filter (fun p => inc p.1 p.2 = j)).card = 2
  conn : ∀ u v, u < nb → v < nb →
    Relation.ReflTransGen (fun a b : ℕ => a < nb ∧ b < nb ∧
      ∃ i : ℕ, i < 4 ∧ ∃ i' : ℕ, i' < 4 ∧ inc a i = inc b i') u v
  odd : ((Finset.range nb).filter (fun v => c v % 2 = 1)).card % 2 = 1

def Net.n (G : Net) := 2*G.ne + 8*G.nb
abbrev Vert (G : Net) := Fin G.n

abbrev Net.adj (G : Net) (x y : ℕ) : Prop :=
  let L := 2 * G.ne
  (x < L ∧ y < L ∧ x / 2 = y / 2 ∧ x ≠ y) ∨
  (x < L ∧ L ≤ y ∧ (y - L) / 8 < G.nb ∧
    ((G.inc ((y - L) / 8) (2 * ((y - L) / 4 % 2)) = x / 2 ∧
      x % 2 = (y - L) / 2 % 2) ∨
     (G.inc ((y - L) / 8) (2 * ((y - L) / 4 % 2) + 1) = x / 2 ∧
      x % 2 = (y - L) % 2))) ∨
  (y < L ∧ L ≤ x ∧ (x - L) / 8 < G.nb ∧
    ((G.inc ((x - L) / 8) (2 * ((x - L) / 4 % 2)) = y / 2 ∧
      y % 2 = (x - L) / 2 % 2) ∨
     (G.inc ((x - L) / 8) (2 * ((x - L) / 4 % 2) + 1) = y / 2 ∧
      y % 2 = (x - L) % 2))) ∨
  (L ≤ x ∧ L ≤ y ∧ (x - L) / 8 = (y - L) / 8 ∧ (x - L) / 8 < G.nb ∧
    (((x - L) / 4 % 2 = (y - L) / 4 % 2 ∧ (x - L) % 2 = (y - L) % 2 ∧
      (x - L) / 2 % 2 ≠ (y - L) / 2 % 2) ∨
     ((x - L) / 4 % 2 ≠ (y - L) / 4 % 2 ∧
      ((x - L) / 2 % 2 + (x - L) % 2 + (y - L) / 2 % 2 +
        (y - L) % 2 + G.c ((x - L) / 8)) % 2 = 1)))

def num (G : Net) (x : ℕ) : Vert G :=
  ⟨x % G.n, Nat.mod_lt _ (by have hp := G.pos; unfold Net.n; omega)⟩

def lit (G : Net) (j w : ℕ) := num G (2*j+w)
def root (G : Net) := G.inc 0 0

theorem rootLt (G : Net) : root G < G.ne := G.bound 0 0 G.pos (by decide)

theorem litVal (G : Net) {j w : ℕ} (hj : j < G.ne) (hw : w < 2) :
    (lit G j w).val = 2*j+w := by
  apply Nat.mod_eq_of_lt
  unfold Net.n
  omega

def label (G : Net) (v x : ℕ) : Vert G :=
  if x < 8 then lit G (G.inc v (x/2)) (x % 2)
  else num G (2*G.ne + 8*v + (x-8))

def bit (A : Finset ℕ) (j : ℕ) : ℕ := if j ∈ A then 1 else 0

def proj (G : Net) (F Z : Finset ℕ) (x : Vert G) : Vert G :=
  if x.val < 2*G.ne ∧ x.val/2 ∈ F ∧ x.val/2 ≠ root G then
    lit G (root G) ((x.val % 2 + bit Z (x.val/2)) % 2)
  else x

theorem projRoot (G : Net) (F Z : Finset ℕ) (b : ℕ) (hb : b < 2) :
    proj G F Z (lit G (root G) b) = lit G (root G) b := by
  have he := litVal G (rootLt G) hb
  have hd : (lit G (root G) b).val/2 = root G := by omega
  simp [proj, hd]

def line (G : Net) (F Z : Finset ℕ) : Line (Vert G) where
  d := fun u v => decide (G.adj u.val v.val)
  p := proj G F Z
  idem := by
    intro x
    unfold proj
    split
    · change proj G F Z (lit G (root G) _) = _
      exact projRoot G F Z _ (Nat.mod_lt _ (by decide))
    · rfl

def ports (G : Net) (S : Finset ℕ) : Finset ℕ :=
  S.biUnion (fun v => (Finset.range 4).image (G.inc v))

def avail (G : Net) (F S : Finset ℕ) := ports G S \ F

def Closed (G : Net) (F S : Finset ℕ) : Prop :=
  ∀ v ∈ S, ∀ i, i < 4 → G.inc v i ∉ F →
    ∀ w, w < G.nb → ∀ k, k < 4 → G.inc w k = G.inc v i → w ∈ S

def weight (G : Net) (Z : Finset ℕ) (v : ℕ) :=
  G.c v + ∑ i ∈ Finset.range 4, bit Z (G.inc v i)

def total (G : Net) (Z S : Finset ℕ) := ∑ v ∈ S, weight G Z v

structure Region (G : Net) (F Z S : Finset ℕ) : Prop where
  small : S ⊆ Finset.range G.nb
  closed : Closed G F S
  odd : total G Z S % 2 = 1

def Site (G : Net) (F S : Finset ℕ) (v i j : ℕ) : Prop :=
  v ∈ S ∧ i < 4 ∧ j < 4 ∧ G.inc v i ∈ F ∧ G.inc v j ∉ F

theorem memAvail {G : Net} {F S : Finset ℕ} {e : ℕ} :
    e ∈ avail G F S ↔ (∃ v ∈ S, ∃ i, i < 4 ∧ G.inc v i = e) ∧ e ∉ F := by
  simp only [avail, ports, Finset.mem_sdiff, Finset.mem_biUnion,
    Finset.mem_image, Finset.mem_range]

theorem siteOrEnd (G : Net) (F Z S : Finset ℕ) (hr : root G ∈ F)
    (h : Region G F Z S) :
    (∃ v ∈ S, weight G Z v % 2 = 1 ∧ ∀ i, i < 4 → G.inc v i ∈ F) ∨
    ∃ v i j, Site G F S v i j := by
  classical
  by_cases hm : ∃ v i j, Site G F S v i j
  · exact Or.inr hm
  left
  have allPins (v : ℕ) (hv : v ∈ S) (i : ℕ) (hi : i < 4) : G.inc v i ∈ F := by
    by_contra hfree
    let P := fun a : ℕ => a ∈ S ∧ ∀ k, k < 4 → G.inc a k ∉ F
    have initial : P v := by
      refine ⟨hv, ?_⟩
      intro k hk hpk
      exact hm ⟨v, k, i, hv, hk, hi, hpk, hfree⟩
    have path := G.conn v 0 (Finset.mem_range.mp (h.small hv)) G.pos
    have walk : ∀ {w}, Relation.ReflTransGen (fun a b : ℕ =>
        a < G.nb ∧ b < G.nb ∧ ∃ k : ℕ, k < 4 ∧ ∃ l : ℕ, l < 4 ∧
        G.inc a k = G.inc b l) v w → P w := by
      intro w hp
      induction hp with
      | refl => exact initial
      | tail hp hs ih =>
        obtain ⟨ha, hb, k, hk, l, hl, he⟩ := hs
        have hfk := ih.2 k hk
        have hin := h.closed _ ih.1 k hk hfk _ hb l hl he.symm
        refine ⟨hin, ?_⟩
        intro t ht hpin
        exact hm ⟨_, t, l, hin, ht, hl, hpin, he ▸ hfk⟩
    exact (walk path).2 0 (by decide) hr
  have oddTerm (T : Finset ℕ) (ht : total G Z T % 2 = 1) :
      ∃ v ∈ T, weight G Z v % 2 = 1 := by
    induction T using Finset.induction_on with
    | empty => simp [total] at ht
    | @insert a T ha ih =>
      have he : total G Z (insert a T) = weight G Z a + total G Z T := by
        simp [total, ha]
      by_cases hb : weight G Z a % 2 = 1
      · exact ⟨a, Finset.mem_insert_self _ _, hb⟩
      · obtain ⟨v, hv, hodd⟩ := ih (by omega)
        exact ⟨v, Finset.mem_insert_of_mem hv, hodd⟩
  obtain ⟨v, hv, ho⟩ := oddTerm S h.odd
  exact ⟨v, hv, ho, allPins v hv⟩

theorem closedInsert {G : Net} {F S : Finset ℕ} (hc : Closed G F S) (e : ℕ) :
    Closed G (insert e F) S := by
  intro v hv i hi hn w hw k hk he
  exact hc v hv i hi (fun h => hn (Finset.mem_insert_of_mem h)) w hw k hk he

theorem freeDecreases {G : Net} {F S : Finset ℕ} {e : ℕ}
    (he : e ∈ avail G F S) :
    (avail G (insert e F) S).card < (avail G F S).card := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro a ha
    obtain ⟨hp, hn⟩ := memAvail.mp ha
    exact memAvail.mpr ⟨hp, fun h => hn (Finset.mem_insert_of_mem h)⟩
  · intro eq
    have hh : e ∈ avail G (insert e F) S := eq.symm ▸ he
    exact (memAvail.mp hh).2 (Finset.mem_insert_self _ _)

def hits (G : Net) (e v : ℕ) :=
  ∑ i ∈ Finset.range 4, if G.inc v i = e then 1 else 0

theorem totalInsert (G : Net) (Z T : Finset ℕ) (e : ℕ) (he : e ∉ Z) :
    total G (insert e Z) T = total G Z T + ∑ v ∈ T, hits G e v := by
  unfold total
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v hv
  unfold weight hits
  rw [Nat.add_assoc, ← Finset.sum_add_distrib]
  apply congrArg (G.c v + ·)
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : G.inc v i = e <;> simp [bit, h, he]

def Flow (G : Net) (F : Finset ℕ) (e : ℕ) (d : ℕ → Fin 2) : Prop :=
  d e = 1 ∧ (∀ j ∈ F, d j = 0) ∧
  ∀ v, v < G.nb → (∑ i ∈ Finset.range 4, d (G.inc v i)) = 0

def occurrences (G : Net) (k : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range G.nb ×ˢ Finset.range 4).filter (fun p => G.inc p.1 p.2 = k)

theorem memOccurrences (G : Net) (k : ℕ) (p : ℕ × ℕ) :
    p ∈ occurrences G k ↔ (p.1 < G.nb ∧ p.2 < 4) ∧ G.inc p.1 p.2 = k := by
  simp [occurrences]

theorem pairHits (G : Net) (k : ℕ) (p q : ℕ × ℕ) (hpq : p ≠ q)
    (hp : occurrences G k = {p,q}) (x : ℕ) (hx : x < G.nb) :
    hits G k x = (if p.1 = x then 1 else 0) + (if q.1 = x then 1 else 0) := by
  classical
  have hn : p ∉ ({q} : Finset (ℕ × ℕ)) := by
    simpa only [Finset.mem_singleton] using hpq
  calc
    hits G k x = ∑ v ∈ Finset.range G.nb, if v = x then hits G k v else 0 := by
      simp [hx]
    _ = ∑ r ∈ occurrences G k, if r.1 = x then 1 else 0 := by
      rw [occurrences, Finset.sum_filter, Finset.sum_product]
      apply Finset.sum_congr rfl
      intro v hv
      by_cases he : v = x <;> simp [hits, he]
    _ = _ := by rw [hp, Finset.sum_insert hn, Finset.sum_singleton]

set_option maxHeartbeats 0 in
theorem pathOrCut (G : Net) (F S : Finset ℕ)
    (hs : S ⊆ Finset.range G.nb) (hc : Closed G F S)
    (e : ℕ) (he : e ∈ avail G F S) :
    (∃ d, Flow G F e d) ∨
    ∃ T ⊆ S, Closed G (insert e F) T ∧ Closed G (insert e F) (S \ T) ∧
      (∑ v ∈ T, hits G e v) = 1 ∧ (∑ v ∈ S \ T, hits G e v) = 1 := by
  classical
  obtain ⟨⟨v, hv, i, hi, hvi⟩, hn⟩ := memAvail.mp he
  have hvb := Finset.mem_range.mp (hs hv)
  have heb : e < G.ne := hvi ▸ G.bound v i hvb hi
  obtain ⟨a, b, hab, hpair⟩ := Finset.card_eq_two.mp (G.twice e heb)
  change occurrences G e = {a,b} at hpair
  let H := insert e F
  let R := fun u w : ℕ => ∃ (k : ℕ) (p q : ℕ × ℕ),
    k ∉ H ∧ p ≠ q ∧ occurrences G k = {p,q} ∧ p.1 = u ∧ q.1 = w
  have travel (u w s t : ℕ) (hu : u < G.nb) (hw : w < G.nb)
      (hs' : s < 4) (ht : t < 4) (hn' : G.inc u s ∉ H)
      (eq : G.inc w t = G.inc u s) : Relation.ReflTransGen R u w := by
    by_cases same : u = w
    · subst w
      exact .refl
    obtain ⟨p,q,hpq,ep⟩ := Finset.card_eq_two.mp (G.twice _ (G.bound u s hu hs'))
    change occurrences G (G.inc u s) = {p,q} at ep
    have m₁ := (memOccurrences G (G.inc u s) (u,s)).2 ⟨⟨hu,hs'⟩,rfl⟩
    have m₂ := (memOccurrences G (G.inc u s) (w,t)).2 ⟨⟨hw,ht⟩,eq⟩
    simp only [ep, Finset.mem_insert, Finset.mem_singleton] at m₁ m₂
    rcases m₁ with h₁ | h₁ <;> rcases m₂ with h₂ | h₂
    · exact (same (congrArg Prod.fst (h₁.trans h₂.symm))).elim
    · exact .single ⟨_,p,q,hn',hpq,ep,congrArg Prod.fst h₁.symm,congrArg Prod.fst h₂.symm⟩
    · exact .single ⟨_,q,p,hn',hpq.symm,ep.trans (Finset.pair_comm _ _),
        congrArg Prod.fst h₁.symm,congrArg Prod.fst h₂.symm⟩
    · exact (same (congrArg Prod.fst (h₁.trans h₂.symm))).elim
  by_cases reachable : Relation.ReflTransGen R a.1 b.1
  · left
    let I := fun u x : ℕ => if u = x then (1 : Fin 2) else 0
    let D := fun k j : ℕ => if j = k then (1 : Fin 2) else 0
    let flux := fun (d : ℕ → Fin 2) (x : ℕ) => ∑ i ∈ Finset.range 4, d (G.inc x i)
    have delta (k : ℕ) (p q : ℕ × ℕ) (ne : p ≠ q) (pair : occurrences G k = {p,q})
        (x : ℕ) (hx : x < G.nb) : flux (D k) x = I p.1 x + I q.1 x := by
      have hp : p ∉ ({q} : Finset (ℕ × ℕ)) := by
        simpa only [Finset.mem_singleton] using ne
      calc
        flux (D k) x =
            ∑ v ∈ Finset.range G.nb, if v = x then flux (D k) v else 0 := by
          simp [hx]
        _ = ∑ r ∈ occurrences G k, I r.1 x := by
          rw [occurrences, Finset.sum_filter, Finset.sum_product]
          apply Finset.sum_congr rfl
          intro v hv
          by_cases he : v = x <;> simp [flux, D, I, he]
        _ = _ := by rw [pair, Finset.sum_insert hp, Finset.sum_singleton]
    have addFlux (d g : ℕ → Fin 2) (x : ℕ) :
        flux (fun j => d j + g j) x = flux d x + flux g x := Finset.sum_add_distrib
    have twiceZero : ∀ u : Fin 2, u + u = 0 := by decide
    have cancel : ∀ u v w : Fin 2, (u+v)+(v+w) = u+w := by decide
    have walk : ∀ {w}, Relation.ReflTransGen R a.1 w →
        ∃ g : ℕ → Fin 2, g e = 0 ∧ (∀ j ∈ F, g j = 0) ∧
          ∀ x, x < G.nb → flux g x = I a.1 x + I w x := by
      intro w path
      induction path with
      | refl =>
        refine ⟨fun _ => 0,rfl,fun _ _ => rfl,?_⟩
        intro x hx
        simp [flux, twiceZero]
      | tail path step ih =>
        obtain ⟨k,p,q,hk,ne,pair,ep,eq⟩ := step
        obtain ⟨g,ge,gF,gx⟩ := ih
        have hke : e ≠ k := by
          intro ek
          apply hk
          simpa [H, ← ek]
        have hkF : k ∉ F := fun h => hk (Finset.mem_insert_of_mem h)
        refine ⟨fun j => g j + D k j,by simp [D,ge,hke],?_,?_⟩
        · intro j hj
          have hne : j ≠ k := fun h => hkF (h ▸ hj)
          simp [D,gF j hj,hne]
        · intro x hx
          rw [addFlux, gx x hx, delta k p q ne pair x hx, ep, eq, cancel]
    obtain ⟨g,ge,gF,gx⟩ := walk reachable
    refine ⟨fun j => g j + D e j,by simp [D,ge],?_,?_⟩
    · intro j hj
      have hne : j ≠ e := fun h => hn (h ▸ hj)
      simp [D,gF j hj,hne]
    · intro x hx
      change flux (fun j => g j + D e j) x = 0
      rw [addFlux, gx x hx, delta e a b hab hpair x hx, twiceZero]
  · right
    let T := S.filter (fun w => Relation.ReflTransGen R a.1 w)
    have sub : T ⊆ S := Finset.filter_subset _ _
    have endpoint (p : ℕ × ℕ) (hp : p ∈ occurrences G e) : p.1 ∈ S := by
      obtain ⟨⟨hpb,hpi⟩,hpe⟩ := (memOccurrences G e p).1 hp
      exact hc v hv i hi (by rwa [hvi]) _ hpb _ hpi (hpe.trans hvi.symm)
    have haS := endpoint a (by simp [hpair])
    have hbS := endpoint b (by simp [hpair])
    have haT : a.1 ∈ T := Finset.mem_filter.mpr ⟨haS,.refl⟩
    have hbT : b.1 ∉ T := fun h => reachable (Finset.mem_filter.mp h).2
    have cs := closedInsert hc e
    have cT : Closed G H T := by
      intro u hu s hsi hfree w hw t ht eq
      obtain ⟨huS,huR⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨cs u huS s hsi hfree w hw t ht eq,
        huR.trans (travel u w s t (Finset.mem_range.mp (hs huS)) hw hsi ht hfree eq)⟩
    have cU : Closed G H (S \ T) := by
      intro u hu s hsi hfree w hw t ht eq
      obtain ⟨huS,huT⟩ := Finset.mem_sdiff.mp hu
      refine Finset.mem_sdiff.mpr ⟨cs u huS s hsi hfree w hw t ht eq,?_⟩
      intro hwT
      exact huT (cT w hwT t ht (by rwa [eq]) u (Finset.mem_range.mp (hs huS)) s hsi eq.symm)
    have count (U : Finset ℕ) (hU : U ⊆ S) :
        (∑ x ∈ U, hits G e x) =
          (if a.1 ∈ U then 1 else 0) + (if b.1 ∈ U then 1 else 0) := by
      calc
        _ = ∑ x ∈ U, ((if a.1 = x then 1 else 0) + (if b.1 = x then 1 else 0)) :=
          Finset.sum_congr rfl (fun x hx => pairHits G e a b hab hpair x (Finset.mem_range.mp (hs (hU hx))))
        _ = _ := by rw [Finset.sum_add_distrib]; simp
    refine ⟨T,sub,cT,cU,?_,?_⟩
    · simpa [haT,hbT] using count T sub
    · simpa [haT,hbT,haS,hbS] using
        count (S \ T) (fun _ h => (Finset.mem_sdiff.mp h).1)

theorem cutSize (G : Net) (F S T : Finset ℕ) (e : ℕ)
    (hT : T ⊆ S) (hs : S ⊆ Finset.range G.nb)
    (hc : Closed G (insert e F) T) (he : e ∈ avail G F S) :
    (avail G (insert e F) T).card + (avail G (insert e F) (S \ T)).card <
      (avail G F S).card := by
  let H := insert e F
  have dis : Disjoint (avail G H T) (avail G H (S \ T)) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨⟨v, hv, i, hi, hvi⟩, hn⟩ := memAvail.mp ha
    obtain ⟨⟨w, hw, j, hj, hwj⟩, hn'⟩ := memAvail.mp hb
    obtain ⟨hwS, hwT⟩ := Finset.mem_sdiff.mp hw
    exact hwT (hc v hv i hi (hvi ▸ hn : G.inc v i ∉ H) w
      (Finset.mem_range.mp (hs hwS)) j hj (hwj.trans hvi.symm))
  have sub : avail G H T ∪ avail G H (S \ T) ⊆ avail G H S := by
    intro a ha
    rcases Finset.mem_union.mp ha with h | h
    · obtain ⟨⟨v, hv, i, hi, eq⟩, hn⟩ := memAvail.mp h
      exact memAvail.mpr ⟨⟨v, hT hv, i, hi, eq⟩, hn⟩
    · obtain ⟨⟨v, hv, i, hi, eq⟩, hn⟩ := memAvail.mp h
      exact memAvail.mpr ⟨⟨v, (Finset.mem_sdiff.mp hv).1, i, hi, eq⟩, hn⟩
  have hle := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis] at hle
  exact lt_of_le_of_lt hle (freeDecreases he)

def middle (G : Net) (v h a b : ℕ) : Vert G :=
  num G (2*G.ne + 8*v + 4*h + 2*a + b)

theorem middleVal (G : Net) {v h a b : ℕ} (hv : v < G.nb)
    (hh : h < 2) (ha : a < 2) (hb : b < 2) :
    (middle G v h a b).val = 2*G.ne + 8*v + 4*h + 2*a + b := by
  apply Nat.mod_eq_of_lt
  unfold Net.n
  omega

theorem middleCoords (G : Net) {v h a b : ℕ} (hv : v < G.nb)
    (hh : h < 2) (ha : a < 2) (hb : b < 2) :
    let x := (middle G v h a b).val
    let t := x - 2*G.ne
    2*G.ne ≤ x ∧ t/8 = v ∧ t/4 % 2 = h ∧ t/2 % 2 = a ∧ t % 2 = b := by
  dsimp only
  rw [middleVal G hv hh ha hb]
  exact ⟨by omega,by omega,by omega,by omega,by omega⟩

theorem litCoords (G : Net) {j b : ℕ} (hj : j < G.ne) (hb : b < 2) :
    let x := (lit G j b).val
    x < 2*G.ne ∧ x/2 = j ∧ x % 2 = b := by
  dsimp only
  rw [litVal G hj hb]
  exact ⟨by omega,by omega,by omega⟩

theorem describeVert (G : Net) (x : Vert G) :
    (∃ j b, j < G.ne ∧ b < 2 ∧ x = lit G j b) ∨
    ∃ v h a b, v < G.nb ∧ h < 2 ∧ a < 2 ∧ b < 2 ∧ x = middle G v h a b := by
  have hx := x.isLt
  change x.val < 2*G.ne + 8*G.nb at hx
  by_cases hl : x.val < 2*G.ne
  · have hj : x.val/2 < G.ne := by omega
    have hb : x.val % 2 < 2 := by omega
    left
    refine ⟨_,_,hj,hb,Fin.ext ?_⟩
    rw [litVal G hj hb]
    omega
  · let t := x.val-2*G.ne
    have et : x.val = 2*G.ne+t := by dsimp [t]; omega
    have hv : t/8 < G.nb := by omega
    have hh : t/4 % 2 < 2 := by omega
    have ha : t/2 % 2 < 2 := by omega
    have hb : t % 2 < 2 := by omega
    right
    refine ⟨_,_,_,_,hv,hh,ha,hb,Fin.ext ?_⟩
    rw [middleVal G hv hh ha hb]
    omega

theorem adjSym (G : Net) {x y : ℕ} (edge : G.adj x y) : G.adj y x := by
  rcases edge with ⟨hx,hy,hd,hn⟩ | h | h | ⟨hx,hy,hv,hb,h⟩
  · exact Or.inl ⟨hy,hx,hd.symm,hn.symm⟩
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inl h)
  · right; right; right
    refine ⟨hy,hx,hv.symm,hv ▸ hb,?_⟩
    rcases h with ⟨hh,hl,hn⟩ | ⟨hh,ho⟩
    · exact Or.inl ⟨hh.symm,hl.symm,hn.symm⟩
    · exact Or.inr ⟨hh.symm,by rw [← hv]; omega⟩

theorem adjLL (G : Net) {j k a b : ℕ} (hj : j < G.ne) (hk : k < G.ne)
    (ha : a < 2) (hb : b < 2) :
    G.adj (lit G j a).val (lit G k b).val ↔ j = k ∧ a ≠ b := by
  obtain ⟨hl,hd,hm⟩ := litCoords G hj ha
  obtain ⟨hl',hd',hm'⟩ := litCoords G hk hb
  simp only [Net.adj,hl,hl',not_le.mpr hl,not_le.mpr hl',hd,hd',true_and,
    false_and, and_false, or_false, false_or]
  have ea := litVal G hj ha
  have eb := litVal G hk hb
  omega

theorem adjLM (G : Net) {j z v h a b : ℕ} (hj : j < G.ne) (hz : z < 2)
    (hv : v < G.nb) (hh : h < 2) (ha : a < 2) (hb : b < 2) :
    G.adj (lit G j z).val (middle G v h a b).val ↔
      (G.inc v (2*h) = j ∧ z = a) ∨ (G.inc v (2*h+1) = j ∧ z = b) := by
  obtain ⟨hl,hd,hm⟩ := litCoords G hj hz
  obtain ⟨hl',ev,eh,ea,eb⟩ := middleCoords G hv hh ha hb
  simp [Net.adj,hl,not_le.mpr hl,hl',not_lt.mpr hl',hd,hm,ev,eh,ea,eb,hv]

theorem adjMM (G : Net) {v w h k a b s t : ℕ}
    (hv : v < G.nb) (hw : w < G.nb) (hh : h < 2) (hk : k < 2)
    (ha : a < 2) (hb : b < 2) (hs : s < 2) (ht : t < 2) :
    G.adj (middle G v h a b).val (middle G w k s t).val ↔
      v = w ∧ ((h = k ∧ b = t ∧ a ≠ s) ∨
        (h ≠ k ∧ (a+b+s+t+G.c v) % 2 = 1)) := by
  obtain ⟨hl,ev,eh,ea,eb⟩ := middleCoords G hv hh ha hb
  obtain ⟨hl',ew,ek,es,et⟩ := middleCoords G hw hk hs ht
  simp [Net.adj,hl,not_lt.mpr hl,hl',not_lt.mpr hl',ev,ew,eh,ek,ea,eb,es,et,hv]

def switched (G : Net) (d : ℕ → Fin 2) (x : Vert G) : Vert G :=
  if x.val < 2*G.ne then lit G (x.val/2) ((x.val % 2+(d (x.val/2)).val) % 2)
  else
    let t := x.val-2*G.ne
    let v := t/8
    let h := t/4 % 2
    middle G v h ((t/2 % 2+(d (G.inc v (2*h))).val) % 2)
      ((t % 2+(d (G.inc v (2*h+1))).val) % 2)

theorem switchedLit (G : Net) (d : ℕ → Fin 2) {j b : ℕ} (hj : j < G.ne)
    (hb : b < 2) :
    switched G d (lit G j b) = lit G j ((b+(d j).val) % 2) := by
  obtain ⟨hl,hd,hm⟩ := litCoords G hj hb
  simp [switched,hl,hd,hm]

theorem switchedMid (G : Net) (d : ℕ → Fin 2) {v h a b : ℕ}
    (hv : v < G.nb) (hh : h < 2) (ha : a < 2) (hb : b < 2) :
    switched G d (middle G v h a b) =
      middle G v h ((a+(d (G.inc v (2*h))).val) % 2)
        ((b+(d (G.inc v (2*h+1))).val) % 2) := by
  obtain ⟨hl,ev,eh,ea,eb⟩ := middleCoords G hv hh ha hb
  simp [switched,not_lt.mpr hl,ev,eh,ea,eb]

theorem projLit (G : Net) (F Z : Finset ℕ) {j b : ℕ} (hj : j < G.ne)
    (hb : b < 2) :
    proj G F Z (lit G j b) =
      if j ∈ F ∧ j ≠ root G then lit G (root G) ((b+bit Z j) % 2) else lit G j b := by
  obtain ⟨hl,hd,hm⟩ := litCoords G hj hb
  simp [proj,hl,hd,hm]

theorem projMid (G : Net) (F Z : Finset ℕ) {v h a b : ℕ}
    (hv : v < G.nb) (hh : h < 2) (ha : a < 2) (hb : b < 2) :
    proj G F Z (middle G v h a b) = middle G v h a b := by
  have hl := (middleCoords G hv hh ha hb).1
  simp [proj,not_lt.mpr hl]

theorem flipNe {a b k : ℕ} (ha : a < 2) (hb : b < 2) (hk : k < 2) (h : a ≠ b) :
    (a+k) % 2 ≠ (b+k) % 2 := by
  interval_cases a <;> interval_cases b <;> interval_cases k <;> omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem crossParity :
    ∀ a b s t i j k l c : Fin 2, i+j+k+l = 0 →
      (a.val+b.val+s.val+t.val+c.val) % 2 = 1 →
      ((a.val+i.val) % 2+(b.val+j.val) % 2+(s.val+k.val) % 2+
        (t.val+l.val) % 2+c.val) % 2 = 1 := by decide

set_option maxHeartbeats 0 in
theorem switchMap (G : Net) (F Z : Finset ℕ) (hr : root G ∈ F)
    (hz : Z ⊆ F) (e : ℕ) (hn : e ∉ F) (d : ℕ → Fin 2)
    (hf : Flow G F e d) :
    Maps (line G (insert e F) Z) (line G (insert e F) (insert e Z)) := by
  let H := insert e F
  have mb (k : ℕ) : k % 2 < 2 := Nat.mod_lt _ (by decide)
  have rootFix (b : ℕ) (hb : b < 2) : switched G d (lit G (root G) b) = lit G (root G) b := by
    rw [switchedLit G d (rootLt G) hb]
    simp [hf.2.1 _ hr,Nat.mod_eq_of_lt hb]
  have commutes (x : Vert G) :
      proj G H (insert e Z) (switched G d x) = switched G d (proj G H Z x) := by
    rcases describeVert G x with ⟨j,b,hj,hb,rfl⟩ | ⟨v,h,a,b,hv,hh,ha,hb,rfl⟩
    · rw [switchedLit G d hj hb, projLit G H (insert e Z) hj (mb _), projLit G H Z hj hb]
      by_cases pin : j ∈ H ∧ j ≠ root G
      · simp only [if_pos pin]
        rw [rootFix _ (mb _)]
        apply congrArg (lit G (root G))
        by_cases je : j = e
        · subst j
          have hez : e ∉ Z := fun h => hn (hz h)
          simp [bit,hez,hf.1,Nat.mod_eq_of_lt hb] <;> omega
        · have jf : j ∈ F := (Finset.mem_insert.mp pin.1).resolve_left je
          simp [hf.2.1 _ jf,bit,je,Nat.mod_eq_of_lt hb]
      · simp only [if_neg pin,switchedLit G d hj hb]
    · rw [switchedMid G d hv hh ha hb, projMid G H (insert e Z) hv hh (mb _) (mb _),
        projMid G H Z hv hh ha hb, switchedMid G d hv hh ha hb]
  refine ⟨switched G d,?_,?_⟩
  · intro u v heq
    change proj G H (insert e Z) (switched G d u) = proj G H (insert e Z) (switched G d v)
    exact (commutes u).trans ((congrArg (switched G d) heq).trans (commutes v).symm)
  · intro x y hxy
    refine ⟨switched G d x,switched G d y,rfl,rfl,?_⟩
    have edge : G.adj x.val y.val := of_decide_eq_true hxy
    apply decide_eq_true
    have mixed (j z v h a b : ℕ) (hj : j < G.ne) (hz' : z < 2)
        (hv : v < G.nb) (hh : h < 2) (ha : a < 2) (hb : b < 2)
        (ed : G.adj (lit G j z).val (middle G v h a b).val) :
        G.adj (switched G d (lit G j z)).val (switched G d (middle G v h a b)).val := by
      rw [switchedLit G d hj hz',switchedMid G d hv hh ha hb]
      apply (adjLM G hj (mb _) hv hh (mb _) (mb _)).2
      rcases (adjLM G hj hz' hv hh ha hb).1 ed with ⟨ej,ez⟩ | ⟨ej,ez⟩
      · exact Or.inl ⟨ej,by rw [ej,ez]⟩
      · exact Or.inr ⟨ej,by rw [ej,ez]⟩
    rcases describeVert G x with ⟨j,z,hj,hz',rfl⟩ | ⟨v,h,a,b,hv,hh,ha,hb,rfl⟩
    · rcases describeVert G y with ⟨k,t,hk,ht,rfl⟩ | ⟨w,k,s,t,hw,hk,hs,ht,rfl⟩
      · obtain ⟨ej,ez⟩ := (adjLL G hj hk hz' ht).1 edge
        subst k
        rw [switchedLit G d hj hz',switchedLit G d hj ht]
        exact (adjLL G hj hj (mb _) (mb _)).2 ⟨rfl,flipNe hz' ht (d j).isLt ez⟩
      · exact mixed _ _ _ _ _ _ hj hz' hw hk hs ht edge
    · rcases describeVert G y with ⟨j,z,hj,hz',rfl⟩ | ⟨w,k,s,t,hw,hk,hs,ht,rfl⟩
      · exact adjSym G (mixed _ _ _ _ _ _ hj hz' hv hh ha hb (adjSym G edge))
      · obtain ⟨ev,ed⟩ := (adjMM G hv hw hh hk ha hb hs ht).1 edge
        subst w
        rw [switchedMid G d hv hh ha hb,switchedMid G d hv hk hs ht]
        apply (adjMM G hv hv hh hk (mb _) (mb _) (mb _) (mb _)).2
        refine ⟨rfl,?_⟩
        rcases ed with ⟨eh,eb,en⟩ | ⟨en,ep⟩
        · subst k
          subst t
          exact Or.inl ⟨rfl,rfl,flipNe ha hs (d _).isLt en⟩
        · have parity := hf.2.2 v hv
          simp [Finset.sum_range_succ] at parity
          have order : d (G.inc v (2*h)) + d (G.inc v (2*h+1)) +
              d (G.inc v (2*k)) + d (G.inc v (2*k+1)) = 0 := by
            interval_cases h <;> interval_cases k <;>
              first
              | exact (en rfl).elim
              | simpa [add_assoc,add_left_comm,add_comm] using parity
          refine Or.inr ⟨en,?_⟩
          have hc : (a+b+s+t+(G.c v) % 2) % 2 = 1 := by
            simpa only [Nat.add_mod_mod] using ep
          have out := crossParity ⟨a,ha⟩ ⟨b,hb⟩ ⟨s,hs⟩ ⟨t,ht⟩
            (d (G.inc v (2*h))) (d (G.inc v (2*h+1)))
            (d (G.inc v (2*k))) (d (G.inc v (2*k+1)))
            ⟨(G.c v) % 2,mb _⟩ order hc
          simpa only [Nat.add_mod_mod] using out

theorem labelPort (G : Net) (v i b : ℕ) (hi : i < 4) (hb : b < 2) :
    label G v (2*i+b) = lit G (G.inc v i) b := by
  have h : 2*i+b < 8 := by omega
  have hd : (2*i+b)/2 = i := by omega
  have hm : (2*i+b) % 2 = b := by omega
  simp [label, h, hd, hm]

theorem labelMiddle (G : Net) (v x : ℕ) (hx : 8 ≤ x) (hx' : x < 16) :
    label G v x = middle G v ((x-8)/4) ((x-8)/2 % 2) ((x-8) % 2) := by
  simp only [label,if_neg (not_lt.mpr hx),middle]
  apply congrArg (num G)
  omega

set_option maxHeartbeats 0 in
theorem labelEdges (G : Net) (F Z : Finset ℕ) (v : ℕ) (hv : v < G.nb)
    (a b : ℕ) (he : plain (G.c v % 2) a b = true) :
    Both (line G F Z) (label G v a) (label G v b) := by
  have bound (x : ℕ) (hx : x < 8) : G.inc v (x/2) < G.ne :=
    G.bound v _ hv (by omega)
  have limbEdge (x y : ℕ) (hl : limb x y) :
      G.adj (label G v x).val (label G v y).val := by
    obtain ⟨hx,hy,hy',hp⟩ := hl
    rw [labelMiddle G v y hy hy']
    simp only [label,if_pos hx]
    apply (adjLM G (bound x hx) (by omega) hv (by omega) (by omega) (by omega)).2
    rcases hp with h | h
    · left
      exact ⟨congrArg (G.inc v) (show 2*((y-8)/4) = x/2 by omega),by omega⟩
    · right
      exact ⟨congrArg (G.inc v) (show 2*((y-8)/4)+1 = x/2 by omega),by omega⟩
  have edge : G.adj (label G v a).val (label G v b).val := by
    simp only [plain,decide_eq_true_eq] at he
    rcases he with ⟨ha,hb,eq,ne⟩ | h | h | ⟨ha,ha',hb,hb',p⟩
    · simp only [label,if_pos ha,if_pos hb]
      apply (adjLL G (bound a ha) (bound b hb) (by omega) (by omega)).2
      exact ⟨congrArg (G.inc v) eq,by omega⟩
    · exact limbEdge a b h
    · exact adjSym G (limbEdge b a h)
    · rw [labelMiddle G v a ha ha',labelMiddle G v b hb hb']
      apply (adjMM G hv hv (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)).2
      refine ⟨rfl,?_⟩
      have coords (x : ℕ) (lo : 8 ≤ x) (hi : x < 16) :
          (x-8)/4 = x/4 % 2 ∧ (x-8)/2 % 2 = x/2 % 2 ∧ (x-8) % 2 = x % 2 := by
        exact ⟨by omega,by omega,by omega⟩
      obtain ⟨ah,au,al⟩ := coords a ha ha'
      obtain ⟨bh,bu,bl⟩ := coords b hb hb'
      simpa only [ah,au,al,bh,bu,bl,Nat.add_mod_mod] using p
  exact ⟨⟨_,_,rfl,rfl,decide_eq_true edge⟩,
         ⟨_,_,rfl,rfl,decide_eq_true (adjSym G edge)⟩⟩

theorem pinnedValue (G : Net) (F Z : Finset ℕ) (j b : ℕ)
    (hj : j < G.ne) (hf : j ∈ F) (hb : b < 2) (hr : root G ∉ Z) :
    proj G F Z (lit G j b) = lit G (root G) ((b+bit Z j) % 2) := by
  by_cases h : j = root G
  · subst j
    rw [projRoot G F Z b hb]
    simp [bit, hr, Nat.mod_eq_of_lt hb]
  · have he := litVal G hj hb
    have hd : (lit G j b).val/2 = j := by omega
    have hm : (lit G j b).val % 2 = b := by omega
    have hl : (lit G j b).val < 2*G.ne := by omega
    simp [proj, hl, hd, hf, h, hm]

set_option maxHeartbeats 0 in
theorem endPattern :
    ∀ c a b s t : Fin 2, (c.val + (a.val+b.val+s.val+t.val)) % 2 = 1 →
      let m := 8+2*a.val+(1-b.val)
      let n := 12+2*s.val+(1-t.val)
      plain c.val (2*0+a.val) (2*0+(1-a.val)) = true ∧
      plain c.val (2*0+a.val) m = true ∧
      plain c.val (2*2+s.val) n = true ∧
      plain c.val (2*1+(1-b.val)) m = true ∧
      plain c.val (2*3+(1-t.val)) n = true ∧
      plain c.val m n = true := by decide

set_option maxHeartbeats 0 in
theorem endClique (G : Net) (F Z : Finset ℕ) (v : ℕ) (hv : v < G.nb)
    (hr : root G ∉ Z) (hp : ∀ i, i < 4 → G.inc v i ∈ F)
    (ho : weight G Z v % 2 = 1) : Clique (line G F Z) := by
  let w := fun i => bit Z (G.inc v i)
  have wb (i : ℕ) : w i < 2 := by
    dsimp [w,bit]
    split <;> decide
  let m := 8 + 2*w 0 + (1-w 1)
  let n := 12 + 2*w 2 + (1-w 3)
  have sumEq : (G.c v + (w 0+w 1+w 2+w 3)) % 2 = 1 := by
    simpa [weight,Finset.sum_range_succ,w] using ho
  have par : ((G.c v) % 2 + (w 0+w 1+w 2+w 3)) % 2 = 1 := by
    simpa only [Nat.mod_add_mod] using sumEq
  obtain ⟨e01,e0m,e0n,e1m,e1n,emn⟩ := endPattern ⟨G.c v % 2,by omega⟩
    ⟨w 0,wb 0⟩ ⟨w 1,wb 1⟩ ⟨w 2,wb 2⟩ ⟨w 3,wb 3⟩ par
  have phase (i b k : ℕ) (hi : i < 4) (hb : b < 2) (hk : k < 2)
      (eq : (b+w i) % 2 = k) :
      (line G F Z).p (label G v (2*i+b)) = (line G F Z).p (lit G (root G) k) := by
    rw [labelPort G v i b hi hb]
    change proj G F Z _ = proj G F Z _
    rw [pinnedValue G F Z _ b (G.bound v i hv hi) (hp i hi) hb hr,projRoot G F Z k hk]
    exact congrArg (lit G (root G)) eq
  have p0 (i : ℕ) (hi : i < 4) :=
    phase i (w i) 0 hi (wb i) (by decide) (by omega)
  have p1 (i : ℕ) (hi : i < 4) :=
    phase i (1-w i) 1 hi (by omega) (by decide) (by have h := wb i; omega)
  have ed := labelEdges G F Z v hv
  apply cliqueFour (line G F Z) (lit G (root G) 0) (lit G (root G) 1)
    (label G v m) (label G v n)
  · exact bothCongr (p0 0 (by decide)) (p1 0 (by decide)) (ed _ _ e01)
  · exact bothCongr (p0 0 (by decide)) rfl (ed _ _ e0m)
  · exact bothCongr (p0 2 (by decide)) rfl (ed _ _ e0n)
  · exact bothCongr (p1 1 (by decide)) rfl (ed _ _ e1m)
  · exact bothCongr (p1 3 (by decide)) rfl (ed _ _ e1n)
  · exact ed _ _ emn

theorem pinMap (G : Net) (F Z : Finset ℕ) (t : Line (Vert G)) (e w : ℕ)
    (he : e < G.ne) (hn : e ∉ F) (hr : root G ∈ F) (hz : Z ⊆ F)
    (hw : w < 2) (ht : Strong (line G F Z) t)
    (hx : t.p (lit G e 0) = t.p (lit G (root G) w))
    (hy : t.p (lit G e 1) = t.p (lit G (root G) (1-w))) :
    Maps (line G (insert e F) (if w = 0 then Z else insert e Z)) t := by
  let Z' := if w = 0 then Z else insert e Z
  have hez : e ∉ Z := fun h => hn (hz h)
  have her : e ≠ root G := fun h => hn (h ▸ hr)
  have factor (u : Vert G) : t.p (proj G (insert e F) Z' u) = t.p u := by
    by_cases hnew : u.val < 2*G.ne ∧ u.val/2 = e
    · obtain ⟨hsmall, hd⟩ := hnew
      have hl : u = lit G e (u.val % 2) := by
        apply Fin.ext
        rw [litVal G he (Nat.mod_lt _ (by decide))]
        omega
      have hbit : u.val % 2 = 0 ∨ u.val % 2 = 1 := by omega
      rcases hbit with hb | hb
      · rw [hb] at hl
        rw [hl]
        have h0 := litVal G he (show 0 < 2 by decide)
        have hw' : w = 0 ∨ w = 1 := by omega
        rcases hw' with rfl | rfl <;>
          simpa [proj, Z', h0, Nat.mul_comm 2 e, he, her, bit, hez,
            show e*2 < 2*G.ne by omega] using hx.symm
      · rw [hb] at hl
        rw [hl]
        have h1 := litVal G he (show 1 < 2 by decide)
        have hd1 : (lit G e 1).val/2 = e := by omega
        have hm1 : (lit G e 1).val % 2 = 1 := by omega
        have hs1 : (lit G e 1).val < 2*G.ne := by omega
        have hw' : w = 0 ∨ w = 1 := by omega
        rcases hw' with rfl | rfl <;>
          simpa [proj, Z', hs1, hd1, hm1, her, bit, hez] using hy.symm
    · have eq : proj G (insert e F) Z' u = proj G F Z u := by
        by_cases hl : u.val < 2*G.ne
        · have hd : u.val/2 ≠ e := fun hh => hnew ⟨hl,hh⟩
          by_cases hzero : w = 0 <;> simp [proj, hl, Z', hzero, bit, hd]
        · simp [proj, hl]
      rw [eq]
      exact ht.1 _ _ ((line G F Z).idem u)
  refine ⟨id, ?_, ?_⟩
  · intro u v heq
    exact (factor u).symm.trans ((congrArg t.p heq).trans (factor v))
  · intro u v hd
    exact ⟨u,v,rfl,rfl,ht.2 u v hd⟩

theorem siteSplit (G : Net) (F Z S : Finset ℕ) (r : Region G F Z S)
    (hr : root G ∈ F) (hz : Z ⊆ F) (hrz : root G ∉ Z)
    (v i j : ℕ) (site : Site G F S v i j) (B : Book (Vert G))
    (h0 : Has B (line G (insert (G.inc v j) F) Z))
    (h1 : Has B (line G (insert (G.inc v j) F) (insert (G.inc v j) Z))) :
    Build B (line G F Z) 87 := by
  obtain ⟨hv, hi, hj, hfi, hfj⟩ := site
  have hvb := Finset.mem_range.mp (r.small hv)
  let e := G.inc v j
  let a := lit G (root G) 0
  let b := lit G (root G) 1
  let x := lit G e 0
  let y := lit G e 1
  have hp (w : ℕ) (hw : w < 2) :=
    labelPort G v j w hj hw
  have eb := G.bound v j hvb hj
  have dij : (⟨i,hi⟩ : Fin 4) ≠ ⟨j,hj⟩ := by
    intro eq
    have hij : i = j := congrArg Fin.val eq
    exact hfj (hij ▸ hfi)
  have eplain : plain (G.c v % 2) (2*j+0) (2*j+1) = true := by
    apply decide_eq_true
    left
    exact ⟨by omega,by omega,by omega,by omega⟩
  have hxy := labelEdges G F Z v hvb _ _ eplain
  rw [hp 0 (by decide), hp 1 (by decide)] at hxy
  apply orientations B (line G F Z) a b x y hxy
  · intro C t ht bad
    have run (w : Fin 2)
        (hbad : Both t (lit G e w.val) a ∧ Both t (lit G e w.val) b) :
        Build C t 27 := by
      apply mismatchBuild t C (label G v) ⟨G.c v % 2, Nat.mod_lt _ (by decide)⟩
        ⟨i,hi⟩ ⟨j,hj⟩ w dij
      · intro k l he
        exact bothLift ht (labelEdges G F Z v hvb k l he)
      · intro z hzb
        rw [hp w.val w.isLt, labelPort G v i z hi hzb]
        have pv := pinnedValue G F Z (G.inc v i) z (G.bound v i hvb hi) hfi hzb hrz
        let k := (z+bit Z (G.inc v i)) % 2
        have hk : k < 2 := Nat.mod_lt _ (by decide)
        have eq : t.p (lit G (G.inc v i) z) = t.p (lit G (root G) k) := by
          apply ht.1
          exact pv.trans (projRoot G F Z k hk).symm
        have casesK : k = 0 ∨ k = 1 := by omega
        rcases casesK with h | h
        · rw [h] at eq
          exact bothCongr rfl eq.symm hbad.1
        · rw [h] at eq
          exact bothCongr rfl eq.symm hbad.2
    rcases bad with h | h
    · exact run 0 h
    · exact run 1 h
  · intro C t hBC ht hg
    rcases hg with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · exact push C t (.copy (hBC _ h0)
        (pinMap G F Z t e 0 eb hfj hr hz (by decide) ht hx hy))
    · exact push C t (.copy (hBC _ h1)
        (pinMap G F Z t e 1 eb hfj hr hz (by decide) ht hx hy))

set_option maxHeartbeats 0 in
theorem derive (G : Net) (k : ℕ) :
    ∀ F Z S : Finset ℕ, (avail G F S).card = k →
      root G ∈ F → Z ⊆ F → root G ∉ Z → Region G F Z S →
      ∀ B : Book (Vert G), Build B (line G F Z) (90*k+1) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro F Z S hk hr hz hrz reg B
    rcases siteOrEnd G F Z S hr reg with ⟨v,hv,ho,hp⟩ | ⟨v,i,j,site⟩
    · apply budget (push B _ (.cl (endClique G F Z v
        (Finset.mem_range.mp (reg.small hv)) hrz hp ho)))
      omega
    let e := G.inc v j
    let H := insert e F
    have hn : e ∉ F := site.2.2.2.2
    have hnz : e ∉ Z := fun h => hn (hz h)
    have hne : root G ≠ e := fun h => hn (h ▸ hr)
    have hrH : root G ∈ H := Finset.mem_insert_of_mem hr
    have hzH : Z ⊆ H := fun _ h => Finset.mem_insert_of_mem (hz h)
    have hzH' : insert e Z ⊆ H := Finset.insert_subset_insert _ hz
    have hrz' : root G ∉ insert e Z := by simp [hne,hrz]
    have he : e ∈ avail G F S :=
      memAvail.mpr ⟨⟨v,site.1,j,site.2.2.1,rfl⟩,hn⟩
    have dec : (avail G H S).card < k := hk ▸ freeDecreases he
    rcases pathOrCut G F S reg.small reg.closed e he with ⟨d,hd⟩ | cut
    · have r0 : Region G H Z S := ⟨reg.small,closedInsert reg.closed e,reg.odd⟩
      obtain ⟨C,hBC,hC,lC⟩ := ih _ dec H Z S rfl hrH hzH hrz r0 B
      obtain ⟨D,hCD,hD,lD⟩ := push C _ (.copy hC (switchMap G F Z hr hz e hn d hd))
      obtain ⟨K,hDK,hK,lK⟩ := siteSplit G F Z S reg hr hz hrz v i j site D (hCD _ hC) hD
      exact ⟨K,keepTrans hBC (keepTrans hCD hDK),hK,by omega⟩
    · obtain ⟨T,hT,cT,cU,nT,nU⟩ := cut
      let U := S \ T
      have su : U ⊆ Finset.range G.nb := fun _ h => reg.small (Finset.mem_sdiff.mp h).1
      have part : total G Z U + total G Z T = total G Z S := by
        exact Finset.sum_sdiff hT
      have chT := totalInsert G Z T e hnz
      have chU := totalInsert G Z U e hnz
      change (∑ v ∈ U, hits G e v) = 1 at nU
      rw [nT] at chT
      rw [nU] at chU
      have sz := cutSize G F S T e hT reg.small cT he
      change (avail G H T).card + (avail G H U).card < (avail G F S).card at sz
      rw [hk] at sz
      have oldOdd := reg.odd
      have finish (S0 S1 : Finset ℕ) (r0 : Region G H Z S0)
          (r1 : Region G H (insert e Z) S1)
          (sumLt : (avail G H S0).card + (avail G H S1).card < k) :
          Build B (line G F Z) (90*k+1) := by
        have d0 : (avail G H S0).card < k := by omega
        have d1 : (avail G H S1).card < k := by omega
        obtain ⟨C,hBC,hC,lC⟩ := ih _ d0 H Z S0 rfl hrH hzH hrz r0 B
        obtain ⟨D,hCD,hD,lD⟩ := ih _ d1 H (insert e Z) S1 rfl hrH hzH' hrz' r1 C
        obtain ⟨K,hDK,hK,lK⟩ := siteSplit G F Z S reg hr hz hrz v i j site D (hCD _ hC) hD
        exact ⟨K,keepTrans hBC (keepTrans hCD hDK),hK,by omega⟩
      by_cases ht : total G Z T % 2 = 1
      · exact finish T U ⟨fun _ h => reg.small (hT h),cT,ht⟩
          ⟨su,cU,by omega⟩ sz
      · exact finish U T ⟨su,cU,by omega⟩
          ⟨fun _ h => reg.small (hT h),cT,by omega⟩ (by omega)

theorem sumParity (S : Finset ℕ) (c : ℕ → ℕ) :
    (∑ v ∈ S, c v) % 2 = (S.filter (fun v => c v % 2 = 1)).card % 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    by_cases hp : c a % 2 = 1
    · have hn : a ∉ S.filter (fun v => c v % 2 = 1) :=
        fun h => ha (Finset.mem_filter.mp h).1
      simp only [Finset.sum_insert ha,Finset.filter_insert,if_pos hp,
        Finset.card_insert_of_notMem hn]
      omega
    · simp only [Finset.sum_insert ha,Finset.filter_insert,if_neg hp]
      omega

def initial (G : Net) := line G {root G} ∅

theorem initialId (G : Net) : (initial G).p = fun u => u := by
  funext u
  simp [initial,line,proj]

theorem initialBook (G : Net) :
    ∃ (B : Book (Vert G)) (last : ℕ),
      last < B.len ∧ B.row last = initial G ∧
      last+1 ≤ G.n^2+14*G.n+6504 := by
  let F : Finset ℕ := {root G}
  let S := Finset.range G.nb
  let emptyBook : Book (Vert G) := {
    len := 0
    row := fun _ => initial G
    legal := by intro i hi; omega }
  have hr : root G ∈ F := Finset.mem_singleton_self _
  have hreg : Region G F ∅ S := by
    constructor
    · exact fun _ h => h
    · intro v hv i hi hn w hw l hl eq
      exact Finset.mem_range.mpr hw
    · simpa [total,weight,bit,S] using (sumParity S G.c).trans G.odd
  obtain ⟨B,hkeep,⟨last,hlast,hrow⟩,hlen⟩ :=
    derive G _ F ∅ S rfl hr (Finset.empty_subset _) (Finset.notMem_empty _) hreg emptyBook
  have hs : avail G F S ⊆ Finset.range G.ne := by
    intro e he
    obtain ⟨⟨v,hv,i,hi,eq⟩,hn⟩ := memAvail.mp he
    exact Finset.mem_range.mpr (eq ▸ G.bound v i (Finset.mem_range.mp hv) hi)
  have hcount := Finset.card_le_card hs
  rw [Finset.card_range] at hcount
  change B.len ≤ 0 + (90*(avail G F S).card+1) at hlen
  have hne : 2*G.ne ≤ G.n := by unfold Net.n; omega
  have hsquare : (G.n : ℤ)^2 - 31*(G.n : ℤ) + 6503 ≥ 0 := by
    nlinarith [sq_nonneg (2*(G.n : ℤ)-31)]
  have hbound : 45*G.n+1 ≤ G.n^2+14*G.n+6504 := by
    exact_mod_cast (show 45*(G.n : ℤ)+1 ≤ (G.n : ℤ)^2+14*(G.n : ℤ)+6504 by linarith)
  exact ⟨B,last,hlast,hrow,by omega⟩

end PEqualNP.Outside.L_lib_25481

theorem PEqualNP.Outside.L_lib_25481 :
∀ (nb ne : ℕ) (inc : ℕ → ℕ → ℕ) (c : ℕ → ℕ),
  (∀ v i : ℕ, v < nb → i < 4 → inc v i < ne) →
  (∀ j : ℕ, j < ne → ((Finset.range nb ×ˢ Finset.range 4).filter (fun p => inc p.1 p.2 = j)).card = 2) →
  (∀ u v : ℕ, u < nb → v < nb →
    Relation.ReflTransGen (fun a b : ℕ => a < nb ∧ b < nb ∧ ∃ i : ℕ, i < 4 ∧ ∃ i' : ℕ, i' < 4 ∧ inc a i = inc b i') u v) →
  ((Finset.range nb).filter (fun v => c v % 2 = 1)).card % 2 = 1 →
  let L := 2 * ne
  let A : (ℕ → ℕ) → ℕ → ℕ → Prop := fun c x y =>
    (x < L ∧ y < L ∧ x / 2 = y / 2 ∧ x ≠ y) ∨
    (x < L ∧ L ≤ y ∧ (y - L) / 8 < nb ∧ ((inc ((y - L) / 8) (2 * ((y - L) / 4 % 2)) = x / 2 ∧ x % 2 = (y - L) / 2 % 2) ∨ (inc ((y - L) / 8) (2 * ((y - L) / 4 % 2) + 1) = x / 2 ∧ x % 2 = (y - L) % 2))) ∨
    (y < L ∧ L ≤ x ∧ (x - L) / 8 < nb ∧ ((inc ((x - L) / 8) (2 * ((x - L) / 4 % 2)) = y / 2 ∧ y % 2 = (x - L) / 2 % 2) ∨ (inc ((x - L) / 8) (2 * ((x - L) / 4 % 2) + 1) = y / 2 ∧ y % 2 = (x - L) % 2))) ∨
    (L ≤ x ∧ L ≤ y ∧ (x - L) / 8 = (y - L) / 8 ∧ (x - L) / 8 < nb ∧
      (((x - L) / 4 % 2 = (y - L) / 4 % 2 ∧ (x - L) % 2 = (y - L) % 2 ∧ (x - L) / 2 % 2 ≠ (y - L) / 2 % 2) ∨
       ((x - L) / 4 % 2 ≠ (y - L) / 4 % 2 ∧ ((x - L) / 2 % 2 + (x - L) % 2 + (y - L) / 2 % 2 + (y - L) % 2 + c ((x - L) / 8)) % 2 = 1)))
  let n := L + 8 * nb
  ∃ (len : ℕ) (D : ℕ → Fin n → Fin n → Bool) (p : ℕ → Fin n → Fin n),
    0 < len ∧ len ≤ n ^ 2 + 14 * n + 6504 ∧ (∀ (i : ℕ) (u : Fin n), p i (p i u) = p i u) ∧
    (∀ u v : Fin n, D (len - 1) u v = true ↔ A c u.val v.val) ∧ p (len - 1) = (fun u => u) ∧
    (∀ i, i < len →
      ((∃ f : Fin 4 → Fin n, ∀ x y, x ≠ y → ∃ u v : Fin n, p i u = f x ∧ p i v = f y ∧ D i u v = true) ∨
        (∃ i1 i2 : ℕ, i1 < i ∧ i2 < i ∧ ∃ a b : Fin n,
          p i1 = p i ∧
          D i1 = (fun u v => if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then true else D i u v) ∧
          D i2 = D i ∧
          p i2 = (fun u => if p i u = p i b then p i a else p i u)) ∨
        (∃ i1 : ℕ, i1 < i ∧ ∃ ψ : Fin n → Fin n,
          (∀ u v : Fin n, p i1 u = p i1 v → p i (ψ u) = p i (ψ v)) ∧
          (∀ u v : Fin n, D i1 u v = true → ∃ u' v' : Fin n, p i u' = p i (ψ u) ∧ p i v' = p i (ψ v) ∧ D i u' v' = true)))) := by
  intro nb ne inc c hbound htwice hconn hodd
  have hpos : 0 < nb := by
    by_contra hn
    have hzero : nb = 0 := by omega
    simp [hzero] at hodd
  let G : PEqualNP.Outside.L_lib_25481.Net :=
    ⟨nb,ne,inc,c,hpos,hbound,htwice,hconn,hodd⟩
  obtain ⟨B,last,hlast,hrow,hlen⟩ :=
    PEqualNP.Outside.L_lib_25481.initialBook G
  have lastD (u v : PEqualNP.Outside.L_lib_25481.Vert G) :
      (B.row last).d u v = true ↔ G.adj u.val v.val := by
    rw [hrow]
    exact decide_eq_true_iff
  have lastP := (congrArg PEqualNP.Outside.L_lib_25481.Line.p hrow).trans
    (PEqualNP.Outside.L_lib_25481.initialId G)
  refine ⟨last+1,fun i => (B.row i).d,fun i => (B.row i).p,
    by omega,hlen,fun i => (B.row i).idem,lastD,lastP,?_⟩
  intro i hi
  have rule := B.legal i (show i < B.len by omega)
  cases rule with
  | cl hc => exact Or.inl hc
  | split a b ha hb =>
    obtain ⟨i1,hi1,e1⟩ := ha
    obtain ⟨i2,hi2,e2⟩ := hb
    have hp1 := congrArg PEqualNP.Outside.L_lib_25481.Line.p e1
    have hd1 := congrArg PEqualNP.Outside.L_lib_25481.Line.d e1
    have hd2 := congrArg PEqualNP.Outside.L_lib_25481.Line.d e2
    have hp2 := congrArg PEqualNP.Outside.L_lib_25481.Line.p e2
    exact Or.inr (Or.inl ⟨i1,i2,hi1,hi2,a,b,hp1,hd1,hd2,hp2⟩)
  | copy hs hm =>
    obtain ⟨i1,hi1,eq⟩ := hs
    have maps : PEqualNP.Outside.L_lib_25481.Maps (B.row i1) (B.row i) := eq.symm ▸ hm
    obtain ⟨ψ,hp,hd⟩ := maps
    exact Or.inr (Or.inr ⟨i1,hi1,ψ,hp,hd⟩)
