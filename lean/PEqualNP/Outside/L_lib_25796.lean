import Mathlib.Data.Nat.Dist
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25796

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

private theorem distStep (a b : ℕ) :
    (Nat.dist a (b + 1) : ℤ) ≤ (Nat.dist a b : ℤ) + 1 ∧
    (Nat.dist a b : ℤ) ≤ (Nat.dist a (b + 1) : ℤ) + 1 := by
  unfold Nat.dist
  omega

private def paint (z : ℤ) : Fin 3 :=
  ⟨(z % 3).toNat, by omega⟩

private abbrev Field := ℕ → ℕ → ℤ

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

private theorem fill {ι : Type*} (S : Finset ι) (x y : ι → ℕ) (z : ι → ℤ)
    (bound : ∀ a ∈ S, ∀ b ∈ S,
      |z a - z b| ≤ ((Nat.dist (x a) (x b) + Nat.dist (y a) (y b) : ℕ) : ℤ)) :
    ∃ H : Field, (∀ a ∈ S, H (x a) (y a) = z a) ∧
      (∀ i j, |H i (j+1) - H i j| ≤ 1) ∧ (∀ i j, |H (i+1) j - H i j| ≤ 1) := by
  classical
  by_cases hn : S.Nonempty
  · let c (i j : ℕ) (a : ι) := z a + (Nat.dist (x a) i : ℤ) + (Nat.dist (y a) j : ℤ)
    choose a ha hmin using fun i j => Finset.exists_min_image S (c i j) hn
    let H i j := c i j (a i j)
    refine ⟨H,?_,?_,?_⟩
    · intro b hb
      have hu := hmin (x b) (y b) b hb
      change H (x b) (y b) ≤ c (x b) (y b) b at hu
      simp [c,Nat.dist] at hu
      apply le_antisymm hu
      have hl := (abs_sub_le_iff.mp (bound _ (ha (x b) (y b)) b hb)).2
      dsimp only [H,c]
      push_cast at hl
      omega
    · intro i j
      have h₁ := hmin i (j+1) _ (ha i j)
      have h₂ := hmin i j _ (ha i (j+1))
      have h₃ := distStep (y (a i j)) j
      have h₄ := distStep (y (a i (j+1))) j
      rw [abs_le]
      dsimp only [H,c] at *
      omega
    · intro i j
      have h₁ := hmin (i+1) j _ (ha i j)
      have h₂ := hmin i j _ (ha (i+1) j)
      have h₃ := distStep (x (a i j)) i
      have h₄ := distStep (x (a (i+1) j)) i
      rw [abs_le]
      dsimp only [H,c] at *
      omega
  · exact ⟨fun _ _ => 0,fun a ha => (hn ⟨a,ha⟩).elim,by simp,by simp⟩

private def rounded (n z : ℤ) := paint (n + 2 * ((z-n)/2))

private theorem roundEdge (n u v : ℤ) (h : |v-u| ≤ 1) :
    rounded n u ≠ rounded (n+1) v := by
  intro he
  have := congrArg Fin.val he
  simp only [rounded,paint] at this
  rw [abs_le] at h
  omega

private theorem roundDiag (n m u v : ℤ) (hp : n % 2 = m % 2)
    (h : v-u = 2 ∨ v-u = -2) : rounded n u ≠ rounded m v := by
  intro he
  have := congrArg Fin.val he
  simp only [rounded,paint] at this
  omega

private abbrev Mark := ℕ → ℕ → Fin 3
private abbrev Label := ℕ → ℕ → ℕ
private abbrev Colorable (R C : ℕ) (d : Mark) :=
  ∃ col : ℕ → ℕ → Fin 3,
    (∀ i j, i < R → j+1 < C → col i j ≠ col i (j+1)) ∧
    (∀ i j, i+1 < R → j < C → col i j ≠ col (i+1) j) ∧
    (∀ i j, i+1 < R → j+1 < C → (d i j = 1 → col i j ≠ col (i+1) (j+1)) ∧
      (d i j = 2 → col i (j+1) ≠ col (i+1) j))

private abbrev Forms (R C : ℕ) (d : Mark) (g : Label) (f : ℕ → Field) :=
  ∀ i j, i+1 < R → j+1 < C →
    (d i j = 1 → f (g i j) i (j+1) = f (g i j) (i+1) j ∧
      f (g i j) i j + f (g i j) (i+1) (j+1) = 2*f (g i j) i (j+1) ∧
      |f (g i j) i (j+1) - f (g i j) i j| = 1) ∧
    (d i j = 2 → f (g i j) i j = f (g i j) (i+1) (j+1) ∧
      f (g i j) i (j+1) + f (g i j) (i+1) j = 2*f (g i j) i j ∧
      |f (g i j) i j - f (g i j) i (j+1)| = 1)

private abbrev Pt := ℕ × ℕ

private def gap (p q : Pt) : ℤ := ((Nat.dist p.1 q.1 + Nat.dist p.2 q.2 : ℕ) : ℤ)

private theorem gapComm (p q : Pt) : gap p q = gap q p := by
  simp only [gap, Nat.dist_comm p.1 q.1, Nat.dist_comm p.2 q.2]

private abbrev Valid (R C : ℕ) (s : Pt) := s.1 + 1 < R ∧ s.2 + 1 < C
private abbrev Corner (s p : Pt) :=
  s.1 ≤ p.1 ∧ p.1 ≤ s.1 + 1 ∧ s.2 ≤ p.2 ∧ p.2 ≤ s.2 + 1
private def On (R C : ℕ) (d : Mark) (g : Label) (n : ℕ) (p : Pt) :=
  ∃ s : Pt, Valid R C s ∧ d s.1 s.2 ≠ 0 ∧ g s.1 s.2 = n ∧ Corner s p

private abbrev Lip (h : Field) :=
  (∀ i j, |h i (j+1) - h i j| ≤ 1) ∧ (∀ i j, |h (i+1) j - h i j| ≤ 1)

private abbrev Pairs (R C : ℕ) (d : Mark) (g : Label) (f : ℕ → Field) :=
  ∀ a b, ∃ u : ℤ, ∀ p q, On R C d g a p → On R C d g b q →
    |f a p.1 p.2 - f b q.1 q.2 - u| ≤ gap p q

private theorem liftColor {R C d} (g : Label) (hc : Colorable R C d) :
    ∃ H : Field, Forms R C d g (fun _ => H) ∧
    ∀ i j k l, i < R → j < C → k < R → l < C →
      |H i j - H k l| ≤ gap (i,j) (k,l) := by
  obtain ⟨col,hor,ver,dia⟩ := hc
  let H := height col
  have top (i j : ℕ) (hi : i < R) (hj : j+1 < C) : |H i (j+1) - H i j| = 1 := by
    simpa only [H,height,add_sub_cancel_left] using unitStep _ _ (hor i j hi hj)
  have left (i j : ℕ) (hi : i+1 < R) (hj : j < C) : |H (i+1) j - H i j| = 1 := by
    simp only [H,vertical hor ver i j hi hj,add_sub_cancel_left]
    exact unitStep _ _ (ver i j hi hj)
  refine ⟨H, ?_, globalBound H top left⟩
  intro i j hi hj
  have h₁ := top i j (by omega) hj
  have h₂ := left i j hi (by omega)
  have h₃ := top (i+1) j hi hj
  have h₄ := left i (j+1) hi hj
  rw [abs_eq_max_neg] at h₁ h₂ h₃ h₄
  constructor
  · intro hd
    have hn : H i j ≠ H (i+1) (j+1) := distinctHeight ((dia i j hi hj).1 hd)
    dsimp only
    rw [abs_eq_max_neg]
    omega
  · intro hd
    have hn : H i (j+1) ≠ H (i+1) j := distinctHeight ((dia i j hi hj).2 hd)
    dsimp only
    rw [abs_eq_max_neg]
    omega

private theorem sameBound {R C d g f} (h : Pairs R C d g f) (a : ℕ) (p q : Pt)
    (hp : On R C d g a p) (hq : On R C d g a q) :
    |f a p.1 p.2 - f a q.1 q.2| ≤ gap p q := by
  obtain ⟨u,hu⟩ := h a a
  have h₁ := abs_le.mp (hu p q hp hq)
  have h₂ := abs_le.mp (hu q p hq hp)
  rw [gapComm q p] at h₂
  rw [abs_le]
  omega

private theorem common {R C d g f} (hp : Pairs R C d g f) (a b : ℕ) :
    ∃ (H : Field) (t : ℕ → ℤ), Lip H ∧
    ∀ n, n = a ∨ n = b → ∀ p : Pt, On R C d g n p → H p.1 p.2 = f n p.1 p.2 + t n := by
  classical
  obtain ⟨u,hu⟩ := hp a b
  let t (n : ℕ) : ℤ := if n = a then 0 else u
  have hbnd (n m : ℕ) (hn : n = a ∨ n = b) (hm : m = a ∨ m = b)
      (p q : Pt) (hp' : On R C d g n p) (hq : On R C d g m q) :
      |(f n p.1 p.2 + t n) - (f m q.1 q.2 + t m)| ≤ gap p q := by
    by_cases he : n = m
    · subst m
      simpa using sameBound hp n p q hp' hq
    · rcases hn with rfl | rfl <;> rcases hm with rfl | rfl <;> try contradiction
      · simpa [t, Ne.symm he, sub_sub] using hu p q hp' hq
      · rw [abs_sub_comm, gapComm]
        simpa [t, he, sub_sub] using hu q p hq hp'
  let I := Fin R × Fin C × Bool
  let pt (v : I) : Pt := (v.1.val, v.2.1.val)
  let label (v : I) := if v.2.2 then a else b
  let S := Finset.univ.filter (fun v : I => On R C d g (label v) (pt v))
  have mem (v : I) : v ∈ S ↔ On R C d g (label v) (pt v) := by simp [S]
  have horb (v : I) : label v = a ∨ label v = b := by unfold label; split <;> simp
  obtain ⟨H, pin, hh, hv⟩ := fill S (fun v => (pt v).1) (fun v => (pt v).2)
    (fun v => f (label v) (pt v).1 (pt v).2 + t (label v))
    (fun v hv w hw => hbnd _ _ (horb v) (horb w) _ _ ((mem v).mp hv) ((mem w).mp hw))
  refine ⟨H,t,⟨hh,hv⟩,?_⟩
  intro n hn p hon
  obtain ⟨s,⟨hi,hj⟩,_,_,⟨_,hx,_,hy⟩⟩ := (show On R C d g n p from hon)
  rcases hn with rfl | rfl
  · let v : I := (⟨p.1,by omega⟩,⟨p.2,by omega⟩,true)
    exact pin v ((mem v).mpr hon)
  · let v : I := (⟨p.1,by omega⟩,⟨p.2,by omega⟩,false)
    exact pin v ((mem v).mpr hon)

private abbrev Adj (s t : Pt) :=
  (s.1 = t.1 ∧ (s.2 = t.2+1 ∨ t.2 = s.2+1)) ∨
  (s.2 = t.2 ∧ (s.1 = t.1+1 ∨ t.1 = s.1+1))

private theorem adjSymm {s t : Pt} (h : Adj s t) : Adj t s := by
  unfold Adj at *
  grind

private theorem labelEq {R C : ℕ} {P : ℕ → ℕ → Prop} {label : Label}
    (hh : ∀ i j, i+1 < R → j+2 < C → P i j → P i (j+1) → label i j = label i (j+1))
    (hv : ∀ i j, i+2 < R → j+1 < C → P i j → P (i+1) j → label i j = label (i+1) j)
    {s t : Pt} (hs : Valid R C s) (ht : Valid R C t) (hn : Adj s t)
    (es : P s.1 s.2) (et : P t.1 t.2) : label s.1 s.2 = label t.1 t.2 := by
  obtain ⟨i,j⟩ := s
  obtain ⟨k,l⟩ := t
  change i+1 < R ∧ j+1 < C at hs
  change k+1 < R ∧ l+1 < C at ht
  change (i = k ∧ (j = l+1 ∨ l = j+1)) ∨ (j = l ∧ (i = k+1 ∨ k = i+1)) at hn
  rcases hn with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
  · exact (hh _ _ hs.1 hs.2 et es).symm
  · exact hh _ _ hs.1 ht.2 es et
  · exact (hv _ _ hs.1 hs.2 et es).symm
  · exact hv _ _ ht.1 hs.2 es et

private def Border (R C : ℕ) (d : Mark) (g r : Label) (z n : ℕ) :=
  ∃ e s : Pt, Valid R C e ∧ d e.1 e.2 = 0 ∧ r e.1 e.2 = z ∧
    Valid R C s ∧ d s.1 s.2 ≠ 0 ∧ g s.1 s.2 = n ∧ Adj s e

private theorem twoLabels (B : ℕ → Prop)
    (h : ∀ a b c, B a → B b → B c → a = b ∨ a = c ∨ b = c) :
    ∃ a b : ℕ, ∀ n, B n → n = a ∨ n = b := by
  classical
  by_cases he : ∃ a, B a
  · obtain ⟨a,ha⟩ := he
    by_cases ho : ∃ b, B b ∧ a ≠ b
    · obtain ⟨b,hb,hn⟩ := ho
      exact ⟨a,b,fun n hh => ((h a b n ha hb hh).resolve_left hn).imp Eq.symm Eq.symm⟩
    · exact ⟨a,a,fun n hn => Or.inl (by by_contra hne; exact ho ⟨n,hn,Ne.symm hne⟩)⟩
  · exact ⟨0,0,fun n hn => (he ⟨n,hn⟩).elim⟩

private abbrev Diff (h : Field) (p q : Pt) := h q.1 q.2 - h p.1 p.2

private theorem patches {R C d g f} (r : Label) (hp : Pairs R C d g f)
    (gh : ∀ s t, Valid R C s → Valid R C t → Adj s t → d s.1 s.2 ≠ 0 →
      d t.1 t.2 ≠ 0 → g s.1 s.2 = g t.1 t.2)
    (rh : ∀ s t, Valid R C s → Valid R C t → Adj s t → d s.1 s.2 = 0 →
      d t.1 t.2 = 0 → r s.1 s.2 = r t.1 t.2)
    (two : ∀ z, ∃ a b, ∀ n, Border R C d g r z n → n = a ∨ n = b) :
    ∃ H : Pt → Field, (∀ s, Lip (H s)) ∧
    (∀ s t, Valid R C s → Valid R C t → Adj s t → ∀ p q,
      Corner s p → Corner s q → Corner t p → Corner t q → Diff (H s) p q = Diff (H t) p q) ∧
    (∀ s, Valid R C s → d s.1 s.2 ≠ 0 → ∀ p q, Corner s p → Corner s q →
      Diff (H s) p q = Diff (f (g s.1 s.2)) p q) := by
  classical
  choose A B cover using two
  choose E shift elip ehit using fun z => common hp (A z) (B z)
  choose D off dlip dhit using fun n => common hp n n
  let W (s : Pt) := if d s.1 s.2 = 0 then E (r s.1 s.2) else D (g s.1 s.2)
  have rigid (s : Pt) (hs : Valid R C s) (hd : d s.1 s.2 ≠ 0)
      (p q : Pt) (cp : Corner s p) (cq : Corner s q) :
      Diff (W s) p q = Diff (f (g s.1 s.2)) p q := by
    let n := g s.1 s.2
    have atP := dhit n n (Or.inl rfl) p ⟨s,hs,hd,rfl,cp⟩
    have atQ := dhit n n (Or.inl rfl) q ⟨s,hs,hd,rfl,cq⟩
    simp only [Diff,W,hd,ite_false]
    change D n q.1 q.2 - D n p.1 p.2 = f n q.1 q.2 - f n p.1 p.2
    rw [atP,atQ]
    abel
  have mixed (s t : Pt) (hs : Valid R C s) (ht : Valid R C t) (ha : Adj s t)
      (hd : d s.1 s.2 ≠ 0) (he : d t.1 t.2 = 0) (p q : Pt)
      (cp : Corner s p) (cq : Corner s q) : Diff (W s) p q = Diff (W t) p q := by
    let n := g s.1 s.2
    let z := r t.1 t.2
    have hn := cover z n ⟨t,s,ht,he,rfl,hs,hd,rfl,ha⟩
    have atP := ehit z n hn p ⟨s,hs,hd,rfl,cp⟩
    have atQ := ehit z n hn q ⟨s,hs,hd,rfl,cq⟩
    rw [rigid s hs hd p q cp cq]
    simp only [Diff,W,he,ite_true]
    change f n q.1 q.2 - f n p.1 p.2 = E z q.1 q.2 - E z p.1 p.2
    rw [atP,atQ]
    abel
  refine ⟨W, ?_, ?_, rigid⟩
  · intro s
    unfold W
    split
    · exact elip _
    · exact dlip _
  · intro s t hs ht ha p q sp sq tp tq
    by_cases es : d s.1 s.2 = 0 <;> by_cases et : d t.1 t.2 = 0
    · simp [W,es,et,rh s t hs ht ha es et]
    · exact (mixed t s ht hs (adjSymm ha) et es p q tp tq).symm
    · exact mixed s t hs ht ha es et p q sp sq
    · simp [W,es,et,gh s t hs ht ha es et]

private def down (v : Field) : ℕ → ℤ
  | 0 => 0
  | i+1 => down v i + v i 0

private def integrate (h v : Field) (i : ℕ) : ℕ → ℤ
  | 0 => down v i
  | j+1 => integrate h v i j + h i j

private theorem integrateV {R C : ℕ} (h v : Field)
    (curl : ∀ i j, i+1 < R → j+1 < C → h i j + v i (j+1) = v i j + h (i+1) j)
    (i j : ℕ) (hi : i+1 < R) (hj : j < C) :
    integrate h v (i+1) j = integrate h v i j + v i j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hc := curl i j hi hj
    simp only [integrate, ih (by omega)]
    omega

private abbrev across (w : Field) (i j : ℕ) := w i (j+1) - w i j
private abbrev along (w : Field) (i j : ℕ) := w (i+1) j - w i j

private theorem assemble {R C d g f} (form : Forms R C d g f) (W : Pt → Field)
    (lip : ∀ s, Lip (W s))
    (matchEdge : ∀ s t, Valid R C s → Valid R C t → Adj s t → ∀ p q,
      Corner s p → Corner s q → Corner t p → Corner t q → Diff (W s) p q = Diff (W t) p q)
    (rigid : ∀ s, Valid R C s → d s.1 s.2 ≠ 0 → ∀ p q, Corner s p → Corner s q →
      Diff (W s) p q = Diff (f (g s.1 s.2)) p q) : Colorable R C d := by
  let h (i j : ℕ) := across (W (if i+1 < R then i else i-1,j)) i j
  let v (i j : ℕ) := along (W (i,if j+1 < C then j else j-1)) i j
  have top (i j : ℕ) (hi : i+1 < R) : h i j = across (W (i,j)) i j := by simp [h,hi]
  have left (i j : ℕ) (hj : j+1 < C) : v i j = along (W (i,j)) i j := by simp [v,hj]
  have bot (i j : ℕ) (hi : i+1 < R) (hj : j+1 < C) :
      h (i+1) j = across (W (i,j)) (i+1) j := by
    by_cases hi' : i+1+1 < R
    · rw [top _ _ hi']
      apply matchEdge (i+1,j) (i,j) ⟨hi',hj⟩ ⟨hi,hj⟩ (Or.inr ⟨rfl,Or.inl rfl⟩)
        (i+1,j) (i+1,j+1) <;> simp [Corner]
    · simp [h,hi']
  have right (i j : ℕ) (hi : i+1 < R) (hj : j+1 < C) :
      v i (j+1) = along (W (i,j)) i (j+1) := by
    by_cases hj' : j+1+1 < C
    · rw [left _ _ hj']
      apply matchEdge (i,j+1) (i,j) ⟨hi,hj'⟩ ⟨hi,hj⟩ (Or.inl ⟨rfl,Or.inl rfl⟩)
        (i,j+1) (i+1,j+1) <;> simp [Corner]
    · simp [v,hj']
  have curl (i j : ℕ) (hi : i+1 < R) (hj : j+1 < C) :
      h i j + v i (j+1) = v i j + h (i+1) j := by
    rw [top _ _ hi, left _ _ hj, bot _ _ hi hj, right _ _ hi hj]
    unfold across along
    abel
  let H := integrate h v
  have eh (i j : ℕ) : H i (j+1) = H i j + h i j := rfl
  have ev (i j : ℕ) (hi : i+1 < R) (hj : j < C) : H (i+1) j = H i j + v i j :=
    integrateV h v curl i j hi hj
  refine ⟨fun i j => rounded ((i : ℤ)+j) (H i j), ?_, ?_, ?_⟩
  · intro i j _ _
    simp only [Nat.cast_add,Nat.cast_one]
    apply roundEdge
    rw [eh,add_sub_cancel_left]
    exact (lip _).1 i j
  · intro i j hi hj
    have he : ((i+1 : ℕ) : ℤ) + j = ((i : ℤ)+j)+1 := by omega
    dsimp only
    rw [he]
    apply roundEdge
    rw [ev i j hi hj,add_sub_cancel_left]
    exact (lip _).2 i j
  · intro i j hi hj
    have hr (hd : d i j ≠ 0) := rigid (i,j) ⟨hi,hj⟩ hd
    constructor
    · intro hd
      have hr' := hr (by simp [hd]) (i,j) (i+1,j+1) (by simp [Corner]) (by simp [Corner])
      obtain ⟨_,hs,hu⟩ := (form i j hi hj).1 hd
      rw [abs_eq_max_neg] at hu
      apply roundDiag _ _ _ _ (by push_cast; omega)
      rw [ev i (j+1) hi hj, eh i j, top _ _ hi, right _ _ hi hj]
      dsimp only [Diff] at hr'
      unfold across along
      omega
    · intro hd
      have hr' := hr (by simp [hd]) (i,j+1) (i+1,j) (by simp [Corner]) (by simp [Corner])
      obtain ⟨_,hs,hu⟩ := (form i j hi hj).2 hd
      rw [abs_eq_max_neg] at hu
      apply roundDiag _ _ _ _ (by push_cast; omega)
      rw [ev i j hi (by omega), eh i j, top _ _ hi, left _ _ hj]
      dsimp only [Diff] at hr'
      unfold across along
      omega

private theorem asOffsets {s p : Pt} (h : Corner s p) :
    ∃ a b : ℕ, a ≤ 1 ∧ b ≤ 1 ∧ p = (s.1+a,s.2+b) := by
  unfold Corner at h
  exact ⟨p.1-s.1,p.2-s.2,by omega,by omega,Prod.ext (by dsimp; omega) (by dsimp; omega)⟩

end PEqualNP.Outside.L_lib_25796

theorem PEqualNP.Outside.L_lib_25796 : ∀ (R C : ℕ) (d : ℕ → ℕ → Fin 3) (grp rk reg : ℕ → ℕ → ℕ),
  (∀ i j : ℕ, i + 1 < R → j + 2 < C → d i j ≠ 0 → d i (j + 1) ≠ 0 → grp i j = grp i (j + 1)) →
  (∀ i j : ℕ, i + 2 < R → j + 1 < C → d i j ≠ 0 → d (i + 1) j ≠ 0 → grp i j = grp (i + 1) j) →
  (∀ i j : ℕ, i + 1 < R → j + 1 < C → d i j ≠ 0 → (rk i j = 0 ∨ (∃ k l : ℕ, k + 1 < R ∧ l + 1 < C ∧ d k l ≠ 0 ∧ grp k l = grp i j ∧ rk k l < rk i j ∧ ((k = i ∧ (l = j + 1 ∨ j = l + 1)) ∨ (l = j ∧ (k = i + 1 ∨ i = k + 1)))))) →
  (∀ i j k l : ℕ, i + 1 < R → j + 1 < C → k + 1 < R → l + 1 < C → d i j ≠ 0 → d k l ≠ 0 → grp i j = grp k l → rk i j = 0 → rk k l = 0 → (i = k ∧ j = l)) →
  (∀ i j : ℕ, i + 1 < R → j + 2 < C → d i j = 0 → d i (j + 1) = 0 → reg i j = reg i (j + 1)) →
  (∀ i j : ℕ, i + 2 < R → j + 1 < C → d i j = 0 → d (i + 1) j = 0 → reg i j = reg (i + 1) j) →
  (∀ i1 j1 i2 j2 i3 j3 k1 l1 k2 l2 k3 l3 : ℕ,
     i1 + 1 < R → j1 + 1 < C → d i1 j1 = 0 → i2 + 1 < R → j2 + 1 < C → d i2 j2 = 0 → i3 + 1 < R → j3 + 1 < C → d i3 j3 = 0 →
     reg i1 j1 = reg i2 j2 → reg i2 j2 = reg i3 j3 →
     k1 + 1 < R → l1 + 1 < C → d k1 l1 ≠ 0 → k2 + 1 < R → l2 + 1 < C → d k2 l2 ≠ 0 → k3 + 1 < R → l3 + 1 < C → d k3 l3 ≠ 0 →
     ((k1 = i1 ∧ (l1 = j1 + 1 ∨ j1 = l1 + 1)) ∨ (l1 = j1 ∧ (k1 = i1 + 1 ∨ i1 = k1 + 1))) → ((k2 = i2 ∧ (l2 = j2 + 1 ∨ j2 = l2 + 1)) ∨ (l2 = j2 ∧ (k2 = i2 + 1 ∨ i2 = k2 + 1))) → ((k3 = i3 ∧ (l3 = j3 + 1 ∨ j3 = l3 + 1)) ∨ (l3 = j3 ∧ (k3 = i3 + 1 ∨ i3 = k3 + 1))) →
     (grp k1 l1 = grp k2 l2 ∨ grp k1 l1 = grp k3 l3 ∨ grp k2 l2 = grp k3 l3)) →
  ((∃ col : ℕ → ℕ → Fin 3,
      ((∀ i j : ℕ, i < R → j + 1 < C → col i j ≠ col i (j + 1)) ∧ (∀ i j : ℕ, i + 1 < R → j < C → col i j ≠ col (i + 1) j) ∧ (∀ i j : ℕ, i + 1 < R → j + 1 < C → (d i j = 1 → col i j ≠ col (i + 1) (j + 1)) ∧ (d i j = 2 → col i (j + 1) ≠ col (i + 1) j)))) ↔
   (∃ f : ℕ → ℕ → ℕ → ℤ,
      (∀ i j : ℕ, i + 1 < R → j + 1 < C →
       (d i j = 1 → (f (grp i j) i (j + 1) = f (grp i j) (i + 1) j ∧ f (grp i j) i j + f (grp i j) (i + 1) (j + 1) = 2 * f (grp i j) i (j + 1) ∧ |f (grp i j) i (j + 1) - f (grp i j) i j| = 1)) ∧
       (d i j = 2 → (f (grp i j) i j = f (grp i j) (i + 1) (j + 1) ∧ f (grp i j) i (j + 1) + f (grp i j) (i + 1) j = 2 * f (grp i j) i j ∧ |f (grp i j) i j - f (grp i j) i (j + 1)| = 1))) ∧
      (∀ g e : ℕ, ∃ u : ℤ,
       ∀ i j k l : ℕ, i + 1 < R → j + 1 < C → k + 1 < R → l + 1 < C → d i j ≠ 0 → d k l ≠ 0 → grp i j = g → grp k l = e →
       ∀ a b p q : ℕ, a ≤ 1 → b ≤ 1 → p ≤ 1 → q ≤ 1 →
         |f g (i + a) (j + b) - f e (k + p) (l + q) - u| ≤ ((Nat.dist (i + a) (k + p) + Nat.dist (j + b) (l + q) : ℕ) : ℤ)))) := by
  classical
  intro R C d grp rk reg gh gv _ _ rh rv triple
  constructor
  · intro hc
    obtain ⟨H,hform,bound⟩ := L_lib_25796.liftColor grp hc
    refine ⟨fun _ => H,hform,?_⟩
    intro a b
    refine ⟨0, ?_⟩
    intro i j k l hi hj hk hl _ _ _ _ x y z w hx hy hz hw
    simpa only [sub_zero,L_lib_25796.gap] using bound (i+x) (j+y) (k+z) (l+w)
      (by omega) (by omega) (by omega) (by omega)
  · rintro ⟨f,form,pair⟩
    have hp : L_lib_25796.Pairs R C d grp f := by
      intro a b
      obtain ⟨u,hu⟩ := pair a b
      refine ⟨u,?_⟩
      rintro p q ⟨s,hs,ds,gs,cs⟩ ⟨t,ht,dt,gt,ct⟩
      obtain ⟨x,y,hx,hy,rfl⟩ := L_lib_25796.asOffsets cs
      obtain ⟨z,w,hz,hw,rfl⟩ := L_lib_25796.asOffsets ct
      exact hu s.1 s.2 t.1 t.2 hs.1 hs.2 ht.1 ht.2 ds dt gs gt x y z w hx hy hz hw
    obtain ⟨W,hl,hm,hd⟩ := L_lib_25796.patches reg hp
      (fun _ _ => L_lib_25796.labelEq (P := fun i j => d i j ≠ 0) gh gv)
      (fun _ _ => L_lib_25796.labelEq (P := fun i j => d i j = 0) rh rv) (by
        intro n
        apply L_lib_25796.twoLabels
        rintro a b c ⟨x,s,hx,dx,rx,hs,ds,gs,as'⟩ ⟨y,t,hy,dy,ry,ht,dt,gt,at'⟩
          ⟨z,v,hz,dz,rz,hv,dv,gv',av⟩
        rw [← gs,← gt,← gv']
        exact triple x.1 x.2 y.1 y.2 z.1 z.2 s.1 s.2 t.1 t.2 v.1 v.2
          hx.1 hx.2 dx hy.1 hy.2 dy hz.1 hz.2 dz (rx.trans ry.symm) (ry.trans rz.symm)
          hs.1 hs.2 ds ht.1 ht.2 dt hv.1 hv.2 dv as' at' av)
    exact L_lib_25796.assemble form W hl hm hd
