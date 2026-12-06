import Mathlib.Data.Nat.Dist
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25769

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

private def Form (d : Fin 3) (a b c e : ℤ) :=
  (d = 1 → b = c ∧ a + e = 2*b ∧ |b-a| = 1) ∧
  (d = 2 → a = e ∧ b + c = 2*a ∧ |a-b| = 1)

private theorem cellFit {h f : Field} {i j : ℕ} {d : Fin 3} (hd : d ≠ 0)
    (hf : Form d (f i j) (f i (j+1)) (f (i+1) j) (f (i+1) (j+1)))
    (ht : |h i (j+1) - h i j| = 1)
    (hl : |h (i+1) j - h i j| = 1)
    (hr : |h (i+1) (j+1) - h i (j+1)| = 1)
    (hb : |h (i+1) (j+1) - h (i+1) j| = 1)
    (hg : (d = 1 → h i j ≠ h (i+1) (j+1)) ∧ (d = 2 → h i (j+1) ≠ h (i+1) j)) :
    ∃ v : ℤ × ℤ, (v.1 = 1 ∨ v.1 = -1) ∧ Fits h f i j v := by
  have hd' : d = 1 ∨ d = 2 := by fin_cases d <;> simp_all
  rcases hd' with hd' | hd'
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

private def rimI (S t : ℕ) :=
  if t < S then 0 else if t < 2 * S then t - S else if t < 3 * S then S else 4 * S - t

private def rimJ (S t : ℕ) :=
  if t < S then t else if t < 2 * S then S else if t < 3 * S then 3 * S - t else 0

private theorem rimBounds {S t : ℕ} (ht : t < 4 * S) :
    rimI S t ≤ S ∧ rimJ S t ≤ S ∧
    (rimI S t = 0 ∨ rimI S t = S ∨ rimJ S t = 0 ∨ rimJ S t = S) := by
  unfold rimI rimJ
  split_ifs <;> omega

private theorem rimAdj {S t : ℕ} (ht : t+1 < 4 * S) :
    Adj (rimI S t) (rimJ S t) (rimI S (t+1)) (rimJ S (t+1)) := by
  unfold Adj rimI rimJ
  split_ifs <;> omega

private theorem adjacentUnit {H : Field} {S i j k l : ℕ}
    (hor : ∀ i j, i ≤ S → j < S → |H i (j+1) - H i j| = 1)
    (ver : ∀ i j, i < S → j ≤ S → |H (i+1) j - H i j| = 1)
    (hi : i ≤ S) (hj : j ≤ S) (hk : k ≤ S) (hl : l ≤ S)
    (ha : Adj i j k l) : |H k l - H i j| = 1 := by
  rcases ha with ⟨rfl,rfl | rfl⟩ | ⟨rfl,rfl | rfl⟩
  · exact hor _ _ hi (by omega)
  · rw [abs_sub_comm]
    exact hor _ _ hi (by omega)
  · exact ver _ _ (by omega) hj
  · rw [abs_sub_comm]
    exact ver _ _ (by omega) hj

private theorem increment {x y : ℤ} {a b : ℕ} (hx : x % 3 = a) (hy : y % 3 = b)
    (hu : |y-x| = 1) : y-x = if b = (a+1) % 3 then 1 else -1 := by
  simp only [abs_eq_max_neg] at hu
  split <;> omega

private theorem rimHeight {S : ℕ} (col : ℕ → ℕ → Fin 3) (gb : ℕ → ℕ → ℕ) (hb : ℕ → ℕ)
    (hor : ∀ i j, i ≤ S → j < S → |height col i (j+1) - height col i j| = 1)
    (ver : ∀ i j, i < S → j ≤ S → |height col (i+1) j - height col i j| = 1)
    (boundary : ∀ i j : ℕ, i < S + 1 → j < S + 1 → (i = 0 ∨ i = S ∨ j = 0 ∨ j = S) →
      (col i j).val = gb i j)
    (check : ∀ t : ℕ, t < 4*S → t+1 < 4*S →
      if gb (rimI S (t+1)) (rimJ S (t+1)) = (gb (rimI S t) (rimJ S t) + 1) % 3 then
        hb (t+1) = hb t + 1 else hb t = hb (t+1) + 1) :
    ∀ t, t < 4*S → height col (rimI S t) (rimJ S t) - hb t =
      height col (rimI S 0) (rimJ S 0) - hb 0 := by
  have colorAt (t : ℕ) (ht : t < 4*S) :
      height col (rimI S t) (rimJ S t) % 3 = gb (rimI S t) (rimJ S t) := by
    obtain ⟨hi,hj,he⟩ := rimBounds ht
    rw [heightMod, boundary _ _ (by omega) (by omega) he]
  intro t ht
  induction t with
  | zero => rfl
  | succ t ih =>
    have ht' : t < 4*S := by omega
    obtain ⟨hi,hj,_⟩ := rimBounds ht'
    obtain ⟨hk,hl,_⟩ := rimBounds ht
    have he := increment (colorAt t ht') (colorAt (t+1) ht)
      (adjacentUnit hor ver hi hj hk hl (rimAdj ht))
    have hb' := check t ht' ht
    have hh := ih ht'
    split at he <;> rename_i hp <;> simp only [hp,ite_true,ite_false] at hb' <;> omega

private theorem cycleBound {n : ℕ} (u d : ℕ → ℕ) (z : ℕ → ℤ)
    (link : ∀ t, t < n → (u t : ℤ) - d t ≤ z (t % n) - z ((t+1) % n)) :
    ((List.range n).map u).sum ≤ ((List.range n).map d).sum := by
  have partialSum (k : ℕ) (hk : k ≤ n) :
      (((List.range k).map u).sum : ℤ) - ((List.range k).map d).sum ≤
        z (0 % n) - z (k % n) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h₁ := ih (by omega)
      have h₂ := link k (by omega)
      simp only [List.range_succ,List.map_append,List.map_cons,List.map_nil,List.sum_append,
        List.sum_cons,List.sum_nil,add_zero,Nat.cast_add]
      omega
  have h := partialSum n le_rfl
  simp only [Nat.zero_mod,Nat.mod_self,sub_self] at h
  omega

private def Marks (d a b c e : ℕ) : Prop :=
  (d = 1 ∧ ((b = a+1 ∧ c = a+1 ∧ e = a+2) ∨
             (a = b+1 ∧ a = c+1 ∧ a = e+2))) ∨
  (d = 2 ∧ ((b = a+1 ∧ a = c+1 ∧ e = a) ∨
             (a = b+1 ∧ c = a+1 ∧ e = a)))

private theorem markedFit {H : Field} {f : ℕ → ℕ → ℕ} {i j d : ℕ}
    (marks : Marks d (f i j) (f i (j+1)) (f (i+1) j) (f (i+1) (j+1)))
    (ht : |H i (j+1) - H i j| = 1) (hl : |H (i+1) j - H i j| = 1)
    (hr : |H (i+1) (j+1) - H i (j+1)| = 1)
    (hb : |H (i+1) (j+1) - H (i+1) j| = 1)
    (dg : (d = 1 → H i j ≠ H (i+1) (j+1)) ∧ (d = 2 → H i (j+1) ≠ H (i+1) j)) :
    ∃ v : ℤ × ℤ, (v.1 = 1 ∨ v.1 = -1) ∧ Fits H (fun x y => (f x y : ℤ)) i j v := by
  rcases marks with ⟨rfl,hm⟩ | ⟨rfl,hm⟩
  · apply cellFit (d := 1) (by decide) _ ht hl hr hb
    · simpa using dg
    · simp only [Form,show (1 : Fin 3) ≠ 2 by decide, false_implies,true_implies,and_true,
        abs_eq_max_neg]
      rcases hm with ⟨_,_,_⟩ | ⟨_,_,_⟩ <;> omega
  · apply cellFit (d := 2) (by decide) _ ht hl hr hb
    · simpa using dg
    · simp only [Form,show (2 : Fin 3) ≠ 1 by decide, false_implies,true_implies,true_and,
        abs_eq_max_neg]
      rcases hm with ⟨_,_,_⟩ | ⟨_,_,_⟩ <;> omega

private theorem groups {n S G : ℕ} {D : ℕ → ℕ → ℕ} {cg ci cj cp : ℕ → ℕ}
    {f : ℕ → ℕ → ℕ → ℕ} (H : Field)
    (hor : ∀ i j, i < S+1 → j+1 < S+1 → |H i (j+1) - H i j| = 1)
    (ver : ∀ i j, i+1 < S+1 → j < S+1 → |H (i+1) j - H i j| = 1)
    (diag : ∀ i j, i+1 < S+1 → j+1 < S+1 →
      (D i j = 1 → H i j ≠ H (i+1) (j+1)) ∧ (D i j = 2 → H i (j+1) ≠ H (i+1) j))
    (cells : ∀ k, k < n → ci k + 1 < S+1 ∧ cj k + 1 < S+1 ∧
      (k < G → cg k = k) ∧ (G ≤ k → cp k < k ∧ cg (cp k) = cg k ∧
        Adj (ci k) (cj k) (ci (cp k)) (cj (cp k))) ∧
      Marks (D (ci k) (cj k)) (f (cg k) (ci k) (cj k)) (f (cg k) (ci k) (cj k+1))
        (f (cg k) (ci k+1) (cj k)) (f (cg k) (ci k+1) (cj k+1))) :
    ∃ w : ℕ → ℤ × ℤ, (∀ g, (w g).1 = 1 ∨ (w g).1 = -1) ∧ ∀ k, k < n →
      cg k < G ∧ Fits H (fun x y => (f (cg k) x y : ℤ)) (ci k) (cj k) (w (cg k)) := by
  classical
  have each (k : ℕ) : ∃ v : ℤ × ℤ, (v.1 = 1 ∨ v.1 = -1) ∧
      (k < n → Fits H (fun x y => (f (cg k) x y : ℤ)) (ci k) (cj k) v) := by
    by_cases hk : k < n
    · obtain ⟨hi,hj,_,_,hm⟩ := cells k hk
      obtain ⟨v,hs,hf⟩ := markedFit hm (hor _ _ (by omega) hj)
        (ver _ _ hi (by omega)) (ver _ _ hi hj) (hor _ _ hi hj) (diag _ _ hi hj)
      exact ⟨v,hs,fun _ => hf⟩
    · exact ⟨(1,0),Or.inl rfl,fun h => (hk h).elim⟩
  choose w hs hw using each
  refine ⟨w,hs,?_⟩
  have root (k : ℕ) (hk : k < n) : cg k < G ∧ w (cg k) = w k := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      obtain ⟨hi,hj,hg,hp,_⟩ := cells k hk
      by_cases h : k < G
      · rw [hg h]
        exact ⟨h,rfl⟩
      · obtain ⟨hp,hcg,ha⟩ := hp (by omega)
        have hpn := hp.trans hk
        have hpfit := hw (cp k) hpn
        rw [hcg] at hpfit
        have he := neighbors (hw k hk) hpfit ha (hor _ _ (by omega) hj)
          (ver _ _ hi (by omega)) (ver _ _ hi hj) (hor _ _ hi hj)
        obtain ⟨hg,he'⟩ := ih (cp k) hp hpn
        rw [← hcg]
        exact ⟨hg,he'.trans he.symm⟩
  intro k hk
  obtain ⟨hg,he⟩ := root k hk
  exact ⟨hg,he ▸ hw k hk⟩

private theorem ringLimit {S n : ℕ} (H : Field) (u d x y a b : ℕ → ℕ)
    (hor : ∀ i j, i < S+1 → j+1 < S+1 → |H i (j+1) - H i j| = 1)
    (ver : ∀ i j, i+1 < S+1 → j < S+1 → |H (i+1) j - H i j| = 1)
    (links : ∀ t, t < n → x t ≤ S ∧ y t ≤ S ∧ a t ≤ S ∧ b t ≤ S ∧
      (u t : ℤ) - d t = H (a t) (b t) - H (x t) (y t)) :
    ((List.range n).map u).sum ≤ ((List.range n).map (fun t =>
      d t + Nat.dist (a t) (x ((t+1) % n)) + Nat.dist (b t) (y ((t+1) % n)))).sum := by
  apply cycleBound _ _ (fun t => -H (x t) (y t))
  intro t ht
  let j := (t+1) % n
  have hj : j < n := Nat.mod_lt _ (by omega)
  obtain ⟨_,_,ha,hb,he⟩ := links t ht
  obtain ⟨hx,hy,_⟩ := links j hj
  have h := (abs_le.mp (globalBound H hor ver (a t) (b t) (x j) (y j)
    (by omega) (by omega) (by omega) (by omega))).2
  rw [Nat.mod_eq_of_lt ht]
  change (u t : ℤ) - ((d t + Nat.dist (a t) (x j) + Nat.dist (b t) (y j) : ℕ) : ℤ) ≤
    -H (x t) (y t) - -H (x j) (y j)
  push_cast at h ⊢
  omega

end PEqualNP.Outside.L_lib_25769

open PEqualNP.Outside.L_lib_25769 in
theorem PEqualNP.Outside.L_lib_25769 : ∀ (S : ℕ) (X : List (List ℕ)) (gb : ℕ → ℕ → ℕ) (G : ℕ) (K : List (List ℕ)) (F : List (List (List ℕ))) (HB : List ℕ) (W : List (List (List ℕ))),
  let D : ℕ → ℕ → ℕ := fun i j => (X.getD i []).getD j 0
  let bi : ℕ → ℕ := fun t => if t < S then 0 else if t < 2 * S then t - S else if t < 3 * S then S else 4 * S - t
  let bj : ℕ → ℕ := fun t => if t < S then t else if t < 2 * S then S else if t < 3 * S then 3 * S - t else 0
  let cg : ℕ → ℕ := fun k => (K.getD k []).getD 0 0
  let ci : ℕ → ℕ := fun k => (K.getD k []).getD 1 0
  let cj : ℕ → ℕ := fun k => (K.getD k []).getD 2 0
  let cp : ℕ → ℕ := fun k => (K.getD k []).getD 3 0
  let f : ℕ → ℕ → ℕ → ℕ := fun g i j => ((F.getD g []).getD i []).getD j 0
  let hb : ℕ → ℕ := fun t => HB.getD t 0
  let hp : ℕ → ℕ → ℕ → ℕ := fun v t x => ((W.getD v []).getD t []).getD x 0
  let nh : ℕ → ℕ := fun v => (W.getD v []).length
  let si : ℕ → ℕ → ℕ := fun v t => if hp v t 0 = 0 then ci (hp v t 1) + hp v t 2 / 2 else bi (hp v t 1)
  let sj : ℕ → ℕ → ℕ := fun v t => if hp v t 0 = 0 then cj (hp v t 1) + hp v t 2 % 2 else bj (hp v t 1)
  let ei : ℕ → ℕ → ℕ := fun v t => if hp v t 0 = 0 then ci (hp v t 3) + hp v t 4 / 2 else bi (hp v t 2)
  let ej : ℕ → ℕ → ℕ := fun v t => if hp v t 0 = 0 then cj (hp v t 3) + hp v t 4 % 2 else bj (hp v t 2)
  let up : ℕ → ℕ → ℕ := fun v t =>
    if hp v t 0 = 0 then (if v.testBit (cg (hp v t 1)) = true then f (cg (hp v t 1)) (ei v t) (ej v t) else f (cg (hp v t 1)) (si v t) (sj v t))
    else hb (hp v t 2)
  let dn : ℕ → ℕ → ℕ := fun v t =>
    if hp v t 0 = 0 then (if v.testBit (cg (hp v t 1)) = true then f (cg (hp v t 1)) (si v t) (sj v t) else f (cg (hp v t 1)) (ei v t) (ej v t))
    else hb (hp v t 1)
  let gap : ℕ → ℕ → ℕ := fun a b => (a - b) + (b - a)
  ((∀ k : ℕ, k < K.length →
     ci k + 1 < S + 1 ∧ cj k + 1 < S + 1 ∧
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
  (∀ t : ℕ, t < 4 * S → t + 1 < 4 * S →
     (if gb (bi (t + 1)) (bj (t + 1)) = (gb (bi t) (bj t) + 1) % 3 then hb (t + 1) = hb t + 1 else hb t = hb (t + 1) + 1)) ∧
  (∀ v : ℕ, v < 2 ^ G →
     (∀ t : ℕ, t < nh v →
        (hp v t 0 = 0 → hp v t 1 < K.length ∧ hp v t 3 < K.length ∧ cg (hp v t 1) = cg (hp v t 3) ∧ hp v t 2 < 4 ∧ hp v t 4 < 4) ∧
        (hp v t 0 ≠ 0 → hp v t 1 < 4 * S ∧ hp v t 2 < 4 * S)) ∧
     ((List.range (nh v)).map (fun t => dn v t + gap (ei v t) (si v ((t + 1) % nh v)) + gap (ej v t) (sj v ((t + 1) % nh v)))).sum
       < ((List.range (nh v)).map (fun t => up v t)).sum)) →
  ¬ ∃ col : ℕ → ℕ → Fin 3,
      (((∀ i j : ℕ, i < S + 1 → j + 1 < S + 1 → col i j ≠ col i (j + 1)) ∧ (∀ i j : ℕ, i + 1 < S + 1 → j < S + 1 → col i j ≠ col (i + 1) j) ∧ (∀ i j : ℕ, i + 1 < S + 1 → j + 1 < S + 1 → (D i j = 1 → col i j ≠ col (i + 1) (j + 1)) ∧ (D i j = 2 → col i (j + 1) ≠ col (i + 1) j))) ∧
       (∀ i j : ℕ, i < S + 1 → j < S + 1 → (i = 0 ∨ i = S ∨ j = 0 ∨ j = S) → (col i j).val = gb i j)) := by
  intro S X gb G K F HB W D bi bj cg ci cj cp f hb hp nh si sj ei ej up dn gap
  rintro ⟨cells,bcheck,rings⟩ ⟨col,⟨hor,ver,dia⟩,boundary⟩
  let H := height col
  have top (i j : ℕ) (hi : i < S+1) (hj : j+1 < S+1) : |H i (j+1) - H i j| = 1 := by
    simpa only [H,height,add_sub_cancel_left] using unitStep _ _ (hor i j hi hj)
  have left (i j : ℕ) (hi : i+1 < S+1) (hj : j < S+1) : |H (i+1) j - H i j| = 1 := by
    simp only [H,vertical hor ver i j hi hj,add_sub_cancel_left]
    exact unitStep _ _ (ver i j hi hj)
  obtain ⟨w,sign,fit⟩ := groups (n := K.length) (G := G) (D := D)
    (cg := cg) (ci := ci) (cj := cj) (cp := cp) (f := f) H top left
    (fun i j hi hj => ⟨fun hd => distinctHeight ((dia i j hi hj).1 hd),
      fun hd => distinctHeight ((dia i j hi hj).2 hd)⟩) (by
      intro k hk
      obtain ⟨hi,hj,hg,hp,hm⟩ := cells k hk
      refine ⟨hi,hj,hg,?_,hm⟩
      intro h
      obtain ⟨hlt,he,ha⟩ := hp h
      refine ⟨hlt,he,?_⟩
      unfold Adj
      omega)
  have rim := rimHeight (S := S) col gb hb (fun i j hi hj => top i j (by omega) (by omega))
    (fun i j hi hj => left i j (by omega) (by omega)) boundary bcheck
  let bits (g : ℕ) := decide ((w g).1 = 1)
  let v := pack G bits
  obtain ⟨checks,bad⟩ := rings v (pack_lt G bits)
  apply (Nat.not_lt_of_ge ?_) bad
  apply ringLimit H (up v) (dn v) (si v) (sj v) (ei v) (ej v) top left
  intro t ht
  by_cases hc : hp v t 0 = 0
  · obtain ⟨h₁,h₃,he,h₂,h₄⟩ := (checks t ht).1 hc
    let k := hp v t 1
    let l := hp v t 3
    have hg : cg k = cg l := he
    obtain ⟨hgk,hfk⟩ := fit k h₁
    obtain ⟨_,hfl⟩ := fit l h₃
    rw [← hg] at hfl
    have pk := fitsAt hfk (a := hp v t 2 / 2) (b := hp v t 2 % 2) (by omega) (by omega)
    have pl := fitsAt hfl (a := hp v t 4 / 2) (b := hp v t 4 % 2) (by omega) (by omega)
    have ik := (cells k h₁).1
    have jk := (cells k h₁).2.1
    have il := (cells l h₃).1
    have jl := (cells l h₃).2.1
    simp only [up,dn,si,sj,ei,ej,hc,ite_true]
    change ci k + _ ≤ S ∧ cj k + _ ≤ S ∧ ci l + _ ≤ S ∧ cj l + _ ≤ S ∧ _
    refine ⟨by omega,by omega,by omega,by omega,?_⟩
    have bit := pack_bit G bits (cg k) hgk
    change v.testBit (cg k) = decide ((w (cg k)).1 = 1) at bit
    rcases sign (cg k) with hs | hs
    · have hv : v.testBit (cg k) = true := by simp [bit,hs]
      change v.testBit (cg (hp v t 1)) = true at hv
      simp only [hv,ite_true]
      simp only [hs,one_mul] at pk pl
      exact sub_eq_sub_iff_add_eq_add.mpr (by dsimp only [k,l] at pk pl; omega)
    · have hv : v.testBit (cg k) = false := by simp [bit,hs]
      change v.testBit (cg (hp v t 1)) = false at hv
      simp only [hv,Bool.false_eq_true,ite_false]
      simp only [hs,neg_one_mul] at pk pl
      dsimp only [k,l] at pk pl
      omega
  · obtain ⟨h₁,h₂⟩ := (checks t ht).2 hc
    obtain ⟨hi,hj,_⟩ := rimBounds h₁
    obtain ⟨hk,hl,_⟩ := rimBounds h₂
    simp only [up,dn,si,sj,ei,ej,hc,ite_false]
    refine ⟨hi,hj,hk,hl,?_⟩
    have hstart := rim _ h₁
    have hstop := rim _ h₂
    change (hb _ : ℤ) - hb _ = height col (rimI S _) (rimJ S _) - height col (rimI S _) (rimJ S _)
    omega
