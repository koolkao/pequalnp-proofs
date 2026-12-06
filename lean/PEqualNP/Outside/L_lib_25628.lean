import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25628

def layout (nv nc : ℕ) (var : ℕ → ℕ → ℕ) (neg : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ :=
  let TC := nv + 4 * nc
  fun a b =>
    if b < nv then
      (if a = b then 6
       else if a + b = 2 * nv + 2 then 5
       else if b < a ∧ a + b < 2 * nv + 2 then 2
       else if b + 1 = TC then 10 else 1)
    else if a < nv then
      (if (b - nv) % 4 = 1 ∨ (b - nv) % 4 = 3 then
         (if var ((b - nv) / 4) ((b - nv) % 4 / 2) = a then (if b + 1 = TC then 4 else 8)
          else if var ((b - nv) / 4) ((b - nv) % 4 / 2) < a then 11
          else if b + 1 = TC then 10 else 1)
       else 1)
    else if a = nv then
      (if (b - nv) % 4 = 0 ∨ (b - nv) % 4 = 2 then 6
       else if (b - nv) % 4 = 1 then (if neg ((b - nv) / 4) 0 = true then 7 else 3)
       else (if neg ((b - nv) / 4) 1 = true then 3 else 7))
    else if a = nv + 1 then
      (if (b - nv) % 4 = 0 then 5 else if (b - nv) % 4 = 1 then 1 else if (b - nv) % 4 = 2 then 12 else 10)
    else if a = nv + 2 then
      (if (b - nv) % 4 = 1 then 6
       else if (b - nv) % 4 = 2 then (if neg ((b - nv) / 4) 2 = true then 7 else 3)
       else 0)
    else
      (if (b - nv) % 4 = 1 then
         (if var ((b - nv) / 4) 2 + a = 2 * nv + 2 then 9
          else if var ((b - nv) / 4) 2 + a < 2 * nv + 2 then 11
          else 1)
       else if b + 1 = TC then 10 else 1)

def mark : ℕ → ℕ → ℕ → ℕ :=
  let X : List (List ℕ) := [[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 2, 1, 1, 2, 0, 0, 0, 0], [1, 2, 1, 2, 0, 0, 0, 0, 1, 2, 1, 2], [0, 0, 2, 0, 2, 1, 1, 2, 0, 1, 0, 0], [0, 0, 1, 0, 1, 2, 2, 1, 0, 2, 0, 0], [0, 0, 2, 1, 0, 0, 0, 0, 2, 1, 0, 0], [0, 0, 0, 0, 1, 2, 2, 1, 0, 0, 0, 0], [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0]]
  let Y : List (List ℕ) := [[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0], [1, 2, 1, 2, 0, 0, 1, 2, 1, 2, 1, 2], [0, 0, 2, 0, 2, 1, 0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 1, 0, 0, 0, 0, 2, 0, 0], [0, 0, 2, 0, 2, 0, 0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 1, 2, 2, 1, 0, 2, 0, 0], [0, 0, 2, 1, 0, 0, 0, 0, 2, 1, 0, 0], [0, 0, 0, 0, 1, 2, 2, 1, 0, 0, 0, 0], [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0]]
  let pat : ℕ → ℕ → ℕ → ℕ := fun t i j =>
    if t = 11 then (X.getD i []).getD j 0
    else if t = 12 then (Y.getD i []).getD j 0
    else if t = 0 then 0
    else if i = 4 ∧ j = 4 then (if t = 7 then 2 else 1)
    else if (i = 4 ∧ j < 4 ∧ (t = 1 ∨ t = 3 ∨ t = 4 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10)) ∨ (i = 4 ∧ 4 < j ∧ (t = 1 ∨ t = 5 ∨ t = 6 ∨ t = 8 ∨ t = 9)) ∨
            (j = 4 ∧ i < 4 ∧ (t = 2 ∨ t = 3 ∨ t = 5 ∨ t = 7 ∨ t = 9)) ∨ (j = 4 ∧ 4 < i ∧ (t = 2 ∨ t = 4 ∨ t = 6 ∨ t = 8))
      then (if (i + j) % 2 = 0 then 1 else 2)
    else 0
  pat

def fits (t : ℕ) (w e n s : Bool) : Prop :=
  match t with
  | 0 => True
  | 1 => w = e
  | 2 => n = s
  | 3 => w = n
  | 4 => w = s
  | 5 => e = n
  | 6 => e = s
  | 7 => w = !n
  | 8 => w = e ∧ w = s
  | 9 => w = e ∧ w = n
  | 10 => True
  | 11 => w = e ∧ n = s
  | 12 => w = e ∧ ¬ (w = !n ∧ !n = s)
  | _ => False


def grid (r k : ℕ) (p : ℕ → ℕ → ℕ) (c : ℕ → ℕ → Fin 3) : Prop :=
  (∀ i j, i ≤ r → j < k → c i j ≠ c i (j+1)) ∧
  (∀ i j, i < r → j ≤ k → c i j ≠ c (i+1) j) ∧
  (∀ i j, i < r → j < k →
    (p i j = 1 → c i j ≠ c (i+1) (j+1)) ∧
    (p i j = 2 → c i (j+1) ≠ c (i+1) j))

def bit (a b : Fin 3) : Bool := decide (b = a + 1)

def rim (w e n s : Bool) (i j : ℕ) : Fin 3 :=
  if (i = 5 ∧ j = 0 ∧ w = false) ∨ (i = 5 ∧ j = 12 ∧ e = false) ∨
    (i = 0 ∧ j = 5 ∧ n = false) ∨ (i = 12 ∧ j = 5 ∧ s = false) then 2
  else if (i + j) % 2 = 0 then 0 else 1

def rimOK (c : ℕ → ℕ → Fin 3) (w e n s : Bool) : Prop :=
  ∀ i j, i ≤ 12 → j ≤ 12 → (i = 0 ∨ i = 12 ∨ j = 0 ∨ j = 12) →
    c i j = rim w e n s i j

private def rule (p : ℕ) (h b l r : Bool) : Prop :=
  if p = 1 then h = b ∧ l = r ∧ h = l
  else if p = 2 then h = b ∧ l = r ∧ h = !l
  else (h = b ∧ l = r) ∨ (h = l ∧ b = r)

private theorem squareRule : ∀ (a b c d : Fin 3) (p : Fin 3),
    a ≠ b → a ≠ c → b ≠ d → c ≠ d → (p.val = 1 → a ≠ d) → (p.val = 2 → b ≠ c) →
    rule p.val (bit a b) (bit c d) (bit a c) (bit b d) := by unfold rule; decide

private theorem cells {t : ℕ} {c : ℕ → ℕ → Fin 3} (hg : grid 12 12 (mark t) c)
    (i j : ℕ) (hi : i < 12) (hj : j < 12) :
    rule (mark t i j) (bit (c i j) (c i (j+1))) (bit (c (i+1) j) (c (i+1) (j+1)))
      (bit (c i j) (c (i+1) j)) (bit (c i (j+1)) (c (i+1) (j+1))) := by
  obtain ⟨h,v,g⟩ := hg
  generalize hp : mark t i j = p
  have hh := g i j hi hj
  rw [hp] at hh
  by_cases h1 : p = 1
  · rw [h1] at hh ⊢
    exact squareRule _ _ _ _ 1 (h i j (by omega) hj) (v i j hi (by omega))
      (v i (j+1) hi (by omega)) (h (i+1) j (by omega) hj) hh.1 hh.2
  by_cases h2 : p = 2
  · rw [h2] at hh ⊢
    exact squareRule _ _ _ _ 2 (h i j (by omega) hj) (v i j hi (by omega))
      (v i (j+1) hi (by omega)) (h (i+1) j (by omega) hj) hh.1 hh.2
  simpa [rule,h1,h2] using squareRule _ _ _ _ 0 (h i j (by omega) hj) (v i j hi (by omega))
    (v i (j+1) hi (by omega)) (h (i+1) j (by omega) hj) (by simp) (by simp)

private theorem revFlip {x y : Bool} (h : x = !y) : y = !x := by simp [h]

private theorem force0 (h v : ℕ → ℕ → Bool)
    (_hc : ∀ i j, i < 12 → j < 12 → rule (mark 0 i j) (h i j) (h (i+1) j) (v i j) (v i (j+1))) :
    fits 0 (v 4 0) (v 4 12) (h 0 4) (h 12 4) := by
  trivial

private theorem force1 (h v : ℕ → ℕ → Bool)
    (hc : ∀ i j, i < 12 → j < 12 → rule (mark 1 i j) (h i j) (h (i+1) j) (v i j) (v i (j+1))) :
    fits 1 (v 4 0) (v 4 12) (h 0 4) (h 12 4) := by
  have r4_0 : h 4 0 = h 5 0 ∧ v 4 0 = v 4 1 ∧ h 4 0 = v 4 0 := hc 4 0 (by decide) (by decide)
  have r4_1 : h 4 1 = h 5 1 ∧ v 4 1 = v 4 2 ∧ h 4 1 = !v 4 1 := hc 4 1 (by decide) (by decide)
  have r4_2 : h 4 2 = h 5 2 ∧ v 4 2 = v 4 3 ∧ h 4 2 = v 4 2 := hc 4 2 (by decide) (by decide)
  have r4_3 : h 4 3 = h 5 3 ∧ v 4 3 = v 4 4 ∧ h 4 3 = !v 4 3 := hc 4 3 (by decide) (by decide)
  have r4_4 : h 4 4 = h 5 4 ∧ v 4 4 = v 4 5 ∧ h 4 4 = v 4 4 := hc 4 4 (by decide) (by decide)
  have r4_5 : h 4 5 = h 5 5 ∧ v 4 5 = v 4 6 ∧ h 4 5 = !v 4 5 := hc 4 5 (by decide) (by decide)
  have r4_6 : h 4 6 = h 5 6 ∧ v 4 6 = v 4 7 ∧ h 4 6 = v 4 6 := hc 4 6 (by decide) (by decide)
  have r4_7 : h 4 7 = h 5 7 ∧ v 4 7 = v 4 8 ∧ h 4 7 = !v 4 7 := hc 4 7 (by decide) (by decide)
  have r4_8 : h 4 8 = h 5 8 ∧ v 4 8 = v 4 9 ∧ h 4 8 = v 4 8 := hc 4 8 (by decide) (by decide)
  have r4_9 : h 4 9 = h 5 9 ∧ v 4 9 = v 4 10 ∧ h 4 9 = !v 4 9 := hc 4 9 (by decide) (by decide)
  have r4_10 : h 4 10 = h 5 10 ∧ v 4 10 = v 4 11 ∧ h 4 10 = v 4 10 := hc 4 10 (by decide) (by decide)
  have r4_11 : h 4 11 = h 5 11 ∧ v 4 11 = v 4 12 ∧ h 4 11 = !v 4 11 := hc 4 11 (by decide) (by decide)
  clear hc
  simp only [fits]
  grind

private theorem force2 (h v : ℕ → ℕ → Bool)
    (hc : ∀ i j, i < 12 → j < 12 → rule (mark 2 i j) (h i j) (h (i+1) j) (v i j) (v i (j+1))) :
    fits 2 (v 4 0) (v 4 12) (h 0 4) (h 12 4) := by
  have r0_4 : h 0 4 = h 1 4 ∧ v 0 4 = v 0 5 ∧ h 0 4 = v 0 4 := hc 0 4 (by decide) (by decide)
  have r1_4 : h 1 4 = h 2 4 ∧ v 1 4 = v 1 5 ∧ h 1 4 = !v 1 4 := hc 1 4 (by decide) (by decide)
  have r2_4 : h 2 4 = h 3 4 ∧ v 2 4 = v 2 5 ∧ h 2 4 = v 2 4 := hc 2 4 (by decide) (by decide)
  have r3_4 : h 3 4 = h 4 4 ∧ v 3 4 = v 3 5 ∧ h 3 4 = !v 3 4 := hc 3 4 (by decide) (by decide)
  have r4_4 : h 4 4 = h 5 4 ∧ v 4 4 = v 4 5 ∧ h 4 4 = v 4 4 := hc 4 4 (by decide) (by decide)
  have r5_4 : h 5 4 = h 6 4 ∧ v 5 4 = v 5 5 ∧ h 5 4 = !v 5 4 := hc 5 4 (by decide) (by decide)
  have r6_4 : h 6 4 = h 7 4 ∧ v 6 4 = v 6 5 ∧ h 6 4 = v 6 4 := hc 6 4 (by decide) (by decide)
  have r7_4 : h 7 4 = h 8 4 ∧ v 7 4 = v 7 5 ∧ h 7 4 = !v 7 4 := hc 7 4 (by decide) (by decide)
  have r8_4 : h 8 4 = h 9 4 ∧ v 8 4 = v 8 5 ∧ h 8 4 = v 8 4 := hc 8 4 (by decide) (by decide)
  have r9_4 : h 9 4 = h 10 4 ∧ v 9 4 = v 9 5 ∧ h 9 4 = !v 9 4 := hc 9 4 (by decide) (by decide)
  have r10_4 : h 10 4 = h 11 4 ∧ v 10 4 = v 10 5 ∧ h 10 4 = v 10 4 := hc 10 4 (by decide) (by decide)
  have r11_4 : h 11 4 = h 12 4 ∧ v 11 4 = v 11 5 ∧ h 11 4 = !v 11 4 := hc 11 4 (by decide) (by decide)
  clear hc
  simp only [fits]
  grind

private theorem force3 (h v : ℕ → ℕ → Bool)
    (hc : ∀ i j, i < 12 → j < 12 → rule (mark 3 i j) (h i j) (h (i+1) j) (v i j) (v i (j+1))) :
    fits 3 (v 4 0) (v 4 12) (h 0 4) (h 12 4) := by
  have r0_4 : h 0 4 = h 1 4 ∧ v 0 4 = v 0 5 ∧ h 0 4 = v 0 4 := hc 0 4 (by decide) (by decide)
  have r1_4 : h 1 4 = h 2 4 ∧ v 1 4 = v 1 5 ∧ h 1 4 = !v 1 4 := hc 1 4 (by decide) (by decide)
  have r2_4 : h 2 4 = h 3 4 ∧ v 2 4 = v 2 5 ∧ h 2 4 = v 2 4 := hc 2 4 (by decide) (by decide)
  have r3_4 : h 3 4 = h 4 4 ∧ v 3 4 = v 3 5 ∧ h 3 4 = !v 3 4 := hc 3 4 (by decide) (by decide)
  have r4_0 : h 4 0 = h 5 0 ∧ v 4 0 = v 4 1 ∧ h 4 0 = v 4 0 := hc 4 0 (by decide) (by decide)
  have r4_1 : h 4 1 = h 5 1 ∧ v 4 1 = v 4 2 ∧ h 4 1 = !v 4 1 := hc 4 1 (by decide) (by decide)
  have r4_2 : h 4 2 = h 5 2 ∧ v 4 2 = v 4 3 ∧ h 4 2 = v 4 2 := hc 4 2 (by decide) (by decide)
  have r4_3 : h 4 3 = h 5 3 ∧ v 4 3 = v 4 4 ∧ h 4 3 = !v 4 3 := hc 4 3 (by decide) (by decide)
  have r4_4 : h 4 4 = h 5 4 ∧ v 4 4 = v 4 5 ∧ h 4 4 = v 4 4 := hc 4 4 (by decide) (by decide)
  clear hc
  simp only [fits]
  grind

private theorem force4 (h v : ℕ → ℕ → Bool)
    (hc : ∀ i j, i < 12 → j < 12 → rule (mark 4 i j) (h i j) (h (i+1) j) (v i j) (v i (j+1))) :
    fits 4 (v 4 0) (v 4 12) (h 0 4) (h 12 4) := by
  have r4_0 : h 4 0 = h 5 0 ∧ v 4 0 = v 4 1 ∧ h 4 0 = v 4 0 := hc 4 0 (by decide) (by decide)
  have r4_1 : h 4 1 = h 5 1 ∧ v 4 1 = v 4 2 ∧ h 4 1 = !v 4 1 := hc 4 1 (by decide) (by decide)
  have r4_2 : h 4 2 = h 5 2 ∧ v 4 2 = v 4 3 ∧ h 4 2 = v 4 2 := hc 4 2 (by decide) (by decide)
  have r4_3 : h 4 3 = h 5 3 ∧ v 4 3 = v 4 4 ∧ h 4 3 = !v 4 3 := hc 4 3 (by decide) (by decide)
  have r4_4 : h 4 4 = h 5 4 ∧ v 4 4 = v 4 5 ∧ h 4 4 = v 4 4 := hc 4 4 (by decide) (by decide)
  have r5_4 : h 5 4 = h 6 4 ∧ v 5 4 = v 5 5 ∧ h 5 4 = !v 5 4 := hc 5 4 (by decide) (by decide)
  have r6_4 : h 6 4 = h 7 4 ∧ v 6 4 = v 6 5 ∧ h 6 4 = v 6 4 := hc 6 4 (by decide) (by decide)
  have r7_4 : h 7 4 = h 8 4 ∧ v 7 4 = v 7 5 ∧ h 7 4 = !v 7 4 := hc 7 4 (by decide) (by decide)
  have r8_4 : h 8 4 = h 9 4 ∧ v 8 4 = v 8 5 ∧ h 8 4 = v 8 4 := hc 8 4 (by decide) (by decide)
  have r9_4 : h 9 4 = h 10 4 ∧ v 9 4 = v 9 5 ∧ h 9 4 = !v 9 4 := hc 9 4 (by decide) (by decide)
  have r10_4 : h 10 4 = h 11 4 ∧ v 10 4 = v 10 5 ∧ h 10 4 = v 10 4 := hc 10 4 (by decide) (by decide)
  have r11_4 : h 11 4 = h 12 4 ∧ v 11 4 = v 11 5 ∧ h 11 4 = !v 11 4 := hc 11 4 (by decide) (by decide)
  clear hc
  simp only [fits]
  grind

private theorem force5 (h v : ℕ → ℕ → Bool)
    (hc : ∀ i j, i < 12 → j < 12 → rule (mark 5 i j) (h i j) (h (i+1) j) (v i j) (v i (j+1))) :
    fits 5 (v 4 0) (v 4 12) (h 0 4) (h 12 4) := by
  have r0_4 : h 0 4 = h 1 4 ∧ v 0 4 = v 0 5 ∧ h 0 4 = v 0 4 := hc 0 4 (by decide) (by decide)
  have r1_4 : h 1 4 = h 2 4 ∧ v 1 4 = v 1 5 ∧ h 1 4 = !v 1 4 := hc 1 4 (by decide) (by decide)
  have r2_4 : h 2 4 = h 3 4 ∧ v 2 4 = v 2 5 ∧ h 2 4 = v 2 4 := hc 2 4 (by decide) (by decide)
  have r3_4 : h 3 4 = h 4 4 ∧ v 3 4 = v 3 5 ∧ h 3 4 = !v 3 4 := hc 3 4 (by decide) (by decide)
  have r4_4 : h 4 4 = h 5 4 ∧ v 4 4 = v 4 5 ∧ h 4 4 = v 4 4 := hc 4 4 (by decide) (by decide)
  have r4_5 : h 4 5 = h 5 5 ∧ v 4 5 = v 4 6 ∧ h 4 5 = !v 4 5 := hc 4 5 (by decide) (by decide)
  have r4_6 : h 4 6 = h 5 6 ∧ v 4 6 = v 4 7 ∧ h 4 6 = v 4 6 := hc 4 6 (by decide) (by decide)
  have r4_7 : h 4 7 = h 5 7 ∧ v 4 7 = v 4 8 ∧ h 4 7 = !v 4 7 := hc 4 7 (by decide) (by decide)
  have r4_8 : h 4 8 = h 5 8 ∧ v 4 8 = v 4 9 ∧ h 4 8 = v 4 8 := hc 4 8 (by decide) (by decide)
  have r4_9 : h 4 9 = h 5 9 ∧ v 4 9 = v 4 10 ∧ h 4 9 = !v 4 9 := hc 4 9 (by decide) (by decide)
  have r4_10 : h 4 10 = h 5 10 ∧ v 4 10 = v 4 11 ∧ h 4 10 = v 4 10 := hc 4 10 (by decide) (by decide)
  have r4_11 : h 4 11 = h 5 11 ∧ v 4 11 = v 4 12 ∧ h 4 11 = !v 4 11 := hc 4 11 (by decide) (by decide)
  clear hc
  simp only [fits]
  grind

private theorem force6 (h v : ℕ → ℕ → Bool)
    (hc : ∀ i j, i < 12 → j < 12 → rule (mark 6 i j) (h i j) (h (i+1) j) (v i j) (v i (j+1))) :
    fits 6 (v 4 0) (v 4 12) (h 0 4) (h 12 4) := by
  have r4_4 : h 4 4 = h 5 4 ∧ v 4 4 = v 4 5 ∧ h 4 4 = v 4 4 := hc 4 4 (by decide) (by decide)
  have r4_5 : h 4 5 = h 5 5 ∧ v 4 5 = v 4 6 ∧ h 4 5 = !v 4 5 := hc 4 5 (by decide) (by decide)
  have r4_6 : h 4 6 = h 5 6 ∧ v 4 6 = v 4 7 ∧ h 4 6 = v 4 6 := hc 4 6 (by decide) (by decide)
  have r4_7 : h 4 7 = h 5 7 ∧ v 4 7 = v 4 8 ∧ h 4 7 = !v 4 7 := hc 4 7 (by decide) (by decide)
  have r4_8 : h 4 8 = h 5 8 ∧ v 4 8 = v 4 9 ∧ h 4 8 = v 4 8 := hc 4 8 (by decide) (by decide)
  have r4_9 : h 4 9 = h 5 9 ∧ v 4 9 = v 4 10 ∧ h 4 9 = !v 4 9 := hc 4 9 (by decide) (by decide)
  have r4_10 : h 4 10 = h 5 10 ∧ v 4 10 = v 4 11 ∧ h 4 10 = v 4 10 := hc 4 10 (by decide) (by decide)
  have r4_11 : h 4 11 = h 5 11 ∧ v 4 11 = v 4 12 ∧ h 4 11 = !v 4 11 := hc 4 11 (by decide) (by decide)
  have r5_4 : h 5 4 = h 6 4 ∧ v 5 4 = v 5 5 ∧ h 5 4 = !v 5 4 := hc 5 4 (by decide) (by decide)
  have r6_4 : h 6 4 = h 7 4 ∧ v 6 4 = v 6 5 ∧ h 6 4 = v 6 4 := hc 6 4 (by decide) (by decide)
  have r7_4 : h 7 4 = h 8 4 ∧ v 7 4 = v 7 5 ∧ h 7 4 = !v 7 4 := hc 7 4 (by decide) (by decide)
  have r8_4 : h 8 4 = h 9 4 ∧ v 8 4 = v 8 5 ∧ h 8 4 = v 8 4 := hc 8 4 (by decide) (by decide)
  have r9_4 : h 9 4 = h 10 4 ∧ v 9 4 = v 9 5 ∧ h 9 4 = !v 9 4 := hc 9 4 (by decide) (by decide)
  have r10_4 : h 10 4 = h 11 4 ∧ v 10 4 = v 10 5 ∧ h 10 4 = v 10 4 := hc 10 4 (by decide) (by decide)
  have r11_4 : h 11 4 = h 12 4 ∧ v 11 4 = v 11 5 ∧ h 11 4 = !v 11 4 := hc 11 4 (by decide) (by decide)
  clear hc
  simp only [fits]
  grind

private theorem force7 (h v : ℕ → ℕ → Bool)
    (hc : ∀ i j, i < 12 → j < 12 → rule (mark 7 i j) (h i j) (h (i+1) j) (v i j) (v i (j+1))) :
    fits 7 (v 4 0) (v 4 12) (h 0 4) (h 12 4) := by
  have r0_4 : h 0 4 = h 1 4 ∧ v 0 4 = v 0 5 ∧ h 0 4 = v 0 4 := hc 0 4 (by decide) (by decide)
  have r1_4 : h 1 4 = h 2 4 ∧ v 1 4 = v 1 5 ∧ h 1 4 = !v 1 4 := hc 1 4 (by decide) (by decide)
  have r2_4 : h 2 4 = h 3 4 ∧ v 2 4 = v 2 5 ∧ h 2 4 = v 2 4 := hc 2 4 (by decide) (by decide)
  have r3_4 : h 3 4 = h 4 4 ∧ v 3 4 = v 3 5 ∧ h 3 4 = !v 3 4 := hc 3 4 (by decide) (by decide)
  have r4_0 : h 4 0 = h 5 0 ∧ v 4 0 = v 4 1 ∧ h 4 0 = v 4 0 := hc 4 0 (by decide) (by decide)
  have r4_1 : h 4 1 = h 5 1 ∧ v 4 1 = v 4 2 ∧ h 4 1 = !v 4 1 := hc 4 1 (by decide) (by decide)
  have r4_2 : h 4 2 = h 5 2 ∧ v 4 2 = v 4 3 ∧ h 4 2 = v 4 2 := hc 4 2 (by decide) (by decide)
  have r4_3 : h 4 3 = h 5 3 ∧ v 4 3 = v 4 4 ∧ h 4 3 = !v 4 3 := hc 4 3 (by decide) (by decide)
  have r4_4 : h 4 4 = h 5 4 ∧ v 4 4 = v 4 5 ∧ h 4 4 = !v 4 4 := hc 4 4 (by decide) (by decide)
  clear hc
  have kh1_4 : h 1 4 = h 0 4 := (r0_4.1).symm
  have kh2_4 : h 2 4 = h 0 4 := by
    calc h 2 4 = h 1 4 := (r1_4.1).symm
         _ = _ := by rw [kh1_4]
  have kh3_4 : h 3 4 = h 0 4 := by
    calc h 3 4 = h 2 4 := (r2_4.1).symm
         _ = _ := by rw [kh2_4]
  have kh4_4 : h 4 4 = h 0 4 := by
    calc h 4 4 = h 3 4 := (r3_4.1).symm
         _ = _ := by rw [kh3_4]
  have kv4_4 : v 4 4 = !h 0 4 := by
    calc v 4 4 = !h 4 4 := revFlip r4_4.2.2
         _ = _ := by rw [kh4_4]
  have kv4_3 : v 4 3 = !h 0 4 := by
    calc v 4 3 = v 4 4 := r4_3.2.1
         _ = _ := by rw [kv4_4]
  have kv4_2 : v 4 2 = !h 0 4 := by
    calc v 4 2 = v 4 3 := r4_2.2.1
         _ = _ := by rw [kv4_3]
  have kv4_1 : v 4 1 = !h 0 4 := by
    calc v 4 1 = v 4 2 := r4_1.2.1
         _ = _ := by rw [kv4_2]
  have kv4_0 : v 4 0 = !h 0 4 := by
    calc v 4 0 = v 4 1 := r4_0.2.1
         _ = _ := by rw [kv4_1]
  simp only [fits, kv4_0]


private theorem force8 (h v : ℕ → ℕ → Bool)
    (hc : ∀ i j, i < 12 → j < 12 → rule (mark 8 i j) (h i j) (h (i+1) j) (v i j) (v i (j+1))) :
    fits 8 (v 4 0) (v 4 12) (h 0 4) (h 12 4) := by
  have r4_0 : h 4 0 = h 5 0 ∧ v 4 0 = v 4 1 ∧ h 4 0 = v 4 0 := hc 4 0 (by decide) (by decide)
  have r4_1 : h 4 1 = h 5 1 ∧ v 4 1 = v 4 2 ∧ h 4 1 = !v 4 1 := hc 4 1 (by decide) (by decide)
  have r4_2 : h 4 2 = h 5 2 ∧ v 4 2 = v 4 3 ∧ h 4 2 = v 4 2 := hc 4 2 (by decide) (by decide)
  have r4_3 : h 4 3 = h 5 3 ∧ v 4 3 = v 4 4 ∧ h 4 3 = !v 4 3 := hc 4 3 (by decide) (by decide)
  have r4_4 : h 4 4 = h 5 4 ∧ v 4 4 = v 4 5 ∧ h 4 4 = v 4 4 := hc 4 4 (by decide) (by decide)
  have r4_5 : h 4 5 = h 5 5 ∧ v 4 5 = v 4 6 ∧ h 4 5 = !v 4 5 := hc 4 5 (by decide) (by decide)
  have r4_6 : h 4 6 = h 5 6 ∧ v 4 6 = v 4 7 ∧ h 4 6 = v 4 6 := hc 4 6 (by decide) (by decide)
  have r4_7 : h 4 7 = h 5 7 ∧ v 4 7 = v 4 8 ∧ h 4 7 = !v 4 7 := hc 4 7 (by decide) (by decide)
  have r4_8 : h 4 8 = h 5 8 ∧ v 4 8 = v 4 9 ∧ h 4 8 = v 4 8 := hc 4 8 (by decide) (by decide)
  have r4_9 : h 4 9 = h 5 9 ∧ v 4 9 = v 4 10 ∧ h 4 9 = !v 4 9 := hc 4 9 (by decide) (by decide)
  have r4_10 : h 4 10 = h 5 10 ∧ v 4 10 = v 4 11 ∧ h 4 10 = v 4 10 := hc 4 10 (by decide) (by decide)
  have r4_11 : h 4 11 = h 5 11 ∧ v 4 11 = v 4 12 ∧ h 4 11 = !v 4 11 := hc 4 11 (by decide) (by decide)
  have r5_4 : h 5 4 = h 6 4 ∧ v 5 4 = v 5 5 ∧ h 5 4 = !v 5 4 := hc 5 4 (by decide) (by decide)
  have r6_4 : h 6 4 = h 7 4 ∧ v 6 4 = v 6 5 ∧ h 6 4 = v 6 4 := hc 6 4 (by decide) (by decide)
  have r7_4 : h 7 4 = h 8 4 ∧ v 7 4 = v 7 5 ∧ h 7 4 = !v 7 4 := hc 7 4 (by decide) (by decide)
  have r8_4 : h 8 4 = h 9 4 ∧ v 8 4 = v 8 5 ∧ h 8 4 = v 8 4 := hc 8 4 (by decide) (by decide)
  have r9_4 : h 9 4 = h 10 4 ∧ v 9 4 = v 9 5 ∧ h 9 4 = !v 9 4 := hc 9 4 (by decide) (by decide)
  have r10_4 : h 10 4 = h 11 4 ∧ v 10 4 = v 10 5 ∧ h 10 4 = v 10 4 := hc 10 4 (by decide) (by decide)
  have r11_4 : h 11 4 = h 12 4 ∧ v 11 4 = v 11 5 ∧ h 11 4 = !v 11 4 := hc 11 4 (by decide) (by decide)
  clear hc
  simp only [fits]
  grind

private theorem force9 (h v : ℕ → ℕ → Bool)
    (hc : ∀ i j, i < 12 → j < 12 → rule (mark 9 i j) (h i j) (h (i+1) j) (v i j) (v i (j+1))) :
    fits 9 (v 4 0) (v 4 12) (h 0 4) (h 12 4) := by
  have r0_4 : h 0 4 = h 1 4 ∧ v 0 4 = v 0 5 ∧ h 0 4 = v 0 4 := hc 0 4 (by decide) (by decide)
  have r1_4 : h 1 4 = h 2 4 ∧ v 1 4 = v 1 5 ∧ h 1 4 = !v 1 4 := hc 1 4 (by decide) (by decide)
  have r2_4 : h 2 4 = h 3 4 ∧ v 2 4 = v 2 5 ∧ h 2 4 = v 2 4 := hc 2 4 (by decide) (by decide)
  have r3_4 : h 3 4 = h 4 4 ∧ v 3 4 = v 3 5 ∧ h 3 4 = !v 3 4 := hc 3 4 (by decide) (by decide)
  have r4_0 : h 4 0 = h 5 0 ∧ v 4 0 = v 4 1 ∧ h 4 0 = v 4 0 := hc 4 0 (by decide) (by decide)
  have r4_1 : h 4 1 = h 5 1 ∧ v 4 1 = v 4 2 ∧ h 4 1 = !v 4 1 := hc 4 1 (by decide) (by decide)
  have r4_2 : h 4 2 = h 5 2 ∧ v 4 2 = v 4 3 ∧ h 4 2 = v 4 2 := hc 4 2 (by decide) (by decide)
  have r4_3 : h 4 3 = h 5 3 ∧ v 4 3 = v 4 4 ∧ h 4 3 = !v 4 3 := hc 4 3 (by decide) (by decide)
  have r4_4 : h 4 4 = h 5 4 ∧ v 4 4 = v 4 5 ∧ h 4 4 = v 4 4 := hc 4 4 (by decide) (by decide)
  have r4_5 : h 4 5 = h 5 5 ∧ v 4 5 = v 4 6 ∧ h 4 5 = !v 4 5 := hc 4 5 (by decide) (by decide)
  have r4_6 : h 4 6 = h 5 6 ∧ v 4 6 = v 4 7 ∧ h 4 6 = v 4 6 := hc 4 6 (by decide) (by decide)
  have r4_7 : h 4 7 = h 5 7 ∧ v 4 7 = v 4 8 ∧ h 4 7 = !v 4 7 := hc 4 7 (by decide) (by decide)
  have r4_8 : h 4 8 = h 5 8 ∧ v 4 8 = v 4 9 ∧ h 4 8 = v 4 8 := hc 4 8 (by decide) (by decide)
  have r4_9 : h 4 9 = h 5 9 ∧ v 4 9 = v 4 10 ∧ h 4 9 = !v 4 9 := hc 4 9 (by decide) (by decide)
  have r4_10 : h 4 10 = h 5 10 ∧ v 4 10 = v 4 11 ∧ h 4 10 = v 4 10 := hc 4 10 (by decide) (by decide)
  have r4_11 : h 4 11 = h 5 11 ∧ v 4 11 = v 4 12 ∧ h 4 11 = !v 4 11 := hc 4 11 (by decide) (by decide)
  clear hc
  simp only [fits]
  grind

private theorem force10 (h v : ℕ → ℕ → Bool)
    (_hc : ∀ i j, i < 12 → j < 12 → rule (mark 10 i j) (h i j) (h (i+1) j) (v i j) (v i (j+1))) :
    fits 10 (v 4 0) (v 4 12) (h 0 4) (h 12 4) := by
  trivial

private theorem force11 (h v : ℕ → ℕ → Bool)
    (hc : ∀ i j, i < 12 → j < 12 → rule (mark 11 i j) (h i j) (h (i+1) j) (v i j) (v i (j+1))) :
    fits 11 (v 4 0) (v 4 12) (h 0 4) (h 12 4) := by
  have r0_4 : h 0 4 = h 1 4 ∧ v 0 4 = v 0 5 ∧ h 0 4 = v 0 4 := hc 0 4 (by decide) (by decide)
  have r1_4 : h 1 4 = h 2 4 ∧ v 1 4 = v 1 5 ∧ h 1 4 = !v 1 4 := hc 1 4 (by decide) (by decide)
  have r2_4 : h 2 4 = h 3 4 ∧ v 2 4 = v 2 5 ∧ h 2 4 = v 2 4 := hc 2 4 (by decide) (by decide)
  have r3_4 : h 3 4 = h 4 4 ∧ v 3 4 = v 3 5 ∧ h 3 4 = !v 3 4 := hc 3 4 (by decide) (by decide)
  have r3_5 : h 3 5 = h 4 5 ∧ v 3 5 = v 3 6 ∧ h 3 5 = v 3 5 := hc 3 5 (by decide) (by decide)
  have r3_6 : h 3 6 = h 4 6 ∧ v 3 6 = v 3 7 ∧ h 3 6 = v 3 6 := hc 3 6 (by decide) (by decide)
  have r4_0 : h 4 0 = h 5 0 ∧ v 4 0 = v 4 1 ∧ h 4 0 = v 4 0 := hc 4 0 (by decide) (by decide)
  have r4_1 : h 4 1 = h 5 1 ∧ v 4 1 = v 4 2 ∧ h 4 1 = !v 4 1 := hc 4 1 (by decide) (by decide)
  have r4_2 : h 4 2 = h 5 2 ∧ v 4 2 = v 4 3 ∧ h 4 2 = v 4 2 := hc 4 2 (by decide) (by decide)
  have r4_5 : (h 4 5 = h 5 5 ∧ v 4 5 = v 4 6) ∨ (h 4 5 = v 4 5 ∧ h 5 5 = v 4 6) := hc 4 5 (by decide) (by decide)
  have r4_6 : (h 4 6 = h 5 6 ∧ v 4 6 = v 4 7) ∨ (h 4 6 = v 4 6 ∧ h 5 6 = v 4 7) := hc 4 6 (by decide) (by decide)
  have r4_9 : h 4 9 = h 5 9 ∧ v 4 9 = v 4 10 ∧ h 4 9 = !v 4 9 := hc 4 9 (by decide) (by decide)
  have r4_10 : h 4 10 = h 5 10 ∧ v 4 10 = v 4 11 ∧ h 4 10 = v 4 10 := hc 4 10 (by decide) (by decide)
  have r4_11 : h 4 11 = h 5 11 ∧ v 4 11 = v 4 12 ∧ h 4 11 = !v 4 11 := hc 4 11 (by decide) (by decide)
  have r5_2 : h 5 2 = h 6 2 ∧ v 5 2 = v 5 3 ∧ h 5 2 = !v 5 2 := hc 5 2 (by decide) (by decide)
  have r5_5 : h 5 5 = h 6 5 ∧ v 5 5 = v 5 6 ∧ h 5 5 = v 5 5 := hc 5 5 (by decide) (by decide)
  have r5_6 : h 5 6 = h 6 6 ∧ v 5 6 = v 5 7 ∧ h 5 6 = v 5 6 := hc 5 6 (by decide) (by decide)
  have r5_9 : h 5 9 = h 6 9 ∧ v 5 9 = v 5 10 ∧ h 5 9 = v 5 9 := hc 5 9 (by decide) (by decide)
  have r6_2 : h 6 2 = h 7 2 ∧ v 6 2 = v 6 3 ∧ h 6 2 = v 6 2 := hc 6 2 (by decide) (by decide)
  have r6_4 : h 6 4 = h 7 4 ∧ v 6 4 = v 6 5 ∧ h 6 4 = v 6 4 := hc 6 4 (by decide) (by decide)
  have r6_5 : h 6 5 = h 7 5 ∧ v 6 5 = v 6 6 ∧ h 6 5 = !v 6 5 := hc 6 5 (by decide) (by decide)
  have r6_6 : h 6 6 = h 7 6 ∧ v 6 6 = v 6 7 ∧ h 6 6 = !v 6 6 := hc 6 6 (by decide) (by decide)
  have r6_7 : h 6 7 = h 7 7 ∧ v 6 7 = v 6 8 ∧ h 6 7 = v 6 7 := hc 6 7 (by decide) (by decide)
  have r6_9 : h 6 9 = h 7 9 ∧ v 6 9 = v 6 10 ∧ h 6 9 = !v 6 9 := hc 6 9 (by decide) (by decide)
  have r7_2 : h 7 2 = h 8 2 ∧ v 7 2 = v 7 3 ∧ h 7 2 = !v 7 2 := hc 7 2 (by decide) (by decide)
  have r7_3 : h 7 3 = h 8 3 ∧ v 7 3 = v 7 4 ∧ h 7 3 = v 7 3 := hc 7 3 (by decide) (by decide)
  have r7_4 : (h 7 4 = h 8 4 ∧ v 7 4 = v 7 5) ∨ (h 7 4 = v 7 4 ∧ h 8 4 = v 7 5) := hc 7 4 (by decide) (by decide)
  have r7_5 : (h 7 5 = h 8 5 ∧ v 7 5 = v 7 6) ∨ (h 7 5 = v 7 5 ∧ h 8 5 = v 7 6) := hc 7 5 (by decide) (by decide)
  have r7_6 : (h 7 6 = h 8 6 ∧ v 7 6 = v 7 7) ∨ (h 7 6 = v 7 6 ∧ h 8 6 = v 7 7) := hc 7 6 (by decide) (by decide)
  have r7_7 : (h 7 7 = h 8 7 ∧ v 7 7 = v 7 8) ∨ (h 7 7 = v 7 7 ∧ h 8 7 = v 7 8) := hc 7 7 (by decide) (by decide)
  have r7_8 : h 7 8 = h 8 8 ∧ v 7 8 = v 7 9 ∧ h 7 8 = !v 7 8 := hc 7 8 (by decide) (by decide)
  have r7_9 : h 7 9 = h 8 9 ∧ v 7 9 = v 7 10 ∧ h 7 9 = v 7 9 := hc 7 9 (by decide) (by decide)
  have r8_4 : h 8 4 = h 9 4 ∧ v 8 4 = v 8 5 ∧ h 8 4 = v 8 4 := hc 8 4 (by decide) (by decide)
  have r8_5 : h 8 5 = h 9 5 ∧ v 8 5 = v 8 6 ∧ h 8 5 = !v 8 5 := hc 8 5 (by decide) (by decide)
  have r8_6 : h 8 6 = h 9 6 ∧ v 8 6 = v 8 7 ∧ h 8 6 = !v 8 6 := hc 8 6 (by decide) (by decide)
  have r8_7 : h 8 7 = h 9 7 ∧ v 8 7 = v 8 8 ∧ h 8 7 = v 8 7 := hc 8 7 (by decide) (by decide)
  have r9_4 : h 9 4 = h 10 4 ∧ v 9 4 = v 9 5 ∧ h 9 4 = !v 9 4 := hc 9 4 (by decide) (by decide)
  have r10_4 : h 10 4 = h 11 4 ∧ v 10 4 = v 10 5 ∧ h 10 4 = v 10 4 := hc 10 4 (by decide) (by decide)
  have r11_4 : h 11 4 = h 12 4 ∧ v 11 4 = v 11 5 ∧ h 11 4 = !v 11 4 := hc 11 4 (by decide) (by decide)
  clear hc
  have kh1_4 : h 1 4 = h 0 4 := (r0_4.1).symm
  have kh2_4 : h 2 4 = h 0 4 := by
    calc h 2 4 = h 1 4 := (r1_4.1).symm
         _ = _ := by rw [kh1_4]
  have kh3_4 : h 3 4 = h 0 4 := by
    calc h 3 4 = h 2 4 := (r2_4.1).symm
         _ = _ := by rw [kh2_4]
  have kv3_4 : v 3 4 = !h 0 4 := by
    calc v 3 4 = !h 3 4 := revFlip r3_4.2.2
         _ = _ := by rw [kh3_4]
  have kv3_5 : v 3 5 = !h 0 4 := by
    calc v 3 5 = v 3 4 := (r3_4.2.1).symm
         _ = _ := by rw [kv3_4]
  have kv3_6 : v 3 6 = !h 0 4 := by
    calc v 3 6 = v 3 5 := (r3_5.2.1).symm
         _ = _ := by rw [kv3_5]
  have kh3_5 : h 3 5 = !h 0 4 := by
    calc h 3 5 = v 3 5 := r3_5.2.2
         _ = _ := by rw [kv3_5]
  have kh3_6 : h 3 6 = !h 0 4 := by
    calc h 3 6 = v 3 6 := r3_6.2.2
         _ = _ := by rw [kv3_6]
  have kh4_5 : h 4 5 = !h 0 4 := by
    calc h 4 5 = h 3 5 := (r3_5.1).symm
         _ = _ := by rw [kh3_5]
  have kh4_6 : h 4 6 = !h 0 4 := by
    calc h 4 6 = h 3 6 := (r3_6.1).symm
         _ = _ := by rw [kh3_6]
  have kh6_5 : h 6 5 = h 5 5 := (r5_5.1).symm
  have kv5_5 : v 5 5 = h 5 5 := (r5_5.2.2).symm
  have kh7_5 : h 7 5 = h 5 5 := by
    calc h 7 5 = h 6 5 := (r6_5.1).symm
         _ = _ := by rw [kh6_5]
  have kv6_5 : v 6 5 = !h 5 5 := by
    calc v 6 5 = !h 6 5 := revFlip r6_5.2.2
         _ = _ := by rw [kh6_5]
  have kv5_6 : v 5 6 = h 5 5 := by
    calc v 5 6 = v 5 5 := (r5_5.2.1).symm
         _ = _ := by rw [kv5_5]
  have kv6_4 : v 6 4 = !h 5 5 := by
    calc v 6 4 = v 6 5 := r6_4.2.1
         _ = _ := by rw [kv6_5]
  have kv6_6 : v 6 6 = !h 5 5 := by
    calc v 6 6 = v 6 5 := (r6_5.2.1).symm
         _ = _ := by rw [kv6_5]
  have kh5_6 : h 5 6 = h 5 5 := by
    calc h 5 6 = v 5 6 := r5_6.2.2
         _ = _ := by rw [kv5_6]
  have kh6_4 : h 6 4 = !h 5 5 := by
    calc h 6 4 = v 6 4 := r6_4.2.2
         _ = _ := by rw [kv6_4]
  have kv6_7 : v 6 7 = !h 5 5 := by
    calc v 6 7 = v 6 6 := (r6_6.2.1).symm
         _ = _ := by rw [kv6_6]
  have kh6_6 : h 6 6 = h 5 5 := by
    calc h 6 6 = !v 6 6 := r6_6.2.2
         _ = _ := by rw [kv6_6]; exact Bool.not_not _
  have kh7_4 : h 7 4 = !h 5 5 := by
    calc h 7 4 = h 6 4 := (r6_4.1).symm
         _ = _ := by rw [kh6_4]
  have kh6_7 : h 6 7 = !h 5 5 := by
    calc h 6 7 = v 6 7 := r6_7.2.2
         _ = _ := by rw [kv6_7]
  have kh7_6 : h 7 6 = h 5 5 := by
    calc h 7 6 = h 6 6 := (r6_6.1).symm
         _ = _ := by rw [kh6_6]
  have kh7_7 : h 7 7 = !h 5 5 := by
    calc h 7 7 = h 6 7 := (r6_7.1).symm
         _ = _ := by rw [kh6_7]
  have kh9_4 : h 9 4 = h 8 4 := (r8_4.1).symm
  have kv8_4 : v 8 4 = h 8 4 := (r8_4.2.2).symm
  have kh10_4 : h 10 4 = h 8 4 := by
    calc h 10 4 = h 9 4 := (r9_4.1).symm
         _ = _ := by rw [kh9_4]
  have kv8_5 : v 8 5 = h 8 4 := by
    calc v 8 5 = v 8 4 := (r8_4.2.1).symm
         _ = _ := by rw [kv8_4]
  have kh11_4 : h 11 4 = h 8 4 := by
    calc h 11 4 = h 10 4 := (r10_4.1).symm
         _ = _ := by rw [kh10_4]
  have kv8_6 : v 8 6 = h 8 4 := by
    calc v 8 6 = v 8 5 := (r8_5.2.1).symm
         _ = _ := by rw [kv8_5]
  have kh8_5 : h 8 5 = !h 8 4 := by
    calc h 8 5 = !v 8 5 := r8_5.2.2
         _ = _ := by rw [kv8_5]
  have kh12_4 : h 12 4 = h 8 4 := by
    calc h 12 4 = h 11 4 := (r11_4.1).symm
         _ = _ := by rw [kh11_4]
  have kv8_7 : v 8 7 = h 8 4 := by
    calc v 8 7 = v 8 6 := (r8_6.2.1).symm
         _ = _ := by rw [kv8_6]
  have kh8_6 : h 8 6 = !h 8 4 := by
    calc h 8 6 = !v 8 6 := r8_6.2.2
         _ = _ := by rw [kv8_6]
  have kh8_7 : h 8 7 = h 8 4 := by
    calc h 8 7 = v 8 7 := r8_7.2.2
         _ = _ := by rw [kv8_7]
  have kv4_1 : v 4 1 = v 4 0 := (r4_0.2.1).symm
  have kv4_2 : v 4 2 = v 4 0 := by
    calc v 4 2 = v 4 1 := (r4_1.2.1).symm
         _ = _ := by rw [kv4_1]
  have kh4_2 : h 4 2 = v 4 0 := by
    calc h 4 2 = v 4 2 := r4_2.2.2
         _ = _ := by rw [kv4_2]
  have kh5_2 : h 5 2 = v 4 0 := by
    calc h 5 2 = h 4 2 := (r4_2.1).symm
         _ = _ := by rw [kh4_2]
  have kh6_2 : h 6 2 = v 4 0 := by
    calc h 6 2 = h 5 2 := (r5_2.1).symm
         _ = _ := by rw [kh5_2]
  have kh7_2 : h 7 2 = v 4 0 := by
    calc h 7 2 = h 6 2 := (r6_2.1).symm
         _ = _ := by rw [kh6_2]
  have kv7_2 : v 7 2 = !v 4 0 := by
    calc v 7 2 = !h 7 2 := revFlip r7_2.2.2
         _ = _ := by rw [kh7_2]
  have kv7_3 : v 7 3 = !v 4 0 := by
    calc v 7 3 = v 7 2 := (r7_2.2.1).symm
         _ = _ := by rw [kv7_2]
  have kv7_4 : v 7 4 = !v 4 0 := by
    calc v 7 4 = v 7 3 := (r7_3.2.1).symm
         _ = _ := by rw [kv7_3]
  have kv4_11 : v 4 11 = v 4 12 := r4_11.2.1
  have kv4_10 : v 4 10 = v 4 12 := by
    calc v 4 10 = v 4 11 := r4_10.2.1
         _ = _ := by rw [kv4_11]
  have kv4_9 : v 4 9 = v 4 12 := by
    calc v 4 9 = v 4 10 := r4_9.2.1
         _ = _ := by rw [kv4_10]
  have kh4_9 : h 4 9 = !v 4 12 := by
    calc h 4 9 = !v 4 9 := r4_9.2.2
         _ = _ := by rw [kv4_9]
  have kh5_9 : h 5 9 = !v 4 12 := by
    calc h 5 9 = h 4 9 := (r4_9.1).symm
         _ = _ := by rw [kh4_9]
  have kh6_9 : h 6 9 = !v 4 12 := by
    calc h 6 9 = h 5 9 := (r5_9.1).symm
         _ = _ := by rw [kh5_9]
  have kh7_9 : h 7 9 = !v 4 12 := by
    calc h 7 9 = h 6 9 := (r6_9.1).symm
         _ = _ := by rw [kh6_9]
  have kv7_9 : v 7 9 = !v 4 12 := by
    calc v 7 9 = h 7 9 := (r7_9.2.2).symm
         _ = _ := by rw [kh7_9]
  have kv7_8 : v 7 8 = !v 4 12 := by
    calc v 7 8 = v 7 9 := r7_8.2.1
         _ = _ := by rw [kv7_9]
  revert r4_5 r4_6 r7_4 r7_5 r7_6 r7_7
  simp only [fits, kh4_5, kh4_6, kh5_6, kh7_4, kh7_5, kh7_6, kh7_7, kh8_5, kh8_6, kh8_7, kh12_4, kv7_4, kv7_8]
  generalize (h 0 4) = b0, (h 5 5) = b1, (h 8 4) = b2, (v 4 0) = b3, (v 4 5) = b4, (v 4 6) = b5, (v 4 7) = b6, (v 4 12) = b7, (v 7 5) = b8, (v 7 6) = b9, (v 7 7) = b10
  revert b2 b3 b4 b5 b6 b7 b8 b9 b10
  cases b0 <;> cases b1 <;> decide


private theorem force12 (h v : ℕ → ℕ → Bool)
    (hc : ∀ i j, i < 12 → j < 12 → rule (mark 12 i j) (h i j) (h (i+1) j) (v i j) (v i (j+1))) :
    fits 12 (v 4 0) (v 4 12) (h 0 4) (h 12 4) := by
  have r0_4 : h 0 4 = h 1 4 ∧ v 0 4 = v 0 5 ∧ h 0 4 = v 0 4 := hc 0 4 (by decide) (by decide)
  have r1_4 : h 1 4 = h 2 4 ∧ v 1 4 = v 1 5 ∧ h 1 4 = !v 1 4 := hc 1 4 (by decide) (by decide)
  have r2_4 : h 2 4 = h 3 4 ∧ v 2 4 = v 2 5 ∧ h 2 4 = v 2 4 := hc 2 4 (by decide) (by decide)
  have r3_4 : h 3 4 = h 4 4 ∧ v 3 4 = v 3 5 ∧ h 3 4 = !v 3 4 := hc 3 4 (by decide) (by decide)
  have r3_5 : h 3 5 = h 4 5 ∧ v 3 5 = v 3 6 ∧ h 3 5 = v 3 5 := hc 3 5 (by decide) (by decide)
  have r4_0 : h 4 0 = h 5 0 ∧ v 4 0 = v 4 1 ∧ h 4 0 = v 4 0 := hc 4 0 (by decide) (by decide)
  have r4_1 : h 4 1 = h 5 1 ∧ v 4 1 = v 4 2 ∧ h 4 1 = !v 4 1 := hc 4 1 (by decide) (by decide)
  have r4_2 : h 4 2 = h 5 2 ∧ v 4 2 = v 4 3 ∧ h 4 2 = v 4 2 := hc 4 2 (by decide) (by decide)
  have r4_3 : h 4 3 = h 5 3 ∧ v 4 3 = v 4 4 ∧ h 4 3 = !v 4 3 := hc 4 3 (by decide) (by decide)
  have r4_4 : (h 4 4 = h 5 4 ∧ v 4 4 = v 4 5) ∨ (h 4 4 = v 4 4 ∧ h 5 4 = v 4 5) := hc 4 4 (by decide) (by decide)
  have r4_5 : (h 4 5 = h 5 5 ∧ v 4 5 = v 4 6) ∨ (h 4 5 = v 4 5 ∧ h 5 5 = v 4 6) := hc 4 5 (by decide) (by decide)
  have r4_6 : h 4 6 = h 5 6 ∧ v 4 6 = v 4 7 ∧ h 4 6 = v 4 6 := hc 4 6 (by decide) (by decide)
  have r4_7 : h 4 7 = h 5 7 ∧ v 4 7 = v 4 8 ∧ h 4 7 = !v 4 7 := hc 4 7 (by decide) (by decide)
  have r4_8 : h 4 8 = h 5 8 ∧ v 4 8 = v 4 9 ∧ h 4 8 = v 4 8 := hc 4 8 (by decide) (by decide)
  have r4_9 : h 4 9 = h 5 9 ∧ v 4 9 = v 4 10 ∧ h 4 9 = !v 4 9 := hc 4 9 (by decide) (by decide)
  have r4_10 : h 4 10 = h 5 10 ∧ v 4 10 = v 4 11 ∧ h 4 10 = v 4 10 := hc 4 10 (by decide) (by decide)
  have r4_11 : h 4 11 = h 5 11 ∧ v 4 11 = v 4 12 ∧ h 4 11 = !v 4 11 := hc 4 11 (by decide) (by decide)
  have r5_4 : h 5 4 = h 6 4 ∧ v 5 4 = v 5 5 ∧ h 5 4 = !v 5 4 := hc 5 4 (by decide) (by decide)
  have r5_5 : h 5 5 = h 6 5 ∧ v 5 5 = v 5 6 ∧ h 5 5 = v 5 5 := hc 5 5 (by decide) (by decide)
  have r6_4 : h 6 4 = h 7 4 ∧ v 6 4 = v 6 5 ∧ h 6 4 = v 6 4 := hc 6 4 (by decide) (by decide)
  have r7_4 : h 7 4 = h 8 4 ∧ v 7 4 = v 7 5 ∧ h 7 4 = !v 7 4 := hc 7 4 (by decide) (by decide)
  have r8_4 : h 8 4 = h 9 4 ∧ v 8 4 = v 8 5 ∧ h 8 4 = v 8 4 := hc 8 4 (by decide) (by decide)
  have r8_5 : h 8 5 = h 9 5 ∧ v 8 5 = v 8 6 ∧ h 8 5 = !v 8 5 := hc 8 5 (by decide) (by decide)
  have r8_6 : h 8 6 = h 9 6 ∧ v 8 6 = v 8 7 ∧ h 8 6 = !v 8 6 := hc 8 6 (by decide) (by decide)
  have r9_5 : (h 9 5 = h 10 5 ∧ v 9 5 = v 9 6) ∨ (h 9 5 = v 9 5 ∧ h 10 5 = v 9 6) := hc 9 5 (by decide) (by decide)
  have r9_6 : (h 9 6 = h 10 6 ∧ v 9 6 = v 9 7) ∨ (h 9 6 = v 9 6 ∧ h 10 6 = v 9 7) := hc 9 6 (by decide) (by decide)
  have r10_4 : h 10 4 = h 11 4 ∧ v 10 4 = v 10 5 ∧ h 10 4 = v 10 4 := hc 10 4 (by decide) (by decide)
  have r10_5 : h 10 5 = h 11 5 ∧ v 10 5 = v 10 6 ∧ h 10 5 = !v 10 5 := hc 10 5 (by decide) (by decide)
  have r10_6 : h 10 6 = h 11 6 ∧ v 10 6 = v 10 7 ∧ h 10 6 = !v 10 6 := hc 10 6 (by decide) (by decide)
  have r11_4 : h 11 4 = h 12 4 ∧ v 11 4 = v 11 5 ∧ h 11 4 = !v 11 4 := hc 11 4 (by decide) (by decide)
  clear hc
  have kh1_4 : h 1 4 = h 0 4 := (r0_4.1).symm
  have kh2_4 : h 2 4 = h 0 4 := by
    calc h 2 4 = h 1 4 := (r1_4.1).symm
         _ = _ := by rw [kh1_4]
  have kh3_4 : h 3 4 = h 0 4 := by
    calc h 3 4 = h 2 4 := (r2_4.1).symm
         _ = _ := by rw [kh2_4]
  have kh4_4 : h 4 4 = h 0 4 := by
    calc h 4 4 = h 3 4 := (r3_4.1).symm
         _ = _ := by rw [kh3_4]
  have kv3_4 : v 3 4 = !h 0 4 := by
    calc v 3 4 = !h 3 4 := revFlip r3_4.2.2
         _ = _ := by rw [kh3_4]
  have kv3_5 : v 3 5 = !h 0 4 := by
    calc v 3 5 = v 3 4 := (r3_4.2.1).symm
         _ = _ := by rw [kv3_4]
  have kh3_5 : h 3 5 = !h 0 4 := by
    calc h 3 5 = v 3 5 := r3_5.2.2
         _ = _ := by rw [kv3_5]
  have kh4_5 : h 4 5 = !h 0 4 := by
    calc h 4 5 = h 3 5 := (r3_5.1).symm
         _ = _ := by rw [kh3_5]
  have kh6_4 : h 6 4 = h 5 4 := (r5_4.1).symm
  have kv5_4 : v 5 4 = !h 5 4 := revFlip r5_4.2.2
  have kh7_4 : h 7 4 = h 5 4 := by
    calc h 7 4 = h 6 4 := (r6_4.1).symm
         _ = _ := by rw [kh6_4]
  have kv5_5 : v 5 5 = !h 5 4 := by
    calc v 5 5 = v 5 4 := (r5_4.2.1).symm
         _ = _ := by rw [kv5_4]
  have kh8_4 : h 8 4 = h 5 4 := by
    calc h 8 4 = h 7 4 := (r7_4.1).symm
         _ = _ := by rw [kh7_4]
  have kh5_5 : h 5 5 = !h 5 4 := by
    calc h 5 5 = v 5 5 := r5_5.2.2
         _ = _ := by rw [kv5_5]
  have kv8_4 : v 8 4 = h 5 4 := by
    calc v 8 4 = h 8 4 := (r8_4.2.2).symm
         _ = _ := by rw [kh8_4]
  have kv8_5 : v 8 5 = h 5 4 := by
    calc v 8 5 = v 8 4 := (r8_4.2.1).symm
         _ = _ := by rw [kv8_4]
  have kv8_6 : v 8 6 = h 5 4 := by
    calc v 8 6 = v 8 5 := (r8_5.2.1).symm
         _ = _ := by rw [kv8_5]
  have kh8_5 : h 8 5 = !h 5 4 := by
    calc h 8 5 = !v 8 5 := r8_5.2.2
         _ = _ := by rw [kv8_5]
  have kh8_6 : h 8 6 = !h 5 4 := by
    calc h 8 6 = !v 8 6 := r8_6.2.2
         _ = _ := by rw [kv8_6]
  have kh9_5 : h 9 5 = !h 5 4 := by
    calc h 9 5 = h 8 5 := (r8_5.1).symm
         _ = _ := by rw [kh8_5]
  have kh9_6 : h 9 6 = !h 5 4 := by
    calc h 9 6 = h 8 6 := (r8_6.1).symm
         _ = _ := by rw [kh8_6]
  have kv10_5 : v 10 5 = !h 10 5 := revFlip r10_5.2.2
  have kv10_4 : v 10 4 = !h 10 5 := by
    calc v 10 4 = v 10 5 := r10_4.2.1
         _ = _ := by rw [kv10_5]
  have kv10_6 : v 10 6 = !h 10 5 := by
    calc v 10 6 = v 10 5 := (r10_5.2.1).symm
         _ = _ := by rw [kv10_5]
  have kh10_4 : h 10 4 = !h 10 5 := by
    calc h 10 4 = v 10 4 := r10_4.2.2
         _ = _ := by rw [kv10_4]
  have kh10_6 : h 10 6 = h 10 5 := by
    calc h 10 6 = !v 10 6 := r10_6.2.2
         _ = _ := by rw [kv10_6]; exact Bool.not_not _
  have kh11_4 : h 11 4 = !h 10 5 := by
    calc h 11 4 = h 10 4 := (r10_4.1).symm
         _ = _ := by rw [kh10_4]
  have kh12_4 : h 12 4 = !h 10 5 := by
    calc h 12 4 = h 11 4 := (r11_4.1).symm
         _ = _ := by rw [kh11_4]
  have kv4_1 : v 4 1 = v 4 0 := (r4_0.2.1).symm
  have kv4_2 : v 4 2 = v 4 0 := by
    calc v 4 2 = v 4 1 := (r4_1.2.1).symm
         _ = _ := by rw [kv4_1]
  have kv4_3 : v 4 3 = v 4 0 := by
    calc v 4 3 = v 4 2 := (r4_2.2.1).symm
         _ = _ := by rw [kv4_2]
  have kv4_4 : v 4 4 = v 4 0 := by
    calc v 4 4 = v 4 3 := (r4_3.2.1).symm
         _ = _ := by rw [kv4_3]
  have kv4_7 : v 4 7 = v 4 6 := (r4_6.2.1).symm
  have kv4_8 : v 4 8 = v 4 6 := by
    calc v 4 8 = v 4 7 := (r4_7.2.1).symm
         _ = _ := by rw [kv4_7]
  have kv4_9 : v 4 9 = v 4 6 := by
    calc v 4 9 = v 4 8 := (r4_8.2.1).symm
         _ = _ := by rw [kv4_8]
  have kv4_10 : v 4 10 = v 4 6 := by
    calc v 4 10 = v 4 9 := (r4_9.2.1).symm
         _ = _ := by rw [kv4_9]
  have kv4_11 : v 4 11 = v 4 6 := by
    calc v 4 11 = v 4 10 := (r4_10.2.1).symm
         _ = _ := by rw [kv4_10]
  have kv4_12 : v 4 12 = v 4 6 := by
    calc v 4 12 = v 4 11 := (r4_11.2.1).symm
         _ = _ := by rw [kv4_11]
  revert r4_4 r4_5 r9_5 r9_6
  simp only [fits, kh4_4, kh4_5, kh5_5, kh9_5, kh9_6, kh10_6, kh12_4, kv4_4, kv4_12]
  generalize (h 0 4) = b0, (h 5 4) = b1, (h 10 5) = b2, (v 4 0) = b3, (v 4 5) = b4, (v 4 6) = b5, (v 9 5) = b6, (v 9 6) = b7, (v 9 7) = b8
  revert b0 b1 b2 b3 b4 b5 b6 b7 b8
  decide


private theorem localOut {t : ℕ} {c : ℕ → ℕ → Fin 3} (ht : t < 13) (hg : grid 12 12 (mark t) c) :
    fits t (bit (c 4 0) (c 5 0)) (bit (c 4 12) (c 5 12))
      (bit (c 0 4) (c 0 5)) (bit (c 12 4) (c 12 5)) := by
  let h i j := bit (c i j) (c i (j+1))
  let v i j := bit (c i j) (c (i+1) j)
  change fits t (v 4 0) (v 4 12) (h 0 4) (h 12 4)
  have hc : ∀ i j, i < 12 → j < 12 → rule (mark t i j) (h i j) (h (i+1) j) (v i j) (v i (j+1)) := cells hg
  interval_cases t
  · exact force0 h v hc
  · exact force1 h v hc
  · exact force2 h v hc
  · exact force3 h v hc
  · exact force4 h v hc
  · exact force5 h v hc
  · exact force6 h v hc
  · exact force7 h v hc
  · exact force8 h v hc
  · exact force9 h v hc
  · exact force10 h v hc
  · exact force11 h v hc
  · exact force12 h v hc


private def packed (a : Array ℕ) (i j : ℕ) : Fin 3 :=
  ⟨(((a[i]?.getD 0) >>> (2*j)) % 4) % 3, Nat.mod_lt _ (by decide)⟩

private def tested (a : Array ℕ) (t : ℕ) (w e n s : Bool) : Bool :=
  let c := packed a
  (List.range 13).all fun i => (List.range 13).all fun j =>
    decide ((j < 12 → c i j ≠ c i (j+1)) ∧ (i < 12 → c i j ≠ c (i+1) j) ∧
      (i < 12 → j < 12 → (mark t i j = 1 → c i j ≠ c (i+1) (j+1)) ∧
      (mark t i j = 2 → c i (j+1) ≠ c (i+1) j)) ∧
      ((i = 0 ∨ i = 12 ∨ j = 0 ∨ j = 12) → c i j = rim w e n s i j))

private theorem unpack {a : Array ℕ} {t : ℕ} {w e n s : Bool} (h : tested a t w e n s = true) :
    ∃ c, grid 12 12 (mark t) c ∧ rimOK c w e n s := by
  simp only [tested, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact ⟨packed a, ⟨fun i j hi hj => (h i (by omega) j (by omega)).1 hj,
    fun i j hi hj => (h i (by omega) j (by omega)).2.1 hi,
    fun i j hi hj => (h i (by omega) j (by omega)).2.2.1 hi hj⟩,
    fun i j hi hj => (h i (by omega) j (by omega)).2.2.2⟩

private theorem win0_0000 : ∃ c, grid 12 12 (mark 0) c ∧ rimOK c false false false false :=
  unpack (a := #[4474948, 17895697, 4473924, 17895697, 4473924, 34672914, 4473924, 17895697, 4473924, 17895697, 4473924, 17895697, 4474948]) (by decide +kernel)

private theorem win0_0001 : ∃ c, grid 12 12 (mark 0) c ∧ rimOK c false false false true :=
  unpack (a := #[4474948, 17895697, 4473924, 17895697, 4473924, 34672914, 4473924, 17895697, 4473924, 17895697, 4473924, 17895697, 4473924]) (by decide +kernel)

private theorem win0_0010 : ∃ c, grid 12 12 (mark 0) c ∧ rimOK c false false true false :=
  unpack (a := #[4473924, 17895697, 4473924, 17895697, 4473924, 34672914, 4473924, 17895697, 4473924, 17895697, 4473924, 17895697, 4474948]) (by decide +kernel)

private theorem win0_0011 : ∃ c, grid 12 12 (mark 0) c ∧ rimOK c false false true true :=
  unpack (a := #[4473924, 17895697, 4473924, 17895697, 4473924, 34672914, 4473924, 17895697, 4473924, 17895697, 4473924, 17895697, 4473924]) (by decide +kernel)

private theorem win0_0100 : ∃ c, grid 12 12 (mark 0) c ∧ rimOK c false true false false :=
  unpack (a := #[4474948, 17895697, 4473924, 17895697, 4473924, 17895698, 4473924, 17895697, 4473924, 17895697, 4473924, 17895697, 4474948]) (by decide +kernel)

private theorem win0_0101 : ∃ c, grid 12 12 (mark 0) c ∧ rimOK c false true false true :=
  unpack (a := #[4474948, 17895697, 4473924, 17895697, 4473924, 17895698, 4473924, 17895697, 4473924, 17895697, 4473924, 17895697, 4473924]) (by decide +kernel)

private theorem win0_0110 : ∃ c, grid 12 12 (mark 0) c ∧ rimOK c false true true false :=
  unpack (a := #[4473924, 17895697, 4473924, 17895697, 4473924, 17895698, 4473924, 17895697, 4473924, 17895697, 4473924, 17895697, 4474948]) (by decide +kernel)

private theorem win0_0111 : ∃ c, grid 12 12 (mark 0) c ∧ rimOK c false true true true :=
  unpack (a := #[4473924, 17895697, 4473924, 17895697, 4473924, 17895698, 4473924, 17895697, 4473924, 17895697, 4473924, 17895697, 4473924]) (by decide +kernel)

private theorem win0_1000 : ∃ c, grid 12 12 (mark 0) c ∧ rimOK c true false false false :=
  unpack (a := #[4474948, 17895697, 4473924, 17895697, 4473924, 34672913, 4473924, 17895697, 4473924, 17895697, 4473924, 17895697, 4474948]) (by decide +kernel)

private theorem win0_1001 : ∃ c, grid 12 12 (mark 0) c ∧ rimOK c true false false true :=
  unpack (a := #[4474948, 17895697, 4473924, 17895697, 4473924, 34672913, 4473924, 17895697, 4473924, 17895697, 4473924, 17895697, 4473924]) (by decide +kernel)

private theorem win0_1010 : ∃ c, grid 12 12 (mark 0) c ∧ rimOK c true false true false :=
  unpack (a := #[4473924, 17895697, 4473924, 17895697, 4473924, 34672913, 4473924, 17895697, 4473924, 17895697, 4473924, 17895697, 4474948]) (by decide +kernel)

private theorem win0_1011 : ∃ c, grid 12 12 (mark 0) c ∧ rimOK c true false true true :=
  unpack (a := #[4473924, 17895697, 4473924, 17895697, 4473924, 34672913, 4473924, 17895697, 4473924, 17895697, 4473924, 17895697, 4473924]) (by decide +kernel)

private theorem win0_1100 : ∃ c, grid 12 12 (mark 0) c ∧ rimOK c true true false false :=
  unpack (a := #[4474948, 17895697, 4473924, 17895697, 4473924, 17895697, 4473924, 17895697, 4473924, 17895697, 4473924, 17895697, 4474948]) (by decide +kernel)

private theorem win0_1101 : ∃ c, grid 12 12 (mark 0) c ∧ rimOK c true true false true :=
  unpack (a := #[4474948, 17895697, 4473924, 17895697, 4473924, 17895697, 4473924, 17895697, 4473924, 17895697, 4473924, 17895697, 4473924]) (by decide +kernel)

private theorem win0_1110 : ∃ c, grid 12 12 (mark 0) c ∧ rimOK c true true true false :=
  unpack (a := #[4473924, 17895697, 4473924, 17895697, 4473924, 17895697, 4473924, 17895697, 4473924, 17895697, 4473924, 17895697, 4474948]) (by decide +kernel)

private theorem win0_1111 : ∃ c, grid 12 12 (mark 0) c ∧ rimOK c true true true true :=
  unpack (a := #[4473924, 17895697, 4473924, 17895697, 4473924, 17895697, 4473924, 17895697, 4473924, 17895697, 4473924, 17895697, 4473924]) (by decide +kernel)

private theorem win1_0000 : ∃ c, grid 12 12 (mark 1) c ∧ rimOK c false false false false :=
  unpack (a := #[4474948, 17895697, 4473924, 17895697, 8947848, 40265318, 8947848, 17895697, 4473924, 17895697, 4473924, 17895697, 4474948]) (by decide +kernel)

private theorem win1_0001 : ∃ c, grid 12 12 (mark 1) c ∧ rimOK c false false false true :=
  unpack (a := #[4474948, 17895697, 4473924, 17895697, 8947848, 40265318, 8947848, 17895697, 4473924, 17895697, 4473924, 17895697, 4473924]) (by decide +kernel)

private theorem win1_0010 : ∃ c, grid 12 12 (mark 1) c ∧ rimOK c false false true false :=
  unpack (a := #[4473924, 17895697, 4473924, 17895697, 8947848, 40265318, 8947848, 17895697, 4473924, 17895697, 4473924, 17895697, 4474948]) (by decide +kernel)

private theorem win1_0011 : ∃ c, grid 12 12 (mark 1) c ∧ rimOK c false false true true :=
  unpack (a := #[4473924, 17895697, 4473924, 17895697, 8947848, 40265318, 8947848, 17895697, 4473924, 17895697, 4473924, 17895697, 4473924]) (by decide +kernel)

private theorem win1_1100 : ∃ c, grid 12 12 (mark 1) c ∧ rimOK c true true false false :=
  unpack (a := #[4474948, 17895697, 4473924, 17895697, 4473924, 26843545, 4473924, 17895697, 4473924, 17895697, 4473924, 17895697, 4474948]) (by decide +kernel)

private theorem win1_1101 : ∃ c, grid 12 12 (mark 1) c ∧ rimOK c true true false true :=
  unpack (a := #[4474948, 17895697, 4473924, 17895697, 4473924, 26843545, 4473924, 17895697, 4473924, 17895697, 4473924, 17895697, 4473924]) (by decide +kernel)

private theorem win1_1110 : ∃ c, grid 12 12 (mark 1) c ∧ rimOK c true true true false :=
  unpack (a := #[4473924, 17895697, 4473924, 17895697, 4473924, 26843545, 4473924, 17895697, 4473924, 17895697, 4473924, 17895697, 4474948]) (by decide +kernel)

private theorem win1_1111 : ∃ c, grid 12 12 (mark 1) c ∧ rimOK c true true true true :=
  unpack (a := #[4473924, 17895697, 4473924, 17895697, 4473924, 26843545, 4473924, 17895697, 4473924, 17895697, 4473924, 17895697, 4473924]) (by decide +kernel)

private theorem win2_0000 : ∃ c, grid 12 12 (mark 2) c ∧ rimOK c false false false false :=
  unpack (a := #[4474948, 17901073, 4474948, 17901073, 4474948, 34678290, 4474948, 17901073, 4474948, 17901073, 4474948, 17901073, 4474948]) (by decide +kernel)

private theorem win2_0011 : ∃ c, grid 12 12 (mark 2) c ∧ rimOK c false false true true :=
  unpack (a := #[4473924, 17897745, 4473924, 17897745, 4473924, 34674962, 4473924, 17897745, 4473924, 17897745, 4473924, 17897745, 4473924]) (by decide +kernel)

private theorem win2_0100 : ∃ c, grid 12 12 (mark 2) c ∧ rimOK c false true false false :=
  unpack (a := #[4474948, 17901073, 4474948, 17901073, 4474948, 17901074, 4474948, 17901073, 4474948, 17901073, 4474948, 17901073, 4474948]) (by decide +kernel)

private theorem win2_0111 : ∃ c, grid 12 12 (mark 2) c ∧ rimOK c false true true true :=
  unpack (a := #[4473924, 17897745, 4473924, 17897745, 4473924, 17897746, 4473924, 17897745, 4473924, 17897745, 4473924, 17897745, 4473924]) (by decide +kernel)

private theorem win2_1000 : ∃ c, grid 12 12 (mark 2) c ∧ rimOK c true false false false :=
  unpack (a := #[4474948, 17901073, 4474948, 17901073, 4474948, 34678289, 4474948, 17901073, 4474948, 17901073, 4474948, 17901073, 4474948]) (by decide +kernel)

private theorem win2_1011 : ∃ c, grid 12 12 (mark 2) c ∧ rimOK c true false true true :=
  unpack (a := #[4473924, 17897745, 4473924, 17897745, 4473924, 34674961, 4473924, 17897745, 4473924, 17897745, 4473924, 17897745, 4473924]) (by decide +kernel)

private theorem win2_1100 : ∃ c, grid 12 12 (mark 2) c ∧ rimOK c true true false false :=
  unpack (a := #[4474948, 17901073, 4474948, 17901073, 4474948, 17901073, 4474948, 17901073, 4474948, 17901073, 4474948, 17901073, 4474948]) (by decide +kernel)

private theorem win2_1111 : ∃ c, grid 12 12 (mark 2) c ∧ rimOK c true true true true :=
  unpack (a := #[4473924, 17897745, 4473924, 17897745, 4473924, 17897745, 4473924, 17897745, 4473924, 17897745, 4473924, 17897745, 4473924]) (by decide +kernel)

private theorem win3_0000 : ∃ c, grid 12 12 (mark 3) c ∧ rimOK c false false false false :=
  unpack (a := #[4474948, 17901073, 4474948, 17901073, 4475016, 34678374, 4475016, 17895697, 4473924, 17895697, 4473924, 17895697, 4474948]) (by decide +kernel)

private theorem win3_0001 : ∃ c, grid 12 12 (mark 3) c ∧ rimOK c false false false true :=
  unpack (a := #[4474948, 17901073, 4474948, 17901073, 4475016, 34678374, 4475016, 17895697, 4473924, 17895697, 4473924, 17895697, 4473924]) (by decide +kernel)

private theorem win3_0100 : ∃ c, grid 12 12 (mark 3) c ∧ rimOK c false true false false :=
  unpack (a := #[4474948, 17901073, 4474948, 17901073, 4475016, 17901158, 4475016, 17895697, 4473924, 17895697, 4473924, 17895697, 4474948]) (by decide +kernel)

private theorem win3_0101 : ∃ c, grid 12 12 (mark 3) c ∧ rimOK c false true false true :=
  unpack (a := #[4474948, 17901073, 4474948, 17901073, 4475016, 17901158, 4475016, 17895697, 4473924, 17895697, 4473924, 17895697, 4473924]) (by decide +kernel)

private theorem win3_1010 : ∃ c, grid 12 12 (mark 3) c ∧ rimOK c true false true false :=
  unpack (a := #[4473924, 17897745, 4473924, 17897745, 4473924, 34675097, 4473924, 17895697, 4473924, 17895697, 4473924, 17895697, 4474948]) (by decide +kernel)

private theorem win3_1011 : ∃ c, grid 12 12 (mark 3) c ∧ rimOK c true false true true :=
  unpack (a := #[4473924, 17897745, 4473924, 17897745, 4473924, 34675097, 4473924, 17895697, 4473924, 17895697, 4473924, 17895697, 4473924]) (by decide +kernel)

private theorem win3_1110 : ∃ c, grid 12 12 (mark 3) c ∧ rimOK c true true true false :=
  unpack (a := #[4473924, 17897745, 4473924, 17897745, 4473924, 17897881, 4473924, 17895697, 4473924, 17895697, 4473924, 17895697, 4474948]) (by decide +kernel)

private theorem win3_1111 : ∃ c, grid 12 12 (mark 3) c ∧ rimOK c true true true true :=
  unpack (a := #[4473924, 17897745, 4473924, 17897745, 4473924, 17897881, 4473924, 17895697, 4473924, 17895697, 4473924, 17895697, 4473924]) (by decide +kernel)

private theorem win4_0000 : ∃ c, grid 12 12 (mark 4) c ∧ rimOK c false false false false :=
  unpack (a := #[4474948, 17895697, 4473924, 17895697, 4475016, 34678374, 4475016, 17901073, 4474948, 17901073, 4474948, 17901073, 4474948]) (by decide +kernel)

private theorem win4_0010 : ∃ c, grid 12 12 (mark 4) c ∧ rimOK c false false true false :=
  unpack (a := #[4473924, 17895697, 4473924, 17895697, 4475016, 34678374, 4475016, 17901073, 4474948, 17901073, 4474948, 17901073, 4474948]) (by decide +kernel)

private theorem win4_0100 : ∃ c, grid 12 12 (mark 4) c ∧ rimOK c false true false false :=
  unpack (a := #[4474948, 17895697, 4473924, 17895697, 4475016, 17901158, 4475016, 17901073, 4474948, 17901073, 4474948, 17901073, 4474948]) (by decide +kernel)

private theorem win4_0110 : ∃ c, grid 12 12 (mark 4) c ∧ rimOK c false true true false :=
  unpack (a := #[4473924, 17895697, 4473924, 17895697, 4475016, 17901158, 4475016, 17901073, 4474948, 17901073, 4474948, 17901073, 4474948]) (by decide +kernel)

private theorem win4_1001 : ∃ c, grid 12 12 (mark 4) c ∧ rimOK c true false false true :=
  unpack (a := #[4474948, 17895697, 4473924, 17895697, 4473924, 34675097, 4473924, 17897745, 4473924, 17897745, 4473924, 17897745, 4473924]) (by decide +kernel)

private theorem win4_1011 : ∃ c, grid 12 12 (mark 4) c ∧ rimOK c true false true true :=
  unpack (a := #[4473924, 17895697, 4473924, 17895697, 4473924, 34675097, 4473924, 17897745, 4473924, 17897745, 4473924, 17897745, 4473924]) (by decide +kernel)

private theorem win4_1101 : ∃ c, grid 12 12 (mark 4) c ∧ rimOK c true true false true :=
  unpack (a := #[4474948, 17895697, 4473924, 17895697, 4473924, 17897881, 4473924, 17897745, 4473924, 17897745, 4473924, 17897745, 4473924]) (by decide +kernel)

private theorem win4_1111 : ∃ c, grid 12 12 (mark 4) c ∧ rimOK c true true true true :=
  unpack (a := #[4473924, 17895697, 4473924, 17895697, 4473924, 17897881, 4473924, 17897745, 4473924, 17897745, 4473924, 17897745, 4473924]) (by decide +kernel)

private theorem win5_0000 : ∃ c, grid 12 12 (mark 5) c ∧ rimOK c false false false false :=
  unpack (a := #[4474948, 17901073, 4474948, 17901073, 8947780, 40265234, 8947780, 17895697, 4473924, 17895697, 4473924, 17895697, 4474948]) (by decide +kernel)

private theorem win5_0001 : ∃ c, grid 12 12 (mark 5) c ∧ rimOK c false false false true :=
  unpack (a := #[4474948, 17901073, 4474948, 17901073, 8947780, 40265234, 8947780, 17895697, 4473924, 17895697, 4473924, 17895697, 4473924]) (by decide +kernel)

private theorem win5_0110 : ∃ c, grid 12 12 (mark 5) c ∧ rimOK c false true true false :=
  unpack (a := #[4473924, 17897745, 4473924, 17897745, 4473924, 26843410, 4473924, 17895697, 4473924, 17895697, 4473924, 17895697, 4474948]) (by decide +kernel)

private theorem win5_0111 : ∃ c, grid 12 12 (mark 5) c ∧ rimOK c false true true true :=
  unpack (a := #[4473924, 17897745, 4473924, 17897745, 4473924, 26843410, 4473924, 17895697, 4473924, 17895697, 4473924, 17895697, 4473924]) (by decide +kernel)

private theorem win5_1000 : ∃ c, grid 12 12 (mark 5) c ∧ rimOK c true false false false :=
  unpack (a := #[4474948, 17901073, 4474948, 17901073, 8947780, 40265233, 8947780, 17895697, 4473924, 17895697, 4473924, 17895697, 4474948]) (by decide +kernel)

private theorem win5_1001 : ∃ c, grid 12 12 (mark 5) c ∧ rimOK c true false false true :=
  unpack (a := #[4474948, 17901073, 4474948, 17901073, 8947780, 40265233, 8947780, 17895697, 4473924, 17895697, 4473924, 17895697, 4473924]) (by decide +kernel)

private theorem win5_1110 : ∃ c, grid 12 12 (mark 5) c ∧ rimOK c true true true false :=
  unpack (a := #[4473924, 17897745, 4473924, 17897745, 4473924, 26843409, 4473924, 17895697, 4473924, 17895697, 4473924, 17895697, 4474948]) (by decide +kernel)

private theorem win5_1111 : ∃ c, grid 12 12 (mark 5) c ∧ rimOK c true true true true :=
  unpack (a := #[4473924, 17897745, 4473924, 17897745, 4473924, 26843409, 4473924, 17895697, 4473924, 17895697, 4473924, 17895697, 4473924]) (by decide +kernel)

private theorem win6_0000 : ∃ c, grid 12 12 (mark 6) c ∧ rimOK c false false false false :=
  unpack (a := #[4474948, 17895697, 4473924, 17895697, 8947780, 40265234, 8947780, 17901073, 4474948, 17901073, 4474948, 17901073, 4474948]) (by decide +kernel)

private theorem win6_0010 : ∃ c, grid 12 12 (mark 6) c ∧ rimOK c false false true false :=
  unpack (a := #[4473924, 17895697, 4473924, 17895697, 8947780, 40265234, 8947780, 17901073, 4474948, 17901073, 4474948, 17901073, 4474948]) (by decide +kernel)

private theorem win6_0101 : ∃ c, grid 12 12 (mark 6) c ∧ rimOK c false true false true :=
  unpack (a := #[4474948, 17895697, 4473924, 17895697, 4473924, 26843410, 4473924, 17897745, 4473924, 17897745, 4473924, 17897745, 4473924]) (by decide +kernel)

private theorem win6_0111 : ∃ c, grid 12 12 (mark 6) c ∧ rimOK c false true true true :=
  unpack (a := #[4473924, 17895697, 4473924, 17895697, 4473924, 26843410, 4473924, 17897745, 4473924, 17897745, 4473924, 17897745, 4473924]) (by decide +kernel)

private theorem win6_1000 : ∃ c, grid 12 12 (mark 6) c ∧ rimOK c true false false false :=
  unpack (a := #[4474948, 17895697, 4473924, 17895697, 8947780, 40265233, 8947780, 17901073, 4474948, 17901073, 4474948, 17901073, 4474948]) (by decide +kernel)

private theorem win6_1010 : ∃ c, grid 12 12 (mark 6) c ∧ rimOK c true false true false :=
  unpack (a := #[4473924, 17895697, 4473924, 17895697, 8947780, 40265233, 8947780, 17901073, 4474948, 17901073, 4474948, 17901073, 4474948]) (by decide +kernel)

private theorem win6_1101 : ∃ c, grid 12 12 (mark 6) c ∧ rimOK c true true false true :=
  unpack (a := #[4474948, 17895697, 4473924, 17895697, 4473924, 26843409, 4473924, 17897745, 4473924, 17897745, 4473924, 17897745, 4473924]) (by decide +kernel)

private theorem win6_1111 : ∃ c, grid 12 12 (mark 6) c ∧ rimOK c true true true true :=
  unpack (a := #[4473924, 17895697, 4473924, 17895697, 4473924, 26843409, 4473924, 17897745, 4473924, 17897745, 4473924, 17897745, 4473924]) (by decide +kernel)

private theorem win7_0010 : ∃ c, grid 12 12 (mark 7) c ∧ rimOK c false false true false :=
  unpack (a := #[4473924, 17897745, 4473924, 17897745, 4473992, 34673254, 4473992, 17895697, 4473924, 17895697, 4473924, 17895697, 4474948]) (by decide +kernel)

private theorem win7_0011 : ∃ c, grid 12 12 (mark 7) c ∧ rimOK c false false true true :=
  unpack (a := #[4473924, 17897745, 4473924, 17897745, 4473992, 34673254, 4473992, 17895697, 4473924, 17895697, 4473924, 17895697, 4473924]) (by decide +kernel)

private theorem win7_0110 : ∃ c, grid 12 12 (mark 7) c ∧ rimOK c false true true false :=
  unpack (a := #[4473924, 17897745, 4473924, 17897745, 4473992, 17896038, 4473992, 17895697, 4473924, 17895697, 4473924, 17895697, 4474948]) (by decide +kernel)

private theorem win7_0111 : ∃ c, grid 12 12 (mark 7) c ∧ rimOK c false true true true :=
  unpack (a := #[4473924, 17897745, 4473924, 17897745, 4473992, 17896038, 4473992, 17895697, 4473924, 17895697, 4473924, 17895697, 4473924]) (by decide +kernel)

private theorem win7_1000 : ∃ c, grid 12 12 (mark 7) c ∧ rimOK c true false false false :=
  unpack (a := #[4474948, 17901073, 4474948, 17901073, 4474948, 34673049, 4473924, 17895697, 4473924, 17895697, 4473924, 17895697, 4474948]) (by decide +kernel)

private theorem win7_1001 : ∃ c, grid 12 12 (mark 7) c ∧ rimOK c true false false true :=
  unpack (a := #[4474948, 17901073, 4474948, 17901073, 4474948, 34673049, 4473924, 17895697, 4473924, 17895697, 4473924, 17895697, 4473924]) (by decide +kernel)

private theorem win7_1100 : ∃ c, grid 12 12 (mark 7) c ∧ rimOK c true true false false :=
  unpack (a := #[4474948, 17901073, 4474948, 17901073, 4474948, 17895833, 4473924, 17895697, 4473924, 17895697, 4473924, 17895697, 4474948]) (by decide +kernel)

private theorem win7_1101 : ∃ c, grid 12 12 (mark 7) c ∧ rimOK c true true false true :=
  unpack (a := #[4474948, 17901073, 4474948, 17901073, 4474948, 17895833, 4473924, 17895697, 4473924, 17895697, 4473924, 17895697, 4473924]) (by decide +kernel)

private theorem win8_0000 : ∃ c, grid 12 12 (mark 8) c ∧ rimOK c false false false false :=
  unpack (a := #[4474948, 17895697, 4473924, 17895697, 8947848, 40265318, 8947848, 17901073, 4474948, 17901073, 4474948, 17901073, 4474948]) (by decide +kernel)

private theorem win8_0010 : ∃ c, grid 12 12 (mark 8) c ∧ rimOK c false false true false :=
  unpack (a := #[4473924, 17895697, 4473924, 17895697, 8947848, 40265318, 8947848, 17901073, 4474948, 17901073, 4474948, 17901073, 4474948]) (by decide +kernel)

private theorem win8_1101 : ∃ c, grid 12 12 (mark 8) c ∧ rimOK c true true false true :=
  unpack (a := #[4474948, 17895697, 4473924, 17895697, 4473924, 26843545, 4473924, 17897745, 4473924, 17897745, 4473924, 17897745, 4473924]) (by decide +kernel)

private theorem win8_1111 : ∃ c, grid 12 12 (mark 8) c ∧ rimOK c true true true true :=
  unpack (a := #[4473924, 17895697, 4473924, 17895697, 4473924, 26843545, 4473924, 17897745, 4473924, 17897745, 4473924, 17897745, 4473924]) (by decide +kernel)

private theorem win9_0000 : ∃ c, grid 12 12 (mark 9) c ∧ rimOK c false false false false :=
  unpack (a := #[4474948, 17901073, 4474948, 17901073, 8947848, 40265318, 8947848, 17895697, 4473924, 17895697, 4473924, 17895697, 4474948]) (by decide +kernel)

private theorem win9_0001 : ∃ c, grid 12 12 (mark 9) c ∧ rimOK c false false false true :=
  unpack (a := #[4474948, 17901073, 4474948, 17901073, 8947848, 40265318, 8947848, 17895697, 4473924, 17895697, 4473924, 17895697, 4473924]) (by decide +kernel)

private theorem win9_1110 : ∃ c, grid 12 12 (mark 9) c ∧ rimOK c true true true false :=
  unpack (a := #[4473924, 17897745, 4473924, 17897745, 4473924, 26843545, 4473924, 17895697, 4473924, 17895697, 4473924, 17895697, 4474948]) (by decide +kernel)

private theorem win9_1111 : ∃ c, grid 12 12 (mark 9) c ∧ rimOK c true true true true :=
  unpack (a := #[4473924, 17897745, 4473924, 17897745, 4473924, 26843545, 4473924, 17895697, 4473924, 17895697, 4473924, 17895697, 4473924]) (by decide +kernel)

private theorem win10_0000 : ∃ c, grid 12 12 (mark 10) c ∧ rimOK c false false false false :=
  unpack (a := #[4474948, 17895697, 4473924, 17895697, 4475016, 34678374, 4475016, 17895697, 4473924, 17895697, 4473924, 17895697, 4474948]) (by decide +kernel)

private theorem win10_0001 : ∃ c, grid 12 12 (mark 10) c ∧ rimOK c false false false true :=
  unpack (a := #[4474948, 17895697, 4473924, 17895697, 4475016, 34678374, 4475016, 17895697, 4473924, 17895697, 4473924, 17895697, 4473924]) (by decide +kernel)

private theorem win10_0010 : ∃ c, grid 12 12 (mark 10) c ∧ rimOK c false false true false :=
  unpack (a := #[4473924, 17895697, 4473924, 17895697, 4475016, 34678374, 4475016, 17895697, 4473924, 17895697, 4473924, 17895697, 4474948]) (by decide +kernel)

private theorem win10_0011 : ∃ c, grid 12 12 (mark 10) c ∧ rimOK c false false true true :=
  unpack (a := #[4473924, 17895697, 4473924, 17895697, 4475016, 34678374, 4475016, 17895697, 4473924, 17895697, 4473924, 17895697, 4473924]) (by decide +kernel)

private theorem win10_0100 : ∃ c, grid 12 12 (mark 10) c ∧ rimOK c false true false false :=
  unpack (a := #[4474948, 17895697, 4473924, 17895697, 4475016, 17901158, 4475016, 17895697, 4473924, 17895697, 4473924, 17895697, 4474948]) (by decide +kernel)

private theorem win10_0101 : ∃ c, grid 12 12 (mark 10) c ∧ rimOK c false true false true :=
  unpack (a := #[4474948, 17895697, 4473924, 17895697, 4475016, 17901158, 4475016, 17895697, 4473924, 17895697, 4473924, 17895697, 4473924]) (by decide +kernel)

private theorem win10_0110 : ∃ c, grid 12 12 (mark 10) c ∧ rimOK c false true true false :=
  unpack (a := #[4473924, 17895697, 4473924, 17895697, 4475016, 17901158, 4475016, 17895697, 4473924, 17895697, 4473924, 17895697, 4474948]) (by decide +kernel)

private theorem win10_0111 : ∃ c, grid 12 12 (mark 10) c ∧ rimOK c false true true true :=
  unpack (a := #[4473924, 17895697, 4473924, 17895697, 4475016, 17901158, 4475016, 17895697, 4473924, 17895697, 4473924, 17895697, 4473924]) (by decide +kernel)

private theorem win10_1000 : ∃ c, grid 12 12 (mark 10) c ∧ rimOK c true false false false :=
  unpack (a := #[4474948, 17895697, 4473924, 17895697, 4473924, 34675097, 4473924, 17895697, 4473924, 17895697, 4473924, 17895697, 4474948]) (by decide +kernel)

private theorem win10_1001 : ∃ c, grid 12 12 (mark 10) c ∧ rimOK c true false false true :=
  unpack (a := #[4474948, 17895697, 4473924, 17895697, 4473924, 34675097, 4473924, 17895697, 4473924, 17895697, 4473924, 17895697, 4473924]) (by decide +kernel)

private theorem win10_1010 : ∃ c, grid 12 12 (mark 10) c ∧ rimOK c true false true false :=
  unpack (a := #[4473924, 17895697, 4473924, 17895697, 4473924, 34675097, 4473924, 17895697, 4473924, 17895697, 4473924, 17895697, 4474948]) (by decide +kernel)

private theorem win10_1011 : ∃ c, grid 12 12 (mark 10) c ∧ rimOK c true false true true :=
  unpack (a := #[4473924, 17895697, 4473924, 17895697, 4473924, 34675097, 4473924, 17895697, 4473924, 17895697, 4473924, 17895697, 4473924]) (by decide +kernel)

private theorem win10_1100 : ∃ c, grid 12 12 (mark 10) c ∧ rimOK c true true false false :=
  unpack (a := #[4474948, 17895697, 4473924, 17895697, 4473924, 17897881, 4473924, 17895697, 4473924, 17895697, 4473924, 17895697, 4474948]) (by decide +kernel)

private theorem win10_1101 : ∃ c, grid 12 12 (mark 10) c ∧ rimOK c true true false true :=
  unpack (a := #[4474948, 17895697, 4473924, 17895697, 4473924, 17897881, 4473924, 17895697, 4473924, 17895697, 4473924, 17895697, 4473924]) (by decide +kernel)

private theorem win10_1110 : ∃ c, grid 12 12 (mark 10) c ∧ rimOK c true true true false :=
  unpack (a := #[4473924, 17895697, 4473924, 17895697, 4473924, 17897881, 4473924, 17895697, 4473924, 17895697, 4473924, 17895697, 4474948]) (by decide +kernel)

private theorem win10_1111 : ∃ c, grid 12 12 (mark 10) c ∧ rimOK c true true true true :=
  unpack (a := #[4473924, 17895697, 4473924, 17895697, 4473924, 17897881, 4473924, 17895697, 4473924, 17895697, 4473924, 17895697, 4473924]) (by decide +kernel)

private theorem win11_0000 : ∃ c, grid 12 12 (mark 11) c ∧ rimOK c false false false false :=
  unpack (a := #[4474948, 17901073, 4474948, 17966609, 8931464, 40248934, 8931464, 19277409, 4737156, 17966609, 4474948, 17901073, 4474948]) (by decide +kernel)

private theorem win11_0011 : ∃ c, grid 12 12 (mark 11) c ∧ rimOK c false false true true :=
  unpack (a := #[4473924, 17897745, 4473924, 17897745, 8946824, 40264294, 8984968, 19292769, 4752516, 17897745, 4473924, 17897745, 4473924]) (by decide +kernel)

private theorem win11_1100 : ∃ c, grid 12 12 (mark 11) c ∧ rimOK c true true false false :=
  unpack (a := #[4474948, 17901073, 4474948, 17966609, 4474948, 26841497, 4597316, 18452881, 4474948, 17966609, 4474948, 17901073, 4474948]) (by decide +kernel)

private theorem win11_1111 : ∃ c, grid 12 12 (mark 11) c ∧ rimOK c true true true true :=
  unpack (a := #[4473924, 17897745, 4473924, 17897745, 4490308, 26810777, 4490308, 18422161, 4490308, 17897745, 4473924, 17897745, 4473924]) (by decide +kernel)

private theorem win12_0000 : ∃ c, grid 12 12 (mark 12) c ∧ rimOK c false false false false :=
  unpack (a := #[4474948, 17901073, 4474948, 17901073, 8947848, 40265318, 8947848, 19277409, 4737156, 19277409, 4737156, 17966609, 4474948]) (by decide +kernel)

private theorem win12_0001 : ∃ c, grid 12 12 (mark 12) c ∧ rimOK c false false false true :=
  unpack (a := #[4474948, 17901073, 4474948, 17901073, 8947848, 40264294, 8984968, 19161697, 4790660, 19292769, 4752516, 17897745, 4473924]) (by decide +kernel)

private theorem win12_0011 : ∃ c, grid 12 12 (mark 12) c ∧ rimOK c false false true true :=
  unpack (a := #[4473924, 17897745, 4473924, 17897745, 8946824, 40264294, 8984968, 19161697, 4790660, 19292769, 4752516, 17897745, 4473924]) (by decide +kernel)

private theorem win12_1100 : ∃ c, grid 12 12 (mark 12) c ∧ rimOK c true true false false :=
  unpack (a := #[4474948, 17901073, 4474948, 17901073, 4474948, 26841497, 4597316, 18387345, 4597316, 18452881, 4474948, 17966609, 4474948]) (by decide +kernel)

private theorem win12_1110 : ∃ c, grid 12 12 (mark 12) c ∧ rimOK c true true true false :=
  unpack (a := #[4473924, 17897745, 4473924, 17897745, 4473924, 26841497, 4597316, 18387345, 4597316, 18452881, 4474948, 17966609, 4474948]) (by decide +kernel)

private theorem win12_1111 : ∃ c, grid 12 12 (mark 12) c ∧ rimOK c true true true true :=
  unpack (a := #[4473924, 17897745, 4473924, 17897745, 4473924, 26843545, 4473924, 18422161, 4490308, 18422161, 4490308, 17897745, 4473924]) (by decide +kernel)

private theorem localIn {t : ℕ} {w e n s : Bool} (ht : t < 13) (hf : fits t w e n s) :
    ∃ c, grid 12 12 (mark t) c ∧ rimOK c w e n s := by
  interval_cases t <;> cases w <;> cases e <;> cases n <;> cases s
  · exact win0_0000
  · exact win0_0001
  · exact win0_0010
  · exact win0_0011
  · exact win0_0100
  · exact win0_0101
  · exact win0_0110
  · exact win0_0111
  · exact win0_1000
  · exact win0_1001
  · exact win0_1010
  · exact win0_1011
  · exact win0_1100
  · exact win0_1101
  · exact win0_1110
  · exact win0_1111
  · exact win1_0000
  · exact win1_0001
  · exact win1_0010
  · exact win1_0011
  · simp [fits] at hf
  · simp [fits] at hf
  · simp [fits] at hf
  · simp [fits] at hf
  · simp [fits] at hf
  · simp [fits] at hf
  · simp [fits] at hf
  · simp [fits] at hf
  · exact win1_1100
  · exact win1_1101
  · exact win1_1110
  · exact win1_1111
  · exact win2_0000
  · simp [fits] at hf
  · simp [fits] at hf
  · exact win2_0011
  · exact win2_0100
  · simp [fits] at hf
  · simp [fits] at hf
  · exact win2_0111
  · exact win2_1000
  · simp [fits] at hf
  · simp [fits] at hf
  · exact win2_1011
  · exact win2_1100
  · simp [fits] at hf
  · simp [fits] at hf
  · exact win2_1111
  · exact win3_0000
  · exact win3_0001
  · simp [fits] at hf
  · simp [fits] at hf
  · exact win3_0100
  · exact win3_0101
  · simp [fits] at hf
  · simp [fits] at hf
  · simp [fits] at hf
  · simp [fits] at hf
  · exact win3_1010
  · exact win3_1011
  · simp [fits] at hf
  · simp [fits] at hf
  · exact win3_1110
  · exact win3_1111
  · exact win4_0000
  · simp [fits] at hf
  · exact win4_0010
  · simp [fits] at hf
  · exact win4_0100
  · simp [fits] at hf
  · exact win4_0110
  · simp [fits] at hf
  · simp [fits] at hf
  · exact win4_1001
  · simp [fits] at hf
  · exact win4_1011
  · simp [fits] at hf
  · exact win4_1101
  · simp [fits] at hf
  · exact win4_1111
  · exact win5_0000
  · exact win5_0001
  · simp [fits] at hf
  · simp [fits] at hf
  · simp [fits] at hf
  · simp [fits] at hf
  · exact win5_0110
  · exact win5_0111
  · exact win5_1000
  · exact win5_1001
  · simp [fits] at hf
  · simp [fits] at hf
  · simp [fits] at hf
  · simp [fits] at hf
  · exact win5_1110
  · exact win5_1111
  · exact win6_0000
  · simp [fits] at hf
  · exact win6_0010
  · simp [fits] at hf
  · simp [fits] at hf
  · exact win6_0101
  · simp [fits] at hf
  · exact win6_0111
  · exact win6_1000
  · simp [fits] at hf
  · exact win6_1010
  · simp [fits] at hf
  · simp [fits] at hf
  · exact win6_1101
  · simp [fits] at hf
  · exact win6_1111
  · simp [fits] at hf
  · simp [fits] at hf
  · exact win7_0010
  · exact win7_0011
  · simp [fits] at hf
  · simp [fits] at hf
  · exact win7_0110
  · exact win7_0111
  · exact win7_1000
  · exact win7_1001
  · simp [fits] at hf
  · simp [fits] at hf
  · exact win7_1100
  · exact win7_1101
  · simp [fits] at hf
  · simp [fits] at hf
  · exact win8_0000
  · simp [fits] at hf
  · exact win8_0010
  · simp [fits] at hf
  · simp [fits] at hf
  · simp [fits] at hf
  · simp [fits] at hf
  · simp [fits] at hf
  · simp [fits] at hf
  · simp [fits] at hf
  · simp [fits] at hf
  · simp [fits] at hf
  · simp [fits] at hf
  · exact win8_1101
  · simp [fits] at hf
  · exact win8_1111
  · exact win9_0000
  · exact win9_0001
  · simp [fits] at hf
  · simp [fits] at hf
  · simp [fits] at hf
  · simp [fits] at hf
  · simp [fits] at hf
  · simp [fits] at hf
  · simp [fits] at hf
  · simp [fits] at hf
  · simp [fits] at hf
  · simp [fits] at hf
  · simp [fits] at hf
  · simp [fits] at hf
  · exact win9_1110
  · exact win9_1111
  · exact win10_0000
  · exact win10_0001
  · exact win10_0010
  · exact win10_0011
  · exact win10_0100
  · exact win10_0101
  · exact win10_0110
  · exact win10_0111
  · exact win10_1000
  · exact win10_1001
  · exact win10_1010
  · exact win10_1011
  · exact win10_1100
  · exact win10_1101
  · exact win10_1110
  · exact win10_1111
  · exact win11_0000
  · simp [fits] at hf
  · simp [fits] at hf
  · exact win11_0011
  · simp [fits] at hf
  · simp [fits] at hf
  · simp [fits] at hf
  · simp [fits] at hf
  · simp [fits] at hf
  · simp [fits] at hf
  · simp [fits] at hf
  · simp [fits] at hf
  · exact win11_1100
  · simp [fits] at hf
  · simp [fits] at hf
  · exact win11_1111
  · exact win12_0000
  · exact win12_0001
  · simp [fits] at hf
  · exact win12_0011
  · simp [fits] at hf
  · simp [fits] at hf
  · simp [fits] at hf
  · simp [fits] at hf
  · simp [fits] at hf
  · simp [fits] at hf
  · simp [fits] at hf
  · simp [fits] at hf
  · exact win12_1100
  · simp [fits] at hf
  · exact win12_1110
  · exact win12_1111

private abbrev boardOK (R C : ℕ) (T : ℕ → ℕ → ℕ) (w n : ℕ → ℕ → Bool) :=
  ∀ a b, a < R → b < C → fits (T a b) (w a b) (w a (b+1)) (n a b) (n (a+1) b)

private def west (nv : ℕ) (v : ℕ → ℕ → ℕ) (g : ℕ → ℕ → Bool) (x : ℕ → Bool) (a b : ℕ) :=
  let q := (b-nv)/4
  let r := (b-nv) % 4
  if a < nv then x a
  else if a = nv then
    (if r = 1 then x (v q 0) != g q 0 else !(x (v q 1) != g q 1))
  else if a = nv+1 then x (v q 0) != g q 0
  else if a = nv+2 then x (v q 2)
  else x (2*nv+2-a)

private def north (nv : ℕ) (v : ℕ → ℕ → ℕ) (g : ℕ → ℕ → Bool) (x : ℕ → Bool) (a b : ℕ) :=
  let q := (b-nv)/4
  let r := (b-nv) % 4
  if b < nv then x b
  else if a ≤ nv then x (v q (r/2))
  else if a = nv+1 then
    (if r = 0 then x (v q 0) != g q 0 else !(x (v q 1) != g q 1))
  else if a = nv+2 then x (v q 2) != g q 2
  else x (v q 2)

private theorem leftIn (nv nc a b : ℕ) (v : ℕ → ℕ → ℕ) (g : ℕ → ℕ → Bool) (x : ℕ → Bool)
    (hb : b < nv) :
    fits (layout nv nc v g a b) (west nv v g x a b) (west nv v g x a (b+1))
      (north nv v g x a b) (north nv v g x (a+1) b) := by
  simp only [layout, ite_eq_left hb, north]
  by_cases h : a = b
  · subst a
    simp [hb, west, fits]
  rw [ite_eq_right h]
  by_cases h' : a+b = 2*nv+2
  · have h₁ : ¬ a < nv := by omega
    have h₂ : a ≠ nv := by omega
    have h₃ : a ≠ nv+1 := by omega
    have h₄ : a ≠ nv+2 := by omega
    have h₅ : 2*nv+2-a = b := by omega
    simp [h', west, h₁,h₂,h₃,h₄,h₅, fits]
  rw [ite_eq_right h']
  by_cases hi : b < a ∧ a+b < 2*nv+2
  · simp [hi, fits]
  rw [ite_eq_right hi]
  split
  · trivial
  · by_cases ha : a < nv
    · simp [fits, west, ha]
    · have h₂ : a ≠ nv := by omega
      have h₃ : a ≠ nv+1 := by omega
      have h₄ : a ≠ nv+2 := by omega
      simp [fits, west, ha,h₂,h₃,h₄]

private theorem layoutLt (nv nc : ℕ) (v : ℕ → ℕ → ℕ) (g : ℕ → ℕ → Bool) (a b : ℕ) :
    layout nv nc v g a b < 13 := by
  unfold layout
  repeat' split
  all_goals decide

private theorem routeIn (nv nc : ℕ) (v : ℕ → ℕ → ℕ) (g : ℕ → ℕ → Bool) (x : ℕ → Bool)
    (hx : ∀ q, q < nc → ¬ ((x (v q 0) != g q 0) = (x (v q 1) != g q 1) ∧
      (x (v q 1) != g q 1) = (x (v q 2) != g q 2))) :
    boardOK (2*nv+3) (nv+4*nc) (layout nv nc v g) (west nv v g x) (north nv v g x) := by
  intro a b _ hb
  by_cases hl : b < nv
  · exact leftIn nv nc a b v g x hl
  let q := (b-nv)/4
  let r := (b-nv) % 4
  have hq : q < nc := by dsimp [q]; omega
  have hr : r < 4 := Nat.mod_lt _ (by decide)
  have hbr : b = nv + 4*q + r := by dsimp [q,r]; omega
  have hform := hx q hq
  have hq₁ : (b+1-nv)/4 = if r = 3 then q+1 else q := by dsimp [q,r]; split <;> omega
  have hr₁ : (b+1-nv) % 4 = (r+1) % 4 := by omega
  simp only [layout,west,north,ite_eq_right hl, ← show q = (b-nv)/4 from rfl,
    ← show r = (b-nv) % 4 from rfl,hq₁,hr₁]
  by_cases ha : a < nv
  · have hh : a+1 ≤ nv := by omega
    have hk : a ≤ nv := by omega
    simp only [ite_eq_left ha,ite_eq_left hh,ite_eq_left hk]
    repeat' split
    all_goals simp_all [fits]
  rw [ite_eq_right ha]
  by_cases h₀ : a = nv
  · subst a
    cases e0 : g q 0 <;> cases e1 : g q 1 <;> interval_cases r <;> simp [e0,e1,fits]
  rw [ite_eq_right h₀]
  have hh : ¬ a ≤ nv := by omega
  have hh' : ¬ a+1 ≤ nv := by omega
  have hne : a+1 ≠ nv+1 := by omega
  simp only [ite_eq_right hh,ite_eq_right hh',ite_eq_right hne]
  by_cases h₁ : a = nv+1
  · subst a
    interval_cases r <;> simp [*, fits]
  rw [ite_eq_right h₁]
  by_cases h₂ : a = nv+2
  · subst a
    cases e2 : g q 2 <;> interval_cases r <;> simp [*,fits]
  have hne' : a+1 ≠ nv+2 := by omega
  simp only [ite_eq_right h₂,ite_eq_right hne']
  repeat' split
  all_goals simp_all [fits]
  congr 1
  omega

private theorem carry {f : ℕ → Bool} {i j : ℕ} (hij : i ≤ j)
    (h : ∀ k, i ≤ k → k < j → f k = f (k+1)) : f i = f j := by
  induction j with
  | zero => have hi : i = 0 := by omega
            simp [hi]
  | succ j ih =>
    by_cases he : i = j+1
    · rw [he]
    · exact (ih (by omega) (fun k hk hk' => h k hk (by omega))).trans (h j (by omega) (by omega))

private theorem rowStep {nv nc : ℕ} {v : ℕ → ℕ → ℕ} {g w n : ℕ → ℕ → Bool}
    (ok : boardOK (2*nv+3) (nv+4*nc) (layout nv nc v g) w n)
    {k a b : ℕ} (hk : k < nv) (ha : a = k ∨ a+k = 2*nv+2)
    (hb : k < b) (hc : b+1 < nv+4*nc) : w a b = w a (b+1) := by
  have h := ok a b (by rcases ha with h | h <;> omega) (by omega)
  unfold layout at h
  have hn : b+1 ≠ nv+4*nc := by omega
  by_cases hl : b < nv
  · have h₁ : a ≠ b := by rcases ha with h | h <;> omega
    have h₂ : a+b ≠ 2*nv+2 := by rcases ha with h | h <;> omega
    have h₃ : ¬ (b<a ∧ a+b<2*nv+2) := by rcases ha with h | h <;> omega
    simpa only [ite_eq_left hl,ite_eq_right h₁,ite_eq_right h₂,ite_eq_right h₃,ite_eq_right hn,fits] using h
  rw [ite_eq_right hl] at h
  rcases ha with ha | ha
  · have hlt : a < nv := by omega
    simp only [ite_eq_left hlt,ite_eq_right hn] at h
    repeat' split at h
    all_goals first | exact h | exact h.1
  · have h₀ : ¬ a < nv := by omega
    have h₁ : a ≠ nv := by omega
    have h₂ : a ≠ nv+1 := by omega
    have h₃ : a ≠ nv+2 := by omega
    simp only [ite_eq_right h₀,ite_eq_right h₁,ite_eq_right h₂,ite_eq_right h₃,ite_eq_right hn] at h
    repeat' split at h
    all_goals first | exact h | exact h.1

private theorem onWire {nv nc : ℕ} {v : ℕ → ℕ → ℕ} {g w n : ℕ → ℕ → Bool}
    (ok : boardOK (2*nv+3) (nv+4*nc) (layout nv nc v g) w n)
    {k a b : ℕ} (hk : k < nv) (ha : a = k ∨ a+k = 2*nv+2)
    (hb : k < b) (hc : b < nv+4*nc) : w a b = n (k+1) k := by
  have hr : w a (k+1) = w a b :=
    carry (by omega) (fun j hj hj' => rowStep ok hk ha (by omega) (by omega))
  rw [← hr]
  have ht := ok a k (by rcases ha with h | h <;> omega) (by omega)
  rcases ha with h | h
  · subst a
    simpa only [layout,ite_eq_left hk,ite_true,fits] using ht
  · have h₁ : a ≠ k := by omega
    have he : w a (k+1) = n a k := by simpa only [layout,ite_eq_left hk,ite_eq_right h₁,ite_eq_left h,fits] using ht
    rw [he]
    symm
    apply carry (f := fun i => n i k) (by omega)
    intro j hj hj'
    have h' := ok j k (by omega) (by omega)
    have h₁ : j ≠ k := by omega
    have h₂ : j+k ≠ 2*nv+2 := by omega
    have h₃ : k<j ∧ j+k<2*nv+2 := by omega
    simpa only [layout,ite_eq_left hk,ite_eq_right h₁,ite_eq_right h₂,ite_eq_left h₃,fits] using h'

private theorem upperTap {nv nc : ℕ} {v : ℕ → ℕ → ℕ} {g w n : ℕ → ℕ → Bool}
    (ok : boardOK (2*nv+3) (nv+4*nc) (layout nv nc v g) w n)
    {b : ℕ} (hl : nv ≤ b) (hb : b < nv+4*nc)
    (hr : (b-nv) % 4 = 1 ∨ (b-nv) % 4 = 3)
    (hk : v ((b-nv)/4) ((b-nv) % 4 / 2) < nv) :
    n nv b = n (v ((b-nv)/4) ((b-nv) % 4 / 2)+1) (v ((b-nv)/4) ((b-nv) % 4 / 2)) := by
  let k := v ((b-nv)/4) ((b-nv) % 4 / 2)
  have hk' : k < nv := hk
  have hl' : ¬ b < nv := by omega
  have h := ok k b (by omega) hb
  change fits (layout nv nc v g k b) _ _ _ _ at h
  simp only [layout,ite_eq_right hl',ite_eq_left hk',ite_eq_left hr, ← show k = v ((b-nv)/4) ((b-nv) % 4 / 2) from rfl,ite_true] at h
  have h' : w k b = n (k+1) b := by split at h <;> first | exact h | exact h.2
  have he : n (k+1) b = n nv b := by
    apply carry (f := fun i => n i b) (by omega)
    intro j hj hj'
    have h := ok j b (by omega) hb
    have hne : k ≠ j := by omega
    have hlt : k < j := by omega
    simp only [layout,ite_eq_right hl',ite_eq_left hj',ite_eq_left hr, ← show k = v ((b-nv)/4) ((b-nv) % 4 / 2) from rfl,ite_eq_right hne,ite_eq_left hlt,fits] at h
    exact h.2
  exact he.symm.trans (h'.symm.trans (onWire ok hk' (Or.inl rfl) (by omega) hb))

private theorem lowerTap {nv nc : ℕ} {v : ℕ → ℕ → ℕ} {g w n : ℕ → ℕ → Bool}
    (ok : boardOK (2*nv+3) (nv+4*nc) (layout nv nc v g) w n)
    {b : ℕ} (hl : nv ≤ b) (hb : b < nv+4*nc) (hr : (b-nv) % 4 = 1)
    (hk : v ((b-nv)/4) 2 < nv) :
    n (nv+3) b = n (v ((b-nv)/4) 2+1) (v ((b-nv)/4) 2) := by
  let k := v ((b-nv)/4) 2
  let a := 2*nv+2-k
  have hk' : k < nv := hk
  have hsum : k+a = 2*nv+2 := by dsimp [a]; omega
  have hl' : ¬ b < nv := by omega
  have base (j : ℕ) (hj : nv+2 < j) (hm : j ≤ a) :
      fits (if k+j = 2*nv+2 then 9 else if k+j < 2*nv+2 then 11 else 1)
        (w j b) (w j (b+1)) (n j b) (n (j+1) b) := by
    have h₀ : ¬ j < nv := by omega
    have h₁ : j ≠ nv := by omega
    have h₂ : j ≠ nv+1 := by omega
    have h₃ : j ≠ nv+2 := by omega
    simpa only [layout,ite_eq_right hl',ite_eq_right h₀,ite_eq_right h₁,ite_eq_right h₂,ite_eq_right h₃,ite_eq_left hr] using
      ok j b (by omega) hb
  have h := base a (by omega) le_rfl
  rw [ite_eq_left hsum] at h
  have he : n (nv+3) b = n a b := by
    apply carry (f := fun i => n i b) (by omega)
    intro j hj hj'
    have h₁ : k+j ≠ 2*nv+2 := by omega
    have h₂ : k+j < 2*nv+2 := by omega
    have hh := base j (by omega) (by omega)
    rw [ite_eq_right h₁, ite_eq_left h₂] at hh
    exact hh.2
  exact he.trans (h.2.symm.trans (onWire ok hk' (Or.inr (by omega)) (by omega) hb))

private theorem bend : ∀ (w e n s g : Bool), fits (if g then 7 else 3) w e n s →
    w = (n != g) ∧ n = (w != g) := by
  intro w e n s g
  cases g <;> cases w <;> cases n <;> simp [fits]

private theorem bendOther : ∀ (w e n s g : Bool), fits (if g then 3 else 7) w e n s →
    w = !(n != g) := by
  intro w e n s g
  cases g <;> cases w <;> cases n <;> simp [fits]

private theorem clauseBits {w e n s : Bool} (h : fits 12 w e n s) : ¬ (w = (!n) ∧ (!n) = s) := by
  cases w <;> cases e <;> cases n <;> cases s <;> simp_all [fits]

private theorem routeOut {nv nc : ℕ} {v : ℕ → ℕ → ℕ} {g w n : ℕ → ℕ → Bool}
    (hv : ∀ q k, q < nc → k < 3 → v q k < nv)
    (ok : boardOK (2*nv+3) (nv+4*nc) (layout nv nc v g) w n) :
    ∃ x : ℕ → Bool, ∀ q, q < nc →
      ¬ ((x (v q 0) != g q 0) = (x (v q 1) != g q 1) ∧
         (x (v q 1) != g q 1) = (x (v q 2) != g q 2)) := by
  refine ⟨fun k => n (k+1) k, ?_⟩
  intro q hq
  let z := nv + 4*q
  have hz : z = nv+4*q := rfl
  have low (i : ℕ) : ¬ z+i < nv := by omega
  have quo (i : ℕ) (hi : i < 4) : (z+i-nv)/4 = q := by omega
  have remn (i : ℕ) (hi : i < 4) : (z+i-nv) % 4 = i := by omega
  have t0 := upperTap ok (b := z+1) (by omega) (by omega) (by rw [remn 1 (by decide)]; decide) (by rw [quo 1 (by decide), remn 1 (by decide)]; exact hv q 0 hq (by decide))
  rw [quo 1 (by decide), remn 1 (by decide)] at t0
  have t1 := upperTap ok (b := z+3) (by omega) (by omega) (by rw [remn 3 (by decide)]; decide) (by rw [quo 3 (by decide), remn 3 (by decide)]; exact hv q 1 hq (by decide))
  rw [quo 3 (by decide), remn 3 (by decide)] at t1
  have t2 := lowerTap ok (b := z+1) (by omega) (by omega) (remn 1 (by decide)) (by rw [quo 1 (by decide)]; exact hv q 2 hq (by decide))
  rw [quo 1 (by decide)] at t2
  have t0_0 := ok (nv+0) (z+0) (by omega) (by omega)
  have e0_0 : layout nv nc v g (nv+0) (z+0) = (6) := by simp [layout, show ¬ z < nv by omega, show (z-nv) % 4 = 0 by omega]
  rw [e0_0] at t0_0
  have t0_1 := ok (nv+0) (z+1) (by omega) (by omega)
  have e0_1 : layout nv nc v g (nv+0) (z+1) = (if g q 0 = true then 7 else 3) := by simp [layout, low, remn 1 (by decide), quo 1 (by decide)]
  rw [e0_1] at t0_1
  have t0_2 := ok (nv+0) (z+2) (by omega) (by omega)
  have e0_2 : layout nv nc v g (nv+0) (z+2) = (6) := by simp [layout, low, remn 2 (by decide)]
  rw [e0_2] at t0_2
  have t0_3 := ok (nv+0) (z+3) (by omega) (by omega)
  have e0_3 : layout nv nc v g (nv+0) (z+3) = (if g q 1 = true then 3 else 7) := by simp [layout, low, remn 3 (by decide), quo 3 (by decide)]
  rw [e0_3] at t0_3
  have t1_0 := ok (nv+1) (z+0) (by omega) (by omega)
  have e1_0 : layout nv nc v g (nv+1) (z+0) = (5) := by simp [layout, show ¬ z < nv by omega, show (z-nv) % 4 = 0 by omega]
  rw [e1_0] at t1_0
  have t1_1 := ok (nv+1) (z+1) (by omega) (by omega)
  have e1_1 : layout nv nc v g (nv+1) (z+1) = (1) := by simp [layout, low, remn 1 (by decide)]
  rw [e1_1] at t1_1
  have t1_2 := ok (nv+1) (z+2) (by omega) (by omega)
  have e1_2 : layout nv nc v g (nv+1) (z+2) = (12) := by simp [layout, low, remn 2 (by decide)]
  rw [e1_2] at t1_2
  have t2_1 := ok (nv+2) (z+1) (by omega) (by omega)
  have e2_1 : layout nv nc v g (nv+2) (z+1) = (6) := by simp [layout, low, remn 1 (by decide)]
  rw [e2_1] at t2_1
  have t2_2 := ok (nv+2) (z+2) (by omega) (by omega)
  have e2_2 : layout nv nc v g (nv+2) (z+2) = (if g q 2 = true then 7 else 3) := by simp [layout, low, remn 2 (by decide), quo 2 (by decide)]
  rw [e2_2] at t2_2

  have hA : w (nv+1) (z+2) = (n nv (z+1) != g q 0) := calc
    _ = w (nv+1) (z+1) := Eq.symm t1_1
    _ = n (nv+1) z := t1_0
    _ = w nv (z+1) := Eq.symm t0_0
    _ = _ := (bend _ _ _ _ _ t0_1).1
  have hB : n (nv+1) (z+2) = !(n nv (z+3) != g q 1) := calc
    _ = w nv (z+3) := Eq.symm t0_2
    _ = _ := bendOther _ _ _ _ _ t0_3
  have hC : n (nv+2) (z+2) = (n (nv+3) (z+1) != g q 2) := calc
    _ = (w (nv+2) (z+2) != g q 2) := (bend _ _ _ _ _ t2_2).2
    _ = _ := congrArg (fun x => x != g q 2) t2_1
  have hh := clauseBits t1_2
  rw [hA,hB,hC,Bool.not_not,t0,t1,t2] at hh
  exact hh

private def mosaic (T : ℕ → ℕ → ℕ) (i j : ℕ) := mark (T (i/12) (j/12)) (i % 12) (j % 12)

private theorem cut {R C : ℕ} {T : ℕ → ℕ → ℕ} {c : ℕ → ℕ → Fin 3}
    (h : grid (12*R) (12*C) (mosaic T) c) {a b : ℕ} (ha : a<R) (hb : b<C) :
    grid 12 12 (mark (T a b)) (fun i j => c (12*a+i) (12*b+j)) := by
  refine ⟨fun i j hi hj => h.1 _ _ (by omega) (by omega),
    fun i j hi hj => h.2.1 _ _ (by omega) (by omega), ?_⟩
  intro i j hi hj
  have g := h.2.2 (12*a+i) (12*b+j) (by omega) (by omega)
  simpa only [mosaic, show (12*a+i)/12 = a by omega, show (12*b+j)/12 = b by omega,
    show (12*a+i) % 12 = i by omega, show (12*b+j) % 12 = j by omega, Nat.add_assoc] using g

private theorem readBoard {R C : ℕ} {T : ℕ → ℕ → ℕ} {c : ℕ → ℕ → Fin 3}
    (ht : ∀ a b, T a b < 13) (h : grid (12*R) (12*C) (mosaic T) c) :
    ∃ w n, boardOK R C T w n := by
  refine ⟨fun a b => bit (c (12*a+4) (12*b)) (c (12*a+5) (12*b)),
    fun a b => bit (c (12*a) (12*b+4)) (c (12*a) (12*b+5)), ?_⟩
  intro a b ha hb
  simpa only [Nat.mul_add,Nat.mul_one,Nat.add_zero] using localOut (ht a b) (cut h ha hb)

private theorem rimRow (w e n s w' e' s' : Bool) (j : ℕ) :
    rim w e n s 12 j = rim w' e' s s' 0 j := by simp [rim, Nat.add_mod]

private theorem rimCol (w e n s e' n' s' : Bool) (i : ℕ) :
    rim w e n s i 12 = rim e e' n' s' i 0 := by simp [rim, Nat.add_mod]

private theorem patch {f : ℕ → ℕ → ℕ → ℕ → Fin 3} {w n : ℕ → ℕ → Bool}
    (h : ∀ a b, rimOK (f a b) (w a b) (w a (b+1)) (n a b) (n (a+1) b))
    (a b i j : ℕ) (hi : i ≤ 12) (hj : j ≤ 12) :
    f ((12*a+i)/12) ((12*b+j)/12) ((12*a+i) % 12) ((12*b+j) % 12) = f a b i j := by
  by_cases h₁ : i = 12
  · subst i
    rw [show (12*a+12)/12 = a+1 by omega, show (12*a+12) % 12 = 0 by omega]
    by_cases h₂ : j = 12
    · subst j
      rw [show (12*b+12)/12 = b+1 by omega, show (12*b+12) % 12 = 0 by omega,
        h _ _ _ _ (by decide) (by decide) (by decide),h a b 12 12 (by decide) (by decide) (by decide)]
      simp [rim]
    · rw [show (12*b+j)/12 = b by omega, show (12*b+j) % 12 = j by omega,
        h (a+1) b 0 j (by decide) hj (Or.inl rfl),
        h a b 12 j (by decide) hj (Or.inr (Or.inl rfl))]
      exact (rimRow ..).symm
  · rw [show (12*a+i)/12 = a by omega, show (12*a+i) % 12 = i by omega]
    by_cases h₂ : j = 12
    · subst j
      rw [show (12*b+12)/12 = b+1 by omega, show (12*b+12) % 12 = 0 by omega,
        h a (b+1) i 0 hi (by decide) (Or.inr (Or.inr (Or.inl rfl))),
        h a b i 12 hi (by decide) (Or.inr (Or.inr (Or.inr rfl)))]
      exact (rimCol ..).symm
    · rw [show (12*b+j)/12 = b by omega, show (12*b+j) % 12 = j by omega]

private theorem coord {z m : ℕ} (hm : 0 < m) (hz : z ≤ 12*m) :
    ∃ a i, a < m ∧ i ≤ 12 ∧ 12*a+i = z := by
  by_cases he : z = 12*m
  · exact ⟨m-1,12,by omega,by decide,by omega⟩
  · exact ⟨z/12,z % 12,by omega,by omega,by omega⟩

private theorem makeBoard {R C : ℕ} {T : ℕ → ℕ → ℕ} {w n : ℕ → ℕ → Bool}
    (hr : 0 < R) (ht : ∀ a b, T a b < 13) (h : boardOK R C T w n) :
    ∃ c, grid (12*R) (12*C) (mosaic T) c := by
  by_cases hz : C = 0
  · subst C
    refine ⟨fun i _ => if i % 2 = 0 then 0 else 1, ?_⟩
    refine ⟨fun _ _ _ hj => by omega, ?_, fun _ _ _ hj => by omega⟩
    intro i j _ _
    dsimp only
    split <;> split <;> first | decide | omega
  have ex (a b : ℕ) : ∃ c,
      (a < R → b < C → grid 12 12 (mark (T a b)) c) ∧
      rimOK c (w a b) (w a (b+1)) (n a b) (n (a+1) b) := by
    by_cases hab : a < R ∧ b < C
    · obtain ⟨c,hc,hd⟩ := localIn (ht a b) (h a b hab.1 hab.2)
      exact ⟨c, fun _ _ => hc, hd⟩
    · exact ⟨rim _ _ _ _, fun ha hb => (hab ⟨ha,hb⟩).elim, fun _ _ _ _ _ => rfl⟩
  choose f hf hb using ex
  let c i j := f (i/12) (j/12) (i % 12) (j % 12)
  have eqc (a b i j : ℕ) (hi : i ≤ 12) (hj : j ≤ 12) :
      c (12*a+i) (12*b+j) = f a b i j := patch hb a b i j hi hj
  refine ⟨c, ?_, ?_, ?_⟩
  · intro u v hu hv
    obtain ⟨a,i,ha,hi,rfl⟩ := coord hr hu
    let b := v/12
    let j := v % 12
    have hj : j < 12 := Nat.mod_lt _ (by decide)
    have eb : 12*b+j = v := by dsimp [b,j]; omega
    have hb' : b < C := by omega
    rw [← eb, show 12*b+j+1 = 12*b+(j+1) by omega, eqc _ _ _ _ hi (by omega),
      eqc _ _ _ _ hi (by omega)]
    exact (hf a b ha hb').1 i j hi hj
  · intro u v hu hv
    obtain ⟨b,j,hb',hj,rfl⟩ := coord (by omega : 0 < C) hv
    let a := u/12
    let i := u % 12
    have hi : i < 12 := Nat.mod_lt _ (by decide)
    have ea : 12*a+i = u := by dsimp [a,i]; omega
    have ha : a < R := by omega
    rw [← ea, show 12*a+i+1 = 12*a+(i+1) by omega, eqc _ _ _ _ (by omega) hj,
      eqc _ _ _ _ (by omega) hj]
    exact (hf a b ha hb').2.1 i j hi hj
  · intro u v hu hv
    let a := u/12
    let b := v/12
    let i := u % 12
    let j := v % 12
    have hi : i < 12 := Nat.mod_lt _ (by decide)
    have hj : j < 12 := Nat.mod_lt _ (by decide)
    have ea : 12*a+i = u := by dsimp [a,i]; omega
    have eb : 12*b+j = v := by dsimp [b,j]; omega
    have g := (hf a b (by omega) (by omega)).2.2 i j hi hj
    change (mark (T a b) i j = 1 → c u v ≠ c (u+1) (v+1)) ∧
      (mark (T a b) i j = 2 → c u (v+1) ≠ c (u+1) v)
    rw [← ea,← eb,show 12*a+i+1 = 12*a+(i+1) by omega,show 12*b+j+1 = 12*b+(j+1) by omega]
    simpa only [eqc a b i j (by omega) (by omega), eqc a b (i+1) (j+1) (by omega) (by omega),
      eqc a b i (j+1) (by omega) (by omega),eqc a b (i+1) j (by omega) (by omega)] using g

end PEqualNP.Outside.L_lib_25628

theorem PEqualNP.Outside.L_lib_25628 : ∀ (nv nc : ℕ) (var : ℕ → ℕ → ℕ) (neg : ℕ → ℕ → Bool) (d : ℕ → ℕ → Fin 3),
  (∀ q k : ℕ, q < nc → k < 3 → var q k < nv) →
  let TR : ℕ := 2 * nv + 3
  let TC : ℕ := nv + 4 * nc
  let T : ℕ → ℕ → ℕ := fun a b =>
    if b < nv then
      (if a = b then 6
       else if a + b = 2 * nv + 2 then 5
       else if b < a ∧ a + b < 2 * nv + 2 then 2
       else if b + 1 = TC then 10 else 1)
    else if a < nv then
      (if (b - nv) % 4 = 1 ∨ (b - nv) % 4 = 3 then
         (if var ((b - nv) / 4) ((b - nv) % 4 / 2) = a then (if b + 1 = TC then 4 else 8)
          else if var ((b - nv) / 4) ((b - nv) % 4 / 2) < a then 11
          else if b + 1 = TC then 10 else 1)
       else 1)
    else if a = nv then
      (if (b - nv) % 4 = 0 ∨ (b - nv) % 4 = 2 then 6
       else if (b - nv) % 4 = 1 then (if neg ((b - nv) / 4) 0 = true then 7 else 3)
       else (if neg ((b - nv) / 4) 1 = true then 3 else 7))
    else if a = nv + 1 then
      (if (b - nv) % 4 = 0 then 5 else if (b - nv) % 4 = 1 then 1 else if (b - nv) % 4 = 2 then 12 else 10)
    else if a = nv + 2 then
      (if (b - nv) % 4 = 1 then 6
       else if (b - nv) % 4 = 2 then (if neg ((b - nv) / 4) 2 = true then 7 else 3)
       else 0)
    else
      (if (b - nv) % 4 = 1 then
         (if var ((b - nv) / 4) 2 + a = 2 * nv + 2 then 9
          else if var ((b - nv) / 4) 2 + a < 2 * nv + 2 then 11
          else 1)
       else if b + 1 = TC then 10 else 1)
  let X : List (List ℕ) := [[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 2, 1, 1, 2, 0, 0, 0, 0], [1, 2, 1, 2, 0, 0, 0, 0, 1, 2, 1, 2], [0, 0, 2, 0, 2, 1, 1, 2, 0, 1, 0, 0], [0, 0, 1, 0, 1, 2, 2, 1, 0, 2, 0, 0], [0, 0, 2, 1, 0, 0, 0, 0, 2, 1, 0, 0], [0, 0, 0, 0, 1, 2, 2, 1, 0, 0, 0, 0], [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0]]
  let Y : List (List ℕ) := [[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0], [1, 2, 1, 2, 0, 0, 1, 2, 1, 2, 1, 2], [0, 0, 2, 0, 2, 1, 0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 1, 0, 0, 0, 0, 2, 0, 0], [0, 0, 2, 0, 2, 0, 0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 1, 2, 2, 1, 0, 2, 0, 0], [0, 0, 2, 1, 0, 0, 0, 0, 2, 1, 0, 0], [0, 0, 0, 0, 1, 2, 2, 1, 0, 0, 0, 0], [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0]]
  let pat : ℕ → ℕ → ℕ → ℕ := fun t i j =>
    if t = 11 then (X.getD i []).getD j 0
    else if t = 12 then (Y.getD i []).getD j 0
    else if t = 0 then 0
    else if i = 4 ∧ j = 4 then (if t = 7 then 2 else 1)
    else if (i = 4 ∧ j < 4 ∧ (t = 1 ∨ t = 3 ∨ t = 4 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10)) ∨ (i = 4 ∧ 4 < j ∧ (t = 1 ∨ t = 5 ∨ t = 6 ∨ t = 8 ∨ t = 9)) ∨
            (j = 4 ∧ i < 4 ∧ (t = 2 ∨ t = 3 ∨ t = 5 ∨ t = 7 ∨ t = 9)) ∨ (j = 4 ∧ 4 < i ∧ (t = 2 ∨ t = 4 ∨ t = 6 ∨ t = 8))
      then (if (i + j) % 2 = 0 then 1 else 2)
    else 0
  (∀ i j : ℕ, i < 12 * TR → j < 12 * TC → (d i j).val = pat (T (i / 12) (j / 12)) (i % 12) (j % 12)) →
  ((∃ col : ℕ → ℕ → Fin 3, (∀ i j : ℕ, i < (12 * TR + 1) → j + 1 < (12 * TC + 1) → col i j ≠ col i (j + 1)) ∧ (∀ i j : ℕ, i + 1 < (12 * TR + 1) → j < (12 * TC + 1) → col i j ≠ col (i + 1) j) ∧ (∀ i j : ℕ, i + 1 < (12 * TR + 1) → j + 1 < (12 * TC + 1) → (d i j = 1 → col i j ≠ col (i + 1) (j + 1)) ∧ (d i j = 2 → col i (j + 1) ≠ col (i + 1) j))) ↔
   (∃ x : ℕ → Bool, ∀ q : ℕ, q < nc →
      ¬ ((x (var q 0) != neg q 0) = (x (var q 1) != neg q 1) ∧
         (x (var q 1) != neg q 1) = (x (var q 2) != neg q 2)))) := by
  intro nv nc var neg d hv TR TC T X Y pat hd
  change ∀ i j, i < 12*(2*nv+3) → j < 12*(nv+4*nc) →
    (d i j).val = PEqualNP.Outside.L_lib_25628.mosaic (PEqualNP.Outside.L_lib_25628.layout nv nc var neg) i j at hd
  constructor
  · rintro ⟨c, h, v, g⟩
    have hg : PEqualNP.Outside.L_lib_25628.grid (12*(2*nv+3)) (12*(nv+4*nc)) (PEqualNP.Outside.L_lib_25628.mosaic (PEqualNP.Outside.L_lib_25628.layout nv nc var neg)) c := by
      refine ⟨fun i j hi hj => h i j (by omega) (by omega),
        fun i j hi hj => v i j (by omega) (by omega), ?_⟩
      intro i j hi hj
      have p := hd i j hi hj
      have cg := g i j (by omega) (by omega)
      exact ⟨fun e => cg.1 (Fin.ext (p.trans e)), fun e => cg.2 (Fin.ext (p.trans e))⟩
    obtain ⟨w,n,ok⟩ := PEqualNP.Outside.L_lib_25628.readBoard (PEqualNP.Outside.L_lib_25628.layoutLt nv nc var neg) hg
    exact PEqualNP.Outside.L_lib_25628.routeOut hv ok
  · rintro ⟨x,hx⟩
    obtain ⟨c,h,v,g⟩ := PEqualNP.Outside.L_lib_25628.makeBoard (by omega) (PEqualNP.Outside.L_lib_25628.layoutLt nv nc var neg) (PEqualNP.Outside.L_lib_25628.routeIn nv nc var neg x hx)
    refine ⟨c, fun i j hi hj => h i j (by omega) (by omega),
      fun i j hi hj => v i j (by omega) (by omega), ?_⟩
    intro i j hi hj
    have hi' : i < 12*(2*nv+3) := by omega
    have hj' : j < 12*(nv+4*nc) := by omega
    have p := hd i j hi' hj'
    obtain ⟨g₁,g₂⟩ := g i j hi' hj'
    exact ⟨fun e => g₁ (p.symm.trans (congrArg Fin.val e)), fun e => g₂ (p.symm.trans (congrArg Fin.val e))⟩
