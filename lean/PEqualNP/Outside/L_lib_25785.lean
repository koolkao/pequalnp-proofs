import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25785

def S : ℕ := 6

def pr : ℕ := 2

def pc : ℕ := 2

def X : List (List ℕ) := [[0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [1, 0, 0, 1, 0, 2], [0, 2, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 2, 0, 0]]

def Cs : List (List (List ℕ)) := [[[0, 1, 0, 2, 0, 1, 0], [1, 0, 2, 1, 2, 0, 1], [0, 2, 1, 0, 1, 2, 0], [2, 1, 0, 1, 2, 1, 2], [0, 2, 1, 2, 0, 2, 0], [1, 0, 2, 0, 1, 0, 1], [0, 1, 0, 2, 0, 1, 0]], [], [], [], [[0, 1, 0, 2, 0, 1, 0], [1, 0, 2, 0, 2, 0, 1], [0, 2, 1, 2, 1, 2, 0], [2, 1, 0, 1, 0, 1, 2], [0, 2, 1, 2, 1, 2, 0], [1, 0, 2, 0, 2, 0, 1], [0, 1, 0, 1, 0, 1, 0]], [], [[0, 1, 0, 1, 0, 1, 0], [1, 0, 2, 0, 2, 0, 1], [0, 2, 1, 2, 1, 2, 0], [2, 1, 0, 1, 0, 1, 2], [0, 2, 1, 2, 1, 2, 0], [1, 0, 2, 0, 2, 0, 1], [0, 1, 0, 1, 0, 1, 0]], [], [], [[0, 1, 0, 2, 0, 1, 0], [1, 0, 1, 0, 1, 0, 1], [0, 1, 2, 1, 2, 1, 0], [1, 2, 0, 2, 0, 2, 1], [0, 1, 2, 1, 2, 1, 0], [1, 0, 1, 0, 1, 0, 1], [0, 1, 0, 2, 0, 1, 0]], [], [[0, 1, 0, 1, 0, 1, 0], [1, 0, 1, 0, 1, 0, 1], [0, 1, 2, 1, 2, 1, 0], [1, 2, 0, 2, 0, 2, 1], [0, 1, 2, 1, 2, 1, 0], [1, 0, 1, 0, 1, 0, 1], [0, 1, 0, 2, 0, 1, 0]], [], [], [], [[0, 1, 0, 1, 0, 1, 0], [1, 0, 1, 2, 1, 0, 1], [0, 1, 2, 0, 2, 1, 0], [1, 2, 0, 2, 1, 2, 1], [0, 1, 2, 1, 0, 1, 0], [1, 0, 1, 0, 2, 0, 1], [0, 1, 0, 1, 0, 1, 0]]]

def G : ℕ := 5

def K : List (List ℕ) := [[0, 2, 0, 0], [1, 2, 3, 0], [2, 2, 5, 0], [3, 3, 1, 0], [4, 5, 3, 0]]

def heights : List (List ℕ) := [[18, 19, 18, 17, 18, 19, 18], [19, 18, 17, 16, 17, 18, 19], [18, 17, 16, 15, 16, 17, 18], [17, 16, 15, 16, 17, 16, 17], [18, 17, 16, 17, 18, 17, 18], [19, 18, 17, 18, 19, 18, 19], [18, 19, 18, 17, 18, 19, 18]]

def F : List (List (List ℕ)) := List.replicate G heights

def HB : List (List ℕ) := [[], [18, 19, 18, 17, 18, 19, 18, 19, 18, 17, 18, 19, 18, 19, 18, 17, 18, 19, 18, 19, 18, 19, 18, 19], [18, 19, 18, 19, 18, 19, 18, 19, 18, 17, 18, 19, 18, 19, 18, 17, 18, 19, 18, 19, 18, 17, 18, 19], [18, 19, 18, 19, 18, 19, 18, 19, 18, 17, 18, 19, 18, 19, 18, 17, 18, 19, 18, 19, 18, 19, 18, 19], [], [18, 19, 18, 17, 18, 19, 18, 19, 18, 17, 18, 19, 18, 19, 18, 19, 18, 19, 18, 19, 18, 19, 18, 19], [], [18, 19, 18, 19, 18, 19, 18, 19, 18, 17, 18, 19, 18, 19, 18, 19, 18, 19, 18, 19, 18, 19, 18, 19], [18, 19, 18, 17, 18, 19, 18, 19, 18, 19, 18, 19, 18, 19, 18, 17, 18, 19, 18, 19, 18, 17, 18, 19], [], [18, 19, 18, 19, 18, 19, 18, 19, 18, 19, 18, 19, 18, 19, 18, 17, 18, 19, 18, 19, 18, 17, 18, 19], [], [18, 19, 18, 17, 18, 19, 18, 19, 18, 19, 18, 19, 18, 19, 18, 19, 18, 19, 18, 19, 18, 17, 18, 19], [18, 19, 18, 17, 18, 19, 18, 19, 18, 19, 18, 19, 18, 19, 18, 19, 18, 19, 18, 19, 18, 19, 18, 19], [18, 19, 18, 19, 18, 19, 18, 19, 18, 19, 18, 19, 18, 19, 18, 19, 18, 19, 18, 19, 18, 17, 18, 19], []]

def ring0 : List (List ℕ) := [[0, 2, 1, 2, 2], [1, 9, 7]]

def ring1 : List (List ℕ) := [[0, 0, 2, 0, 0], [1, 22, 21]]

def ring2 : List (List ℕ) := [[0, 4, 1, 4, 2], [1, 15, 11]]

def ring3 : List (List ℕ) := [[0, 0, 0, 0, 3], [0, 3, 0, 3, 1], [0, 1, 2, 1, 0], [1, 3, 23]]

def ring4 : List (List ℕ) := [[0, 0, 0, 0, 1], [0, 1, 0, 1, 3], [0, 2, 2, 2, 1], [1, 8, 23]]

def ring5 : List (List ℕ) := [[0, 0, 0, 0, 3], [0, 3, 0, 3, 2], [1, 20, 23]]

def row0 : List (List (List ℕ)) := [ring0, ring1, ring0, ring1, ring2, ring1, ring2, ring1, ring0, ring1, ring0, ring1, ring2, ring1, ring2, ring1, ring0, ring1, ring0, ring1, ring3, ring1, ring4, ring1, ring0, ring1, ring0, ring1, ring5, ring1, ring5, ring1]

def ring6 : List (List ℕ) := [[0, 0, 0, 0, 2], [1, 21, 23]]

def ring7 : List (List ℕ) := [[0, 0, 3, 0, 0], [1, 22, 20], [0, 3, 2, 3, 0]]

def ring8 : List (List ℕ) := [[0, 0, 3, 0, 0], [1, 22, 17], [0, 4, 2, 4, 1], [0, 1, 3, 1, 0], [0, 3, 1, 3, 0]]

def ring9 : List (List ℕ) := [[0, 1, 0, 1, 3], [0, 2, 2, 2, 1], [1, 8, 3]]

def row1 : List (List (List ℕ)) := [ring6, ring0, ring6, ring0, ring6, ring2, ring6, ring2, ring6, ring0, ring6, ring0, ring6, ring2, ring6, ring2, ring6, ring0, ring6, ring0, ring6, ring7, ring6, ring7, ring6, ring0, ring6, ring0, ring6, ring8, ring6, ring9]

def ring10 : List (List ℕ) := [[0, 0, 0, 0, 3], [0, 3, 0, 3, 1], [0, 2, 2, 2, 1], [1, 8, 23]]

def row2 : List (List (List ℕ)) := [ring0, ring1, ring0, ring1, ring2, ring1, ring2, ring1, ring0, ring1, ring0, ring1, ring2, ring1, ring2, ring1, ring0, ring1, ring0, ring1, ring10, ring1, ring9, ring1, ring0, ring1, ring0, ring1, ring5, ring1, ring5, ring1]

def ring11 : List (List ℕ) := [[0, 4, 2, 4, 1], [1, 14, 15]]

def row3 : List (List (List ℕ)) := [ring0, ring1, ring0, ring1, ring3, ring1, ring4, ring1, ring0, ring1, ring0, ring1, ring5, ring1, ring5, ring1, ring0, ring1, ring0, ring1, ring11, ring1, ring11, ring1, ring0, ring1, ring0, ring1, ring11, ring1, ring11, ring1]

def row4 : List (List (List ℕ)) := [ring0, ring1, ring0, ring1, ring10, ring1, ring9, ring1, ring0, ring1, ring0, ring1, ring5, ring1, ring5, ring1, ring0, ring1, ring0, ring1, ring11, ring1, ring11, ring1, ring0, ring1, ring0, ring1, ring11, ring1, ring11, ring1]

def ring12 : List (List ℕ) := [[0, 2, 2, 2, 1], [1, 8, 9]]

def ring13 : List (List ℕ) := [[0, 1, 3, 1, 0], [1, 3, 7], [0, 2, 1, 2, 2]]

def ring14 : List (List ℕ) := [[0, 0, 3, 0, 0], [1, 22, 7], [0, 2, 1, 2, 2], [0, 3, 1, 3, 0]]

def row5 : List (List (List ℕ)) := [ring6, ring2, ring6, ring2, ring6, ring12, ring6, ring12, ring6, ring2, ring6, ring2, ring6, ring12, ring6, ring12, ring6, ring7, ring6, ring7, ring6, ring12, ring6, ring12, ring6, ring13, ring6, ring14, ring6, ring12, ring6, ring12]

def ring15 : List (List ℕ) := [[0, 0, 3, 0, 0], [1, 22, 9], [0, 1, 3, 1, 0], [0, 3, 1, 3, 0]]

def ring16 : List (List ℕ) := [[0, 0, 3, 0, 0], [1, 22, 3], [0, 1, 0, 1, 2], [0, 3, 1, 3, 0]]

def row6 : List (List (List ℕ)) := [ring6, ring2, ring6, ring2, ring6, ring12, ring6, ring12, ring6, ring2, ring6, ring2, ring6, ring12, ring6, ring12, ring6, ring7, ring6, ring7, ring6, ring12, ring6, ring12, ring6, ring15, ring6, ring16, ring6, ring12, ring6, ring12]

def row7 : List (List (List ℕ)) := [ring6, ring7, ring6, ring7, ring6, ring12, ring6, ring12, ring6, ring13, ring6, ring14, ring6, ring12, ring6, ring12, ring6, ring11, ring6, ring11, ring6, ring12, ring6, ring12, ring6, ring11, ring6, ring11, ring6, ring12, ring6, ring12]

def ring17 : List (List ℕ) := [[0, 0, 0, 0, 3], [0, 3, 0, 3, 1], [0, 1, 0, 1, 3], [0, 4, 1, 4, 2], [1, 16, 23]]

def row8 : List (List (List ℕ)) := [ring13, ring1, ring17, ring1, ring12, ring1, ring12, ring1, ring5, ring1, ring5, ring1, ring12, ring1, ring12, ring1, ring11, ring1, ring11, ring1, ring12, ring1, ring12, ring1, ring11, ring1, ring11, ring1, ring12, ring1, ring12, ring1]

def row9 : List (List (List ℕ)) := [ring6, ring7, ring6, ring7, ring6, ring12, ring6, ring12, ring6, ring15, ring6, ring16, ring6, ring12, ring6, ring12, ring6, ring11, ring6, ring11, ring6, ring12, ring6, ring12, ring6, ring11, ring6, ring11, ring6, ring12, ring6, ring12]

def W : List (List (List (List ℕ))) := [[], row0, row1, row2, [], row3, [], row4, row5, [], row6, [], row7, row8, row9, []]

def D : ℕ → ℕ → ℕ := fun i j => (X.getD i []).getD j 0

def gb : ℕ → ℕ → ℕ → ℕ := fun u i j =>
    if (i = pr + 1 ∧ j = 0 ∧ u % 2 = 0) ∨ (i = pr + 1 ∧ j = S ∧ u / 8 % 2 = 0) ∨ (i = 0 ∧ j = pc + 1 ∧ u / 2 % 2 = 0) ∨ (i = S ∧ j = pc + 1 ∧ u / 4 % 2 = 0) then 2 else (i + j) % 2

def rel : ℕ → Prop := fun u => (u % 2 = u / 8 % 2 ∧ ¬ (u % 2 ≠ u / 2 % 2 ∧ u / 2 % 2 ≠ u / 4 % 2))

def col : ℕ → ℕ → ℕ → ℕ := fun u i j => ((Cs.getD u []).getD i []).getD j 0

def bi : ℕ → ℕ := fun t => if t < S then 0 else if t < 2 * S then t - S else if t < 3 * S then S else 4 * S - t

def bj : ℕ → ℕ := fun t => if t < S then t else if t < 2 * S then S else if t < 3 * S then 3 * S - t else 0

def cg : ℕ → ℕ := fun k => (K.getD k []).getD 0 0

def ci : ℕ → ℕ := fun k => (K.getD k []).getD 1 0

def cj : ℕ → ℕ := fun k => (K.getD k []).getD 2 0

def cp : ℕ → ℕ := fun k => (K.getD k []).getD 3 0

def f : ℕ → ℕ → ℕ → ℕ := fun g i j => ((F.getD g []).getD i []).getD j 0

def hb : ℕ → ℕ → ℕ := fun u t => (HB.getD u []).getD t 0

def hp : ℕ → ℕ → ℕ → ℕ → ℕ := fun u v t x => (((W.getD u []).getD v []).getD t []).getD x 0

def nh : ℕ → ℕ → ℕ := fun u v => ((W.getD u []).getD v []).length

def si : ℕ → ℕ → ℕ → ℕ := fun u v t => if hp u v t 0 = 0 then ci (hp u v t 1) + hp u v t 2 / 2 else bi (hp u v t 1)

def sj : ℕ → ℕ → ℕ → ℕ := fun u v t => if hp u v t 0 = 0 then cj (hp u v t 1) + hp u v t 2 % 2 else bj (hp u v t 1)

def ei : ℕ → ℕ → ℕ → ℕ := fun u v t => if hp u v t 0 = 0 then ci (hp u v t 3) + hp u v t 4 / 2 else bi (hp u v t 2)

def ej : ℕ → ℕ → ℕ → ℕ := fun u v t => if hp u v t 0 = 0 then cj (hp u v t 3) + hp u v t 4 % 2 else bj (hp u v t 2)

def up : ℕ → ℕ → ℕ → ℕ := fun u v t =>
    if hp u v t 0 = 0 then (if v.testBit (cg (hp u v t 1)) = true then f (cg (hp u v t 1)) (ei u v t) (ej u v t) else f (cg (hp u v t 1)) (si u v t) (sj u v t))
    else hb u (hp u v t 2)

def dn : ℕ → ℕ → ℕ → ℕ := fun u v t =>
    if hp u v t 0 = 0 then (if v.testBit (cg (hp u v t 1)) = true then f (cg (hp u v t 1)) (si u v t) (sj u v t) else f (cg (hp u v t 1)) (ei u v t) (ej u v t))
    else hb u (hp u v t 1)

def gap : ℕ → ℕ → ℕ := fun a b => (a - b) + (b - a)

private theorem finiteCheck {n : ℕ} {p : ℕ → Prop} :
    (∀ i, i < n → p i) ↔ ∀ i : Fin n, p i :=
  ⟨fun h i => h i i.isLt, fun h i hi => h ⟨i, hi⟩⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem checked0 :   (S < 12 ∧ 2 ≤ S ∧ S % 2 = 0 ∧ pr % 2 = 0 ∧ pc % 2 = 0 ∧ pr + 2 ≤ S ∧ pc + 2 ≤ S) := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem checked1 : (∀ i : ℕ, i < S → ∀ j : ℕ, j < S → D i j ≤ 2) := by
  simp only [finiteCheck]
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem checked2 : (∀ u : ℕ, u < 16 → rel u →
     ∀ i : ℕ, i < S + 1 → ∀ j : ℕ, j < S + 1 →
       col u i j < 3 ∧
       ((i = 0 ∨ i = S ∨ j = 0 ∨ j = S) → col u i j = gb u i j) ∧
       (j + 1 < S + 1 → col u i j ≠ col u i (j + 1)) ∧
       (i + 1 < S + 1 → col u i j ≠ col u (i + 1) j) ∧
       (i + 1 < S + 1 → j + 1 < S + 1 → (D i j = 1 → col u i j ≠ col u (i + 1) (j + 1)) ∧ (D i j = 2 → col u i (j + 1) ≠ col u (i + 1) j))) := by
  simp only [finiteCheck, rel]
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem checked3 : (∀ k : ℕ, k < K.length →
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
         (f (cg k) (ci k) (cj k) = f (cg k) (ci k) (cj k + 1) + 1 ∧ f (cg k) (ci k + 1) (cj k) = f (cg k) (ci k) (cj k) + 1 ∧ f (cg k) (ci k + 1) (cj k + 1) = f (cg k) (ci k) (cj k)))))) := by
  simp only [finiteCheck]
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem checked4 : (∀ u : ℕ, u < 16 → ¬ rel u →
     (∀ t : ℕ, t < 4 * S → t + 1 < 4 * S →
        (if gb u (bi (t + 1)) (bj (t + 1)) = (gb u (bi t) (bj t) + 1) % 3 then hb u (t + 1) = hb u t + 1 else hb u t = hb u (t + 1) + 1)) ∧
     (∀ v : ℕ, v < 2 ^ G →
        (∀ t : ℕ, t < nh u v →
           (hp u v t 0 = 0 → hp u v t 1 < K.length ∧ hp u v t 3 < K.length ∧ cg (hp u v t 1) = cg (hp u v t 3) ∧ hp u v t 2 < 4 ∧ hp u v t 4 < 4) ∧
           (hp u v t 0 ≠ 0 → hp u v t 1 < 4 * S ∧ hp u v t 2 < 4 * S)) ∧
        ((List.range (nh u v)).map (fun t => dn u v t + gap (ei u v t) (si u v ((t + 1) % nh u v)) + gap (ej u v t) (sj u v ((t + 1) % nh u v)))).sum
          < ((List.range (nh u v)).map (fun t => up u v t)).sum)) := by
  simp only [finiteCheck, rel]
  decide +kernel

end PEqualNP.Outside.L_lib_25785

theorem PEqualNP.Outside.L_lib_25785 : ∃ (S pr pc : ℕ) (X : List (List ℕ)) (Cs : List (List (List ℕ))) (G : ℕ) (K : List (List ℕ)) (F : List (List (List ℕ))) (HB : List (List ℕ)) (W : List (List (List (List ℕ)))),
  let D : ℕ → ℕ → ℕ := fun i j => (X.getD i []).getD j 0
  let gb : ℕ → ℕ → ℕ → ℕ := fun u i j =>
    if (i = pr + 1 ∧ j = 0 ∧ u % 2 = 0) ∨ (i = pr + 1 ∧ j = S ∧ u / 8 % 2 = 0) ∨ (i = 0 ∧ j = pc + 1 ∧ u / 2 % 2 = 0) ∨ (i = S ∧ j = pc + 1 ∧ u / 4 % 2 = 0) then 2 else (i + j) % 2
  let rel : ℕ → Prop := fun u => (u % 2 = u / 8 % 2 ∧ ¬ (u % 2 ≠ u / 2 % 2 ∧ u / 2 % 2 ≠ u / 4 % 2))
  let col : ℕ → ℕ → ℕ → ℕ := fun u i j => ((Cs.getD u []).getD i []).getD j 0
  let bi : ℕ → ℕ := fun t => if t < S then 0 else if t < 2 * S then t - S else if t < 3 * S then S else 4 * S - t
  let bj : ℕ → ℕ := fun t => if t < S then t else if t < 2 * S then S else if t < 3 * S then 3 * S - t else 0
  let cg : ℕ → ℕ := fun k => (K.getD k []).getD 0 0
  let ci : ℕ → ℕ := fun k => (K.getD k []).getD 1 0
  let cj : ℕ → ℕ := fun k => (K.getD k []).getD 2 0
  let cp : ℕ → ℕ := fun k => (K.getD k []).getD 3 0
  let f : ℕ → ℕ → ℕ → ℕ := fun g i j => ((F.getD g []).getD i []).getD j 0
  let hb : ℕ → ℕ → ℕ := fun u t => (HB.getD u []).getD t 0
  let hp : ℕ → ℕ → ℕ → ℕ → ℕ := fun u v t x => (((W.getD u []).getD v []).getD t []).getD x 0
  let nh : ℕ → ℕ → ℕ := fun u v => ((W.getD u []).getD v []).length
  let si : ℕ → ℕ → ℕ → ℕ := fun u v t => if hp u v t 0 = 0 then ci (hp u v t 1) + hp u v t 2 / 2 else bi (hp u v t 1)
  let sj : ℕ → ℕ → ℕ → ℕ := fun u v t => if hp u v t 0 = 0 then cj (hp u v t 1) + hp u v t 2 % 2 else bj (hp u v t 1)
  let ei : ℕ → ℕ → ℕ → ℕ := fun u v t => if hp u v t 0 = 0 then ci (hp u v t 3) + hp u v t 4 / 2 else bi (hp u v t 2)
  let ej : ℕ → ℕ → ℕ → ℕ := fun u v t => if hp u v t 0 = 0 then cj (hp u v t 3) + hp u v t 4 % 2 else bj (hp u v t 2)
  let up : ℕ → ℕ → ℕ → ℕ := fun u v t =>
    if hp u v t 0 = 0 then (if v.testBit (cg (hp u v t 1)) = true then f (cg (hp u v t 1)) (ei u v t) (ej u v t) else f (cg (hp u v t 1)) (si u v t) (sj u v t))
    else hb u (hp u v t 2)
  let dn : ℕ → ℕ → ℕ → ℕ := fun u v t =>
    if hp u v t 0 = 0 then (if v.testBit (cg (hp u v t 1)) = true then f (cg (hp u v t 1)) (si u v t) (sj u v t) else f (cg (hp u v t 1)) (ei u v t) (ej u v t))
    else hb u (hp u v t 1)
  let gap : ℕ → ℕ → ℕ := fun a b => (a - b) + (b - a)
  (S < 12 ∧ 2 ≤ S ∧ S % 2 = 0 ∧ pr % 2 = 0 ∧ pc % 2 = 0 ∧ pr + 2 ≤ S ∧ pc + 2 ≤ S) ∧
  (∀ i : ℕ, i < S → ∀ j : ℕ, j < S → D i j ≤ 2) ∧
  (∀ u : ℕ, u < 16 → rel u →
     ∀ i : ℕ, i < S + 1 → ∀ j : ℕ, j < S + 1 →
       col u i j < 3 ∧
       ((i = 0 ∨ i = S ∨ j = 0 ∨ j = S) → col u i j = gb u i j) ∧
       (j + 1 < S + 1 → col u i j ≠ col u i (j + 1)) ∧
       (i + 1 < S + 1 → col u i j ≠ col u (i + 1) j) ∧
       (i + 1 < S + 1 → j + 1 < S + 1 → (D i j = 1 → col u i j ≠ col u (i + 1) (j + 1)) ∧ (D i j = 2 → col u i (j + 1) ≠ col u (i + 1) j))) ∧
  (∀ k : ℕ, k < K.length →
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
  (∀ u : ℕ, u < 16 → ¬ rel u →
     (∀ t : ℕ, t < 4 * S → t + 1 < 4 * S →
        (if gb u (bi (t + 1)) (bj (t + 1)) = (gb u (bi t) (bj t) + 1) % 3 then hb u (t + 1) = hb u t + 1 else hb u t = hb u (t + 1) + 1)) ∧
     (∀ v : ℕ, v < 2 ^ G →
        (∀ t : ℕ, t < nh u v →
           (hp u v t 0 = 0 → hp u v t 1 < K.length ∧ hp u v t 3 < K.length ∧ cg (hp u v t 1) = cg (hp u v t 3) ∧ hp u v t 2 < 4 ∧ hp u v t 4 < 4) ∧
           (hp u v t 0 ≠ 0 → hp u v t 1 < 4 * S ∧ hp u v t 2 < 4 * S)) ∧
        ((List.range (nh u v)).map (fun t => dn u v t + gap (ei u v t) (si u v ((t + 1) % nh u v)) + gap (ej u v t) (sj u v ((t + 1) % nh u v)))).sum
          < ((List.range (nh u v)).map (fun t => up u v t)).sum)) := by

  exact ⟨PEqualNP.Outside.L_lib_25785.S, PEqualNP.Outside.L_lib_25785.pr, PEqualNP.Outside.L_lib_25785.pc, PEqualNP.Outside.L_lib_25785.X, PEqualNP.Outside.L_lib_25785.Cs, PEqualNP.Outside.L_lib_25785.G, PEqualNP.Outside.L_lib_25785.K, PEqualNP.Outside.L_lib_25785.F, PEqualNP.Outside.L_lib_25785.HB, PEqualNP.Outside.L_lib_25785.W, PEqualNP.Outside.L_lib_25785.checked0, PEqualNP.Outside.L_lib_25785.checked1, PEqualNP.Outside.L_lib_25785.checked2, PEqualNP.Outside.L_lib_25785.checked3, PEqualNP.Outside.L_lib_25785.checked4⟩
