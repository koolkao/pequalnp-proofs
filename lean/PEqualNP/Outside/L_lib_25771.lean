import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25771

def cells : List (List (ℕ)) :=
  [[0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0], [1, 0, 2, 1, 0, 2], [0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 2, 0, 0, 0]]

def colors : List (List (List (ℕ))) :=
  [[[0, 1, 0, 2, 0, 1, 0], [1, 0, 2, 1, 2, 0, 1], [0, 2, 1, 0, 1, 2, 0], [2, 1, 2, 1, 2, 1, 2], [0, 2, 1, 0, 1, 2, 0], [1, 0, 2, 1, 2, 0, 1], [0, 1, 0, 2, 0, 1, 0]], [], [], [], [], [], [[0, 1, 0, 1, 0, 1, 0], [1, 0, 1, 2, 1, 0, 1], [0, 2, 0, 1, 0, 2, 0], [2, 1, 2, 0, 2, 1, 2], [0, 2, 0, 1, 0, 2, 0], [1, 0, 1, 2, 1, 0, 1], [0, 1, 0, 1, 0, 1, 0]], [], [], [[0, 1, 0, 2, 0, 1, 0], [1, 0, 2, 1, 2, 0, 1], [0, 1, 0, 2, 0, 1, 0], [1, 2, 1, 0, 1, 2, 1], [0, 1, 0, 2, 0, 1, 0], [1, 0, 2, 1, 2, 0, 1], [0, 1, 0, 2, 0, 1, 0]], [], [], [], [], [], [[0, 1, 0, 1, 0, 1, 0], [1, 0, 1, 2, 1, 0, 1], [0, 1, 2, 1, 2, 1, 0], [1, 2, 0, 2, 0, 2, 1], [0, 1, 2, 1, 2, 1, 0], [1, 0, 1, 2, 1, 2, 1], [0, 1, 0, 1, 0, 1, 0]]]

def keys : List (List (ℕ)) :=
  [[0, 0, 2, 0], [1, 2, 0, 0], [2, 2, 2, 0], [3, 2, 5, 0], [4, 5, 2, 0], [2, 3, 2, 2], [2, 2, 3, 2]]

def heights : List (List (List (ℕ))) :=
  [[[0, 0, 2, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [2, 1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 1, 0, 0], [0, 0, 2, 1, 2, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 2], [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 0, 2, 1, 0, 0, 0]]]

def bd : List (List (ℕ)) :=
  [[], [1, 2, 1, 0, 1, 2, 1, 2, 1, 0, 1, 2, 1, 2, 1, 0, 1, 2, 1, 2, 1, 2, 1, 2], [1, 2, 1, 2, 1, 2, 1, 2, 1, 0, 1, 2, 1, 2, 1, 0, 1, 2, 1, 2, 1, 0, 1, 2], [1, 2, 1, 2, 1, 2, 1, 2, 1, 0, 1, 2, 1, 2, 1, 0, 1, 2, 1, 2, 1, 2, 1, 2], [1, 2, 1, 0, 1, 2, 1, 2, 1, 0, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 0, 1, 2], [1, 2, 1, 0, 1, 2, 1, 2, 1, 0, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2], [], [1, 2, 1, 2, 1, 2, 1, 2, 1, 0, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2], [1, 2, 1, 0, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 0, 1, 2, 1, 2, 1, 0, 1, 2], [], [1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 0, 1, 2, 1, 2, 1, 0, 1, 2], [1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 0, 1, 2, 1, 2, 1, 2, 1, 2], [1, 2, 1, 0, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 0, 1, 2], [1, 2, 1, 0, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2], [1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 0, 1, 2], []]

def path0 : List (List (ℕ)) :=
  [[0, 0, 0, 0, 1], [1, 3, 1]]

def path1 : List (List (ℕ)) :=
  [[0, 3, 1, 3, 2], [1, 9, 7]]

def path2 : List (List (ℕ)) :=
  [[0, 1, 2, 1, 0], [1, 22, 21]]

def path3 : List (List (ℕ)) :=
  [[0, 4, 2, 4, 1], [1, 15, 17]]

def path4 : List (List (ℕ)) :=
  [[0, 0, 3, 0, 0], [1, 2, 21], [0, 5, 0, 6, 0]]

def path5 : List (List (ℕ)) :=
  [[0, 1, 0, 1, 1], [0, 2, 0, 6, 3], [0, 3, 2, 3, 1], [1, 8, 23]]

def path6 : List (List (ℕ)) :=
  [[0, 1, 0, 1, 2], [1, 21, 23]]

def path7 : List (List (ℕ)) :=
  [[0, 0, 1, 0, 0], [1, 2, 3]]

def path8 : List (List (ℕ)) :=
  [[0, 0, 0, 0, 2], [0, 2, 0, 5, 3], [0, 4, 1, 4, 2], [1, 16, 1]]

def path9 : List (List (ℕ)) :=
  [[0, 0, 0, 0, 3], [0, 6, 0, 5, 0], [1, 21, 1]]

def path10 : List (List (ℕ)) :=
  [[0, 1, 0, 1, 3], [0, 5, 0, 5, 3], [1, 15, 23]]

def path11 : List (List (ℕ)) :=
  [[0, 0, 0, 0, 3], [0, 6, 0, 6, 3], [1, 9, 1]]

def path12 : List (List (ℕ)) :=
  [[0, 0, 3, 0, 0], [1, 2, 17], [0, 4, 2, 4, 0], [0, 5, 0, 6, 0]]

def path13 : List (List (ℕ)) :=
  [[0, 1, 3, 1, 0], [1, 22, 15], [0, 5, 3, 5, 0]]

def path14 : List (List (ℕ)) :=
  [[0, 4, 1, 4, 2], [1, 16, 15]]

def path15 : List (List (ℕ)) :=
  [[0, 5, 3, 6, 3], [0, 3, 2, 3, 1], [1, 8, 15]]

def path16 : List (List (ℕ)) :=
  [[0, 1, 0, 1, 3], [0, 5, 0, 6, 0], [0, 3, 0, 3, 1], [1, 8, 23]]

def path17 : List (List (ℕ)) :=
  [[0, 3, 2, 3, 1], [1, 8, 9]]

def path18 : List (List (ℕ)) :=
  [[0, 0, 3, 0, 0], [1, 2, 9], [0, 6, 3, 6, 0]]

def path19 : List (List (ℕ)) :=
  [[0, 1, 3, 1, 0], [1, 22, 7], [0, 3, 1, 3, 0], [0, 6, 0, 5, 0]]

def path20 : List (List (ℕ)) :=
  [[0, 6, 3, 5, 3], [0, 4, 1, 4, 2], [1, 16, 9]]

def path21 : List (List (ℕ)) :=
  [[0, 0, 0, 0, 3], [0, 6, 0, 5, 0], [0, 4, 0, 4, 2], [1, 16, 1]]

def path22 : List (List (ℕ)) :=
  [[0, 0, 2, 0, 0], [1, 2, 17], [0, 4, 2, 4, 1], [0, 5, 3, 2, 0]]

def path23 : List (List (ℕ)) :=
  [[0, 1, 1, 1, 0], [1, 22, 7], [0, 3, 1, 3, 2], [0, 6, 3, 2, 0]]

def walks : List (List (List (List (ℕ)))) :=
  [
    [],
    [path0, path1, path0, path2, path0, path1, path0, path2, path0, path3, path0, path2, path0, path3, path0, path2, path0, path1, path0, path2, path0, path1, path0, path2, path0, path4, path0, path2, path0, path5, path0, path2],
    [path6, path7, path1, path7, path6, path7, path1, path7, path6, path7, path3, path7, path6, path7, path3, path7, path6, path7, path1, path7, path6, path7, path1, path7, path6, path7, path8, path7, path6, path7, path9, path7],
    [path1, path7, path2, path7, path1, path7, path2, path7, path3, path7, path2, path7, path3, path7, path2, path7, path1, path7, path2, path7, path1, path7, path2, path7, path10, path7, path2, path7, path11, path7, path2, path7],
    [path0, path6, path0, path1, path0, path6, path0, path1, path0, path6, path0, path12, path0, path6, path0, path13, path0, path6, path0, path1, path0, path6, path0, path1, path0, path6, path0, path14, path0, path6, path0, path14],
    [path0, path1, path0, path2, path0, path1, path0, path2, path0, path4, path0, path2, path0, path15, path0, path2, path0, path1, path0, path2, path0, path1, path0, path2, path0, path14, path0, path2, path0, path14, path0, path2],
    [],
    [path1, path7, path2, path7, path1, path7, path2, path7, path16, path7, path2, path7, path11, path7, path2, path7, path1, path7, path2, path7, path1, path7, path2, path7, path14, path7, path2, path7, path14, path7, path2, path7],
    [path0, path6, path0, path3, path0, path6, path0, path3, path0, path6, path0, path17, path0, path6, path0, path17, path0, path6, path0, path18, path0, path6, path0, path19, path0, path6, path0, path17, path0, path6, path0, path17],
    [],
    [path6, path7, path3, path7, path6, path7, path3, path7, path6, path7, path17, path7, path6, path7, path17, path7, path6, path7, path20, path7, path6, path7, path9, path7, path6, path7, path17, path7, path6, path7, path17, path7],
    [path3, path7, path2, path7, path3, path7, path2, path7, path17, path7, path2, path7, path17, path7, path2, path7, path10, path7, path2, path7, path21, path7, path2, path7, path17, path7, path2, path7, path17, path7, path2, path7],
    [path0, path6, path0, path18, path0, path6, path0, path13, path0, path6, path0, path17, path0, path6, path0, path17, path0, path6, path0, path14, path0, path6, path0, path14, path0, path6, path0, path17, path0, path6, path0, path17],
    [path0, path4, path0, path2, path0, path22, path0, path2, path0, path17, path0, path2, path0, path17, path0, path2, path0, path14, path0, path2, path0, path14, path0, path2, path0, path17, path0, path2, path0, path17, path0, path2],
    [path6, path7, path23, path7, path6, path7, path9, path7, path6, path7, path17, path7, path6, path7, path17, path7, path6, path7, path14, path7, path6, path7, path14, path7, path6, path7, path17, path7, path6, path7, path17, path7],
    []]

def bounded {n : ℕ} {p : ℕ → Prop} (d : ∀ i, Decidable (p i)) :
    Decidable (∀ i < n, p i) :=
  @Nat.decidableBallLT n (fun i _ => p i) (fun i _ => d i)

def implies {p q : Prop} (a : Decidable p) (b : Decidable q) : Decidable (p → q) :=
  match a, b with
  | isFalse h, _ => isTrue (fun k => (h k).elim)
  | _, isTrue k => isTrue (fun _ => k)
  | isTrue h, isFalse k => isFalse (fun f => k (f h))

end PEqualNP.Outside.L_lib_25771

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem PEqualNP.Outside.L_lib_25771 : ∃ (S pr pc : ℕ) (X : List (List ℕ)) (Cs : List (List (List ℕ))) (G : ℕ) (K : List (List ℕ)) (F : List (List (List ℕ))) (HB : List (List ℕ)) (W : List (List (List (List ℕ)))),
  let D : ℕ → ℕ → ℕ := fun i j => (X.getD i []).getD j 0
  let gb : ℕ → ℕ → ℕ → ℕ := fun u i j =>
    if (i = pr + 1 ∧ j = 0 ∧ u % 2 = 0) ∨ (i = pr + 1 ∧ j = S ∧ u / 8 % 2 = 0) ∨ (i = 0 ∧ j = pc + 1 ∧ u / 2 % 2 = 0) ∨ (i = S ∧ j = pc + 1 ∧ u / 4 % 2 = 0) then 2 else (i + j) % 2
  let rel : ℕ → Prop := fun u => (u % 2 = u / 8 % 2 ∧ u / 2 % 2 = u / 4 % 2)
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
  refine ⟨6, 2, 2, L_lib_25771.cells, L_lib_25771.colors, 5, L_lib_25771.keys, L_lib_25771.heights, L_lib_25771.bd, L_lib_25771.walks, ?_⟩
  dsimp only
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  all_goals
    refine @of_decide_eq_true _ ?_ ?_
    · repeat' first
        | apply L_lib_25771.bounded; intro i
        | apply L_lib_25771.implies
        | apply instDecidableAnd
        | infer_instance
    · rfl
