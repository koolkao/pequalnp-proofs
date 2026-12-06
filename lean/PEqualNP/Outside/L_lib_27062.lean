import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27062

def keep (N : List (List ℕ)) (T : List ℕ) : List ℕ :=
  T.filter (fun v => (N.getD v []).any (fun w => T.contains w))

def iter (N : List (List ℕ)) : ℕ → List ℕ → List ℕ
  | 0, T => T
  | k + 1, T => iter N k (keep N T)

def dfs (N : List (List ℕ)) (b : ℕ) : ℕ → List ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, path, v =>
    !((iter N N.length ((List.range N.length).filter (fun u => !(v :: path).contains u))).contains b) ||
    (!path.contains v && (N.getD v []).all (fun w => dfs N b f (v :: path) w))

theorem walk_lt (N : List (List ℕ)) (q : ℕ → ℕ) (hq : ∀ j, q (j + 1) ∈ N.getD (q j) [])
    (j : ℕ) : q j < N.length := by
  by_contra h
  have := hq j
  rw [List.getD_eq_default _ _ (by omega)] at this
  simp at this

theorem iter_mem (N : List (List ℕ)) (q : ℕ → ℕ) (hq : ∀ j, q (j + 1) ∈ N.getD (q j) []) :
    ∀ k T, (∀ j, q j ∈ T) → ∀ j, q j ∈ iter N k T := by
  intro k
  induction k with
  | zero => intro T h; exact h
  | succ k ih =>
    intro T h
    apply ih
    intro j
    simp only [keep, List.mem_filter, List.any_eq_true, List.contains_iff_mem]
    exact ⟨h j, q (j + 1), hq j, by simpa using h (j + 1)⟩

theorem sound (N : List (List ℕ)) (b : ℕ) : ∀ f path v (p q : ℕ → ℕ),
    dfs N b f path v = true → p 0 = v → q 0 = b →
    (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) →
    (∀ i j : ℕ, p i ≠ q j) → (∀ j, q j ∉ path) → False := by
  intro f
  induction f with
  | zero => intro path v p q h; simp [dfs] at h
  | succ f ih =>
    intro path v p q h hp hq hs hd hpath
    simp only [dfs, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, List.all_eq_true] at h
    rcases h with h | ⟨_, h⟩
    · have hm := iter_mem N q (fun j => (hs j).2) N.length
        ((List.range N.length).filter (fun u => !(v :: path).contains u)) (by
          intro j
          refine List.mem_filter.2 ⟨List.mem_range.2 (walk_lt N q (fun j => (hs j).2) j), ?_⟩
          have h1 : q j ≠ v := fun e => hd 0 j (hp.trans e.symm)
          have h2 := hpath j
          simp [h1, h2]) 0
      rw [hq] at hm
      have : (iter N N.length ((List.range N.length).filter
          (fun u => !(v :: path).contains u))).contains b = true := by simpa using hm
      rw [h] at this; exact Bool.false_ne_true this
    · have h1 := (hs 0).1
      rw [hp] at h1
      exact ih (v :: path) (p 1) (fun i => p (i + 1)) q (h _ h1) rfl hq
        (fun i => ⟨(hs (i + 1)).1, (hs i).2⟩) (fun i j => hd (i + 1) j)
        (by
          intro j hj
          simp only [List.mem_cons] at hj
          rcases hj with e | e
          · exact hd 0 j (hp.trans e.symm)
          · exact hpath j e)

def NN : List (List ℕ) := [[2, 4], [2, 3, 7, 10, 11], [3, 4, 9], [0, 5, 9], [1, 5], [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11], [0, 2, 3], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11], [4, 5], [0, 2, 3, 7], [0, 2, 3, 7, 10]]

theorem cert : dfs NN 1 14 [] 0 = true := by decide +kernel

end PEqualNP.Outside.L_lib_27062

theorem PEqualNP.Outside.L_lib_27062 : let N : List (List ℕ) := [[2, 4], [2, 3, 7, 10, 11], [3, 4, 9], [0, 5, 9], [1, 5], [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11], [0, 2, 3], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11], [4, 5], [0, 2, 3, 7], [0, 2, 3, 7, 10]]
¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)) := by
  intro N
  rintro ⟨p, q, hp, hq, hs, hd⟩
  exact PEqualNP.Outside.L_lib_27062.sound PEqualNP.Outside.L_lib_27062.NN 1 14 [] 0 p q
    PEqualNP.Outside.L_lib_27062.cert hp hq hs hd (fun _ h => by simp at h)
