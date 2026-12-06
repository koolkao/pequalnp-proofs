import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25634

open UniformTemplate

theorem mask_succ (n : Nat) (p : Nat → Bool) :
    maskOf (n+1) p = if p n then maskOf n p ||| (1 <<< n) else maskOf n p := by
  simp [maskOf, List.range_succ, List.foldl_append]

theorem mask_bit (n : Nat) (p : Nat → Bool) (i : Nat) :
    (maskOf n p).testBit i = (decide (i < n) && p i) := by
  induction n with
  | zero => simp [maskOf]
  | succ n ih =>
    rw [mask_succ]
    by_cases h : i = n
    · subst i
      cases hp : p n <;> simp [hp, Nat.testBit_or, Nat.shiftLeft_eq, ih]
    · have hh : (i < n + 1) ↔ (i < n) := by omega
      cases hp : p n <;> simp [Nat.testBit_or, Nat.shiftLeft_eq, ih, Ne.symm h, hh]

theorem adj_swap (m u v : ℕ) : adj m u v = adj m v u := by
  unfold adj pairIdx
  rw [min_comm u v, max_comm u v, bne_comm]

theorem answer_congr {n : Nat} (hn : 0 < n) (r : Nat) {m₁ m₂ : Nat}
    (h : ∀ u v, u < v → v < n → adj m₁ u v = adj m₂ u v) (rules : List Rule) :
    answer n r m₁ rules = answer n r m₂ rules := by
  have hh : ∀ u v, u < n → v < n → adj m₁ u v = adj m₂ u v := by
    intro u v hu hv
    rcases lt_trichotomy u v with hl | he | hg
    · exact h _ _ hl hv
    · subst v
      simp [adj]
    · simpa only [adj_swap _ v u] using h v u hg hu
  have he (prv cur : List Nat) (rule : Rule) :
      evalRule n r m₁ prv cur rule = evalRule n r m₂ prv cur rule := by
    cases rule <;> try rfl
    simp only [evalRule]
    congr 1
    funext t
    exact hh _ _ (Nat.mod_lt _ hn) (Nat.mod_lt _ hn)
  have hr (prv : List Nat) : round n r m₁ rules prv = round n r m₂ rules prv := by
    simp only [UniformTemplate.round, he]
  have hi (k : Nat) (s : List Nat) : iter n r m₁ rules k s = iter n r m₂ rules k s := by
    induction k generalizing s with
    | zero => rfl
    | succ k ih => simp only [iter, hr, ih]
  simp only [answer, hi]

def edgeSpec (C : Nat) (d : Nat → Nat → Fin 3) (u v : Nat) : Prop :=
  (v = u + 1 ∧ u % C + 1 < C) ∨ v = u + C ∨
  (v = u + C + 1 ∧ u % C + 1 < C ∧ d (u / C) (u % C) = 1) ∨
  (v + 1 = u + C ∧ 1 ≤ u % C ∧ d (u / C) (u % C - 1) = 2)

theorem edgeSpec_congr {R C : Nat} (hc : 0 < C) {d e : Nat → Nat → Fin 3}
    (h : ∀ i j, i + 1 < R → j + 1 < C → d i j = e i j)
    {u v : Nat} (hv : v < R * C) : edgeSpec C d u v ↔ edgeSpec C e u v := by
  have hh := Nat.mod_lt u hc
  have hl := Nat.div_add_mod u C
  have step (x : Nat) (hx : x < R * C) : x / C < R := (Nat.div_lt_iff_lt_mul hc).2 hx
  have hdiag (a b : Nat → Nat → Fin 3)
      (hab : ∀ i j, i + 1 < R → j + 1 < C → a i j = b i j) :
      edgeSpec C a u v → edgeSpec C b u v := by
    rintro (h1 | h2 | ⟨h3, hc3, hd3⟩ | ⟨h4, hc4, hd4⟩)
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · refine Or.inr (Or.inr (Or.inl ⟨h3, hc3, ?_⟩))
      have hl3 := step (u+C) (by omega)
      rw [Nat.add_div_right _ hc] at hl3
      rwa [← hab _ _ hl3 hc3]
    · refine Or.inr (Or.inr (Or.inr ⟨h4, hc4, ?_⟩))
      have hm : (u/C+1)*C ≤ v := by
        rw [Nat.add_mul, one_mul, Nat.mul_comm (u / C)]
        omega
      have hl4 : u/C + 1 < R := by
        by_contra! hn
        have := Nat.mul_le_mul_right C hn
        omega
      rwa [← hab _ _ hl4 (by omega)]
  exact ⟨hdiag d e h, hdiag e d (fun i j hi hj => (h i j hi hj).symm)⟩


def nv (N : ℕ) : ℕ := 4 * N + 1


def nc (N : ℕ) : ℕ := 2 * N + 3 * (N * N)


def var (N : ℕ) (E : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ := fun q k =>
    if q < 2 * N then
      (if q % 2 = 0 then (if k = 0 then 3 * (q / 2) else if k = 1 then 3 * (q / 2) + 1 else 3 * N + q / 2)
       else (if k = 0 then 3 * N + q / 2 else if k = 1 then 3 * (q / 2) + 2 else 4 * N))
    else if E ((q - 2 * N) / 3 / N) ((q - 2 * N) / 3 % N) = true then
      (if k = 0 then 3 * ((q - 2 * N) / 3 / N) + (q - 2 * N) % 3
       else if k = 1 then 3 * ((q - 2 * N) / 3 % N) + (q - 2 * N) % 3 else 4 * N)
    else 4 * N


def neg (N : ℕ) (E : ℕ → ℕ → Bool) : ℕ → ℕ → Bool := fun q k =>
    if q < 2 * N then (if q % 2 = 0 then false else decide (k = 0))
    else if E ((q - 2 * N) / 3 / N) ((q - 2 * N) / 3 % N) = true then decide (k < 2)
    else decide (k = 1)


def TR (N : ℕ) : ℕ := 2 * (nv N) + 3


def TC (N : ℕ) : ℕ := (nv N) + 4 * (nc N)


def T (N : ℕ) (E : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ := fun a b =>
    if b < (nv N) then
      (if a = b then 6
       else if a + b = 2 * (nv N) + 2 then 5
       else if b < a ∧ a + b < 2 * (nv N) + 2 then 2
       else if b + 1 = (TC N) then 10 else 1)
    else if a < (nv N) then
      (if (b - (nv N)) % 4 = 1 ∨ (b - (nv N)) % 4 = 3 then
         (if (var N E) ((b - (nv N)) / 4) ((b - (nv N)) % 4 / 2) = a then (if b + 1 = (TC N) then 4 else 8)
          else if (var N E) ((b - (nv N)) / 4) ((b - (nv N)) % 4 / 2) < a then 11
          else if b + 1 = (TC N) then 10 else 1)
       else 1)
    else if a = (nv N) then
      (if (b - (nv N)) % 4 = 0 ∨ (b - (nv N)) % 4 = 2 then 6
       else if (b - (nv N)) % 4 = 1 then (if (neg N E) ((b - (nv N)) / 4) 0 = true then 7 else 3)
       else (if (neg N E) ((b - (nv N)) / 4) 1 = true then 3 else 7))
    else if a = (nv N) + 1 then
      (if (b - (nv N)) % 4 = 0 then 5 else if (b - (nv N)) % 4 = 1 then 1 else if (b - (nv N)) % 4 = 2 then 12 else 10)
    else if a = (nv N) + 2 then
      (if (b - (nv N)) % 4 = 1 then 6
       else if (b - (nv N)) % 4 = 2 then (if (neg N E) ((b - (nv N)) / 4) 2 = true then 7 else 3)
       else 0)
    else
      (if (b - (nv N)) % 4 = 1 then
         (if (var N E) ((b - (nv N)) / 4) 2 + a = 2 * (nv N) + 2 then 9
          else if (var N E) ((b - (nv N)) / 4) 2 + a < 2 * (nv N) + 2 then 11
          else 1)
       else if b + 1 = (TC N) then 10 else 1)


def X  : List (List ℕ) := [[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 2, 1, 1, 2, 0, 0, 0, 0], [1, 2, 1, 2, 0, 0, 0, 0, 1, 2, 1, 2], [0, 0, 2, 0, 2, 1, 1, 2, 0, 1, 0, 0], [0, 0, 1, 0, 1, 2, 2, 1, 0, 2, 0, 0], [0, 0, 2, 1, 0, 0, 0, 0, 2, 1, 0, 0], [0, 0, 0, 0, 1, 2, 2, 1, 0, 0, 0, 0], [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0]]


def Y  : List (List ℕ) := [[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0], [1, 2, 1, 2, 0, 0, 1, 2, 1, 2, 1, 2], [0, 0, 2, 0, 2, 1, 0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 1, 0, 0, 0, 0, 2, 0, 0], [0, 0, 2, 0, 2, 0, 0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 1, 2, 2, 1, 0, 2, 0, 0], [0, 0, 2, 1, 0, 0, 0, 0, 2, 1, 0, 0], [0, 0, 0, 0, 1, 2, 2, 1, 0, 0, 0, 0], [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0]]


def pat  : ℕ → ℕ → ℕ → ℕ := fun t i j =>
    if t = 11 then (X.getD i []).getD j 0
    else if t = 12 then (Y.getD i []).getD j 0
    else if t = 0 then 0
    else if i = 4 ∧ j = 4 then (if t = 7 then 2 else 1)
    else if (i = 4 ∧ j < 4 ∧ (t = 1 ∨ t = 3 ∨ t = 4 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10)) ∨ (i = 4 ∧ 4 < j ∧ (t = 1 ∨ t = 5 ∨ t = 6 ∨ t = 8 ∨ t = 9)) ∨
            (j = 4 ∧ i < 4 ∧ (t = 2 ∨ t = 3 ∨ t = 5 ∨ t = 7 ∨ t = 9)) ∨ (j = 4 ∧ 4 < i ∧ (t = 2 ∨ t = 4 ∨ t = 6 ∨ t = 8))
      then (if (i + j) % 2 = 0 then 1 else 2)
    else 0

def rows (n : Nat) := 12 * TR n + 1
def cols (n : Nat) := 12 * TC n + 1

def diag (n g i j : ℕ) : Fin 3 :=
  Fin.ofNat 3 (pat (T n (adj g) (i / 12) (j / 12)) (i % 12) (j % 12))

theorem pairIdx_value {u v : ℕ} (h : u < v) :
    pairIdx u v = v.choose 2 + u := by
  simp [pairIdx, min_eq_left h.le, max_eq_right h.le, Nat.choose_two_right]

theorem pairIdx_bound {u v n : ℕ} (hu : u < v) (hv : v < n) :
    pairIdx u v < n.choose 2 := by
  rw [pairIdx_value hu]
  have h := Nat.choose_le_choose 2 hv
  rw [Nat.choose_succ_succ, Nat.choose_one_right] at h
  change v + v.choose 2 ≤ n.choose 2 at h
  omega

theorem pairIdx_injective {u v x y : ℕ} (h : u < v) (h' : x < y)
    (he : pairIdx u v = pairIdx x y) : u = x ∧ v = y := by
  rcases lt_trichotomy v y with hv | hv | hv
  · have hb := pairIdx_bound h hv
    rw [he, pairIdx_value h'] at hb
    omega
  · subst y
    simpa [pairIdx_value h, pairIdx_value h'] using he
  · have hb := pairIdx_bound h' hv
    rw [← he, pairIdx_value h] at hb
    omega

def graphMask (n : Nat) (E : Nat → Nat → Bool) : Nat :=
  maskOf (n.choose 2) (fun i => decide (∃ u v : Fin n, u < v ∧ pairIdx u v = i ∧ E u v = true))

theorem graphMask_adj {n u v : ℕ} (hu : u < v) (hv : v < n) (E : Nat → Nat → Bool) :
    adj (graphMask n E) u v = E u v := by
  apply Bool.eq_iff_iff.mpr
  simp only [adj, bne_iff_ne, Bool.and_eq_true, graphMask, mask_bit,
    decide_eq_true_eq]
  constructor
  · rintro ⟨_, _, x, y, hxy, he, hE⟩
    obtain ⟨hx, hy⟩ := pairIdx_injective hxy hu he
    simpa [hx, hy] using hE
  · intro hE
    exact ⟨hu.ne, pairIdx_bound hu hv, ⟨u, hu.trans hv⟩, ⟨v, hv⟩, hu, rfl, hE⟩

def gridMask (N g : Nat) : Nat :=
  graphMask (rows N * cols N) (fun u v => by
    exact decide (let C := 12 * TC N + 1
      (v = u + 1 ∧ u % C + 1 < C) ∨ v = u + C ∨
      (v = u + C + 1 ∧ u % C + 1 < C ∧ diag N g (u / C) (u % C) = 1) ∨
      (v + 1 = u + C ∧ 1 ≤ u % C ∧ diag N g (u / C) (u % C - 1) = 2)))

theorem gridMask_spec (N g u v : Nat) (h : u < v) (hv : v < rows N * cols N) :
    adj (gridMask N g) u v = true ↔ edgeSpec (cols N) (diag N g) u v := by
  rw [gridMask, graphMask_adj h hv, decide_eq_true_eq]
  rfl

theorem canonical_answer {N g m r : Nat} {d : Nat → Nat → Fin 3} (rules : List Rule)
    (hd : ∀ i j, i < 12 * TR N → j < 12 * TC N →
      (d i j).val = pat (T N (adj g) (i / 12) (j / 12)) (i % 12) (j % 12))
    (hm : ∀ u v, u < v → v < rows N * cols N →
      (adj m u v = true ↔ edgeSpec (cols N) d u v)) :
    answer (rows N * cols N) r m rules =
    answer (rows N * cols N) r (gridMask N g) rules := by
  have hc : 0 < cols N := Nat.zero_lt_succ _
  have hr : 0 < rows N := Nat.zero_lt_succ _
  apply answer_congr (Nat.mul_pos hr hc)
  intro u v hu hv
  apply Bool.eq_iff_iff.mpr
  rw [hm u v hu hv, gridMask_spec N g u v hu hv]
  apply edgeSpec_congr hc _ hv
  intro i j hi hj
  have he := hd i j (by unfold rows at hi; omega) (by unfold cols at hj; omega)
  apply Fin.ext
  change (d i j).val = _ % 3
  rw [← he, Nat.mod_eq_of_lt (d i j).isLt]

theorem clause_args {n q : ℕ} (hn : 0 < n) (hq : q < nc n) :
    (q - 2 * n) / 3 / n < n ∧ (q - 2 * n) / 3 % n < n := by
  refine ⟨(Nat.div_lt_iff_lt_mul hn).2 ?_, Nat.mod_lt _ hn⟩
  simp only [nc] at hq
  have : 0 < n*n := Nat.mul_pos hn hn
  omega

theorem tile_congr {n : Nat} (hn : 0 < n) {E F : Nat → Nat → Bool}
    (he : ∀ u v, u < n → v < n → E u v = F u v) (a b : Nat) (hb : b < TC n) :
    T n E a b = T n F a b := by
  have hnc : 0 < nc n := by unfold nc; omega
  have hq : (b - nv n) / 4 < nc n := by unfold TC at hb; omega
  obtain ⟨hu, hv⟩ := clause_args hn hq
  have hw (k : Nat) : var n E ((b - nv n) / 4) k = var n F ((b - nv n) / 4) k := by
    simp only [var, he _ _ hu hv]
  have hs (k : Nat) : neg n E ((b - nv n) / 4) k = neg n F ((b - nv n) / 4) k := by
    simp only [neg, he _ _ hu hv]
  simp only [T, hw, hs]

theorem grid_congr {n g f : Nat} (hn : 0 < n)
    (he : ∀ u v, u < n → v < n → adj g u v = adj f u v)
    (r : Nat) (rules : List Rule) :
    answer (rows n * cols n) r (gridMask n g) rules =
    answer (rows n * cols n) r (gridMask n f) rules := by
  have hc : 0 < cols n := Nat.zero_lt_succ _
  apply answer_congr (Nat.mul_pos (Nat.zero_lt_succ _) hc)
  intro u v h hv
  apply Bool.eq_iff_iff.mpr
  rw [gridMask_spec n g u v h hv, gridMask_spec n f u v h hv]
  apply edgeSpec_congr hc _ hv
  intro i j _ hj
  have hb : j / 12 < TC n := by unfold cols at hj; omega
  simp only [diag, tile_congr hn he _ _ hb]

theorem one_vertex (r : Nat) (rules : List Rule) :
    ∃ r₂ rules₂, WellFormed r₂ true rules₂ = true ∧ ∀ g,
    answer 1 r₂ g rules₂ = answer (rows 1 * cols 1) r (gridMask 1 g) rules := by
  let b := answer (rows 1 * cols 1) r (gridMask 1 0) rules
  have hb (g : Nat) : answer (rows 1 * cols 1) r (gridMask 1 g) rules = b := by
    apply grid_congr (by decide)
    intro u v hu hv
    have : u = 0 := by omega
    have : v = u := by omega
    subst v
    simp [adj]
  cases h : b
  · refine ⟨1, [.lt 1 1], by decide, ?_⟩
    intro g
    rw [hb, h]
    rfl
  · refine ⟨1, [.eq 1 1], by decide, ?_⟩
    intro g
    rw [hb, h]
    rfl

theorem vertex_bound {n : Nat} (hn : 2 ≤ n) : rows n * cols n ≤ n ^ 19 := by
  have hn2 : n ≤ n*n := by nlinarith
  have hr : rows n ≤ 157*n := by unfold rows TR nv; omega
  have hc : cols n ≤ 301*(n*n) := by unfold cols TC nv nc; omega
  have hab := Nat.mul_le_mul hr hc
  have hpow := Nat.pow_le_pow_left hn 16
  norm_num1 at hpow
  calc
    rows n * cols n ≤ 157*n * (301*(n*n)) := hab
    _ = 47257 * n^3 := by ring
    _ ≤ n^16 * n^3 := Nat.mul_le_mul_right _ (by omega)
    _ = n^19 := by ring


def Good (r d j : Nat) (rl : Rule) : Prop :=
  let varOk := fun a => 1 ≤ a ∧ a ≤ r
  let argOk := fun a => 1 ≤ a ∧ a ≤ j
  match rl with
  | .E a b | .eq a b | .lt a b => varOk a ∧ varOk b
  | .and i k | .or i k => argOk i ∧ argOk k
  | .ex a i => varOk a ∧ argOk i
  | .not i => argOk i
  | .prev i => 1 ≤ i ∧ i ≤ d

theorem wf_aux_iff {r d j : Nat} (ls : List Rule) :
    wfAux r d true j ls = true ↔ ∀ i (hi : i < ls.length), Good r d (j+i) ls[i] := by
  induction ls generalizing j with
  | nil => simp [wfAux]
  | cons a l ih =>
    have hc : wfAux r d true j (a::l) = true ↔ Good r d j a ∧ wfAux r d true (j+1) l = true := by
      cases a <;> simp [Good, wfAux]
    rw [hc, ih]
    constructor
    · rintro ⟨ha, hr⟩ (_ | i) hi
      · simpa using ha
      · simpa [Nat.add_right_comm, Nat.add_assoc, Nat.add_comm 1] using hr i (by simpa using hi)
    · intro h
      constructor
      · have hh := h 0 (by simp)
        change Good r d (j+0) a at hh
        exact hh
      · intro i hi
        have hh := h (i+1) (by simpa using hi)
        change Good r d (j+(i+1)) l[i] at hh
        convert hh using 1; omega

def runPart (n r m : Nat) (prv cur : List Nat) (rs : List Rule) :=
  rs.foldl (fun acc rl => acc ++ [evalRule n r m prv acc rl]) cur

theorem runPart_append (n r m : Nat) (p c : List Nat) (a b : List Rule) :
    runPart n r m p c (a ++ b) = runPart n r m p (runPart n r m p c a) b := by
  simp [runPart, List.foldl_append]

theorem runPart_shape (n r m : Nat) (p c : List Nat) (rs : List Rule) :
    ∃ x, runPart n r m p c rs = c ++ x ∧ x.length = rs.length := by
  induction rs generalizing c with
  | nil => exact ⟨[], by simp [runPart], rfl⟩
  | cons a l ih =>
    obtain ⟨x, hx, hl⟩ := ih (c ++ [evalRule n r m p c a])
    exact ⟨_::x, by simpa [runPart] using hx, by simp [hl]⟩

theorem rel_append {c z : List Nat} {j : Nat} (h₁ : 1 ≤ j) (h₂ : j ≤ c.length) :
    getRel (c ++ z) j = getRel c j := List.getD_append _ _ _ _ (by omega)

theorem eval_full {n r m d : Nat} {prv c : List Nat} (z : List Nat)
    (rl : Rule) (hg : Good r d c.length rl) :
    evalRule n r m prv (c ++ z) rl = evalRule n r m prv c rl := by
  cases rl <;> simp only [Good] at hg <;> simp only [evalRule] <;>
    first | rw [rel_append hg.1.1 hg.1.2, rel_append hg.2.1 hg.2.2]
          | rw [rel_append hg.1 hg.2] | rw [rel_append hg.2.1 hg.2.2]

theorem round_at {n r m : Nat} {prv : List Nat} {rs : List Rule}
    (i : Nat) (hi : i < rs.length) (hg : Good r rs.length i rs[i]) :
    let v := UniformTemplate.round n r m rs prv
    getRel v (i+1) = evalRule n r m prv v rs[i] := by
  let c := runPart n r m prv [] (rs.take i)
  obtain ⟨x, hx, hl⟩ := runPart_shape n r m prv [] (rs.take i)
  have hc : c.length = i := by simp [c, hx, hl, List.length_take_of_le hi.le]
  let a := evalRule n r m prv c rs[i]
  obtain ⟨z, hz, _⟩ := runPart_shape n r m prv (c ++ [a]) (rs.drop (i+1))
  have hv : UniformTemplate.round n r m rs prv = c ++ a::z := by
    change runPart n r m prv [] rs = _
    conv_lhs => arg 6; rw [← List.take_append_drop i rs]
    rw [runPart_append, List.drop_eq_getElem_cons hi]
    change runPart n r m prv (c ++ [a]) (rs.drop (i+1)) = _
    simpa only [List.append_assoc, List.singleton_append] using hz
  dsimp only
  have hg' : Good r rs.length c.length rs[i] := by simpa only [hc] using hg
  rw [hv, eval_full (a::z) _ hg']
  simp [getRel, hc, a]

def slot (p k i : Nat) := p + i * (k + 6)

def startRule (s : Nat → Nat) (atom : Rule → Nat) : Rule → Rule
  | .and i j => .and (s i) (s j)
  | .or i j => .or (s i) (s j)
  | .not i => .not (s i)
  | .prev i => .prev (s i)
  | .ex _ i => .or (s i) (s i)
  | rl => .or (atom rl) (atom rl)

def projectRule (varAt : Nat → Nat → Nat) (rl : Rule) (j v : Nat) : Rule :=
  match rl with
  | .ex a _ => .ex (varAt a j) v
  | _ => .or v v

def line (p k active : Nat) (atom : Rule → Nat) (varAt : Nat → Nat → Nat)
    (i j : Nat) (rl : Rule) : Rule :=
  let b := slot p k i
  if j = 0 then startRule (slot p k) atom rl
  else if j ≤ k then projectRule varAt rl (j-1) (b+j)
  else if j = k+1 then .prev (slot p k (i+1))
  else if j = k+2 then .not active
  else if j = k+3 then .and active (b+k+1)
  else if j = k+4 then .and (b+k+3) (b+k+2)
  else .or (b+k+4) (b+k+5)

def program (pre : List Rule) (k active : Nat) (atom : Rule → Nat) (varAt : Nat → Nat → Nat)
    (rs : List Rule) := pre ++ (List.range (rs.length*(k+6))).map (fun t =>
      line pre.length k active atom varAt (t/(k+6)) (t % (k+6)) (rs.getD (t/(k+6)) (.prev 1)))

theorem program_len (pre rs : List Rule) (k active : Nat) (atom : Rule → Nat) (varAt : Nat → Nat → Nat) :
    (program pre k active atom varAt rs).length = slot pre.length k rs.length := by
  simp [program, slot]

theorem slot_succ (p k i : Nat) : slot p k (i+1) = slot p k i + (k+6) := by
  simp [slot, Nat.add_mul, Nat.add_assoc]

theorem slot_mono (p k : Nat) {i j : Nat} (h : i ≤ j) : slot p k i ≤ slot p k j := by
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

theorem program_at (pre rs : List Rule) (k active : Nat) (atom : Rule → Nat) (varAt : Nat → Nat → Nat)
    {i j : Nat} (hi : i < rs.length) (hj : j < k+6) :
    let code := program pre k active atom varAt rs
    let t := slot pre.length k i + j
    ∀ (h : t < code.length), code[t] = line pre.length k active atom varAt i j rs[i] := by
  intro code t h
  have he : pre.length ≤ t := by dsimp [t, slot]; omega
  simp only [code, program, List.getElem_append_right he, List.getElem_map, List.getElem_range]
  have ht : t - pre.length = j + (k+6)*i := by dsimp [t, slot]; rw [Nat.mul_comm i]; omega
  rw [ht, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hj,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj, Nat.zero_add, List.getD_eq_getElem _ _ hi]

theorem line_good {p k active r₂ r d i j : Nat} {atom : Rule → Nat} {varAt : Nat → Nat → Nat}
    (ha : 1 ≤ active ∧ active ≤ p) (hat : ∀ rl, 1 ≤ atom rl ∧ atom rl ≤ p)
    (hv : ∀ a q, 1 ≤ a → a ≤ r → q < k → 1 ≤ varAt a q ∧ varAt a q ≤ r₂)
    (hi : i < d) (hj : j < k+6) (rl : Rule) (hg : Good r d i rl) :
    Good r₂ (slot p k d) (slot p k i + j) (line p k active atom varAt i j rl) := by
  let s := slot p k
  have hs (x : Nat) : p ≤ s x := Nat.le_add_right _ _
  have hp (x : Nat) : 1 ≤ s x := by have := hs x; omega
  have hh (x : Nat) (h : x ≤ i) : 1 ≤ s x ∧ s x ≤ s i := ⟨hp x, slot_mono _ _ h⟩
  change Good r₂ (s d) (s i + j) _
  unfold line
  dsimp only
  change Good r₂ (s d) (s i+j) (if j = 0 then startRule s atom rl else _)
  split
  · rename_i h
    subst j
    simp only [Nat.add_zero]
    have hat' (a : Rule) : 1 ≤ atom a ∧ atom a ≤ s i := ⟨(hat a).1, (hat a).2.trans (hs i)⟩
    cases rl <;> simp only [Good, startRule] at hg ⊢
    all_goals first | exact ⟨hat' _, hat' _⟩ | exact ⟨hh _ hg.1.2, hh _ hg.2.2⟩
                    | exact hh _ hg.2 | exact ⟨hp _, slot_mono _ _ hg.2⟩
                    | exact ⟨hh _ hg.2.2, hh _ hg.2.2⟩
  · rename_i hj0
    split
    · rename_i hjk
      have hvv : 1 ≤ s i+j ∧ s i+j ≤ s i+j := ⟨by omega, le_rfl⟩
      cases rl <;> simp only [projectRule, Good] at hg ⊢
      all_goals first | exact ⟨hvv, hvv⟩ | exact ⟨hv _ _ hg.1.1 hg.1.2 (by omega), hvv⟩
    · have hi' := slot_mono p k (show i+1 ≤ d by omega)
      have hp' := hp (i+1)
      have hb := hs i
      split
      · exact ⟨hp', hi'⟩
      · split
        · exact ⟨ha.1, by omega⟩
        · split
          · change (1 ≤ active ∧ active ≤ s i+j) ∧ (1 ≤ s i+k+1 ∧ s i+k+1 ≤ s i+j)
            omega
          · split <;> simp only [Good, s] at ⊢ hb <;> omega

theorem good_mono {r d d' j : Nat} {rl : Rule} (h : d ≤ d') (hg : Good r d j rl) :
    Good r d' j rl := by
  cases rl <;> simp only [Good] at * <;> first | assumption | omega

theorem wf_iff {r : Nat} {rs : List Rule} :
    WellFormed r true rs = true ↔ rs ≠ [] ∧ ∀ i (hi : i < rs.length), Good r rs.length i rs[i] := by
  simp [WellFormed, wf_aux_iff]

theorem program_wf {r₂ r k active : Nat} {pre rs : List Rule} {atom : Rule → Nat}
    {varAt : Nat → Nat → Nat}
    (hpre : WellFormed r₂ true pre = true) (hrs : WellFormed r true rs = true)
    (ha : 1 ≤ active ∧ active ≤ pre.length) (hat : ∀ rl, 1 ≤ atom rl ∧ atom rl ≤ pre.length)
    (hv : ∀ a q, 1 ≤ a → a ≤ r → q < k → 1 ≤ varAt a q ∧ varAt a q ≤ r₂) :
    WellFormed r₂ true (program pre k active atom varAt rs) = true := by
  rw [wf_iff] at hrs hpre ⊢
  refine ⟨by simp [program, hpre.1], ?_⟩
  intro t ht
  have hl := program_len pre rs k active atom varAt
  have hb : pre.length ≤ slot pre.length k rs.length := Nat.le_add_right _ _
  by_cases he : t < pre.length
  · have hget : (program pre k active atom varAt rs)[t] = pre[t] := by
      exact List.getElem_append_left he
    rw [hget]
    apply good_mono _ (hpre.2 t he)
    rwa [hl]
  · let i := (t-pre.length)/(k+6)
    let j := (t-pre.length) % (k+6)
    have hi : i < rs.length := (Nat.div_lt_iff_lt_mul (by omega)).2 (by
      rw [hl] at ht
      unfold slot at ht
      omega)
    have hj : j < k+6 := Nat.mod_lt _ (by omega)
    have ht' : t = slot pre.length k i + j := by
      have h := Nat.div_add_mod (t-pre.length) (k+6)
      dsimp [slot, i, j]
      rw [Nat.mul_comm ((t-pre.length)/(k+6))]
      omega
    obtain ⟨i', j', hii, hjj, rfl⟩ : ∃ i' j', i' < rs.length ∧ j' < k+6 ∧ t = slot pre.length k i' + j' := ⟨i, j, hi, hj, ht'⟩
    rw [program_at pre rs k active atom varAt hii hjj ht, hl]
    exact line_good ha hat hv hii hjj _ (hrs.2 _ hii)

def quantify (n r a w : Nat) : Nat :=
  maskOf (n ^ r) fun t => (List.range n).any fun v => w.testBit (setDig n t a v)

def projects (n r : Nat) (varAt : Nat → Nat → Nat) (rl : Rule) (w : Nat) : Nat → Nat
  | 0 => w
  | j+1 =>
    let z := projects n r varAt rl w j
    match rl with
    | .ex a _ => quantify n r (varAt a j) z
    | _ => z

theorem compiled_bit (pre rs : List Rule) (n r m k active : Nat) (atom : Rule → Nat)
    (varAt : Nat → Nat → Nat) (prv : List Nat) (i : Nat) (hi : i < rs.length)
    (hwf : WellFormed r true (program pre k active atom varAt rs) = true) (t : Nat) (ht : t < n^r) :
    let s := slot pre.length k
    let v := UniformTemplate.round n r m (program pre k active atom varAt rs) prv
    let headVal := evalRule n r m prv v (startRule s atom rs[i])
    (getRel v (s (i+1))).testBit t =
      if (getRel v active).testBit t then (projects n r varAt rs[i] headVal k).testBit t
      else (getRel prv (s (i+1))).testBit t := by
  intro s v headVal
  let b := s i
  let rl := rs[i]
  let code := program pre k active atom varAt rs
  have he (j : Nat) (hj : j < k+6) :
      getRel v (b+j+1) = evalRule n r m prv v (line pre.length k active atom varAt i j rl) := by
    have hc : b+j < code.length := by
      have := slot_mono pre.length k (show i+1 ≤ rs.length from hi)
      rw [slot_succ] at this
      dsimp only [code]
      rw [program_len]
      change slot pre.length k i + j < _
      omega
    have h := round_at (n := n) (m := m) (prv := prv) (b+j) hc ((wf_iff.mp hwf).2 _ hc)
    have hget : code[b+j] = line pre.length k active atom varAt i j rl :=
      program_at pre rs k active atom varAt hi hj hc
    rw [← hget]
    exact h
  have hjv (j : Nat) (hj : j ≤ k) :
      getRel v (b+j+1) = projects n r varAt rl headVal j := by
    induction j with
    | zero => simpa [projects, line, b, s, headVal, rl] using he 0 (by omega)
    | succ j ih =>
      have hh := he (j+1) (by omega)
      simp only [line, Nat.add_one_ne_zero, ↓reduceIte, hj] at hh
      change getRel v (b+(j+1)+1) = evalRule n r m prv v (projectRule varAt rl _ (b+(j+1))) at hh
      have hpos : b+(j+1) = b+j+1 := by omega
      have hp := ih (by omega)
      rw [hpos] at hh
      cases hrl : rl <;> rw [hrl] at hh hp <;> simp only [projectRule, evalRule,
        Nat.add_sub_cancel, Nat.or_self, hp, hpos, projects, quantify] at hh ⊢ <;> exact hh
  have h1 : getRel v (b+k+2) = getRel prv (s (i+1)) := by
    simpa [line, evalRule, s, Nat.add_assoc] using he (k+1) (by omega)
  have h2 : getRel v (b+k+3) = (2^(n^r)-1) ^^^ getRel v active := by
    simpa [line, evalRule, Nat.add_assoc] using he (k+2) (by omega)
  have h3 : getRel v (b+k+4) = getRel v active &&& getRel v (b+k+1) := by
    simpa [line, evalRule, b, s, Nat.add_assoc] using he (k+3) (by omega)
  have h4 : getRel v (b+k+5) = getRel v (b+k+3) &&& getRel v (b+k+2) := by
    simpa [line, evalRule, b, s, Nat.add_assoc] using he (k+4) (by omega)
  have h5 : getRel v (s (i+1)) = getRel v (b+k+4) ||| getRel v (b+k+5) := by
    simpa [line, evalRule, b, s, slot_succ, Nat.add_assoc] using he (k+5) (by omega)
  rw [h5, h3, h4, h2, h1, hjv k le_rfl, Nat.testBit_or, Nat.testBit_and, Nat.testBit_and,
    Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
  cases (getRel v active).testBit t <;> simp [ht, rl]


def Relates (W : Nat) (decode : Nat → Nat) (x y : Nat) : Prop :=
  ∀ t, t < W → x.testBit t = y.testBit (decode t)

theorem same_and {W : Nat} {f : Nat → Nat} {a b c d : Nat}
    (h₁ : Relates W f a b) (h₂ : Relates W f c d) : Relates W f (a &&& c) (b &&& d) := by
  intro t ht
  simp only [Nat.testBit_and, h₁ t ht, h₂ t ht]

theorem same_or {W : Nat} {f : Nat → Nat} {a b c d : Nat}
    (h₁ : Relates W f a b) (h₂ : Relates W f c d) : Relates W f (a ||| c) (b ||| d) := by
  intro t ht
  simp only [Nat.testBit_or, h₁ t ht, h₂ t ht]

theorem same_not {W V : Nat} {f : Nat → Nat} {a b : Nat}
    (hf : ∀ t, t < W → f t < V) (h : Relates W f a b) :
    Relates W f ((2^W-1) ^^^ a) ((2^V-1) ^^^ b) := by
  intro t ht
  simp [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, ht, hf t ht, h t ht]

def atomic : Rule → Bool
  | .E _ _ | .eq _ _ | .lt _ _ => true
  | _ => false

theorem projects_other (n r k : Nat) (varAt : Nat → Nat → Nat) (rl : Rule)
    (h : ∀ a i, rl ≠ .ex a i) (w : Nat) : projects n r varAt rl w k = w := by
  induction k with
  | zero => rfl
  | succ j ih => cases rl <;> simp_all only [projects, ne_eq]
                 exact False.elim (h _ _ rfl)

theorem interpreted_rule {n r m N R M k d i : Nat} {decode : Nat → Nat} {atom : Rule → Nat}
    {varAt : Nat → Nat → Nat} {s : Nat → Nat} {old cur old' cur' : List Nat}
    (hf : ∀ t, t < n^r → decode t < N^R)
    (rl : Rule) (hat : atomic rl = true →
      Relates (n^r) decode (getRel cur (atom rl)) (evalRule N R M old' cur' rl))
    (hex : ∀ a j w z, 1 ≤ a → a ≤ R → Relates (n^r) decode w z →
      Relates (n^r) decode (projects n r varAt (.ex a j) w k) (quantify N R a z))
    (hp : ∀ j, 1 ≤ j → j ≤ d → Relates (n^r) decode (getRel old (s j)) (getRel old' j))
    (hc : ∀ j, 1 ≤ j → j ≤ i → Relates (n^r) decode (getRel cur (s j)) (getRel cur' j))
    (hg : Good R d i rl) :
    Relates (n^r) decode (projects n r varAt rl (evalRule n r m old cur (startRule s atom rl)) k)
      (evalRule N R M old' cur' rl) := by
  cases rl
  all_goals simp only [startRule, evalRule, Nat.or_self, Good] at hg ⊢
  case E a b =>
    rw [projects_other _ _ _ _ (.E a b) (by simp)]
    exact hat rfl
  case eq a b =>
    rw [projects_other _ _ _ _ (.eq a b) (by simp)]
    exact hat rfl
  case lt a b =>
    rw [projects_other _ _ _ _ (.lt a b) (by simp)]
    exact hat rfl
  case and x y =>
    rw [projects_other _ _ _ _ (.and x y) (by simp)]
    exact same_and (hc _ hg.1.1 hg.1.2) (hc _ hg.2.1 hg.2.2)
  case or x y =>
    rw [projects_other _ _ _ _ (.or x y) (by simp)]
    exact same_or (hc _ hg.1.1 hg.1.2) (hc _ hg.2.1 hg.2.2)
  case not x =>
    rw [projects_other _ _ _ _ (.not x) (by simp)]
    exact same_not hf (hc _ hg.1 hg.2)
  case prev x =>
    rw [projects_other _ _ _ _ (.prev x) (by simp)]
    exact hp _ hg.1 hg.2
  case ex a j => exact hex a j _ _ hg.1.1 hg.1.2 (hc _ hg.2.1 hg.2.2)

def RelatedState (d W : Nat) (decode s : Nat → Nat) (v w : List Nat) :=
  ∀ j, 1 ≤ j → j ≤ d → Relates W decode (getRel v (s j)) (getRel w j)

theorem round_sim {n r m N R M k active : Nat} {decode : Nat → Nat} {atom : Rule → Nat}
    {varAt : Nat → Nat → Nat} {old old' : List Nat} {pre rs : List Rule}
    (hcode : WellFormed r true (program pre k active atom varAt rs) = true)
    (hrs : WellFormed R true rs = true)
    (hf : ∀ t, t < n^r → decode t < N^R)
    (hex : ∀ a j w z, 1 ≤ a → a ≤ R → Relates (n^r) decode w z →
      Relates (n^r) decode (projects n r varAt (.ex a j) w k) (quantify N R a z))
    (hp : RelatedState rs.length (n^r) decode (slot pre.length k) old old') (on : Bool) :
    let v := UniformTemplate.round n r m (program pre k active atom varAt rs) old
    let w := UniformTemplate.round N R M rs old'
    (∀ t, t < n^r → (getRel v active).testBit t = on) →
    (on = true → ∀ i (hi : i < rs.length), atomic rs[i] = true →
        Relates (n^r) decode (getRel v (atom rs[i])) (evalRule N R M old' w rs[i])) →
    RelatedState rs.length (n^r) decode (slot pre.length k) v (if on then w else old') := by
  intro v w hact hat
  let s := slot pre.length k
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj hd
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    have hi : i < rs.length := hd
    have hg := (wf_iff.mp hrs).2 i hi
    intro t ht
    have hb := compiled_bit pre rs n r m k active atom varAt old i hi hcode t ht
    change (getRel v (s (i+1))).testBit t = _ at hb ⊢
    rw [hb]
    change (if (getRel v active).testBit t then _ else _) = _
    rw [hact t ht]
    cases on with
    | false => exact hp _ hj hd t ht
    | true =>
      change _ = (getRel w (i+1)).testBit (decode t)
      have hw := round_at (n := N) (r := R) (m := M) (prv := old') i hi hg
      change getRel w (i+1) = _ at hw
      rw [hw]
      apply interpreted_rule (s := s) (cur := v) (old := old) hf rs[i] (hat rfl i hi) hex hp _ hg t ht
      intro j hj' hd'
      exact ih j (by omega) hj' (by omega)

def runState (n r m : Nat) (rs : List Rule) (k : Nat) : List Nat :=
  iter n r m rs k (rs.map fun _ => 0)

theorem iter_last (n r m : Nat) (rs : List Rule) (k : Nat) (st : List Nat) :
    iter n r m rs (k+1) st = UniformTemplate.round n r m rs (iter n r m rs k st) := by
  induction k generalizing st with
  | zero => rfl
  | succ k ih => exact ih (UniformTemplate.round n r m rs st)

theorem state_succ (n r m : Nat) (rs : List Rule) (k : Nat) :
    runState n r m rs (k+1) = UniformTemplate.round n r m rs (runState n r m rs k) :=
  iter_last _ _ _ _ _ _

def clean (K x : Nat) := ∀ t, K ≤ t → x.testBit t = false

theorem getD_prop {α : Type} {P : α → Prop} (l : List α) (d : α) (i : Nat)
    (hd : P d) (hl : ∀ x ∈ l, P x) : P (l.getD i d) := by
  by_cases h : i < l.length
  · rw [List.getD_eq_getElem _ _ h]
    exact hl _ (List.getElem_mem _)
  · simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_none_iff.mpr (by omega : l.length ≤ i)] using hd

theorem clean_mask (K : Nat) (f : Nat → Bool) : clean K (maskOf K f) := by
  intro t ht
  simp [mask_bit, Nat.not_lt.mpr ht]

theorem clean_state (n r m : Nat) (rs : List Rule) (k : Nat) :
    ∀ w ∈ runState n r m rs k, clean (n^r) w := by
  have hz : clean (n^r) 0 := by intro t _; simp
  induction k with
  | zero => simp [runState, iter, hz]
  | succ k ih =>
    rw [state_succ]
    let p := runState n r m rs k
    have hp (j : Nat) : clean (n^r) (getRel p j) := getD_prop _ _ _ hz ih
    have he (rl : Rule) (c : List Nat) (hc : ∀ x ∈ c, clean (n^r) x) :
        clean (n^r) (evalRule n r m p c rl) := by
      have hc' (j : Nat) : clean (n^r) (getRel c j) := getD_prop _ _ _ hz hc
      cases rl <;> simp only [evalRule] <;> try first | apply clean_mask | apply hp
      all_goals intro t ht
      all_goals simp [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor,
        Nat.testBit_two_pow_sub_one, Nat.not_lt.mpr ht, fun j => hc' j t ht]
    have aux (ls : List Rule) (c : List Nat) (hc : ∀ x ∈ c, clean (n^r) x) :
        ∀ x ∈ runPart n r m p c ls, clean (n^r) x := by
      induction ls generalizing c with
      | nil => exact hc
      | cons a l ih' =>
        apply ih'
        intro x hx
        rcases List.mem_append.mp hx with hh | hh
        · exact hc x hh
        · obtain rfl := List.mem_singleton.mp hh
          exact he a c hc
    exact aux rs [] (by simp)

def acceptAt (n r m : Nat) (rs : List Rule) (stop : Nat) :=
  getRel (runState n r m rs stop) rs.length == 2^(n^r)-1

theorem acceptAt_view (n r m : Nat) (rs : List Rule) (stop : Nat) :
    acceptAt n r m rs stop = true ↔
    ∀ t, t < n^r → (getRel (runState n r m rs stop) rs.length).testBit t = true := by
  change (_ == _) = true ↔ _
  rw [beq_iff_eq]
  let w := getRel (runState n r m rs stop) rs.length
  change w = 2^(n^r)-1 ↔ _
  constructor
  · intro h t ht
    change w.testBit t = true
    simp [h, Nat.testBit_two_pow_sub_one, ht]
  · intro h
    have hc : clean (n^r) w := getD_prop _ _ _ (by intro t _; simp) (clean_state _ _ _ _ _)
    apply Nat.eq_of_testBit_eq
    intro t
    rw [Nat.testBit_two_pow_sub_one]
    by_cases ht : t < n^r
    · simpa [ht] using h t ht
    · simpa [ht] using hc t (by omega)

def ticks (on : Nat → Bool) : Nat → Nat
  | 0 => 0
  | t+1 => if on t then ticks on t + 1 else ticks on t

theorem initial_zero (n r m i : Nat) (rs : List Rule) : getRel (runState n r m rs 0) i = 0 := by
  apply getD_prop (P := (· = 0)) (rs.map fun _ => 0) 0 (i-1) rfl
  simp

theorem simulate {n r m N R M k active : Nat} {decode : Nat → Nat} {atom : Rule → Nat}
    {varAt : Nat → Nat → Nat} {pre rs : List Rule} {on : Nat → Bool} (stop : Nat)
    (hrs : WellFormed R true rs = true)
    (hf : ∀ t, t < n^r → decode t < N^R)
    (hs : ∀ u, u < N^R → ∃ t, t < n^r ∧ decode t = u)
    (hex : ∀ a j w z, 1 ≤ a → a ≤ R → Relates (n^r) decode w z →
      Relates (n^r) decode (projects n r varAt (.ex a j) w k) (quantify N R a z)) :
    let code := program pre k active atom varAt rs
    let v := runState n r m code
    WellFormed r true code = true →
    ticks on stop = rs.length*N^R →
    (∀ j t, t < n^r → (getRel (v (j+1)) active).testBit t = on j) →
    (∀ j, on j = true → ∀ i (hi : i < rs.length), atomic rs[i] = true →
      Relates (n^r) decode (getRel (v (j+1)) (atom rs[i]))
        (evalRule N R M (runState N R M rs (ticks on j))
          (runState N R M rs (ticks on j + 1)) rs[i])) →
    acceptAt n r m code stop = answer N R M rs := by
  intro code v hcode htime hact hat
  let s := slot pre.length k
  have h (j : Nat) : RelatedState rs.length (n^r) decode s (v j) (runState N R M rs (ticks on j)) := by
    induction j with
    | zero =>
      intro i _ _ t _
      simp [v, ticks, initial_zero]
    | succ j ih =>
      have hround := round_sim (m := m) (M := M) hcode hrs hf hex ih (on j) (by simpa only [v, state_succ] using hact j) (fun hj => by
        simpa only [v, state_succ] using hat j hj)
      dsimp only [v]
      rw [state_succ]
      cases hj : on j <;> simpa only [ticks, hj, Bool.false_eq_true, ↓reduceIte, state_succ] using hround
  have hr : 1 ≤ rs.length := by have := (wf_iff.mp hrs).1; cases rs <;> simp_all
  have hl : code.length = s rs.length := program_len _ _ _ _ _ _
  have hend := h stop rs.length hr le_rfl
  rw [htime, ← hl] at hend
  apply Bool.eq_iff_iff.mpr
  change (acceptAt _ _ _ _ _ = true ↔ acceptAt N R M rs (rs.length*N^R) = true)
  rw [acceptAt_view, acceptAt_view]
  constructor
  · intro hp u hu
    obtain ⟨t, ht, rfl⟩ := hs u hu
    rw [← hend t ht]
    exact hp t ht
  · intro hp t ht
    rw [hend t ht]
    exact hp _ (hf t ht)


def number {n r : Nat} (x : Fin r → Fin n) : Nat := finFunctionFinEquiv x

theorem number_lt {n r : Nat} (x : Fin r → Fin n) : number x < n^r :=
  (finFunctionFinEquiv x).isLt

theorem dig_number {n r : Nat} (x : Fin r → Fin n) (a : Fin r) :
    dig n (number x) (a.val+1) = (x a).val := by
  simp only [dig, number, Nat.add_sub_cancel]
  rw [← finFunctionFinEquiv_symm_apply_val, Equiv.symm_apply_apply]

theorem update_number {n r : Nat} (x : Fin r → Fin n) (a : Fin r) (v : Fin n) :
    setDig n (number x) (a.val+1) v = number (Function.update x a v) := by
  let rest (y : Fin r → Fin n) := ∑ j ∈ Finset.univ.erase a, (y j).val*n^j.val
  have hh (y : Fin r → Fin n) : number y = rest y + (y a).val*n^a.val := by
    rw [number, finFunctionFinEquiv_apply]
    exact (Finset.sum_erase_add _ _ (Finset.mem_univ a)).symm
  have he : rest (Function.update x a v) = rest x := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [setDig, dig_number]
  simp [hh, he]

theorem quantify_spec {n r : Nat} (x : Fin r → Fin n) (a : Fin r) (w : Nat) :
    (quantify n r (a.val+1) w).testBit (number x) = true ↔
    ∃ v : Fin n, w.testBit (number (Function.update x a v)) = true := by
  simp only [quantify, mask_bit, number_lt, decide_true, Bool.true_and, List.any_eq_true,
    List.mem_range]
  constructor
  · rintro ⟨v,hv,h⟩
    exact ⟨⟨v,hv⟩, by rwa [← update_number]⟩
  · rintro ⟨v,hv⟩
    exact ⟨v.val,v.isLt, by rwa [update_number]⟩

def unchanged {n r k : Nat} (ids : Fin k → Fin r) (l : Nat) (x y : Fin r → Fin n) :=
  ∀ b, (∀ j : Fin k, j.val < l → b ≠ ids j) → y b = x b

theorem projects_spec {n r k a h w : Nat} {varAt : Nat → Nat → Nat}
    (ids : Fin k → Fin r) (hid : ∀ j : Fin k, varAt a j.val = (ids j).val+1)
    (l : Nat) (hl : l ≤ k) (x : Fin r → Fin n) :
    (projects n r varAt (.ex a h) w l).testBit (number x) = true ↔
    ∃ y, unchanged ids l x y ∧ w.testBit (number y) = true := by
  induction l generalizing x with
  | zero =>
    simp only [projects]
    constructor
    · exact fun hw => ⟨x, fun _ _ => rfl, hw⟩
    · rintro ⟨y,hy,hw⟩
      have he : y = x := funext fun b => hy b (by simp)
      rwa [← he]
  | succ l ih =>
    let u : Fin k := ⟨l,hl⟩
    change (quantify n r (varAt a u.val) _).testBit (number x) = true ↔ _
    rw [hid u, quantify_spec]
    constructor
    · rintro ⟨v,hv⟩
      obtain ⟨y,hy,hw⟩ := (ih (by omega) _).mp hv
      refine ⟨y, ?_, hw⟩
      intro b hb
      rw [hy b (fun j hj => hb j (by omega)), Function.update_of_ne (hb u (by simp [u]))]
    · rintro ⟨y,hy,hw⟩
      refine ⟨y (ids u), (ih (by omega) _).mpr ⟨y, ?_, hw⟩⟩
      intro b hb
      by_cases he : b = ids u
      · simp [he]
      rw [Function.update_of_ne he]
      apply hy
      intro j hj
      rcases Nat.lt_or_eq_of_le (show j.val ≤ l by omega) with hlt | heq
      · exact hb j hlt
      · have hh : j = u := Fin.ext heq
        rwa [hh]

def viewTuple {n r N R k : Nat} (e : Fin R × Fin k ↪ Fin r)
    (vertex : (Fin k → Fin n) → Fin N) (x : Fin r → Fin n) : Fin R → Fin N :=
  fun a => vertex (fun j => x (e (a,j)))

def readTuple {n r N R k : Nat} (e : Fin R × Fin k ↪ Fin r)
    (vertex : (Fin k → Fin n) → Fin N) (t : Nat) : Nat :=
  if ht : t < n^r then number (viewTuple e vertex (finFunctionFinEquiv.symm ⟨t,ht⟩)) else 0

theorem read_number {n r N R k : Nat} (e : Fin R × Fin k ↪ Fin r)
    (vertex : (Fin k → Fin n) → Fin N) (x : Fin r → Fin n) :
    readTuple e vertex (number x) = number (viewTuple e vertex x) := by
  unfold readTuple
  simp only [number_lt, ↓reduceDIte]
  change number (viewTuple e vertex (finFunctionFinEquiv.symm (finFunctionFinEquiv x))) = _
  rw [Equiv.symm_apply_apply]

theorem update_view {n r N R k : Nat} (e : Fin R × Fin k ↪ Fin r)
    (vertex : (Fin k → Fin n) → Fin N) (a : Fin R) {x y : Fin r → Fin n}
    (h : unchanged (fun j => e (a,j)) k x y) :
    viewTuple e vertex y = Function.update (viewTuple e vertex x) a (viewTuple e vertex y a) := by
  funext b
  by_cases he : b = a
  · simp [he]
  rw [Function.update_of_ne he]
  apply congrArg vertex
  funext j
  exact h _ (fun l _ hh => he (congrArg Prod.fst (e.injective hh)))

theorem realize_view {n r N R k : Nat} (e : Fin R × Fin k ↪ Fin r)
    (vertex : (Fin k → Fin n) → Fin N) (hs : Function.Surjective vertex)
    (a : Fin R) (x : Fin r → Fin n) (v : Fin N) :
    ∃ y, unchanged (fun j => e (a,j)) k x y ∧ viewTuple e vertex y a = v := by
  classical
  obtain ⟨z,hz⟩ := hs v
  let y (b : Fin r) := if h : ∃ j : Fin k, e (a,j) = b then z h.choose else x b
  refine ⟨y, ?_, ?_⟩
  · intro b hb
    have hh : ¬∃ j : Fin k, e (a,j) = b := fun ⟨j,hj⟩ => hb j j.isLt hj.symm
    simp [y, hh]
  · rw [← hz]
    apply congrArg vertex
    funext j
    have he : ∃ l : Fin k, e (a,l) = e (a,j) := ⟨j,rfl⟩
    simp only [y, he, ↓reduceDIte]
    exact congrArg z (congrArg Prod.snd (e.injective he.choose_spec))

theorem get_assignment {n r t : Nat} (h : t < n^r) : ∃ x : Fin r → Fin n, number x = t := by
  let a : Fin (n^r) := ⟨t,h⟩
  exact ⟨finFunctionFinEquiv.symm a, congrArg Fin.val (finFunctionFinEquiv.apply_symm_apply a)⟩

theorem read_bound {n r N R k : Nat} (e : Fin R × Fin k ↪ Fin r)
    (vertex : (Fin k → Fin n) → Fin N) (t : Nat) (h : t < n^r) :
    readTuple e vertex t < N^R := by
  obtain ⟨x,rfl⟩ := get_assignment h
  rw [read_number]
  exact number_lt _

theorem read_surj {n r N R k : Nat} (hn : 0 < n) (e : Fin R × Fin k ↪ Fin r)
    (vertex : (Fin k → Fin n) → Fin N) (hs : Function.Surjective vertex) (u : Nat) (hu : u < N^R) :
    ∃ t, t < n^r ∧ readTuple e vertex t = u := by
  classical
  obtain ⟨x,rfl⟩ := get_assignment hu
  choose z hz using hs
  let y : Fin r → Fin n := Function.extend e (fun p => z (x p.1) p.2) (fun _ => ⟨0, hn⟩)
  refine ⟨number y, number_lt _, ?_⟩
  rw [read_number]
  apply congrArg number
  funext a
  rw [← hz (x a)]
  apply congrArg vertex
  funext j
  exact e.injective.extend_apply _ _ (a,j)

theorem quantifier_block {n r N R k : Nat} (e : Fin R × Fin k ↪ Fin r)
    (vertex : (Fin k → Fin n) → Fin N) (hs : Function.Surjective vertex)
    (varAt : Nat → Nat → Nat) (hv : ∀ a : Fin R, ∀ j : Fin k,
      varAt (a.val+1) j.val = (e (a,j)).val+1)
    (a j w z : Nat) (ha : 1 ≤ a) (hb : a ≤ R) (h : Relates (n^r) (readTuple e vertex) w z) :
    Relates (n^r) (readTuple e vertex) (projects n r varAt (.ex a j) w k) (quantify N R a z) := by
  let b : Fin R := ⟨a-1, by omega⟩
  have hab : b.val+1 = a := by dsimp [b]; omega
  have hbit (x : Fin r → Fin n) :
      w.testBit (number x) = z.testBit (number (viewTuple e vertex x)) := by
    simpa only [read_number] using h _ (number_lt x)
  intro t ht
  obtain ⟨x,rfl⟩ := get_assignment ht
  apply Bool.eq_iff_iff.mpr
  rw [read_number, ← hab, quantify_spec, projects_spec (fun q => e (b,q)) (hv b) k le_rfl]
  constructor
  · rintro ⟨y,hy,hw⟩
    refine ⟨viewTuple e vertex y b, ?_⟩
    rw [← update_view e vertex b hy, ← hbit y]
    exact hw
  · rintro ⟨v,hz⟩
    obtain ⟨y,hy,hv'⟩ := realize_view e vertex hs b x v
    refine ⟨y,hy,?_⟩
    rwa [hbit, update_view e vertex b hy, hv']

def wordVertex {n N : Nat} (hN : 0 < N) {k : Nat} (x : Fin k → Fin n) : Fin N :=
  ⟨min (number x) (N-1), by omega⟩

theorem wordVertex_surj {n N k : Nat} (hN : 0 < N) (hk : N ≤ n^k) :
    Function.Surjective (wordVertex (n := n) (k := k) hN) := by
  intro v
  obtain ⟨x,hx⟩ := get_assignment (v.isLt.trans_le hk)
  exact ⟨x, Fin.ext (by simp [wordVertex, hx, Nat.min_eq_left (show v.val ≤ N-1 by have := v.isLt; omega)])⟩

theorem agree_rule {n r m d i : Nat} {p q c f : List Nat}
    (hp : ∀ j, 1 ≤ j → j ≤ d → getRel p j = getRel q j)
    (hc : ∀ j, 1 ≤ j → j ≤ i → getRel c j = getRel f j)
    {rl : Rule} (hg : Good r d i rl) :
    evalRule n r m p c rl = evalRule n r m q f rl := by
  cases rl <;> simp only [Good] at hg <;> simp only [evalRule] <;>
    first | rw [hc _ hg.1.1 hg.1.2, hc _ hg.2.1 hg.2.2] | rw [hc _ hg.1 hg.2]
          | rw [hc _ hg.2.1 hg.2.2] | rw [hp _ hg.1 hg.2]

theorem segment_state (n r m : Nat) (pre tail : List Rule) (hw : WellFormed r true pre = true)
    (l j : Nat) (hj : 1 ≤ j) (hd : j ≤ pre.length) :
    getRel (runState n r m (pre++tail) l) j = getRel (runState n r m pre l) j := by
  induction l generalizing j with
  | zero => simp [initial_zero]
  | succ l ih =>
    simp only [state_succ]
    induction j using Nat.strong_induction_on with
    | ind j ih' =>
      obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
      have hi : i < pre.length := hd
      have ht : i < (pre++tail).length := by simp; omega
      have he : (pre++tail)[i] = pre[i] := List.getElem_append_left hi
      have hg := (wf_iff.mp hw).2 i hi
      have hg' : Good r (pre++tail).length i (pre++tail)[i] := by
        rw [he]
        exact good_mono (by simp) hg
      rw [round_at i ht hg', round_at i hi hg, he]
      apply agree_rule (d := pre.length) (i := i) (fun j h₁ h₂ => ih j h₁ h₂) _ hg
      intro j hj' hd'
      exact ih' j (by omega) hj' (by omega)

def coord {R k r : Nat} (e : Fin R × Fin k ↪ Fin r) (a q : Nat) : Nat :=
  if ha : a-1 < R then if hq : q < k then (e (⟨a-1,ha⟩,⟨q,hq⟩)).val+1 else 1 else 1

theorem coord_spec {R k r : Nat} (e : Fin R × Fin k ↪ Fin r) (a : Fin R) (q : Fin k) :
    coord e (a.val+1) q.val = (e (a,q)).val+1 := by
  simp [coord, q.isLt, a.isLt]

theorem coord_bound {R k r : Nat} (e : Fin R × Fin k ↪ Fin r) (a q : Nat)
    (ha : 1 ≤ a) (hb : a ≤ R) (hq : q < k) : 1 ≤ coord e a q ∧ coord e a q ≤ r := by
  let u : Fin R := ⟨a-1,by omega⟩
  let v : Fin k := ⟨q,hq⟩
  have hu : u.val+1 = a := by dsimp [u]; omega
  rw [← hu, coord_spec e u v]
  exact ⟨by omega,(e (u,v)).isLt⟩

def readAtom (N M : Nat) (t : Nat) : Rule → Bool
  | .E a b => adj M (dig N t a) (dig N t b)
  | .eq a b => dig N t a == dig N t b
  | .lt a b => decide (dig N t a < dig N t b)
  | _ => false

theorem atomic_value {N R M t : Nat} {rl : Rule} (p c : List Nat) (h : atomic rl = true)
    (ht : t < N^R) : (evalRule N R M p c rl).testBit t = readAtom N M t rl := by
  cases rl <;> simp_all [atomic, readAtom, evalRule, mask_bit]

def live (delay steps t : Nat) := decide (delay ≤ t ∧ t < delay+steps)

theorem ticks_live (delay steps t : Nat) : ticks (live delay steps) t = min (t-delay) steps := by
  induction t with
  | zero => simp [ticks]
  | succ t ih =>
    rw [ticks, ih]
    simp only [live, decide_eq_true_eq]
    split <;> omega

theorem word_sim {n r m N R M k active : Nat} {atom : Rule → Nat} {pre rs : List Rule}
    (e : Fin R × Fin k ↪ Fin r) (hn : 0 < n) (hN : 0 < N) (hsize : N ≤ n^k)
    (hrs : WellFormed R true rs = true) (hp : WellFormed r true pre = true)
    (ha : 1 ≤ active ∧ active ≤ pre.length) (hat : ∀ rl, 1 ≤ atom rl ∧ atom rl ≤ pre.length)
    (delay stop : Nat) :
    let code := program pre k active atom (coord e) rs
    let read := readTuple e (wordVertex (n := n) (k := k) hN)
    let steps := rs.length*N^R
    delay+steps ≤ stop →
    (∀ j t, t < n^r → (getRel (runState n r m pre (j+1)) active).testBit t = live delay steps j) →
    (∀ j, live delay steps j = true → ∀ i (hi : i < rs.length), atomic rs[i] = true →
      ∀ t, t < n^r → (getRel (runState n r m pre (j+1)) (atom rs[i])).testBit t =
        readAtom N M (read t) rs[i]) →
    WellFormed r true code = true ∧ acceptAt n r m code stop = answer N R M rs := by
  intro code read steps htime hact hread
  have hcode : WellFormed r true code = true := program_wf hp hrs ha hat (coord_bound e)
  refine ⟨hcode, ?_⟩
  have hs := wordVertex_surj hN hsize
  have hex := quantifier_block e _ hs _ (coord_spec e)
  have h := simulate (m := m) (M := M) (on := live delay steps) stop hrs (read_bound e _) (read_surj hn e _ hs) hex hcode
  apply h
  · rw [ticks_live]
    change min (stop - delay) steps = steps
    apply Nat.min_eq_right
    omega
  · intro j t ht
    unfold program
    rw [segment_state n r m pre _ hp _ _ ha.1 ha.2]
    exact hact j t ht
  · intro j hj i hi hh t ht
    unfold program
    rw [segment_state n r m pre _ hp _ _ (hat rs[i]).1 (hat rs[i]).2, hread j hj i hi hh t ht]
    exact (atomic_value _ _ hh (read_bound e _ _ ht)).symm


def finishList (l : Nat) (b : Bool) : List Rule :=
  [.lt 1 2, .ex 1 (l+1), .ex 2 (l+2), .not (l+3),
   if b then .or l (l+4) else .and l (l+3)]

def finish (rs : List Rule) (b : Bool) := rs ++ finishList rs.length b

theorem finish_len (rs : List Rule) (b : Bool) : (finish rs b).length = rs.length+5 := by
  simp [finish, finishList]

theorem finish_wf {r : Nat} (hr : 2 ≤ r) (rs : List Rule) (hw : WellFormed r true rs = true) (b : Bool) :
    WellFormed r true (finish rs b) = true := by
  have hpos : 1 ≤ rs.length := by have := (wf_iff.mp hw).1; cases rs <;> simp_all
  apply wf_iff.mpr
  refine ⟨by simp [finish, finishList], ?_⟩
  intro i hi
  by_cases h : i < rs.length
  · have he : (finish rs b)[i] = rs[i] := List.getElem_append_left h
    rw [he]
    exact good_mono (by rw [finish_len]; omega) ((wf_iff.mp hw).2 i h)
  · have he : (finish rs b)[i] = (finishList rs.length b).getD (i-rs.length) (.prev 1) := by
      have hlt : i-rs.length < (finishList rs.length b).length := by
        rw [finish_len] at hi
        simp [finishList]; omega
      rw [List.getD_eq_getElem _ _ hlt]
      exact List.getElem_append_right (by omega)
    rw [he, finish_len]
    rw [finish_len] at hi
    generalize hj : i-rs.length = j
    have hj' : j < 5 := by omega
    interval_cases j <;> cases b <;> simp [finishList, Good] <;> omega

theorem finish_bit {n r m : Nat} (hr : 2 ≤ r) (rs : List Rule) (hw : WellFormed r true rs = true)
    (b : Bool) (time : Nat) (x : Fin r → Fin n) :
    let code := finish rs b
    (getRel (runState n r m code (time+1)) code.length).testBit (number x) =
      if 2 ≤ n then (getRel (runState n r m rs (time+1)) rs.length).testBit (number x) else b := by
  intro code
  let l := rs.length
  let p := runState n r m code time
  let v := runState n r m code (time+1)
  have hl : 1 ≤ l := by have := (wf_iff.mp hw).1; cases rs <;> simp_all [l]
  have hfull := wf_iff.mp (finish_wf hr rs hw b)
  have each (j : Nat) (hj : j < 5) :
      getRel v (l+j+1) = evalRule n r m p v ((finishList l b).getD j (.prev 1)) := by
    have hi : l+j < code.length := by dsimp [code]; rw [finish_len]; dsimp [l]; omega
    have hh := round_at (n := n) (m := m) (prv := p) (l+j) hi (hfull.2 _ hi)
    have hget : code[l+j] = (finishList l b).getD j (.prev 1) := by
      rw [List.getD_eq_getElem _ _ (by simpa [finishList] using hj)]
      have hhh : rs.length ≤ l+j := Nat.le_add_right _ _
      have h1 : code[l+j] = (finishList l b)[(l+j)-rs.length]'((by simp [finishList, l, hj])) := List.getElem_append_right hhh
      simpa only [l, Nat.add_sub_cancel_left] using h1
    rw [hget] at hh
    simpa only [v, state_succ, p] using hh
  let a₁ : Fin r := ⟨0,by omega⟩
  let a₂ : Fin r := ⟨1,hr⟩
  have ea (y : Fin r → Fin n) :
      (getRel v (l+1)).testBit (number y) = decide (y a₁ < y a₂) := by
    have h := each 0 (by decide)
    change getRel v (l+1) = maskOf (n^r) (fun t => decide (dig n t (a₁.val+1) < dig n t (a₂.val+1))) at h
    simp [h, mask_bit, number_lt, dig_number]
  have h₁ := each 1 (by decide)
  change getRel v (l+2) = quantify n r (a₁.val+1) (getRel v (l+1)) at h₁
  have h₂ := each 2 (by decide)
  change getRel v (l+3) = quantify n r (a₂.val+1) (getRel v (l+2)) at h₂
  have hn₁ : a₁ ≠ a₂ := by intro h; have := congrArg Fin.val h; contradiction
  have hn : (getRel v (l+3)).testBit (number x) = decide (2 ≤ n) := by
    apply Bool.eq_iff_iff.mpr
    simp only [h₂, quantify_spec, h₁, ea, decide_eq_true_eq, Function.update_self,
      Function.update_of_ne hn₁.symm]
    constructor
    · rintro ⟨u,v,h⟩
      have := u.isLt
      change v.val < u.val at h
      omega
    · intro h
      exact ⟨⟨1,h⟩,⟨0,by omega⟩,show 0 < 1 by decide⟩
  have h₃ := each 3 (by decide)
  change getRel v (l+4) = (2^(n^r)-1) ^^^ getRel v (l+3) at h₃
  have h₄ := each 4 (by decide)
  have hbase : getRel v l = getRel (runState n r m rs (time+1)) l := segment_state _ _ _ _ _ hw _ _ hl le_rfl
  change (getRel v code.length).testBit (number x) = _
  rw [show code.length = l+5 from finish_len rs b]
  cases b
  · change getRel v (l+5) = getRel v l &&& getRel v (l+3) at h₄
    rw [h₄, Nat.testBit_and, hn, hbase]
    by_cases h : 2 ≤ n <;> simp [h, l]
  · change getRel v (l+5) = getRel v l ||| getRel v (l+4) at h₄
    rw [h₄, Nat.testBit_or, h₃, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, hn, hbase]
    by_cases h : 2 ≤ n <;> simp [h, l, number_lt]

theorem finish_answer {n r m : Nat} (hn : 0 < n) (hr : 2 ≤ r) (rs : List Rule)
    (hw : WellFormed r true rs = true) (b : Bool) :
    let code := finish rs b
    answer n r m code = if 2 ≤ n then acceptAt n r m rs (code.length*n^r) else b := by
  intro code
  have hp : 0 < code.length*n^r := Nat.mul_pos (by dsimp [code]; rw [finish_len]; omega) (pow_pos hn _)
  obtain ⟨time, ht⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  apply Bool.eq_iff_iff.mpr
  change acceptAt n r m code (code.length*n^r) = true ↔ _
  rw [acceptAt_view, ht]
  have hh (t : Nat) (ht : t < n^r) :
      (getRel (runState n r m code (time+1)) code.length).testBit t =
      if 2 ≤ n then (getRel (runState n r m rs (time+1)) rs.length).testBit t else b := by
    obtain ⟨x,rfl⟩ := get_assignment ht
    exact finish_bit hr rs hw b time x
  by_cases h : 2 ≤ n
  · simp only [h, ↓reduceIte, acceptAt_view]
    constructor <;> intro hh' t ht'
    · simpa only [hh t ht', h, ↓reduceIte] using hh' t ht'
    · simpa only [hh t ht', h, ↓reduceIte] using hh' t ht'
  · simp only [h, ↓reduceIte]
    constructor
    · intro hg
      simpa only [hh 0 (pow_pos hn _), h, ↓reduceIte] using hg 0 (pow_pos hn _)
    · intro hb t ht'
      simp only [hh t ht', h, ↓reduceIte, hb]




def marked (layers delay : Nat) : Nat → Nat → Nat → Prop
  | 0, _, _ => False
  | t+1, v, p => delay ≤ t ∧
    if p = 0 then (∀ u, u < v → marked layers delay t u (layers-1))
    else marked layers delay t v (p-1)

theorem marked_iff {layers : Nat} (hL : 0 < layers) (delay t v p : Nat) (hp : p < layers) :
    marked layers delay t v p ↔ delay + layers*v+p < t := by
  induction t generalizing v p with
  | zero => simp [marked]
  | succ t ih =>
    rw [marked]
    by_cases h : p = 0
    · subst p
      simp only [↓reduceIte, Nat.add_zero]
      constructor
      · rintro ⟨hd,hm⟩
        cases v with
        | zero => simpa using hd
        | succ v =>
          have hprev := (ih v (layers-1) (by omega)).mp (hm v (by omega))
          rw [Nat.mul_succ]
          omega
      · intro ht
        refine ⟨by omega, ?_⟩
        intro u hu
        apply (ih _ _ (by omega)).mpr
        have hmul := Nat.mul_le_mul_left layers (show u+1 ≤ v from hu)
        rw [Nat.mul_succ] at hmul
        omega
    · simp only [h, ↓reduceIte]
      rw [ih _ _ (by omega)]
      omega

theorem unfinished_iff {layers count : Nat} (hL : 0 < layers) (hc : 0 < count)
    (delay t : Nat) :
    (delay ≤ t ∧ ∃ v, v < count ∧ ¬ marked layers delay t v (layers-1)) ↔
    live delay (layers*count) t = true := by
  simp only [live, decide_eq_true_eq, marked_iff hL _ _ _ _ (show layers-1 < layers by omega), not_lt]
  constructor
  · rintro ⟨hd,v,hv,ht⟩
    have hh := Nat.mul_le_mul_left layers (show v+1 ≤ count from hv)
    rw [Nat.mul_succ] at hh
    omega
  · rintro ⟨hd,ht⟩
    obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
    refine ⟨hd,c,by omega,?_⟩
    rw [Nat.mul_succ] at ht
    omega

def lexChunk (l : Nat) (x y : Nat → Nat) : Nat → List Rule
  | 0 => [.lt 1 1]
  | k+1 => lexChunk l x y k ++
    [.lt (x k) (y k), .eq (x k) (y k),
     .and (l+4*k+3) (l+4*k+1), .or (l+4*k+2) (l+4*k+4)]

theorem lex_len (l k : Nat) (x y : Nat → Nat) : (lexChunk l x y k).length = 4*k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [lexChunk, ih, Nat.mul_succ]

def wordPart (n : Nat) (f : Nat → Nat) (t : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => wordPart n f t k + dig n t (f k)*n^k

theorem wordPart_lt {n : Nat} (hn : 0 < n) (f : Nat → Nat) (t k : Nat) :
    wordPart n f t k < n^k := by
  induction k with
  | zero => simp [wordPart]
  | succ k ih =>
    have hd : dig n t (f k) < n := Nat.mod_lt _ hn
    have hmul := Nat.mul_le_mul_right (n^k) (show dig n t (f k)+1 ≤ n from hd)
    rw [Nat.add_mul, one_mul] at hmul
    rw [wordPart, Nat.pow_succ']
    omega

theorem wordPart_succ {n : Nat} (hn : 0 < n) (x y : Nat → Nat) (t k : Nat) :
    wordPart n x t (k+1) < wordPart n y t (k+1) ↔
    dig n t (x k) < dig n t (y k) ∨
    (dig n t (x k) = dig n t (y k) ∧ wordPart n x t k < wordPart n y t k) := by
  let a := dig n t (x k)
  let b := dig n t (y k)
  change wordPart n x t k + a*n^k < wordPart n y t k + b*n^k ↔ _
  have hx := wordPart_lt hn x t k
  have hy := wordPart_lt hn y t k
  rcases lt_trichotomy a b with h | h | h
  · have hh := Nat.mul_le_mul_right (n^k) (show a+1 ≤ b from h)
    rw [Nat.add_mul, one_mul] at hh
    exact iff_of_true (by omega) (Or.inl h)
  · change _ ↔ a < b ∨ a = b ∧ _
    simp [h]
  · have hh := Nat.mul_le_mul_right (n^k) (show b+1 ≤ a from h)
    rw [Nat.add_mul, one_mul] at hh
    exact iff_of_false (by omega) (by change ¬(a < b ∨ a = b ∧ _); omega)

theorem lex_eval {n : Nat} (hn : 0 < n) (r m : Nat) (p c : List Nat) (x y : Nat → Nat)
    (k t : Nat) (ht : t < n^r) :
    let v := runPart n r m p c (lexChunk c.length x y k)
    (getRel v (c.length+4*k+1)).testBit t = decide (wordPart n x t k < wordPart n y t k) := by
  induction k with
  | zero =>
    dsimp [lexChunk, runPart, getRel, evalRule, wordPart]
    simp [mask_bit]
  | succ k ih =>
    let base := runPart n r m p c (lexChunk c.length x y k)
    let s := c.length+4*k+1
    have hlen : base.length = s := by
      obtain ⟨z,hz,hl⟩ := runPart_shape n r m p c (lexChunk c.length x y k)
      simp [base, hz, s, hl, lex_len, Nat.add_assoc]
    let a := evalRule n r m p base (.lt (x k) (y k))
    let b := evalRule n r m p (base++[a]) (.eq (x k) (y k))
    have hbb : getRel (base++[a,b]) (s+2) = b := by simp [getRel, ← hlen]
    have hprev : getRel (base++[a,b]) s = getRel base s := by
      apply rel_append (by dsimp [s]; omega) hlen.ge
    let z := b &&& getRel base s
    have haz : getRel (base++[a,b,z]) (s+1) = a := by simp [getRel, ← hlen]
    have hzz : getRel (base++[a,b,z]) (s+3) = z := by simp [getRel, ← hlen]
    let v := runPart n r m p c (lexChunk c.length x y (k+1))
    have hv : v = base++[a,b,z,a ||| z] := by
      let ab := (base++[a])++[b]
      have hab : ab = base++[a,b] := by simp [ab]
      let z₀ := evalRule n r m p ab (.and (s+2) s)
      have hz₀ : z₀ = z := by simp only [z₀, evalRule, hab, hbb, hprev, z]
      dsimp only [v,lexChunk]
      rw [runPart_append]
      change (ab++[z₀])++[evalRule n r m p (ab++[z₀]) (.or (s+1) (s+3))] = _
      rw [hz₀, hab]
      simp only [List.append_assoc, List.cons_append, List.nil_append, evalRule, haz, hzz]
    change (getRel v _).testBit t = _
    rw [hv, show c.length+4*(k+1)+1 = base.length+4 by dsimp [s] at hlen; omega]
    have hlast : getRel (base++[a,b,z,a ||| z]) (base.length+4) = a ||| z := by
      simp [getRel]
    rw [hlast, Nat.testBit_or]
    have hprev' : (getRel base s).testBit t = _ := ih
    simp only [z, Nat.testBit_and, hprev', a, b, evalRule, mask_bit, ht,
      decide_true, Bool.true_and, wordPart_succ hn]
    by_cases he : dig n t (x k) = dig n t (y k) <;> simp [he]



theorem form_append (r d j : Nat) (ls rs : List Rule) :
    wfAux r d true j (ls++rs) =
      (wfAux r d true j ls && wfAux r d true (j+ls.length) rs) := by
  induction ls generalizing j with
  | nil => simp [wfAux]
  | cons a l ih =>
    simp only [List.cons_append, wfAux, ih, List.length_cons, Bool.and_assoc]
    rw [show j+1+l.length = j+(l.length+1) by omega]

theorem lex_form {r d l k : Nat} (hr : 1 ≤ r) (x y : Nat → Nat)
    (hx : ∀ j, j < k → 1 ≤ x j ∧ x j ≤ r)
    (hy : ∀ j, j < k → 1 ≤ y j ∧ y j ≤ r) :
    wfAux r d true l (lexChunk l x y k) = true := by
  induction k with
  | zero => simp [lexChunk, wfAux, hr]
  | succ k ih =>
    rw [lexChunk, form_append, ih (fun j hj => hx j (by omega)) (fun j hj => hy j (by omega)), lex_len]
    specialize hx k (by omega)
    specialize hy k (by omega)
    simp [wfAux, hx, hy]; omega

theorem wordPart_number {k n : Nat} (z : Fin k → Fin n) (f : Nat → Nat) (t : Nat)
    (hf : ∀ i : Fin k, dig n t (f i.val) = (z i).val) :
    wordPart n f t k = number z := by
  let digit (i : Nat) := dig n t (f i) * n^i
  have h (l : Nat) : wordPart n f t l = ∑ i ∈ Finset.range l, digit i := by
    induction l with
    | zero => simp [wordPart]
    | succ l ih => simp [wordPart, Finset.sum_range_succ, ih, digit]
  rw [h, ← Fin.sum_univ_eq_sum_range, number, finFunctionFinEquiv_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp [digit, hf]

theorem clamp_less (a b cap : Nat) : min a cap < min b cap ↔ a < b ∧ a < cap := by omega



theorem setup_time_bound {r w n : Nat} (e : Fin r × Fin 19 ↪ Fin w) (hn : 2 ≤ n)
    (l p delay : Nat) (hd : delay ≤ n^w) :
    delay + l*(rows n * cols n)^r ≤ (slot p 19 l+5)*n^w := by
  have hw : r*19 ≤ w := by simpa using Fintype.card_le_of_embedding e
  have hsize : (rows n * cols n)^r ≤ n^w := by
    calc
      (rows n * cols n)^r ≤ (n^19)^r := Nat.pow_le_pow_left (vertex_bound hn) _
      _ = n^(r*19) := by rw [← pow_mul, Nat.mul_comm]
      _ ≤ n^w := Nat.pow_le_pow_right (by omega) hw
  have hl : 1+l ≤ slot p 19 l+5 := by unfold slot; omega
  calc
    delay + l*(rows n * cols n)^r ≤ n^w + l*n^w := Nat.add_le_add hd (Nat.mul_le_mul_left _ hsize)
    _ = (1+l)*n^w := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hl


theorem lex_decoded {n w R k M : Nat} (hn : 0 < n) (hM : 0 < M)
    (e : Fin R × Fin k ↪ Fin w) (x : Fin w → Fin n) (a b : Fin R)
    (p c : List Nat) (g : Nat) :
    let v := runPart n w g p c (lexChunk c.length (coord e (a.val+1)) (coord e (b.val+1)) k)
    let read := readTuple e (wordVertex (n := n) (k := k) hM)
    readAtom M 0 (read (number x)) (.lt (a.val+1) (b.val+1)) =
      ((getRel v (c.length+4*k+1)).testBit (number x) &&
        decide (number (fun j => x (e (a,j))) < M-1)) := by
  intro v read
  have hh (z : Fin R) : wordPart n (coord e (z.val+1)) (number x) k =
      number (fun j => x (e (z,j))) := by
    apply wordPart_number
    intro i
    rw [coord_spec, dig_number]
  rw [show (getRel v (c.length+4*k+1)).testBit (number x) = _ from
    lex_eval hn w g p c (coord e (a.val+1)) (coord e (b.val+1)) k _ (number_lt x)]
  simp only [read, read_number, readAtom, dig_number, viewTuple, wordVertex, hh,
    clamp_less, Bool.decide_and]



theorem decoded_edge {n w R k : Nat} (e : Fin R × Fin k ↪ Fin w)
    (vertex : (Fin k → Fin n) → Fin (rows n*cols n)) (g : Nat)
    (x : Fin w → Fin n) (a b : Fin R) :
    let u := (viewTuple e vertex x a).val
    let v := (viewTuple e vertex x b).val
    readAtom (rows n*cols n) (gridMask n g) (readTuple e vertex (number x)) (.E (a.val+1) (b.val+1)) = true ↔
      (u < v ∧ edgeSpec (cols n) (diag n g) u v) ∨
      (v < u ∧ edgeSpec (cols n) (diag n g) v u) := by
  intro u v
  simp only [read_number, readAtom, dig_number]
  change adj (gridMask n g) u v = true ↔ _
  have hu : u < rows n*cols n := (viewTuple e vertex x a).isLt
  have hv : v < rows n*cols n := (viewTuple e vertex x b).isLt
  rcases lt_trichotomy u v with h | h | h
  · simp [h, not_lt.mpr h.le, gridMask_spec n g u v h hv]
  · rw [h]
    simp [adj]
  · rw [adj_swap]
    simp [h, not_lt.mpr h.le, gridMask_spec n g v u h hu]


def preludeExists (r : Nat) (rs : List Rule) : Prop :=
  ∃ w, 2 ≤ w ∧ ∃ (e : Fin r × Fin 19 ↪ Fin w) (pre : List Rule) (active : Nat) (atom : Rule → Nat),
    WellFormed w true pre = true ∧ (1 ≤ active ∧ active ≤ pre.length) ∧
    (∀ rl, 1 ≤ atom rl ∧ atom rl ≤ pre.length) ∧
    ∀ n g, 2 ≤ n →
      let size := rows n * cols n
      let decoder := readTuple e (wordVertex (n := n) (k := 19)
        (Nat.mul_pos (Nat.zero_lt_succ (12*TR n)) (Nat.zero_lt_succ (12*TC n))))
      let steps := rs.length * size^r
      ∃ delay, delay+steps ≤ (slot pre.length 19 rs.length+5)*n^w ∧
        (∀ j t, t < n^w → (getRel (runState n w g pre (j+1)) active).testBit t = live delay steps j) ∧
        ∀ j, live delay steps j = true → ∀ i (hi : i < rs.length), atomic rs[i] = true →
          ∀ t, t < n^w → (getRel (runState n w g pre (j+1)) (atom rs[i])).testBit t =
            readAtom size (gridMask n g) (decoder t) rs[i]

theorem of_prelude (ready : ∀ r rs, WellFormed r true rs = true → preludeExists r rs) : ∀ (r : ℕ) (rules : List PEqualNP.UniformTemplate.Rule),
  PEqualNP.UniformTemplate.WellFormed r true rules = true →
  ∃ (r2 : ℕ) (rules2 : List PEqualNP.UniformTemplate.Rule),
    PEqualNP.UniformTemplate.WellFormed r2 true rules2 = true ∧
    ∀ (N g : ℕ) (d : ℕ → ℕ → Fin 3) (m : ℕ), 1 ≤ N →
  let nv : ℕ := 4 * N + 1
  let nc : ℕ := 2 * N + 3 * (N * N)
  let var : ℕ → ℕ → ℕ := fun q k =>
    if q < 2 * N then
      (if q % 2 = 0 then (if k = 0 then 3 * (q / 2) else if k = 1 then 3 * (q / 2) + 1 else 3 * N + q / 2)
       else (if k = 0 then 3 * N + q / 2 else if k = 1 then 3 * (q / 2) + 2 else 4 * N))
    else if PEqualNP.UniformTemplate.adj g ((q - 2 * N) / 3 / N) ((q - 2 * N) / 3 % N) = true then
      (if k = 0 then 3 * ((q - 2 * N) / 3 / N) + (q - 2 * N) % 3
       else if k = 1 then 3 * ((q - 2 * N) / 3 % N) + (q - 2 * N) % 3 else 4 * N)
    else 4 * N
  let neg : ℕ → ℕ → Bool := fun q k =>
    if q < 2 * N then (if q % 2 = 0 then false else decide (k = 0))
    else if PEqualNP.UniformTemplate.adj g ((q - 2 * N) / 3 / N) ((q - 2 * N) / 3 % N) = true then decide (k < 2)
    else decide (k = 1)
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
  let R : ℕ := 12 * TR + 1
  let C : ℕ := 12 * TC + 1
  (∀ u v : ℕ, u < v → v < R * C → (PEqualNP.UniformTemplate.adj m u v = true ↔ ((v = u + 1 ∧ u % C + 1 < C) ∨ v = u + C ∨ (v = u + C + 1 ∧ u % C + 1 < C ∧ d (u / C) (u % C) = 1) ∨ (v + 1 = u + C ∧ 1 ≤ u % C ∧ d (u / C) (u % C - 1) = 2)))) →
  PEqualNP.UniformTemplate.answer N r2 g rules2 = PEqualNP.UniformTemplate.answer (R * C) r m rules := by
  intro r rs hrs
  obtain ⟨w,hw,e,pre,active,atom,hp,ha,hat,hready⟩ := ready r rs hrs
  let code := program pre 19 active atom (coord e) rs
  let b := answer (rows 1 * cols 1) r (gridMask 1 0) rs
  have hc : WellFormed w true code = true := program_wf hp hrs ha hat (coord_bound e)
  refine ⟨w,finish code b,finish_wf hw code hc b,?_⟩
  intro n g d m hn
  change (∀ i j, i < 12 * TR n → j < 12 * TC n →
      (d i j).val = pat (T n (adj g) (i / 12) (j / 12)) (i % 12) (j % 12)) →
    (∀ u v, u < v → v < rows n * cols n → (adj m u v = true ↔ edgeSpec (cols n) d u v)) →
    answer n w g (finish code b) = answer (rows n * cols n) r m rs
  intro hd hm
  rw [canonical_answer rs hd hm, finish_answer hn hw code hc b]
  by_cases hn' : 2 ≤ n
  · simp only [hn', ↓reduceIte]
    obtain ⟨delay,ht,hact,hread⟩ := hready n g hn'
    have hsize : 0 < rows n * cols n := Nat.mul_pos (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    apply (word_sim e hn hsize (vertex_bound hn') hrs hp ha hat delay _ _ hact hread).2
    rwa [finish_len, show code.length = slot pre.length 19 rs.length from program_len _ _ _ _ _ _]
  · simp only [hn', ↓reduceIte]
    obtain rfl : n = 1 := by omega
    apply grid_congr (by decide)
    intro u v hu hv
    have he : u = v := by omega
    subst v
    simp [adj]



abbrev Val (n : Nat) := Nat → Fin n
abbrev Signal := (n : Nat) → Nat → Nat → Val n → Prop
abbrev Cond := Nat → Nat → Nat → Nat → List Rule → Prop

def pack {n : Nat} (w : Nat) (x : Val n) := number (fun i : Fin w => x i.val)
def bit (n g w t : Nat) (p : List Rule) (i : Nat) (x : Val n) : Prop :=
  (getRel (runState n w g p t) i).testBit (pack w x) = true

def Located (p : List Rule) (o : Nat) (s : List Rule) :=
  ∃ a b, a.length = o ∧ p = a ++ s ++ b

theorem loc_left {p a b : List Rule} {o : Nat} (h : Located p o (a++b)) : Located p o a := by
  obtain ⟨l,r,hl,rfl⟩ := h
  exact ⟨l,b++r,hl,by simp⟩

theorem loc_right {p a b : List Rule} {o : Nat} (h : Located p o (a++b)) :
    Located p (o+a.length) b := by
  obtain ⟨l,r,hl,rfl⟩ := h
  exact ⟨l++a,r,by simp [hl],by simp⟩

def Legal (w d o : Nat) (s : List Rule) := wfAux w d true o s = true

theorem legal_join {w d o : Nat} {a b : List Rule} (ha : Legal w d o a)
    (hb : Legal w d (o+a.length) b) : Legal w d o (a++b) := by
  simpa only [Legal, form_append, Bool.and_eq_true] using And.intro ha hb

def scan (n g : Nat) (old cur : Nat → Val n → Prop) (x : Val n) : Rule → Prop
  | .eq a b => x (a-1) = x (b-1)
  | .lt a b => x (a-1) < x (b-1)
  | .E a b => adj g (x (a-1)) (x (b-1)) = true
  | .and a b => cur a x ∧ cur b x
  | .or a b => cur a x ∨ cur b x
  | .not a => ¬ cur a x
  | .ex a b => ∃ v, cur b (Function.update x (a-1) v)
  | .prev a => old a x

theorem scan_at {n g w t i : Nat} {p : List Rule} {rl : Rule} (hi : i < p.length)
    (hp : p[i] = rl) (hg : Good w p.length i rl) (x : Val n) :
    bit n g w (t+1) p (i+1) x ↔ scan n g (bit n g w t p) (bit n g w (t+1) p) x rl := by
  have h := round_at (n := n) (m := g) (prv := runState n w g p t) i hi (hp ▸ hg)
  dsimp only at h
  rw [hp, ← state_succ] at h
  have hd (a : Nat) (ha : 1 ≤ a ∧ a ≤ w) : dig n (pack w x) a = x (a-1) := by
    let j : Fin w := ⟨a-1,by omega⟩
    simpa [pack,j,Nat.sub_add_cancel ha.1] using dig_number (fun k : Fin w => x k.val) j
  have hx : pack w x < n^w := number_lt _
  unfold bit
  rw [h]
  cases rl <;> simp only [Good] at hg
  case ex a b =>
    let j : Fin w := ⟨a-1,by omega⟩
    change (quantify n w a _).testBit _ = true ↔ _
    rw [show a = j.val+1 by dsimp [j]; omega, pack, quantify_spec]
    apply exists_congr
    intro v
    have hu : Function.update (fun k : Fin w => x k.val) j v =
        fun k : Fin w => Function.update x (a-1) v k.val := by
      funext k
      by_cases he : k = j
      · subst k; simp [j]
      · simp [Function.update_of_ne he, Function.update_of_ne (show k.val ≠ a-1 from
            fun h' => he (Fin.ext h'))]
    simp [pack,hu,j]
  case eq => simp [evalRule,mask_bit,hx,hd _ hg.1,hd _ hg.2,scan,Fin.ext_iff]
  case lt => simp [evalRule,mask_bit,hx,hd _ hg.1,hd _ hg.2,scan]
  case E => simp [evalRule,mask_bit,hx,hd _ hg.1,hd _ hg.2,scan]
  case and => simp [evalRule,Nat.testBit_and,scan]
  case or => simp [evalRule,Nat.testBit_or,scan]
  case not => simp [evalRule,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,hx,scan]
  case prev => rfl

theorem single_at {n g w t o : Nat} {p : List Rule} {rl : Rule} (h : Located p o [rl])
    (hg : Good w p.length o rl) (x : Val n) :
    bit n g w (t+1) p (o+1) x ↔ scan n g (bit n g w t p) (bit n g w (t+1) p) x rl := by
  obtain ⟨a,b,rfl,rfl⟩ := h
  apply scan_at (by simp) _ hg
  simp

def Works (H : Cond) (P : Signal) (o : Nat) (s : List Rule) : Prop :=
  0 < s.length ∧ ∃ v, ∀ w, v ≤ w →
    (∀ d, o+s.length ≤ d → Legal w d o s) ∧
    ∀ n g t p, 2 ≤ n → Located p o s → H n g w t p →
      ∀ x, bit n g w (t+1) p (o+s.length) x ↔ P n g t x

def Can (b : Nat) (H : Cond) (P : Signal) := ∀ o, b ≤ o → ∃ s, Works H P o s

theorem can_map {b : Nat} {H J : Cond} {P Q : Signal} (h : Can b H P)
    (hj : ∀ n g w t p, 2 ≤ n → J n g w t p → H n g w t p)
    (he : ∀ n g w t p, 2 ≤ n → J n g w t p → ∀ x, P n g t x ↔ Q n g t x) :
    Can b J Q := by
  intro o ho
  obtain ⟨s,hs,v,hv⟩ := h o ho
  refine ⟨s,hs,v,fun w hw => ⟨(hv w hw).1,?_⟩⟩
  intro n g t p hn hl hJ x
  exact ((hv w hw).2 n g t p hn hl (hj _ _ _ _ _ hn hJ) x).trans (he _ _ _ _ _ hn hJ x)

theorem loc_size {p s : List Rule} {o : Nat} (h : Located p o s) : o+s.length ≤ p.length := by
  obtain ⟨a,b,rfl,rfl⟩ := h
  simp

theorem work_one {o v : Nat} {H : Cond} {P : Signal} (rl : Rule)
    (good : ∀ w d, v ≤ w → o+1 ≤ d → Good w d o rl)
    (sem : ∀ n g w t p, 2 ≤ n → v ≤ w → H n g w t p →
      ∀ x, scan n g (bit n g w t p) (bit n g w (t+1) p) x rl ↔ P n g t x) :
    Works H P o [rl] := by
  refine ⟨by simp,v,fun w hw => ⟨?_,?_⟩⟩
  · intro d hd
    rw [Legal,wf_aux_iff]
    intro i hi
    obtain rfl : i = 0 := by simpa using hi
    simpa using good w d hw hd
  · intro n g t p hn hl hH x
    exact (single_at hl (good w _ hw (loc_size hl)) x).trans (sem _ _ _ _ _ hn hw hH x)

def With (H : Cond) (i : Nat) (P : Signal) : Cond := fun n g w t p =>
  H n g w t p ∧ ∀ x, bit n g w (t+1) p i x ↔ P n g t x

theorem work_bind {o : Nat} {H : Cond} {P Q : Signal} {s u : List Rule}
    (h : Works H P o s) (k : Works (With H (o+s.length) P) Q (o+s.length) u) :
    Works H Q o (s++u) := by
  obtain ⟨hs,v,hv⟩ := h
  obtain ⟨hu,z,hz⟩ := k
  refine ⟨by simp; omega,max v z,fun w hw => ?_⟩
  have hv' := hv w (le_trans (le_max_left ..) hw)
  have hz' := hz w (le_trans (le_max_right ..) hw)
  refine ⟨?_,?_⟩
  · intro d hd
    simp only [List.length_append] at hd
    exact legal_join (hv'.1 d (by omega)) (hz'.1 d (by omega))
  · intro n g t p hn hl hh x
    simpa only [List.length_append,Nat.add_assoc] using hz'.2 n g t p hn (loc_right hl)
      ⟨hh,hv'.2 n g t p hn (loc_left hl) hh⟩ x

theorem can_bin {b : Nat} {H : Cond} {P Q : Signal} (a : Can b H P) (c : Can b H Q)
    (isAnd : Bool) : Can b H (fun n g t x =>
      if isAnd then P n g t x ∧ Q n g t x else P n g t x ∨ Q n g t x) := by
  intro o ho
  obtain ⟨s,hs⟩ := a o ho
  let i := o+s.length
  have hi : 0 < i := Nat.add_pos_right _ hs.1
  obtain ⟨u,hu⟩ := (can_map (J := With H i P) c (fun _ _ _ _ _ _ hh => hh.1)
    (fun _ _ _ _ _ _ _ _ => Iff.rfl)) i (by dsimp [i]; omega)
  let j := i+u.length
  have hj : 0 < j := Nat.add_pos_right _ hu.1
  have hij : i ≤ j := Nat.le_add_right .. 
  let rl : Rule := if isAnd then .and i j else .or i j
  refine ⟨_,work_bind hs (work_bind hu (work_one (v := 0) rl ?_ ?_))⟩
  · intro w d _ _
    cases isAnd <;> simp [rl,Good] <;> omega
  · intro n g w t p _ _ hh x
    cases isAnd
    · exact or_congr (hh.1.2 x) (hh.2 x)
    · exact and_congr (hh.1.2 x) (hh.2 x)

theorem can_and {b H P Q} (a : Can b H P) (c : Can b H Q) :
    Can b H (fun n g t x => P n g t x ∧ Q n g t x) := can_bin a c true

theorem can_or {b H P Q} (a : Can b H P) (c : Can b H Q) :
    Can b H (fun n g t x => P n g t x ∨ Q n g t x) := can_bin a c false

theorem can_not {b H P} (a : Can b H P) : Can b H (fun n g t x => ¬P n g t x) := by
  intro o ho
  obtain ⟨s,hs⟩ := a o ho
  have hi := Nat.add_pos_right o hs.1
  refine ⟨_,work_bind hs (work_one (v := 0) (.not (o+s.length)) ?_ ?_)⟩
  · intro w d _ _; exact ⟨hi,le_rfl⟩
  · intro n g w t p _ _ h x; exact not_congr (h.2 x)

theorem can_ex {b H P} (i : Nat) (a : Can b H P) :
    Can b H (fun n g t x => ∃ v, P n g t (Function.update x i v)) := by
  intro o ho
  obtain ⟨s,hs⟩ := a o ho
  have hi := Nat.add_pos_right o hs.1
  refine ⟨_,work_bind hs (work_one (v := i+1) (.ex (i+1) (o+s.length)) ?_ ?_)⟩
  · intro w d hw _; simp [Good,hw]; omega
  · intro n g w t p _ _ h x; simpa only [scan,Nat.add_sub_cancel] using exists_congr (fun v => h.2 (Function.update x i v))

theorem can_atom {b H} (i j : Nat) (mode : Fin 3) : Can b H (fun _ g _ x =>
    if mode = 0 then x i = x j else if mode = 1 then x i < x j else adj g (x i) (x j) = true) := by
  intro o _
  let rl : Rule := if mode = 0 then .eq (i+1) (j+1) else if mode = 1 then .lt (i+1) (j+1) else .E (i+1) (j+1)
  refine ⟨_,work_one (v := max (i+1) (j+1)) rl ?_ ?_⟩
  · intro w d hw _
    fin_cases mode <;> simp_all [Good,rl]
  · intro n g w t p _ _ _ x
    fin_cases mode <;> simp [scan,rl]


abbrev Wrd := Nat × Nat
def word {n : Nat} (u : Wrd) (x : Val n) := number (fun i : Fin u.2 => x (u.1+i.val))
def Apart {n : Nat} (u : Wrd) (x y : Val n) := ∀ i, (i < u.1 ∨ u.1+u.2 ≤ i) → x i = y i

theorem word_bound {n : Nat} (u : Wrd) (x : Val n) : word u x < n^u.2 := number_lt _

theorem can_change {b H P Q} (h : Can b H P)
    (he : ∀ n g t x, 2 ≤ n → (P n g t x ↔ Q n g t x)) : Can b H Q :=
  can_map h (fun _ _ _ _ _ _ hH => hH) (fun n g _ t _ hn _ x => he n g t x hn)

theorem can_all {b H P} (i : Nat) (h : Can b H P) :
    Can b H (fun n g t x => ∀ v, P n g t (Function.update x i v)) :=
  can_change (can_not (can_ex i (can_not h))) (by simp)

theorem can_true {b H} : Can b H (fun _ _ _ _ => True) :=
  can_change (can_atom 0 0 0) (by simp)

theorem can_false {b H} : Can b H (fun _ _ _ _ => False) := can_change (can_not can_true) (by simp)

theorem can_ltDigit {b H} (i j : Nat) : Can b H (fun _ _ _ x => x i < x j) := can_atom i j 1
theorem can_eqDigit {b H} (i j : Nat) : Can b H (fun _ _ _ x => x i = x j) := can_atom i j 0
theorem can_edgeDigit {b H} (i j : Nat) : Can b H (fun _ g _ x => adj g (x i) (x j) = true) :=
  can_atom i j 2

theorem can_someWord {b H P} (u : Wrd) (h : Can b H P) :
    Can b H (fun n g t x => ∃ y, Apart u x y ∧ P n g t y) := by
  obtain ⟨a,k⟩ := u
  induction k with
  | zero =>
    apply can_change h
    intro n g t x _
    constructor
    · intro hp; exact ⟨x,fun _ _ => rfl,hp⟩
    · rintro ⟨y,hy,hp⟩
      have he : x = y := funext fun i => hy i (by simp; omega)
      rwa [he]
  | succ k ih =>
    apply can_change (can_ex (a+k) ih)
    intro n g t x _
    constructor
    · rintro ⟨v,y,h₁,h₂⟩
      refine ⟨y,?_,h₂⟩
      intro i hi
      obtain hi | hi := hi <;>
        have hne : i ≠ a+k := by omega
      all_goals simpa [Function.update_of_ne hne] using h₁ i (by omega)
    · rintro ⟨y,hy,hp⟩
      refine ⟨y (a+k),y,?_,hp⟩
      intro i hi
      by_cases he : i = a+k
      · simp [he]
      · rw [Function.update_of_ne he]
        exact hy i (by rcases hi with hi | hi <;> omega)

theorem word_realize {n : Nat} (u : Wrd) (x : Val n) {v : Nat} (hv : v < n^u.2) :
    ∃ y, Apart u x y ∧ word u y = v := by
  obtain ⟨z,hz⟩ := get_assignment hv
  let y (i : Nat) := if h : u.1 ≤ i ∧ i < u.1+u.2 then z ⟨i-u.1,by omega⟩ else x i
  refine ⟨y,?_,?_⟩
  · intro i hi
    simp [y,show ¬(u.1 ≤ i ∧ i < u.1+u.2) by omega]
  · rw [← hz]
    unfold word
    congr 1
    funext j
    simp [y,j.isLt]

theorem word_eq_of_apart {n : Nat} {x y : Val n} {u v : Wrd} (h : Apart u x y)
    (hv : v.1+v.2 ≤ u.1 ∨ u.1+u.2 ≤ v.1) : word v x = word v y := by
  unfold word
  congr 1
  funext i
  exact h _ (by have := i.isLt; omega)

theorem word_step {n : Nat} (a k : Nat) (x : Val n) :
    word (a,k+1) x = word (a,k) x + (x (a+k)).val*n^k := by
  simp [word,number,Fin.sum_univ_castSucc]

def cmpWord (n : Nat) (u : Wrd) (x : Val n) (k : Nat) := word (u.1,min u.2 k) x

theorem cmp_step {n : Nat} (u : Wrd) (x : Val n) (k : Nat) :
    cmpWord n u x (k+1) = cmpWord n u x k + (if k < u.2 then (x (u.1+k)).val else 0)*n^k := by
  by_cases h : k < u.2
  · simp [cmpWord,h,Nat.min_eq_right h.le,word_step]
  · have hh : u.2 ≤ k := by omega
    simp [cmpWord,h,Nat.min_eq_left hh,Nat.min_eq_left (by omega : u.2 ≤ k+1)]

theorem can_zeroDigit {b H} (i : Nat) : Can b H (fun _ _ _ x => (x i).val = 0) := by
  apply can_change (can_not (can_ex (i+1) (can_ltDigit (i+1) i)))
  intro n g t x hn
  simp only [Function.update_self,Function.update_of_ne (by omega : i ≠ i+1)]
  constructor
  · intro h
    by_contra! hh
    exact h ⟨⟨0,by omega⟩,show 0 < (x i).val by omega⟩
  · intro h ⟨v,hv⟩
    change v.val < (x i).val at hv
    omega

def digitOpt {n : Nat} (x : Val n) (a : Option Nat) : Nat := a.elim 0 (fun i => (x i).val)

theorem can_ltOpt {b H} (a c : Option Nat) : Can b H (fun _ _ _ x => digitOpt x a < digitOpt x c) := by
  cases a with
  | none =>
    cases c with
    | none => exact can_change can_false (by simp [digitOpt])
    | some j => exact can_change (can_not (can_zeroDigit j)) (by intros; simp [digitOpt])
  | some i =>
    cases c with
    | none => exact can_change can_false (by simp [digitOpt])
    | some j => exact can_ltDigit i j

theorem can_eqOpt {b H} (a c : Option Nat) : Can b H (fun _ _ _ x => digitOpt x a = digitOpt x c) :=
  can_change (can_not (can_or (can_ltOpt a c) (can_ltOpt c a))) (by intros; omega)

theorem can_wordLT {b H} (u v : Wrd) : Can b H (fun _ _ _ x => word u x < word v x) := by
  have h (k : Nat) : Can b H (fun n _ _ x => cmpWord n u x k < cmpWord n v x k) := by
    induction k with
    | zero => exact can_change can_false (by simp [cmpWord,word,number])
    | succ k ih =>
      let d (a : Wrd) := if k < a.2 then some (a.1+k) else none
      apply can_change (can_or (can_ltOpt (d u) (d v)) (can_and (can_eqOpt (d u) (d v)) ih))
      intro n g t x hn
      have hd (a : Wrd) : digitOpt x (d a) = (if k < a.2 then (x (a.1+k)).val else 0) := by
        by_cases h : k < a.2 <;> simp [digitOpt,d,h]
      rw [cmp_step,cmp_step,← hd,← hd]
      have hb (a : Wrd) : cmpWord n a x k < n^k :=
        (word_bound (a.1,min a.2 k) x).trans_le (Nat.pow_le_pow_right (by omega) (min_le_right ..))
      have hu := hb u
      have hv := hb v
      rcases lt_trichotomy (digitOpt x (d u)) (digitOpt x (d v)) with hl | he | hg
      · have hm := Nat.mul_le_mul_right (n^k) (show digitOpt x (d u)+1 ≤ digitOpt x (d v) from hl)
        rw [Nat.add_mul,one_mul] at hm
        omega
      · rw [he]; omega
      · have hm := Nat.mul_le_mul_right (n^k) (show digitOpt x (d v)+1 ≤ digitOpt x (d u) from hg)
        rw [Nat.add_mul,one_mul] at hm
        omega
  exact can_change (h (max u.2 v.2)) (by simp [cmpWord])

theorem can_wordEQ {b H} (u v : Wrd) : Can b H (fun _ _ _ x => word u x = word v x) :=
  can_change (can_not (can_or (can_wordLT u v) (can_wordLT v u))) (by intros; omega)



abbrev Free : Cond := fun _ _ _ _ _ => True
abbrev Built (P : Signal) := Can 0 Free P
abbrev Env (α : Nat → Type) := (n : Nat) → Val n → α n
def Fixed {α} (u : Wrd) (f : Env α) := ∀ {n} {x y : Val n}, Apart u x y → f n x = f n y
abbrev sep (u v : Wrd) := v.1+v.2 ≤ u.1 ∨ u.1+u.2 ≤ v.1

theorem fixed_word {u v : Wrd} (h : sep u v) : Fixed u (fun _ x => word v x) :=
  fun hh => word_eq_of_apart hh h

theorem can_existsVal {α : Nat → Type} {f : Env α} {b H}
    (u : Wrd) (hf : Fixed u f) (F : (n : Nat) → Nat → Nat → α n → Nat → Prop)
    (h : Can b H (fun n g t x => F n g t (f n x) (word u x))) :
    Can b H (fun n g t x => ∃ v, v < n^u.2 ∧ F n g t (f n x) v) := by
  apply can_change (can_someWord u h)
  intro n g t x _
  constructor
  · rintro ⟨y,hy,hp⟩
    exact ⟨word u y,word_bound u y,hf hy ▸ hp⟩
  · rintro ⟨v,hv,hp⟩
    obtain ⟨y,hy,he⟩ := word_realize u x hv
    exact ⟨y,hy,by rwa [he,← hf hy]⟩

theorem can_allVal {α : Nat → Type} {f : Env α} {b H}
    (u : Wrd) (hf : Fixed u f) (F : (n : Nat) → Nat → Nat → α n → Nat → Prop)
    (h : Can b H (fun n g t x => F n g t (f n x) (word u x))) :
    Can b H (fun n g t x => ∀ v, v < n^u.2 → F n g t (f n x) v) :=
  can_change (can_not (can_existsVal u hf (fun n g t a v => ¬ F n g t a v) (can_not h)))
    (by intros; push Not; rfl)

theorem can_rebind {α : Nat → Type} {f : Env α} {b H} (u v : Wrd) (hs : sep u v)
    (hk : v.2 ≤ u.2) (hf : Fixed u f) (F : (n : Nat) → Nat → Nat → α n → Nat → Prop)
    (h : Can b H (fun n g t x => F n g t (f n x) (word u x))) :
    Can b H (fun n g t x => F n g t (f n x) (word v x)) := by
  apply can_change (can_someWord u (can_and (can_wordEQ u v) h))
  intro n g t x hn
  constructor
  · rintro ⟨y,hy,he,hp⟩
    rwa [he,← word_eq_of_apart hy hs,← hf hy] at hp
  · intro hp
    have hb := (word_bound v x).trans_le (Nat.pow_le_pow_right (by omega) hk)
    obtain ⟨y,hy,he⟩ := word_realize u x hb
    exact ⟨y,hy,by rw [he,word_eq_of_apart hy hs],by rwa [he,← hf hy]⟩

theorem built_lift {P : Signal} (h : Built P) (b : Nat) (H : Cond) : Can b H P :=
  fun o _ => can_map h (J := H) (fun _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ => Iff.rfl) o (Nat.zero_le _)

theorem can_tap {H P i} (hi : 0 < i) : Can i (With H i P) P := by
  intro o ho
  refine ⟨_,work_one (v := 0) (.or i i) ?_ ?_⟩
  · intro w d _ _; exact ⟨⟨hi,ho⟩,hi,ho⟩
  · intro n g w t p _ _ hh x
    simpa only [scan,or_self] using hh.2 x

def prior (P : Signal) : Signal := fun n g t x => match t with
  | 0 => False
  | j+1 => P n g j x

theorem can_feedback (P : Signal)
    (body : ∀ i, 0 < i → Can i (With Free i (prior P)) P) : Built P := by
  intro o _
  obtain ⟨s,hs,v,hv⟩ := body (o+1) (by omega) (o+1) le_rfl
  let z := o+1+s.length
  let rl := Rule.prev z
  refine ⟨[rl]++s,by simp,v,fun w hw => ⟨?_,?_⟩⟩
  · intro d hd
    have hg : Good w d o rl := by
      change 1 ≤ z ∧ z ≤ d
      simp only [List.length_append,List.length_singleton] at hd
      dsimp [z]; omega
    apply legal_join _ ((hv w hw).1 d (by simp only [List.length_append,List.length_singleton] at hd; omega))
    simpa [Legal,wfAux,rl,Good] using hg
  · intro n g t p hn hl _
    have hsz := loc_size hl
    have hg : Good w p.length o rl := by
      change 1 ≤ z ∧ z ≤ p.length
      simp only [List.length_append,List.length_singleton] at hsz
      dsimp [z]; omega
    simp only [List.length_append,List.length_singleton,← Nat.add_assoc]
    induction t with
    | zero =>
      apply (hv w hw).2 n g 0 p hn (loc_right hl)
      refine ⟨trivial,fun x => (single_at (loc_left hl) hg x).trans ?_⟩
      simp [rl,scan,bit,initial_zero,prior]
    | succ t ih =>
      apply (hv w hw).2 n g (t+1) p hn (loc_right hl)
      exact ⟨trivial,fun x => (single_at (loc_left hl) hg x).trans (ih trivial x)⟩

theorem can_once {P} (h : Built P) : Built (fun n g t x => ∃ j, j ≤ t ∧ P n g j x) := by
  apply can_feedback
  intro i hi
  apply can_change (can_or (built_lift h i _) (can_tap hi))
  intro n g t x _
  cases t with
  | zero => simp [prior]
  | succ t =>
    simp only [prior]
    constructor
    · rintro (hj | ⟨j,hj,hp⟩)
      · exact ⟨_,le_rfl,hj⟩
      · exact ⟨j,by omega,hp⟩
    · rintro ⟨j,hj,hp⟩
      by_cases he : j = t+1
      · exact Or.inl (he ▸ hp)
      · exact Or.inr ⟨j,by omega,hp⟩

theorem can_prior {P} (h : Built P) : Built (prior P) := by
  intro o ho
  obtain ⟨s,hs⟩ := h o ho
  have hi := Nat.add_pos_right o hs.1
  obtain ⟨hl,v,hv⟩ := hs
  let rl := Rule.prev (o+s.length)
  refine ⟨s++[rl],by simp,v,fun w hw => ⟨?_,?_⟩⟩
  · intro d hd
    simp only [List.length_append,List.length_singleton] at hd
    apply legal_join ((hv w hw).1 d (by omega))
    simp [Legal,rl,wfAux]; omega
  · intro n g t p hn hp _ x
    have hm := loc_size hp
    simp only [List.length_append,List.length_singleton] at hm ⊢
    rw [← Nat.add_assoc]
    have hh := single_at (t := t) (n := n) (g := g) (loc_right hp)
      (show Good w p.length (o+s.length) rl from ⟨hi,by omega⟩) x
    apply hh.trans
    cases t with
    | zero => simp [rl,scan,bit,initial_zero,prior]
    | succ j => exact (hv w hw).2 n g j p hn (loc_left hp) trivial x

theorem rank_step (d t k : Nat) (rank : Nat → Nat) (ok : Nat → Prop)
    (hlt : ∀ j, j < k → ok j → rank j < rank k)
    (hprev : 0 < rank k → ∃ j, j < k ∧ ok j ∧ rank j + 1 = rank k) :
    (d ≤ t ∧ ∀ j, j < k → ok j → d + rank j < t) ↔ d + rank k ≤ t := by
  constructor
  · rintro ⟨hd,hh⟩
    by_cases hz : rank k = 0
    · omega
    · obtain ⟨j,hj,hok,he⟩ := hprev (by omega)
      have := hh j hj hok
      omega
  · intro h
    exact ⟨by omega,fun j hj hok => by have := hlt j hj hok; omega⟩

theorem can_rank {α : Nat → Type} (f : Env α) (u v : Wrd) (hs : sep u v) (hk : v.2 = u.2)
    (hf : Fixed u f) (hf' : Fixed v f)
    (D : (n : Nat) → Nat → α n → Nat) (R : (n : Nat) → α n → Nat → Nat)
    (ok : (n : Nat) → α n → Nat → Prop)
    (hd : Built (fun n g t x => D n g (f n x) ≤ t))
    (hok : Built (fun n _ _ x => ok n (f n x) (word v x)))
    (hlt : ∀ n a k, 2 ≤ n → k < n^u.2 → ∀ j, j < k → ok n a j → R n a j < R n a k)
    (hp : ∀ n a k, 2 ≤ n → k < n^u.2 → 0 < R n a k →
      ∃ j, j < k ∧ ok n a j ∧ R n a j+1 = R n a k) :
    Built (fun n g t x => D n g (f n x) + R n (f n x) (word u x) ≤ t) := by
  apply can_feedback
  intro i hi
  let F (n g t : Nat) (a : α n) (z : Nat) := D n g a + R n a z < t
  have hlast := can_change (can_tap (H := Free)
    (P := prior (fun n g t x => D n g (f n x) + R n (f n x) (word u x) ≤ t)) hi)
    (Q := fun n g t x => F n g t (f n x) (word u x))
    (by intro n g t x _; cases t <;> simp [prior,F])
  have hmove := can_rebind u v hs hk.le hf F hlast
  have htest := can_change (can_or (can_not (can_and (can_wordLT v u) (built_lift hok i _))) hmove)
    (Q := fun n g t x => word v x < word u x → ok n (f n x) (word v x) → F n g t (f n x) (word v x))
    (by intros; tauto)
  let env : Env (fun n => α n × Nat) := fun n x => (f n x,word u x)
  have henv : Fixed v env := fun h => Prod.ext (hf' h) (word_eq_of_apart h hs.symm)
  have hall := can_allVal v henv (fun n g t a z => z < a.2 → ok n a.1 z → F n g t a.1 z) htest
  apply can_change (can_and (built_lift hd i _) hall)
  intro n g t x hn
  have hb := word_bound u x
  have hstep := rank_step (D n g (f n x)) t (word u x) (R n (f n x)) (ok n (f n x))
    (hlt _ _ _ hn hb) (hp _ _ _ hn hb)
  rw [← hstep]
  dsimp only [env,F]
  rw [hk]
  exact and_congr_right fun _ => ⟨fun h j hj => h j (hj.trans hb) hj, fun h j _ => h j⟩


def Local {α} (b : Nat) (f : Env α) := ∀ {n} {x y : Val n}, (∀ i, i < b → x i = y i) → f n x = f n y

theorem local_fixed {α b} {f : Env α} {u : Wrd} (h : Local b f) (hu : b ≤ u.1) : Fixed u f :=
  fun hh => h fun j hj => hh j (Or.inl (hj.trans_le hu))

theorem word_local (u : Wrd) : Local (u.1+u.2) (fun _ x => word u x) := by
  intro n x y h
  unfold word
  apply congrArg (fun z : Fin u.2 → Fin n => number z)
  funext j
  exact h _ (Nat.add_lt_add_left j.isLt _)

theorem can_waitWord {α s} (f : Env α) (hl : Local s f) (D : (n : Nat) → Nat → α n → Nat)
    (hd : Built (fun n g t x => D n g (f n x) ≤ t)) (c : Wrd) :
    Built (fun n g t x => D n g (f n x) + word c x ≤ t) := by
  let u : Wrd := (max s (c.1+c.2),c.2)
  let v : Wrd := (u.1+c.2,c.2)
  have h₁ : Fixed u f := local_fixed hl (le_max_left ..)
  have h₂ : Fixed v f := local_fixed hl ((le_max_left ..).trans (Nat.le_add_right ..))
  have h := can_rank f u v (Or.inr le_rfl) rfl h₁ h₂ D (fun _ _ z => z) (fun _ _ _ => True)
    hd can_true (by intros; assumption)
    (by intro n a k _ _ hk; exact ⟨k-1,by omega,trivial,by omega⟩)
  exact can_rebind u c (Or.inl (le_max_right ..)) le_rfl h₁ (fun n g t a z => D n g a + z ≤ t) h

theorem can_wordTime (u : Wrd) : Built (fun _ _ t x => word u x ≤ t) := by
  have h := can_waitWord (s := 0) (fun _ _ => ()) (fun _ => rfl) (fun _ _ _ => 0)
    (can_change can_true (by simp)) u
  exact can_change h (by simp)

theorem can_sumTime (a b : Wrd) : Built (fun _ _ t x => word a x + word b x ≤ t) :=
  can_waitWord (fun _ x => word a x) (word_local a) (fun _ _ z => z) (can_wordTime a) b

theorem word_split {n : Nat} (x : Val n) (a k l : Nat) :
    word (a,k+l) x = word (a,k) x + n^k * word (a+k,l) x := by
  induction l with
  | zero => simp [word,number]
  | succ l ih =>
    rw [Nat.add_succ,word_step,ih,word_step,Nat.pow_add]
    simp only [Nat.add_assoc]
    ring

def blockRank (a base z : Nat) := a*(z/base) + min a (z % base)
theorem block_succ {base : Nat} (hb : 0 < base) {a : Nat} (ha : a ≤ base) (z : Nat) :
    blockRank a base (z+1) = blockRank a base z + (if z % base < a then 1 else 0) := by
  have hh := Nat.mod_lt z hb
  have hz := Nat.div_add_mod z base
  by_cases he : z % base + 1 = base
  · have h : z+1 = (z/base+1)*base := by rw [Nat.add_mul,one_mul,Nat.mul_comm (z/base)]; omega
    rw [blockRank,blockRank,h,Nat.mul_div_cancel _ hb,Nat.mul_mod_left,Nat.mul_succ]
    simp only [min_zero,Nat.add_zero]
    split <;> omega
  · have h : z+1 = (z % base+1)+base*(z/base) := by omega
    rw [blockRank,blockRank,h,Nat.add_mul_div_left _ _ hb,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega : z % base+1 < base),Nat.div_eq_of_lt (by omega : z % base+1 < base)]
    simp only [Nat.zero_add]
    split <;> omega

theorem rank_properties (R : Nat → Nat) (ok : Nat → Prop) [DecidablePred ok] (hz : R 0 = 0)
    (hs : ∀ k, R (k+1) = R k + (if ok k then 1 else 0)) (k : Nat) :
    (∀ j, j < k → ok j → R j < R k) ∧
    (0 < R k → ∃ j, j < k ∧ ok j ∧ R j+1 = R k) := by
  induction k with
  | zero => simp [hz]
  | succ k ih =>
    rw [hs]
    constructor
    · intro j hj hok
      by_cases he : j = k
      · subst j; simp [hok]
      · have := ih.1 j (by omega) hok
        omega
    · intro hh
      by_cases hk : ok k <;> simp only [hk, ite_true,ite_false,Nat.add_zero] at hh ⊢
      · exact ⟨k,by omega,hk,rfl⟩
      · obtain ⟨j,hj,ho,he⟩ := ih.2 (by omega)
        exact ⟨j,by omega,ho,by omega⟩

theorem can_mulTime (a b : Wrd) : Built (fun _ _ t x => word a x * word b x ≤ t) := by
  let s := max (a.1+a.2) (b.1+b.2)
  let u : Wrd := (s,a.2+b.2)
  let v : Wrd := (s+u.2,u.2)
  let base (n : Nat) := n^a.2
  let ok (n A z : Nat) := z % base n < min A (base n)
  let R (n A : Nat) := blockRank (min A (base n)) (base n)
  have prop (n A k : Nat) (hn : 2 ≤ n) :=
    rank_properties (R n A) (ok n A) (by simp [R,blockRank]) (fun k => block_succ
      (by exact pow_pos (by omega) _) (min_le_right A (base n)) k) k
  have hsplit (n : Nat) (_hn : 2 ≤ n) (i : Nat) (x : Val n) :
      word (i,a.2+b.2) x % base n = word (i,a.2) x := by
    rw [word_split,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (word_bound (i,a.2) x)]
  have hok : Built (fun n _ _ x => ok n (word a x) (word v x)) := by
    apply can_change (can_wordLT (v.1,a.2) a)
    intro n g t x hn
    unfold ok
    rw [Nat.min_eq_left (word_bound a x).le,show word v x % base n = _ from hsplit n hn v.1 x]
  have hfu : Fixed u (fun _ x => word a x) := fixed_word (Or.inl (le_max_left ..))
  have hfv : Fixed v (fun _ x => word a x) := fixed_word (Or.inl ((le_max_left ..).trans (Nat.le_add_right ..)))
  have hclock := can_rank (fun _ x => word a x) u v (Or.inr le_rfl) rfl hfu hfv
    (fun _ _ _ => 0) R ok (can_change can_true (by simp)) hok
    (fun n A k hn _ => (prop n A k hn).1) (fun n A k hn _ => (prop n A k hn).2)
  have hz : Built (fun _ _ _ x => word (s,a.2) x = 0) :=
    can_change (can_wordEQ (s,a.2) (0,0)) (by simp [word,number])
  apply can_change (can_someWord u (can_and hclock (can_and hz (can_wordEQ (s+a.2,b.2) b))))
  intro n g t x hn
  have hb : 0 < base n := pow_pos (by omega) _
  have hab {y : Val n} (hy : Apart u x y) : word b x = word b y := word_eq_of_apart hy (Or.inl (le_max_right ..))
  have key (y : Val n) : word u y = word (s,a.2) y + base n * word (s+a.2,b.2) y :=
    word_split y s a.2 b.2
  constructor
  · rintro ⟨y,hy,ht,hl,hr⟩
    dsimp only [R] at ht
    simp only [blockRank,key,hl,Nat.zero_add,Nat.mul_div_cancel_left _ hb,Nat.mul_mod_right,
      min_zero,Nat.add_zero,hr,← hab hy,
      ← (show word a x = word a y from hfu hy)] at ht
    rw [Nat.min_eq_left (word_bound a x).le] at ht
    exact ht
  · intro ht
    have hbnd := Nat.mul_lt_mul_of_pos_left (word_bound b x) hb
    rw [← Nat.pow_add] at hbnd
    obtain ⟨y,hy,he⟩ := word_realize u x hbnd
    have hlow := hsplit n hn s y
    change word u y % base n = _ at hlow
    rw [he,Nat.mul_mod_right] at hlow
    have high : word (s+a.2,b.2) y = word b x := by
      have hh := key y
      rw [he,← hlow,Nat.zero_add] at hh
      exact (Nat.eq_of_mul_eq_mul_left hb hh).symm
    refine ⟨y,hy,?_,hlow.symm,high.trans (hab hy)⟩
    dsimp only [R]
    rw [blockRank,he,Nat.mul_div_cancel_left _ hb,Nat.mul_mod_right,min_zero,Nat.add_zero,
      Nat.min_eq_left (word_bound a y).le,Nat.zero_add,← (show word a x = word a y from hfu hy)]
    exact ht

def Settled (P : Signal) := ∃ d F, Built F ∧
  ∀ n g t, 2 ≤ n → n^d ≤ t → ∀ x, F n g t x ↔ P n g t x

theorem settled_of {P} (h : Built P) : Settled P := ⟨0,P,h,by intros; rfl⟩

theorem settled_congr {P Q} (h : Settled P) (he : ∀ n g t x, 2 ≤ n → (P n g t x ↔ Q n g t x)) :
    Settled Q := by
  obtain ⟨d,F,hF,hs⟩ := h
  exact ⟨d,F,hF,fun n g t hn ht x => (hs n g t hn ht x).trans (he n g t x hn)⟩

theorem settled_and {P Q} (a : Settled P) (b : Settled Q) : Settled (fun n g t x => P n g t x ∧ Q n g t x) := by
  obtain ⟨d,F,hF,hs⟩ := a
  obtain ⟨e,G,hG,hu⟩ := b
  refine ⟨max d e,_,can_and hF hG,?_⟩
  intro n g t hn ht x
  exact and_congr (hs _ _ _ hn ((Nat.pow_le_pow_right (by omega) (le_max_left ..)).trans ht) x)
    (hu _ _ _ hn ((Nat.pow_le_pow_right (by omega) (le_max_right ..)).trans ht) x)

theorem settled_not {P} (a : Settled P) : Settled (fun n g t x => ¬ P n g t x) := by
  obtain ⟨d,F,hF,hs⟩ := a
  exact ⟨d,_,can_not hF,fun n g t hn ht x => not_congr (hs n g t hn ht x)⟩

theorem settled_or {P Q} (a : Settled P) (b : Settled Q) : Settled (fun n g t x => P n g t x ∨ Q n g t x) :=
  settled_congr (settled_not (settled_and (settled_not a) (settled_not b))) (by intros; tauto)

theorem settled_someWord {P} (u : Wrd) (h : Settled P) :
    Settled (fun n g t x => ∃ y, Apart u x y ∧ P n g t y) := by
  obtain ⟨d,F,hF,hs⟩ := h
  refine ⟨d,_,can_someWord u hF,?_⟩
  intro n g t hn ht x
  exact exists_congr fun y => and_congr_right fun _ => hs n g t hn ht y

theorem time_eq {F : (n : Nat) → Val n → Nat} (h : Built (fun n _ t x => F n x ≤ t)) :
    Built (fun n _ t x => F n x = t) := by
  apply can_change (can_and h (can_not (can_prior h)))
  intro n g t x _
  cases t <;> simp [prior]; omega

theorem settled_time {F : (n : Nat) → Val n → Nat} (h : Built (fun n _ t x => F n x ≤ t)) (u : Wrd) :
    Settled (fun n _ _ x => F n x = word u x) := by
  refine ⟨u.2,_,can_once (can_and (time_eq h) (time_eq (can_wordTime u))),?_⟩
  intro n g t _ ht x
  have := word_bound u x
  exact ⟨fun ⟨_,_,ha,hb⟩ => ha.trans hb.symm, fun he => ⟨word u x,by omega,he,rfl⟩⟩



abbrev Field (α : Type) := (n : Nat) → Nat → Val n → α
def Scoped {α} (F : Field α) := ∃ b, ∀ g, Local b (fun n x => F n g x)
def Bounded (F : Field Nat) := ∃ k, ∀ n g x, 2 ≤ n → F n g x < n^k
def Calc (F : Field Nat) := Scoped F ∧ Bounded F ∧
  ∀ w, Settled (fun n g _ x => F n g x = word w x)
def Test (P : Field Prop) := Scoped P ∧ Settled (fun n g _ x => P n g x)

theorem scope_const {α} (v : Nat → Nat → α) : Scoped (fun n g _ => v n g) :=
  ⟨0,fun _ => @fun _ _ _ _ => rfl⟩

theorem scope_word (u : Wrd) : Scoped (fun _ _ x => word u x) := ⟨_, fun _ => word_local u⟩

theorem scope_op {α β γ} {A : Field α} {B : Field β} (a : Scoped A) (b : Scoped B)
    (f : Nat → Nat → α → β → γ) : Scoped (fun n g x => f n g (A n g x) (B n g x)) := by
  obtain ⟨s,hs⟩ := a
  obtain ⟨q,hq⟩ := b
  refine ⟨max s q,?_⟩
  intro g n x y h
  have ha : A n g x = A n g y := hs g (fun j hj => h j (hj.trans_le (le_max_left ..)))
  have hb : B n g x = B n g y := hq g (fun j hj => h j (hj.trans_le (le_max_right ..)))
  dsimp only
  rw [ha,hb]

theorem scope_pair {α β} {A : Field α} {B : Field β} (a : Scoped A) (b : Scoped B) :
    Scoped (fun n g x => (A n g x,B n g x)) := scope_op a b (fun _ _ => Prod.mk)

theorem subst_calc {α} {A : Field α} {F : Field Nat} (hA : Scoped A) (hF : Calc F)
    (R : Nat → Nat → α → Nat → Prop)
    (hR : ∀ u, Settled (fun n g _ x => R n g (A n g x) (word u x))) :
    Settled (fun n g _ x => R n g (A n g x) (F n g x)) := by
  obtain ⟨a,ha⟩ := hA
  obtain ⟨⟨b,hb⟩,⟨k,hk⟩,hf⟩ := hF
  let u : Wrd := (max a b,k)
  apply settled_congr (settled_someWord u (settled_and (hf u) (hR u)))
  intro n g t x hn
  have h₁ {y : Val n} (h : Apart u x y) : A n g x = A n g y :=
    local_fixed (ha g) (le_max_left ..) h
  have h₂ {y : Val n} (h : Apart u x y) : F n g x = F n g y :=
    local_fixed (hb g) (le_max_right ..) h
  constructor
  · rintro ⟨y,hy,he,ht⟩
    rwa [← he,← h₁ hy,← h₂ hy] at ht
  · intro ht
    obtain ⟨y,hy,he⟩ := word_realize u x (hk n g x hn)
    exact ⟨y,hy,(h₂ hy).symm.trans he.symm,by rwa [he,← h₁ hy]⟩

theorem subst_two {α} {A : Field α} {F G : Field Nat} (hA : Scoped A) (hF : Calc F) (hG : Calc G)
    (R : Nat → Nat → α → Nat → Nat → Prop)
    (hR : ∀ u v, Settled (fun n g _ x => R n g (A n g x) (word u x) (word v x))) :
    Settled (fun n g _ x => R n g (A n g x) (F n g x) (G n g x)) := by
  apply subst_calc (scope_pair hA hG.1) hF (fun n g a z => R n g a.1 z a.2)
  intro u
  exact subst_calc (scope_pair hA (scope_word u)) hG (fun n g a z => R n g a.1 a.2 z) (hR u)

theorem test_rel {A B : Field Nat} (ha : Calc A) (hb : Calc B) (R : Nat → Nat → Nat → Nat → Prop)
    (hR : ∀ u v, Settled (fun n g _ x => R n g (word u x) (word v x))) :
    Test (fun n g x => R n g (A n g x) (B n g x)) :=
  ⟨scope_op ha.1 hb.1 R,subst_two (scope_const (fun _ _ => ())) ha hb (fun n g _ => R n g) hR⟩

theorem calc_word (u : Wrd) : Calc (fun _ _ x => word u x) :=
  ⟨scope_word _,⟨u.2,fun _ _ x _ => word_bound u x⟩,fun v => settled_of (can_wordEQ u v)⟩

theorem calc_op {A B : Field Nat} (ha : Calc A) (hb : Calc B) (f : Nat → Nat → Nat)
    (hbound : Bounded (fun n g x => f (A n g x) (B n g x)))
    (h : ∀ a b c, Settled (fun _ _ _ x => f (word a x) (word b x) = word c x)) :
    Calc (fun n g x => f (A n g x) (B n g x)) :=
  ⟨scope_op ha.1 hb.1 (fun _ _ => f),hbound,fun c => subst_two (scope_word c) ha hb
    (fun _ _ z a b => f a b = z) (fun a b => h a b c)⟩

theorem calc_add {A B} (ha : Calc A) (hb : Calc B) : Calc (fun n g x => A n g x + B n g x) := by
  apply calc_op ha hb (· + ·) _ (fun a b => settled_time (can_sumTime a b))
  obtain ⟨d,hd⟩ := ha.2.1
  obtain ⟨e,he⟩ := hb.2.1
  refine ⟨max d e + 1,?_⟩
  intro n g x hn
  have h₁ := (hd n g x hn).trans_le (Nat.pow_le_pow_right (by omega) (le_max_left d e))
  have h₂ := (he n g x hn).trans_le (Nat.pow_le_pow_right (by omega) (le_max_right d e))
  dsimp only
  rw [Nat.pow_succ]
  have := Nat.mul_le_mul_left (n^(max d e)) hn
  omega

theorem calc_mul {A B} (ha : Calc A) (hb : Calc B) : Calc (fun n g x => A n g x * B n g x) := by
  apply calc_op ha hb (· * ·) _ (fun a b => settled_time (can_mulTime a b))
  obtain ⟨d,hd⟩ := ha.2.1
  obtain ⟨e,he⟩ := hb.2.1
  exact ⟨d+e,fun n g x hn => (Nat.pow_add n d e) ▸ Nat.mul_lt_mul_of_lt_of_lt (hd n g x hn) (he n g x hn)⟩

theorem calc_zero : Calc (fun _ _ _ => 0) := by
  simpa [word,number] using calc_word (0,0)

theorem calc_one : Calc (fun _ _ _ => 1) := by
  refine ⟨scope_const _,⟨1,by simp; omega⟩,fun w => settled_time (F := fun _ _ => 1) ?_ w⟩
  apply can_change (can_prior can_true)
  intro n g t x _
  cases t <;> simp [prior]

theorem calc_const (k : Nat) : Calc (fun _ _ _ => k) := by
  induction k with
  | zero => exact calc_zero
  | succ k ih => exact calc_add ih calc_one

theorem calc_size : Calc (fun n _ _ => n) := by
  refine ⟨scope_const _,⟨2,by intro n g x hn; nlinarith⟩,fun w => settled_time (F := fun n _ => n) ?_ w⟩
  let u : Wrd := (0,1)
  have h := can_allVal (f := fun _ _ => ()) u (fun _ => rfl) (fun _ _ t _ z => z < t)
    (can_change (can_prior (can_wordTime u)) (by intro n g t x _; cases t <;> simp [prior]))
  apply can_change h
  intro n g t x hn
  simp only [u,pow_one]
  exact ⟨fun hh => by have := hh (n-1) (by omega); omega,fun hh z hz => by omega⟩

theorem test_eq {A B} (ha : Calc A) (hb : Calc B) : Test (fun n g x => A n g x = B n g x) :=
  test_rel ha hb (fun _ _ => Eq) (fun u v => settled_of (can_wordEQ u v))

theorem test_lt {A B} (ha : Calc A) (hb : Calc B) : Test (fun n g x => A n g x < B n g x) :=
  test_rel ha hb (fun _ _ => LT.lt) (fun u v => settled_of (can_wordLT u v))

theorem test_not {P} (hp : Test P) : Test (fun n g x => ¬P n g x) :=
  ⟨scope_op hp.1 hp.1 (fun _ _ a _ => ¬a),settled_not hp.2⟩

theorem test_and {P Q} (hp : Test P) (hq : Test Q) : Test (fun n g x => P n g x ∧ Q n g x) :=
  ⟨scope_op hp.1 hq.1 (fun _ _ => And),settled_and hp.2 hq.2⟩

theorem test_or {P Q} (hp : Test P) (hq : Test Q) : Test (fun n g x => P n g x ∨ Q n g x) :=
  ⟨scope_op hp.1 hq.1 (fun _ _ => Or),settled_or hp.2 hq.2⟩

theorem test_le {A B} (ha : Calc A) (hb : Calc B) : Test (fun n g x => A n g x ≤ B n g x) := by
  simpa only [not_lt] using test_not (test_lt hb ha)

theorem calc_ite {P : Field Prop} [∀ n g x, Decidable (P n g x)] {A B}
    (hp : Test P) (ha : Calc A) (hb : Calc B) :
    Calc (fun n g x => if P n g x then A n g x else B n g x) := by
  classical
  have hscope := scope_op hp.1 (scope_pair ha.1 hb.1) (fun _ _ p ab => if p then ab.1 else ab.2)
  refine ⟨?_,?_,?_⟩
  · convert hscope using 1
    funext n g x
    by_cases h : P n g x <;> simp [h]
  · obtain ⟨d,hd⟩ := ha.2.1
    obtain ⟨e,he⟩ := hb.2.1
    refine ⟨max d e,?_⟩
    intro n g x hn
    dsimp only
    split
    · exact (hd _ _ _ hn).trans_le (Nat.pow_le_pow_right (by omega) (le_max_left ..))
    · exact (he _ _ _ hn).trans_le (Nat.pow_le_pow_right (by omega) (le_max_right ..))
  · intro w
    apply settled_congr (settled_or (settled_and hp.2 (ha.2.2 w)) (settled_and (settled_not hp.2) (hb.2.2 w)))
    intro n g t x _
    by_cases hh : P n g x <;> simp [hh]

theorem calc_sub {A B} (ha : Calc A) (hb : Calc B) : Calc (fun n g x => A n g x - B n g x) := by
  refine ⟨scope_op ha.1 hb.1 (fun _ _ => Nat.sub),?_,?_⟩
  · obtain ⟨d,hd⟩ := ha.2.1
    exact ⟨d,fun n g x hn => (Nat.sub_le ..).trans_lt (hd n g x hn)⟩
  · intro w
    apply settled_congr (test_or (test_and (test_le ha hb) (test_eq (calc_word w) calc_zero))
      (test_eq (calc_add hb (calc_word w)) ha)).2
    intros; dsimp only; omega

theorem calc_div {A B} (ha : Calc A) (hb : Calc B) : Calc (fun n g x => A n g x / B n g x) := by
  refine ⟨scope_op ha.1 hb.1 (fun _ _ => Nat.div),?_,?_⟩
  · obtain ⟨d,hd⟩ := ha.2.1
    exact ⟨d,fun n g x hn => (Nat.div_le_self ..).trans_lt (hd n g x hn)⟩
  · intro w
    apply settled_congr (test_or (test_and (test_eq hb calc_zero) (test_eq (calc_word w) calc_zero))
      (test_and (test_le (calc_mul (calc_word w) hb) ha)
        (test_lt ha (calc_mul (calc_add (calc_word w) calc_one) hb)))).2
    intro n g t x _
    dsimp only
    by_cases hz : B n g x = 0
    · simp [hz,eq_comm]
    · have hpos := Nat.pos_of_ne_zero hz
      rw [← Nat.le_div_iff_mul_le hpos,← Nat.div_lt_iff_lt_mul hpos]
      omega

theorem calc_mod {A B} (ha : Calc A) (hb : Calc B) : Calc (fun n g x => A n g x % B n g x) := by
  simpa only [Nat.mod_eq_sub_mul_div] using calc_sub ha (calc_mul hb (calc_div ha hb))

theorem calc_pow {A} (ha : Calc A) (k : Nat) : Calc (fun n g x => A n g x ^ k) := by
  induction k with
  | zero => simpa using calc_one
  | succ k ih => simpa only [Nat.pow_succ] using calc_mul ih ha



def limited (n g i j : Nat) := decide (i < n ∧ j < n) && adj g i j

theorem word_single {n : Nat} (i : Nat) (x : Val n) : word (i,1) x = (x i).val := by
  simp [word,number]

theorem test_limited {A B} (ha : Calc A) (hb : Calc B) :
    Test (fun n g x => limited n g (A n g x) (B n g x) = true) := by
  apply test_rel ha hb (fun n g a b => limited n g a b = true)
  intro a b
  let s := max (a.1+a.2) (b.1+b.2)
  let u : Wrd := (s,1)
  let v : Wrd := (s+1,1)
  let f : Env (fun _ => Nat × Nat) := fun _ x => (word a x,word b x)
  have hf : Fixed u f := fun h => Prod.ext (word_eq_of_apart h (Or.inl (le_max_left ..)))
    (word_eq_of_apart h (Or.inl (le_max_right ..)))
  let f' : Env (fun _ => (Nat × Nat) × Nat) := fun n x => (f n x,word u x)
  have hf' : Fixed v f' := by
    intro n x y h
    apply Prod.ext _ (word_eq_of_apart h (Or.inl le_rfl))
    apply Prod.ext
    · exact word_eq_of_apart h (Or.inl ((le_max_left ..).trans (Nat.le_succ _)))
    · exact word_eq_of_apart h (Or.inl ((le_max_right ..).trans (Nat.le_succ _)))
  have hE : Built (fun _ g _ x => adj g (word u x) (word v x) = true) := by
    simpa only [u,v,word_single] using can_edgeDigit (b := 0) (H := Free) s (s+1)
  have h₁ := can_existsVal v hf' (fun _ g _ p z => p.1.2 = z ∧ adj g p.2 z = true)
    (can_and (can_wordEQ b v) hE)
  have h₂ := can_existsVal u hf (fun n g _ p z => p.1 = z ∧ ∃ j, j < n^v.2 ∧ p.2 = j ∧ adj g z j = true)
    (can_and (can_wordEQ a u) h₁)
  exact settled_of (can_change h₂ (by simp [f,v,u,limited,and_assoc]))

theorem calc_min {A B} (ha : Calc A) (hb : Calc B) :
    Calc (fun n g x => min (A n g x) (B n g x)) := by
  simpa only [min_def] using calc_ite (test_le ha hb) ha hb

theorem calc_list (l : List Nat) {A} (ha : Calc A) :
    Calc (fun n g x => l.getD (A n g x) 0) := by
  induction l generalizing A with
  | nil => simpa using calc_zero
  | cons z l ih =>
    convert calc_ite (test_eq ha calc_zero) (calc_const z) (ih (calc_sub ha calc_one)) using 1
    funext n g x
    cases A n g x <;> simp

theorem calc_table (l : List (List Nat)) {A B} (ha : Calc A) (hb : Calc B) :
    Calc (fun n g x => (l.getD (A n g x) []).getD (B n g x) 0) := by
  induction l generalizing A with
  | nil => simpa using calc_zero
  | cons z l ih =>
    convert calc_ite (test_eq ha calc_zero) (calc_list z hb) (ih (calc_sub ha calc_one)) using 1
    funext n g x
    cases A n g x <;> simp

theorem test_decide {P : Field Prop} [∀ n g x, Decidable (P n g x)] (h : Test P) :
    Test (fun n g x => decide (P n g x) = true) := by simpa using h

theorem test_boolIte {P : Field Prop} [∀ n g x, Decidable (P n g x)] {F G : Field Bool}
    (hp : Test P) (hf : Test (fun n g x => F n g x = true)) (hg : Test (fun n g x => G n g x = true)) :
    Test (fun n g x => (if P n g x then F n g x else G n g x) = true) := by
  convert test_or (test_and hp hf) (test_and (test_not hp) hg) using 1
  funext n g x
  split <;> simp_all

theorem test_constBool (b : Bool) : Test (fun _ _ _ => b = true) := by
  cases b
  · exact ⟨scope_const _,settled_of (can_change can_false (by simp))⟩
  · exact ⟨scope_const _,settled_of (can_change can_true (by simp))⟩



theorem calc_nv : Calc (fun n _ _ => nv n) :=
  calc_add (calc_mul (calc_const 4) calc_size) calc_one

theorem calc_nc : Calc (fun n _ _ => nc n) :=
  calc_add (calc_mul (calc_const 2) calc_size) (calc_mul (calc_const 3) (calc_mul calc_size calc_size))

theorem calc_TC : Calc (fun n _ _ => TC n) := calc_add calc_nv (calc_mul (calc_const 4) calc_nc)

theorem calc_rows : Calc (fun n _ _ => rows n) :=
  calc_add (calc_mul (calc_const 12) (calc_add (calc_mul (calc_const 2) calc_nv) (calc_const 3))) calc_one

theorem calc_cols : Calc (fun n _ _ => cols n) :=
  calc_add (calc_mul (calc_const 12) calc_TC) calc_one

set_option maxHeartbeats 2000000 in
theorem calc_var {A B} (ha : Calc A) (hb : Calc B) :
    Calc (fun n g x => var n (limited n g) (A n g x) (B n g x)) := by
  unfold var
  repeat' first | assumption | exact calc_size | exact calc_const _ | apply calc_ite | apply test_limited | apply test_lt | apply test_eq | apply calc_mul | apply calc_div | apply calc_mod | apply calc_sub | apply calc_add

theorem test_neg {A B} (ha : Calc A) (hb : Calc B) :
    Test (fun n g x => neg n (limited n g) (A n g x) (B n g x) = true) := by
  unfold neg
  repeat' first | assumption | exact calc_size | exact calc_const _ | exact test_constBool _ | apply test_boolIte | apply test_limited | apply test_decide | apply test_lt | apply test_eq | apply calc_mul | apply calc_div | apply calc_mod | apply calc_sub

set_option maxHeartbeats 4000000 in
theorem calc_tile {A B} (ha : Calc A) (hb : Calc B) :
    Calc (fun n g x => T n (limited n g) (A n g x) (B n g x)) := by
  unfold T
  repeat' first | assumption | exact calc_nv | exact calc_TC | exact calc_const _ | apply test_neg | apply calc_var | apply calc_ite | apply test_and | apply test_or | apply test_lt | apply test_eq | apply calc_mul | apply calc_div | apply calc_mod | apply calc_sub | apply calc_add

set_option maxHeartbeats 2000000 in
theorem calc_pat {A B C} (ha : Calc A) (hb : Calc B) (hc : Calc C) :
    Calc (fun n g x => pat (A n g x) (B n g x) (C n g x)) := by
  unfold pat
  repeat' first | assumption | exact calc_const _ | exact calc_table X hb hc | exact calc_table Y hb hc | apply calc_ite | apply test_and | apply test_or | apply test_lt | apply test_eq | apply calc_mod | apply calc_add

def safeDiag (n g i j : Nat) : Fin 3 := Fin.ofNat 3 (pat (T n (limited n g) (i / 12) (j / 12)) (i % 12) (j % 12))

theorem test_diag {A B} (ha : Calc A) (hb : Calc B) (v : Fin 3) :
    Test (fun n g x => safeDiag n g (A n g x) (B n g x) = v) := by
  simp only [Fin.ext_iff,safeDiag,Fin.val_ofNat]
  apply test_eq _ (calc_const v.val)
  apply calc_mod _ (calc_const 3)
  exact calc_pat (calc_tile (calc_div ha (calc_const 12)) (calc_div hb (calc_const 12)))
    (calc_mod ha (calc_const 12)) (calc_mod hb (calc_const 12))

theorem test_edgeSpec {A B} (ha : Calc A) (hb : Calc B) :
    Test (fun n g x => edgeSpec (cols n) (safeDiag n g) (A n g x) (B n g x)) := by
  unfold edgeSpec
  repeat' first | assumption | exact calc_cols | exact calc_const _ | apply test_or | apply test_and | apply test_diag | apply test_lt | apply test_eq | apply calc_add | apply calc_sub | apply calc_div | apply calc_mod

def vertexVal (a : Nat) : Field Nat := fun n _ x => min (word ((a-1)*19,19) x) (rows n*cols n-1)

theorem calc_vertex (a : Nat) : Calc (vertexVal a) :=
  calc_min (calc_word _) (calc_sub (calc_mul calc_rows calc_cols) calc_one)

theorem vertexVal_lt (n g : Nat) (x : Val n) (a : Nat) : vertexVal a n g x < rows n * cols n := by
  have : 0 < rows n * cols n := Nat.mul_pos (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
  unfold vertexVal
  omega

def atomTest : Rule → Field Prop
  | .eq a b => fun n g x => vertexVal a n g x = vertexVal b n g x
  | .lt a b => fun n g x => vertexVal a n g x < vertexVal b n g x
  | .E a b => fun n g x => adj (gridMask n g) (vertexVal a n g x) (vertexVal b n g x) = true
  | _ => fun _ _ _ => False

theorem grid_edge_iff {n g u v : Nat} (hn : 0 < n) (hu : u < rows n*cols n) (hv : v < rows n*cols n) :
    adj (gridMask n g) u v = true ↔
      (u < v ∧ edgeSpec (cols n) (safeDiag n g) u v) ∨
      (v < u ∧ edgeSpec (cols n) (safeDiag n g) v u) := by
  have same {a b : Nat} (hb : b < rows n*cols n) : edgeSpec (cols n) (diag n g) a b ↔
      edgeSpec (cols n) (safeDiag n g) a b := by
    apply edgeSpec_congr (Nat.zero_lt_succ _) _ hb
    intro i j _ hj
    unfold diag safeDiag
    rw [tile_congr hn (E := adj g) (F := limited n g) (fun u v hu hv => by simp [limited,hu,hv]) _ _
      (by omega)]
  rcases lt_trichotomy u v with h | h | h
  · simp [h,not_lt.mpr h.le,gridMask_spec n g u v h hv,same hv]
  · subst v; simp [adj]
  · rw [adj_swap]
    simp [h,not_lt.mpr h.le,gridMask_spec n g v u h hu,same hu]

theorem settled_atom (rl : Rule) : Settled (fun n g _ x => atomTest rl n g x) := by
  cases rl with
  | eq a b => exact (test_eq (calc_vertex a) (calc_vertex b)).2
  | lt a b => exact (test_lt (calc_vertex a) (calc_vertex b)).2
  | E a b =>
    apply settled_congr (test_or (test_and (test_lt (calc_vertex a) (calc_vertex b))
      (test_edgeSpec (calc_vertex a) (calc_vertex b))) (test_and (test_lt (calc_vertex b) (calc_vertex a))
      (test_edgeSpec (calc_vertex b) (calc_vertex a)))).2
    intro n g t x hn
    exact (grid_edge_iff (by omega) (vertexVal_lt n g x a) (vertexVal_lt n g x b)).symm
  | _ => exact settled_of can_false



theorem power_time (k : Nat) : Built (fun n _ t _ => n^k ≤ t) := by
  let u : Wrd := (0,k)
  have h := can_allVal (f := fun _ _ => ()) u (fun _ => rfl) (fun _ _ t _ z => z < t)
    (can_change (can_prior (can_wordTime u)) (by intro n g t x _; cases t <;> simp [prior]))
  apply can_change h
  intro n g t x hn
  have hb : 0 < n^k := pow_pos (by omega) _
  exact ⟨fun hh => by have := hh (n^k-1) (by change n^k-1 < n^k; omega); omega,
    fun hh z hz => hz.trans_le hh⟩

theorem active_built (r l floor : Nat) : ∃ D, floor ≤ D ∧
    Built (fun n _ t _ => live (n^D) (l*(rows n * cols n)^r) t = true) := by
  let steps (n : Nat) := l*(rows n * cols n)^r
  have hc : Calc (fun n _ _ => steps n) :=
    calc_mul (calc_const l) (calc_pow (calc_mul calc_rows calc_cols) r)
  obtain ⟨k,hk⟩ := hc.2.1
  let u : Wrd := (0,k)
  obtain ⟨d,F,hF,hs⟩ := hc.2.2 u
  let D := max floor d
  have hwait := can_waitWord (s := 0) (fun _ _ => ()) (fun _ => rfl) (fun n _ _ => n^D) (power_time D) u
  refine ⟨D,le_max_left ..,can_change (can_and (power_time D)
    (can_someWord u (can_and hF (can_not hwait)))) ?_⟩
  intro n g t x hn
  have hmono : n^d ≤ n^D := Nat.pow_le_pow_right (by omega) (le_max_right ..)
  simp only [live,decide_eq_true_eq]
  change (n^D ≤ t ∧ ∃ y, Apart u x y ∧ F n g t y ∧ ¬n^D+word u y ≤ t) ↔ n^D ≤ t ∧ t < n^D+steps n
  apply and_congr_right
  intro hd
  constructor
  · rintro ⟨y,_,hy,hy'⟩
    have he : steps n = word u y := (hs _ _ _ hn (hmono.trans hd) y).mp hy
    omega
  · intro ht
    obtain ⟨y,hy,he⟩ := word_realize u x (hk n g x hn)
    exact ⟨y,hy,(hs _ _ _ hn (hmono.trans hd) y).mpr he.symm,by change word u y = steps n at he; omega⟩

theorem gather (F : Rule → Signal) (hf : ∀ a, Built (F a)) (rs : List Rule) (o : Nat) :
    ∃ (s : List Rule) (v : Nat) (idx : Rule → Nat),
      (∀ a ∈ rs, o < idx a ∧ idx a ≤ o+s.length) ∧
      ∀ w, v ≤ w → (∀ d, o+s.length ≤ d → Legal w d o s) ∧
        ∀ n g t p, 2 ≤ n → Located p o s → ∀ a ∈ rs, ∀ x,
          bit n g w (t+1) p (idx a) x ↔ F a n g t x := by
  classical
  induction rs generalizing o with
  | nil =>
    exact ⟨[],0,fun _ => o,by simp,by simp [Legal,wfAux]⟩
  | cons a rs ih =>
    obtain ⟨h,hh,v,hv⟩ := hf a o (Nat.zero_le _)
    obtain ⟨s,z,idx,hi,hz⟩ := ih (o+h.length)
    let idx' (j : Rule) := if j = a then o+h.length else idx j
    refine ⟨h++s,max v z,idx',?_,?_⟩
    · intro j hj
      by_cases he : j = a
      · simp [idx',he,hh]
      · have hh := hi j (List.mem_cons.mp hj |>.resolve_left he)
        simp only [idx',he,↓reduceIte,List.length_append]
        omega
    · intro w hw
      have h₁ := hv w ((le_max_left ..).trans hw)
      have h₂ := hz w ((le_max_right ..).trans hw)
      refine ⟨?_,?_⟩
      · intro d hd
        simp only [List.length_append] at hd
        exact legal_join (h₁.1 d (by omega)) (h₂.1 d (by omega))
      · intro n g t p hn hl j hj x
        by_cases he : j = a
        · subst j
          simpa [idx'] using h₁.2 n g t p hn (loc_left hl) trivial x
        · simpa [idx',he] using h₂.2 n g t p hn (loc_right hl) j (List.mem_cons.mp hj |>.resolve_left he) x

def embedding19 {r w : Nat} (h : r*19 ≤ w) : Fin r × Fin 19 ↪ Fin w where
  toFun p := ⟨p.1.val*19+p.2.val,by have := p.1.isLt; have := p.2.isLt; omega⟩
  inj' := by
    intro a b he
    have h₁ := congrArg Fin.val he
    change a.1.val*19+a.2.val = b.1.val*19+b.2.val at h₁
    have := a.2.isLt
    have := b.2.isLt
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem pack_surj {n w t : Nat} (hn : 0 < n) (ht : t < n^w) : ∃ x : Val n, pack w x = t := by
  obtain ⟨y,hy⟩ := get_assignment ht
  let x : Val n := fun i => if hi : i < w then y ⟨i,hi⟩ else ⟨0,hn⟩
  exact ⟨x,by simpa [pack,x] using hy⟩

theorem read_word19 {r w n g : Nat} (h : r*19 ≤ w) (x : Val n) (a : Nat)
    (ha : 1 ≤ a ∧ a ≤ r) (hs : 0 < rows n * cols n) :
    dig (rows n*cols n) (readTuple (embedding19 h) (wordVertex (n := n) hs) (pack w x)) a = vertexVal a n g x := by
  let y : Fin w → Fin n := fun k => x k.val
  let v := viewTuple (embedding19 h) (wordVertex (n := n) hs) y
  let i : Fin r := ⟨a-1,by omega⟩
  rw [pack,read_number]
  change dig _ (number v) a = _
  calc
    _ = (v i).val := by simpa [i,Nat.sub_add_cancel ha.1] using dig_number v i
    _ = _ := rfl

theorem atom_match {r w n g d i : Nat} (h : r*19 ≤ w) (rl : Rule) (hg : Good r d i rl)
    (ha : atomic rl = true) (hs : 0 < rows n * cols n) (x : Val n) :
    atomTest rl n g x ↔ readAtom (rows n*cols n) (gridMask n g)
      (readTuple (embedding19 h) (wordVertex (n := n) hs) (pack w x)) rl = true := by
  cases rl <;> simp only [Good] at hg <;> simp only [atomic] at ha
  all_goals first | contradiction | simp only [atomTest,readAtom,read_word19 (g := g) h x _ hg.1 hs,
    read_word19 (g := g) h x _ hg.2 hs,beq_iff_eq,decide_eq_true_eq]

theorem prelude_ready (r : Nat) (rs : List Rule) (hwf : WellFormed r true rs = true) : preludeExists r rs := by
  classical
  choose d F hf hsem using settled_atom
  let floor := rs.toFinset.sup d
  obtain ⟨D,hD,htimer⟩ := active_built r rs.length floor
  obtain ⟨a,ha,v,hv⟩ := htimer 0 (by omega)
  obtain ⟨s,z,idx,hidx,hz⟩ := gather F hf rs a.length
  let pre := a++s
  let w := max (max (max v z) D) (max (r*19) 2)
  have hwv : v ≤ w := by dsimp [w]; omega
  have hwz : z ≤ w := by dsimp [w]; omega
  have hwD : D ≤ w := by dsimp [w]; omega
  have hwr : r*19 ≤ w := by dsimp [w]; omega
  have h₂ : 2 ≤ w := by dsimp [w]; omega
  have hA := hv w hwv
  have hS := hz w hwz
  have hlen : pre.length = a.length+s.length := List.length_append
  have hp : WellFormed w true pre = true := by
    have hg : Legal w pre.length 0 pre := legal_join (hA.1 pre.length (by omega))
      (by simpa only [Nat.zero_add] using hS.1 pre.length hlen.ge)
    rw [WellFormed,Bool.and_eq_true]
    have hempty : a.isEmpty = false := by
      cases a with
      | nil => simp at ha
      | cons => rfl
    exact ⟨by simp [pre,hempty],hg⟩
  let atom (j : Rule) := if j ∈ rs then idx j else a.length
  have ha' : 1 ≤ a.length ∧ a.length ≤ pre.length := by omega
  have hat (rl : Rule) : 1 ≤ atom rl ∧ atom rl ≤ pre.length := by
    by_cases hl : rl ∈ rs
    · have := hidx rl hl
      simp only [atom,hl,↓reduceIte]
      omega
    · simpa [atom,hl] using ha'
  refine ⟨w,h₂,embedding19 hwr,pre,a.length,atom,hp,ha',hat,?_⟩
  intro n g hn
  dsimp only
  have hs : 0 < rows n * cols n := Nat.mul_pos (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
  have hl : Located pre 0 pre := ⟨[],[],rfl,by simp⟩
  refine ⟨n^D,setup_time_bound (embedding19 hwr) hn _ _ _ (Nat.pow_le_pow_right (by omega) hwD),?_,?_⟩
  · intro j t ht
    obtain ⟨x,rfl⟩ := pack_surj (by omega) ht
    apply Bool.eq_iff_iff.mpr
    simpa only [Nat.zero_add,bit] using hA.2 n g j pre hn (loc_left hl) trivial x
  · intro j hj i hi hrl t ht
    obtain ⟨x,rfl⟩ := pack_surj (by omega) ht
    have hmem : rs[i] ∈ rs := List.getElem_mem hi
    have hd : d rs[i] ≤ floor := Finset.le_sup (f := d) (List.mem_toFinset.mpr hmem)
    have htime : n ^ d rs[i] ≤ j := (Nat.pow_le_pow_right (by omega) (hd.trans hD)).trans
      ((of_decide_eq_true hj).1)
    have hb := hS.2 n g j pre hn (by simpa only [Nat.zero_add] using loc_right hl) _ hmem x
    apply Bool.eq_iff_iff.mpr
    simp only [atom,hmem,↓reduceIte]
    exact hb.trans ((hsem rs[i] n g j hn htime x).trans
      (atom_match hwr _ ((wf_iff.mp hwf).2 i hi) hrl hs x))


end PEqualNP.Outside.L_lib_25634

theorem PEqualNP.Outside.L_lib_25634 : ∀ (r : ℕ) (rules : List PEqualNP.UniformTemplate.Rule),
  PEqualNP.UniformTemplate.WellFormed r true rules = true →
  ∃ (r2 : ℕ) (rules2 : List PEqualNP.UniformTemplate.Rule),
    PEqualNP.UniformTemplate.WellFormed r2 true rules2 = true ∧
    ∀ (N g : ℕ) (d : ℕ → ℕ → Fin 3) (m : ℕ), 1 ≤ N →
  let nv : ℕ := 4 * N + 1
  let nc : ℕ := 2 * N + 3 * (N * N)
  let var : ℕ → ℕ → ℕ := fun q k =>
    if q < 2 * N then
      (if q % 2 = 0 then (if k = 0 then 3 * (q / 2) else if k = 1 then 3 * (q / 2) + 1 else 3 * N + q / 2)
       else (if k = 0 then 3 * N + q / 2 else if k = 1 then 3 * (q / 2) + 2 else 4 * N))
    else if PEqualNP.UniformTemplate.adj g ((q - 2 * N) / 3 / N) ((q - 2 * N) / 3 % N) = true then
      (if k = 0 then 3 * ((q - 2 * N) / 3 / N) + (q - 2 * N) % 3
       else if k = 1 then 3 * ((q - 2 * N) / 3 % N) + (q - 2 * N) % 3 else 4 * N)
    else 4 * N
  let neg : ℕ → ℕ → Bool := fun q k =>
    if q < 2 * N then (if q % 2 = 0 then false else decide (k = 0))
    else if PEqualNP.UniformTemplate.adj g ((q - 2 * N) / 3 / N) ((q - 2 * N) / 3 % N) = true then decide (k < 2)
    else decide (k = 1)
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
  let R : ℕ := 12 * TR + 1
  let C : ℕ := 12 * TC + 1
  (∀ u v : ℕ, u < v → v < R * C → (PEqualNP.UniformTemplate.adj m u v = true ↔ ((v = u + 1 ∧ u % C + 1 < C) ∨ v = u + C ∨ (v = u + C + 1 ∧ u % C + 1 < C ∧ d (u / C) (u % C) = 1) ∨ (v + 1 = u + C ∧ 1 ≤ u % C ∧ d (u / C) (u % C - 1) = 2)))) →
  PEqualNP.UniformTemplate.answer N r2 g rules2 = PEqualNP.UniformTemplate.answer (R * C) r m rules := by
  exact PEqualNP.Outside.L_lib_25634.of_prelude PEqualNP.Outside.L_lib_25634.prelude_ready
