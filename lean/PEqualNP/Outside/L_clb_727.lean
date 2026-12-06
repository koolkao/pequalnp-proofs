import PEqualNP.Defs
namespace PEqualNP.Outside.L_clb_727
open PEqualNP.CircuitLowerBounds
abbrev B (m : ℕ) := Fin m → Bool
def hits {m : ℕ} (x y : B m) := (Finset.univ.filter (fun i => x i = true ∧ y i = true)).card
def sgn {m : ℕ} (x y : B m) : ℤ := if Odd (hits x y) then -1 else 1
def cons {m : ℕ} (b : Bool) (x : B m) : B (m+1) := Fin.cons b x
theorem hits_cons {m : ℕ} (a b : Bool) (x y : B m) :
    hits (cons a x) (cons b y) = (if a = true ∧ b = true then 1 else 0) + hits x y := by
  unfold hits
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
  rfl
theorem sgn_cons {m : ℕ} (a b : Bool) (x y : B m) :
    sgn (cons a x) (cons b y) = (if a = true ∧ b = true then -1 else 1) * sgn x y := by
  simp only [sgn, hits_cons, Nat.odd_iff]
  split_ifs <;> omega
theorem split_sum {m : ℕ} (f : B (m+1) → ℤ) :
    ∑ x, f x = (∑ x : B m, f (cons true x)) + ∑ x : B m, f (cons false x) := by
  rw [← (Fin.consEquiv (fun _ : Fin (m+1) => Bool)).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool]
  rfl
def coeff {m : ℕ} (f : B m → ℤ) (x : B m) := ∑ y, sgn x y * f y
theorem coeff_cons {m : ℕ} (f : B (m+1) → ℤ) (a : Bool) (x : B m) :
    coeff f (cons a x) = (if a then -1 else 1) * coeff (fun y => f (cons true y)) x +
      coeff (fun y => f (cons false y)) x := by
  unfold coeff
  rw [split_sum]
  cases a <;> simp [sgn_cons]
theorem energy {m : ℕ} (f : B m → ℤ) :
    ∑ x, (coeff f x)^2 = (2 : ℤ)^m * ∑ y, (f y)^2 := by
  induction m with
  | zero => simp [coeff, sgn, hits]
  | succ m ih =>
    rw [split_sum, split_sum (fun y => (f y)^2), ← Finset.sum_add_distrib]
    simp only [coeff_cons, ↓reduceIte, neg_mul, one_mul]
    calc
      _ = ∑ x : B m, (2 * (coeff (fun y => f (cons true y)) x)^2 +
          2 * (coeff (fun y => f (cons false y)) x)^2) := by
            apply Finset.sum_congr rfl
            intro i _
            simp; ring
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ih, ih]; ring
def bit (v : Bool) : ℤ := if v then 1 else 0
theorem bound {m k r : ℕ} (a : Fin k → B (m+1) → Fin r)
    (v : Fin k → Fin r → B (m+1) → Bool) (t : ℤ)
    (h : ∀ x y, t ≤ ∑ i, bit (v i (a i x) y) ↔ Odd (hits x y)) :
    2 ^ m ≤ k^2 * r := by
  classical
  let d := (2 : ℤ)^m
  let f (i : Fin k) (z : Fin r) (y : B m) :=
    bit (v i z (cons true y)) - bit (v i z (cons false y))
  let q (i : Fin k) (x : B m) := coeff (f i (a i (cons true x))) x
  have lower (x : B m) : d ≤ ∑ i, q i x := by
    change d ≤ ∑ i, ∑ y, sgn x y * f i (a i (cons true x)) y
    rw [Finset.sum_comm]
    calc
      d = ∑ _ : B m, (1:ℤ) := by simp [d]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro y _
        rw [← Finset.mul_sum]
        simp only [f, Finset.sum_sub_distrib]
        have h₁ := h (cons true x) (cons true y)
        have h₂ := h (cons true x) (cons false y)
        simp [hits_cons, Nat.odd_iff] at h₁ h₂
        simp only [sgn, Nat.odd_iff]
        split_ifs <;> simp <;> omega
  have upper (i : Fin k) : ∑ x, (q i x)^2 ≤ r*d^2 := by
    calc
      _ ≤ ∑ x : B m, ∑ z : Fin r, (coeff (f i z) x)^2 := by
        apply Finset.sum_le_sum
        intro x _
        exact Finset.single_le_sum (f := fun z => (coeff (f i z) x)^2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ (a i (cons true x)))
      _ = ∑ z : Fin r, d * ∑ y, (f i z y)^2 := by rw [Finset.sum_comm]; simp only [energy, d]
      _ ≤ ∑ _ : Fin r, d * ∑ _ : B m, (1:ℤ) := by
        apply Finset.sum_le_sum
        intro z _
        apply mul_le_mul_of_nonneg_left _ (by dsimp [d]; positivity)
        apply Finset.sum_le_sum
        intro y _
        dsimp [f, bit]
        split_ifs <;> decide
      _ = _ := by simp [d, sq]
  have cs (x : B m) : d^2 ≤ k * ∑ i, (q i x)^2 := by
    have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin k => (1:ℤ)) (fun i => q i x)
    simp at hh
    exact le_trans (pow_le_pow_left₀ (by dsimp [d]; positivity) (lower x) 2) hh
  have H := Finset.sum_le_sum (s := Finset.univ) (fun x _ => cs x)
  rw [← Finset.mul_sum, Finset.sum_comm] at H
  have H' := Finset.sum_le_sum (s := Finset.univ) (fun i _ => upper i)
  simp at H H'
  have hd : 0 < d := by dsimp [d]; positivity
  have hz : d ≤ (k:ℤ)^2 * r := by
    apply le_of_mul_le_mul_right (a := d^2) _ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left H' (Nat.cast_nonneg (α := ℤ) k)]
  dsimp [d] at hz
  exact_mod_cast hz

theorem s1_getD_app_lt {α : Type*} (l l2 : List α) (d : α) (i : ℕ) (h : i < l.length) :
    (l ++ l2).getD i d = l.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem s1_getD_app_right {α : Type*} (l l2 : List α) (d : α) (i : ℕ) (h : l.length ≤ i) :
    (l ++ l2).getD i d = l2.getD (i - l.length) d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

theorem s1_getD_ge {α : Type*} (l : List α) (d : α) (i : ℕ) (h : l.length ≤ i) :
    l.getD i d = d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none h, Option.getD_none]

theorem s1_getD_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) (d : α) (i : ℕ) :
    (List.ofFn f).getD i d = if h : i < n then f ⟨i, h⟩ else d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  split_ifs <;> rfl

theorem s1_lt_of_getElem_some {α : Type*} {l : List α} {k : ℕ} {a : α} (h : l[k]? = some a) :
    k < l.length := by
  by_contra hc
  rw [List.getElem?_eq_none (by omega)] at h
  cases h

def s1_cstep (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem s1_foldl_len (gs : List Gate) (w : List Bool) :
    (gs.foldl s1_cstep w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih]
    simp only [s1_cstep, List.length_append, List.length_cons, List.length_nil]
    omega

theorem s1_foldl_stable (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (gs.foldl s1_cstep w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    have hlen : i < (s1_cstep w g).length := by
      simp only [s1_cstep, List.length_append, List.length_cons, List.length_nil]
      omega
    rw [List.foldl_cons, ih (s1_cstep w g) hlen]
    exact s1_getD_app_lt _ _ _ _ hi

theorem s1_wires_eq (C : Circuit) (x : List Bool) : C.wires x = C.gates.foldl s1_cstep x := rfl

theorem s1_wires_len (C : Circuit) (x : List Bool) : (C.wires x).length = x.length + C.size := by
  rw [s1_wires_eq, s1_foldl_len]; rfl

theorem s1_wires_input (C : Circuit) (x : List Bool) (j : ℕ) (hj : j < x.length) :
    (C.wires x).getD j false = x.getD j false := by
  rw [s1_wires_eq]; exact s1_foldl_stable _ _ _ hj

theorem s1_wires_gate (C : Circuit) (x : List Bool) (k : ℕ) (g : Gate) (hg : C.gates[k]? = some g) :
    (C.wires x).getD (x.length + k) false =
      g.op.eval (g.inputs.map fun j => if j < x.length + k then (C.wires x).getD j false
        else false) := by
  obtain ⟨l1, l2, hl, hl1⟩ : ∃ l1 l2 : List Gate, C.gates = l1 ++ g :: l2 ∧ l1.length = k := by
    have hk : k < C.gates.length := s1_lt_of_getElem_some hg
    refine ⟨C.gates.take k, C.gates.drop (k + 1), ?_, by simp only [List.length_take]; omega⟩
    have h1 : C.gates[k] = g := by
      rw [List.getElem?_eq_getElem hk] at hg; exact Option.some.inj hg
    conv_lhs => rw [← List.take_append_drop k C.gates]
    rw [List.drop_eq_getElem_cons hk, h1]
  have hw : C.wires x = l2.foldl s1_cstep (s1_cstep (l1.foldl s1_cstep x) g) := by
    rw [s1_wires_eq, hl, List.foldl_append, List.foldl_cons]
  have hW : (l1.foldl s1_cstep x).length = x.length + k := by rw [s1_foldl_len, hl1]
  have key : ∀ j, j < x.length + k → (C.wires x).getD j false = (l1.foldl s1_cstep x).getD j false := by
    intro j hj
    rw [hw, s1_foldl_stable _ _ _ (by simp only [s1_cstep, List.length_append, List.length_singleton, hW]; omega)]
    exact s1_getD_app_lt _ _ _ _ (by omega)
  have hL : (C.wires x).getD (x.length + k) false =
      g.op.eval (g.inputs.map fun i => (l1.foldl s1_cstep x).getD i false) := by
    rw [hw, s1_foldl_stable _ _ _ (by simp only [s1_cstep, List.length_append, List.length_singleton, hW]; omega)]
    simp only [s1_cstep]
    rw [s1_getD_app_right _ _ _ _ (by omega), hW, Nat.sub_self, List.getD_cons_zero]
  rw [hL]
  congr 1
  apply List.map_congr_left
  intro j _
  split_ifs with h
  · exact (key j h).symm
  · exact s1_getD_ge _ _ _ (by omega)

def Local {X : Type} (f : X → X → Bool) :=
  (∃ g : X → Bool, ∀ x y, f x y = g x) ∨ (∃ g : X → Bool, ∀ x y, f x y = g y)
def Code {X : Type} (r : ℕ) (f : X → X → Bool) :=
  ∃ a : X → Fin r, ∃ v : Fin r → X → Bool, ∀ x y, f x y = v (a x) y
theorem local_const {X : Type} (b : Bool) : Local (fun _ _ : X => b) :=
  Or.inl ⟨fun _ => b, fun _ _ => rfl⟩
theorem local_neg {X : Type} {f : X → X → Bool} (h : Local f) :
    Local (fun x y => !(f x y)) := by
  rcases h with ⟨g,hg⟩ | ⟨g,hg⟩
  · exact Or.inl ⟨fun x => !(g x), fun x y => congrArg Bool.not (hg x y)⟩
  · exact Or.inr ⟨fun y => !(g y), fun x y => congrArg Bool.not (hg x y)⟩
theorem local_code {X : Type} {W : ℕ} {f : X → X → Bool} (h : Local f) : Code (W+2) f := by
  rcases h with ⟨g,hg⟩ | ⟨g,hg⟩
  · refine ⟨fun x => ⟨(g x).toNat, by cases g x <;> simp⟩,
      fun z _ => decide (z.val = 1), ?_⟩
    intro x y
    change f x y = decide ((g x).toNat = 1)
    rw [hg]; cases g x <;> rfl
  · exact ⟨fun _ => 0, fun _ y => g y, hg⟩
theorem split_count {X : Type} (l : List ℕ) (f : ℕ → X → X → Bool)
    (h : ∀ i ∈ l, Local (f i)) :
    ∃ a b : X → ℕ, (∀ x, a x ≤ l.length) ∧ ∀ x y,
      (l.map (fun i => f i x y)).count true = a x + b y := by
  induction l with
  | nil => exact ⟨fun _ => 0, fun _ => 0, fun _ => by simp, fun _ _ => by simp⟩
  | cons j l ih =>
    obtain ⟨a,b,ha,hab⟩ := ih (fun i hi => h i (by simp [hi]))
    rcases h j (by simp) with ⟨g,hg⟩ | ⟨g,hg⟩
    · refine ⟨fun x => (g x).toNat + a x, b, ?_, ?_⟩
      · intro x; change (g x).toNat + a x ≤ l.length + 1; specialize ha x; cases g x <;> simp_all <;> omega
      · intro x y; simp only [List.map_cons, List.count_cons, hab, hg]
        cases g x <;> simp; omega
    · refine ⟨a, fun y => (g y).toNat + b y, fun x => by simpa using Nat.le_succ_of_le (ha x), ?_⟩
      intro x y; simp only [List.map_cons, List.count_cons, hab, hg]
      cases g y <;> simp; omega
theorem head_local {X : Type} (l : List ℕ) (f : ℕ → X → X → Bool)
    (h : ∀ i ∈ l, Local (f i)) :
    Local (fun x y => GateOp.not.eval (l.map fun i => f i x y)) := by
  cases l with
  | nil => exact local_const true
  | cons j l => exact local_neg (h j (by simp))
theorem and_iff (l : List Bool) : l.all id = true ↔ l.length ≤ l.count true := by
  have hh : l.length ≤ l.count true ↔ l.count true = l.length := by have := List.count_le_length (l := l) (a := true); omega
  rw [hh, List.count_eq_length]
  rw [List.all_eq_true]
  simp only [id_eq]
  constructor <;> intro h b hb <;> exact (h b hb).symm
theorem or_iff (l : List Bool) : l.any id = true ↔ 1 ≤ l.count true := by
  change _ ↔ 0 < _
  rw [List.count_pos_iff]
  simp
theorem gate_code {X : Type} {W : ℕ} (op : GateOp) (l : List ℕ) (f : ℕ → X → X → Bool)
    (h : ∀ i ∈ l, Local (f i)) (hl : l.length ≤ W) :
    Code (W+2) (fun x y => op.eval (l.map fun i => f i x y)) := by
  obtain ⟨a,b,ha,hab⟩ := split_count l f h
  let A (x : X) : Fin (W+2) := ⟨a x, by have := ha x; omega⟩
  cases op with
  | not => exact local_code (head_local l f h)
  | and =>
    refine ⟨A, fun z y => decide (l.length ≤ z.val + b y), fun x y => ?_⟩
    apply Bool.eq_iff_iff.mpr
    simp only [GateOp.eval, and_iff, List.length_map, hab, decide_eq_true_eq, A]
  | or =>
    refine ⟨A, fun z y => decide (1 ≤ z.val + b y), fun x y => ?_⟩
    apply Bool.eq_iff_iff.mpr
    simp only [GateOp.eval, or_iff, hab, decide_eq_true_eq, A]
  | maj => exact ⟨A, fun z y => decide (l.length ≤ 2*(z.val+b y)), fun x y => by simp [GateOp.eval,hab,A]⟩
  | mod k => exact ⟨A, fun z y => decide ((z.val+b y)%k=0), fun x y => by simp [GateOp.eval,hab,A]⟩
theorem count_sum (l : List ℕ) (f : ℕ → Bool) :
    ((l.map f).count true : ℤ) = ∑ i : Fin l.length, bit (f l[i]) := by
  induction l with
  | nil => simp
  | cons j l ih =>
    change _ = ∑ i : Fin (l.length + 1), bit (f (j :: l)[i])
    rw [Fin.sum_univ_succ]
    change _ = bit (f j) + ∑ i : Fin l.length, bit (f l[i])
    rw [← ih, List.map_cons, List.count_cons]
    cases f j <;> simp [bit, add_comm]
theorem threshold (op : GateOp) (k : ℕ)
    (h : op ∈ ({GateOp.and, GateOp.or, GateOp.maj} : Set GateOp)) :
    ∃ t : ℤ, ∀ l : List Bool, l.length = k →
      (t ≤ (l.count true : ℤ) ↔ op.eval l = true) := by
  rcases h with ha | ha | ha
  · subst op; exact ⟨k, fun l hl => by rw [GateOp.eval, and_iff, ← hl]; exact_mod_cast Iff.rfl⟩
  · subst op; exact ⟨1, fun l _ => by rw [GateOp.eval, or_iff]; omega⟩
  · change op = GateOp.maj at ha
    subst op; exact ⟨((k+1)/2 : ℕ), fun l hl => by simp only [GateOp.eval, decide_eq_true_eq]; omega⟩
theorem nonlocal_ip {m : ℕ} (f : B (m+1) → B (m+1) → Bool)
    (h : ∀ x y, f x y = true ↔ Odd (hits x y)) : ¬ Local f := by
  let q : B m := fun _ => false
  have hq : hits q q = 0 := by simp [hits, q]
  have H (a b : Bool) := h (cons a q) (cons b q)
  simp only [hits_cons, hq, Nat.add_zero] at H
  rintro (⟨g,hg⟩ | ⟨g,hg⟩)
  · have h₁ := H true true; have h₂ := H true false
    simp [hg] at h₁ h₂
    simp [h₁] at h₂
  · have h₁ := H true true; have h₂ := H false true
    simp [hg] at h₁ h₂
    simp [h₁] at h₂
end PEqualNP.Outside.L_clb_727

open PEqualNP.CircuitLowerBounds PEqualNP.Outside.L_clb_727 in
theorem PEqualNP.Outside.L_clb_727 : ∀ (m N F W : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) (e : (Fin m → Bool) → (Fin m → Bool) → List Bool),
  1 ≤ m →
  (∀ (x y : Fin m → Bool), (e x y).length = N) →
  (∀ p : ℕ, (∀ (x x' y : Fin m → Bool), (e x y).getD p false = (e x' y).getD p false) ∨
    (∀ (x y y' : Fin m → Bool), (e x y).getD p false = (e x y').getD p false)) →
  (∀ (j : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[j]? = some g →
    (N + j = C.output → g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and, PEqualNP.CircuitLowerBounds.GateOp.or, PEqualNP.CircuitLowerBounds.GateOp.maj} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ F) ∧
    (N + j ≠ C.output → g.inputs.length ≤ W ∧ ∀ i ∈ g.inputs, i < N ∨ N + j ≤ i ∨
      ∃ h : PEqualNP.CircuitLowerBounds.Gate, C.gates[i - N]? = some h ∧ h.op = PEqualNP.CircuitLowerBounds.GateOp.not ∧ ∀ i' ∈ h.inputs, i' < N)) →
  (∀ (x y : Fin m → Bool), C.eval (e x y) = true ↔
    Odd (Finset.univ.filter (fun i : Fin m => x i = true ∧ y i = true)).card) →
  2 ^ m ≤ 8 * F ^ 2 * (W + 2) := by
  classical
  intro m N F W C e hm hlen hind hg hdec
  cases m with
  | zero => omega
  | succ m =>
    let wire (i : ℕ) (x y : B (m+1)) := (C.wires (e x y)).getD i false
    let rd (j i : ℕ) (x y : B (m+1)) := if i < N+j then wire i x y else false
    have wg {j : ℕ} {g : Gate} (hj : C.gates[j]? = some g) (x y) :
        wire (N+j) x y = g.op.eval (g.inputs.map fun i => rd j i x y) := by
      simpa only [wire, rd, hlen] using s1_wires_gate C (e x y) j g hj
    have wi {i : ℕ} (hi : i < N) : Local (wire i) := by
      have E (x y) : wire i x y = (e x y).getD i false :=
        s1_wires_input _ _ _ (by rw [hlen]; exact hi)
      rcases hind i with h | h
      · exact Or.inr ⟨_, fun x y => (E x y).trans (h x (fun _ => false) y)⟩
      · exact Or.inl ⟨_, fun x y => (E x y).trans (h x y (fun _ => false))⟩
    have wn {j : ℕ} {g : Gate} (hj : C.gates[j]? = some g) (ho : g.op = .not)
        (hin : ∀ i ∈ g.inputs, i < N) : Local (wire (N+j)) := by
      have E : wire (N+j) = fun x y => GateOp.not.eval (g.inputs.map fun i => rd j i x y) :=
        funext fun x => funext fun y => by rw [wg hj, ho]
      rw [E]
      apply head_local
      intro i hi
      have hh := hin i hi
      simpa only [rd, ite_eq_left (show i < N+j by omega)] using wi hh
    have H := nonlocal_ip (wire C.output) hdec
    by_cases hi : C.output < N
    · exact False.elim (H (wi hi))
    let j := C.output - N
    have hj : N+j = C.output := by dsimp [j]; omega
    by_cases hj' : j < C.gates.length
    · let g := C.gates[j]
      have he : C.gates[j]? = some g := List.getElem?_eq_getElem hj'
      obtain ⟨hop,hF⟩ := (hg j g he).1 hj
      have HC (i : ℕ) : Code (W+2) (rd j i) := by
        by_cases ij : i < N+j
        · simp only [rd, ite_eq_left ij]
          by_cases il : i < N
          · exact local_code (wi il)
          let z := i-N
          have iz : N+z = i := by dsimp [z]; omega
          have zz : z < j := by omega
          let u := C.gates[z]'(by omega)
          have hu : C.gates[z]? = some u := List.getElem?_eq_getElem (by omega)
          obtain ⟨hw, hs⟩ := (hg z u hu).2 (by omega)
          rw [← iz, show wire (N+z) = _ from funext fun x => funext fun y => wg hu x y]
          apply gate_code _ _ _ _ hw
          intro p hp
          rcases hs p hp with h | h | ⟨v,hv,hvn,hvi⟩
          · simpa only [rd, ite_eq_left (show p < N+z by omega)] using wi h
          · simpa only [rd, ite_eq_right (by omega : ¬ p < N+z)] using
              (local_const (X := B (m+1)) false)
          · by_cases pp : p < N
            · simpa only [rd, ite_eq_left (show p < N+z by omega)] using wi pp
            by_cases pp' : p < N+z
            · simpa only [rd, ite_eq_left pp', Nat.add_sub_of_le (by omega : N ≤ p)] using wn hv hvn hvi
            · simpa only [rd, ite_eq_right pp'] using (local_const (X := B (m+1)) false)
        · simpa only [rd, ite_eq_right ij] using (local_code (W := W) (local_const (X := B (m+1)) false))
      choose a v hv using HC
      obtain ⟨t,ht⟩ := threshold _ g.inputs.length hop
      have hb := bound (fun i : Fin g.inputs.length => a g.inputs[i])
        (fun i : Fin g.inputs.length => v g.inputs[i]) t (by
          intro x y
          simp only [← hv]
          rw [← count_sum g.inputs (fun i => rd j i x y)]
          rw [ht _ (by simp), ← wg he, hj]
          exact hdec x y)
      rw [pow_succ]
      have hh : g.inputs.length^2 * (W+2) ≤ F^2 * (W+2) := by gcongr
      nlinarith [hb.trans hh]
    · exfalso
      apply H
      have E : wire C.output = fun _ _ => false := by
        funext x y
        apply s1_getD_ge
        rw [s1_wires_len, hlen, Circuit.size]
        omega
      rw [E]
      exact local_const false
