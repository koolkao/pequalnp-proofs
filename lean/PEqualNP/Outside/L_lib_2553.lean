import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2553_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover PEqualNP.EdgeOwnership

def rd (ρ : ℕ → Option Bool) (w : List Bool) (i : ℕ) : Bool := (ρ i).getD (w.getD i false)

def W (ρ : ℕ → Option Bool) (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => rd ρ w i)]) x

def val (ρ : ℕ → Option Bool) (gs : List Gate) (x : List Bool) (k : ℕ) : Bool := (W ρ gs x).getD k false

def R (ρ : ℕ → Option Bool) (gs : List Gate) (x : List Bool) (k : ℕ) : Bool := (ρ k).getD (val ρ gs x k)

theorem W_snoc (ρ : ℕ → Option Bool) (gs : List Gate) (g : Gate) (x : List Bool) :
    W ρ (gs ++ [g]) x = W ρ gs x ++ [g.op.eval (g.inputs.map fun i => R ρ gs x i)] := by
  unfold W
  rw [List.foldl_append]
  rfl

theorem W_length (ρ : ℕ → Option Bool) (gs : List Gate) (x : List Bool) :
    (W ρ gs x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [W]
  | append_singleton gs g ih => rw [W_snoc]; simp [ih]; omega

theorem val_lt {n : ℕ} {ρ : ℕ → Option Bool} {gs : List Gate} {g : Gate} {x : List Bool} (hx : x.length = n)
    {k : ℕ} (hk : k < n + gs.length) : val ρ (gs ++ [g]) x k = val ρ gs x k := by
  unfold val
  rw [W_snoc, List.getD_append _ _ _ _ (by rw [W_length]; omega)]

theorem val_top {n : ℕ} {ρ : ℕ → Option Bool} {gs : List Gate} {g : Gate} {x : List Bool} (hx : x.length = n) :
    val ρ (gs ++ [g]) x (n + gs.length) = g.op.eval (g.inputs.map fun i => R ρ gs x i) := by
  unfold val
  rw [W_snoc, List.getD_append_right _ _ _ _ (by rw [W_length]; omega)]
  have e0 : n + gs.length - (W ρ gs x).length = 0 := by rw [W_length]; omega
  rw [e0, List.getD_cons_zero]

theorem val_ge {n : ℕ} {ρ : ℕ → Option Bool} {gs : List Gate} {x : List Bool} (hx : x.length = n)
    {k : ℕ} (hk : n + gs.length ≤ k) : val ρ gs x k = false := by
  unfold val
  exact List.getD_eq_default _ _ (by rw [W_length]; omega)

theorem val_stable {n : ℕ} {ρ : ℕ → Option Bool} (gs ex : List Gate) {x : List Bool} (hx : x.length = n)
    {k : ℕ} (hk : k < n + gs.length) : val ρ (gs ++ ex) x k = val ρ gs x k := by
  induction ex using List.reverseRecOn with
  | nil => simp
  | append_singleton ex g ih =>
    rw [← List.append_assoc, val_lt hx (by simp; omega)]
    exact ih

theorem val_input {n : ℕ} {ρ : ℕ → Option Bool} (gs : List Gate) {x : List Bool} (hx : x.length = n)
    {k : ℕ} (hk : k < n) : val ρ gs x k = x.getD k false := by
  have h := val_stable (ρ := ρ) [] gs hx (k := k) (by simpa using hk)
  simpa [val, W] using h

theorem W_none (gs : List Gate) (o : ℕ) (x : List Bool) :
    W (fun _ => none) gs x = Circuit.wires ⟨gs, o⟩ x := by
  simp [W, Circuit.wires, rd]

theorem R_none (C : Circuit) (x : List Bool) : R (fun _ => none) C.gates x C.output = C.eval x := by
  simp [R, val, Circuit.eval, W, Circuit.wires, rd]

def AO (n : ℕ) (gs : List Gate) : Prop :=
  ∀ (j : ℕ) (g : Gate), gs[j]? = some g → ∃ a b, a < n + j ∧ b < n + j ∧ g.inputs = [a, b] ∧
    (g.op = GateOp.and ∨ g.op = GateOp.or)

theorem AO_init {n : ℕ} {gs : List Gate} {g : Gate} (h : AO n (gs ++ [g])) : AO n gs := by
  intro j g' hj
  obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp hj
  exact h j g' (by rw [List.getElem?_append_left hlt]; exact hj)

theorem AO_last {n : ℕ} {gs : List Gate} {g : Gate} (h : AO n (gs ++ [g])) :
    ∃ a b, a < n + gs.length ∧ b < n + gs.length ∧ g.inputs = [a, b] ∧
      (g.op = GateOp.and ∨ g.op = GateOp.or) := h gs.length g (by simp)

theorem AO_snoc {n : ℕ} {gs : List Gate} {g : Gate} (h : AO n gs) (a b : ℕ) (ha : a < n + gs.length)
    (hb : b < n + gs.length) (hin : g.inputs = [a, b]) (hop : g.op = GateOp.and ∨ g.op = GateOp.or) :
    AO n (gs ++ [g]) := by
  intro j g' hj
  obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp hj
  rcases Nat.lt_or_ge j gs.length with h1 | h1
  · rw [List.getElem?_append_left h1] at hj
    exact h j g' hj
  · have hj' : j = gs.length := by simp at hlt; omega
    subst hj'
    simp at hj
    subst hj
    exact ⟨a, b, ha, hb, hin, hop⟩

theorem AO_of {n : ℕ} {C : Circuit} (h : PEqualNP.TopForm.IsAO2 n C) : AO n C.gates := by
  intro j g hj
  obtain ⟨hlt, hg⟩ := List.getElem?_eq_some_iff.mp hj
  have hmem : g ∈ C.gates := hg ▸ List.getElem_mem hlt
  obtain ⟨a, b, hab⟩ := List.length_eq_two.mp (h.2.2 g hmem)
  have hrb := h.2.1 j hlt
  have hga : gateAt C j = g := by
    simp [gateAt, List.getD_eq_getElem?_getD, hj]
  rw [hga, hab] at hrb
  exact ⟨a, b, hrb a (by simp), hrb b (by simp), hab, h.1 g hmem⟩

theorem IsAO2_of {n : ℕ} {C : Circuit} (h : AO n C.gates) : PEqualNP.TopForm.IsAO2 n C := by
  refine ⟨?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hg
    obtain ⟨a, b, -, -, -, hop⟩ := h j g hj
    exact hop
  · intro j hj i hi
    have hjg : C.gates[j]? = some (gateAt C j) := by
      simp [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    obtain ⟨a, b, ha, hb, hin, -⟩ := h j _ hjg
    rw [hin] at hi
    simp at hi
    rcases hi with rfl | rfl
    · exact ha
    · exact hb
  · intro g hg
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hg
    obtain ⟨a, b, -, -, hin, -⟩ := h j g hj
    rw [hin]; rfl

theorem eval_and (p q : Bool) : GateOp.eval GateOp.and [p, q] = (p && q) := by simp [GateOp.eval]

theorem eval_or (p q : Bool) : GateOp.eval GateOp.or [p, q] = (p || q) := by simp [GateOp.eval]

def Closed {n : ℕ} (Base : ((Fin n → Bool) → Bool) → (Fin n → ℕ) → Prop) : Prop :=
  (∀ (b : Bool) (c : Fin n → ℕ), Base (fun _ => b) c) ∧
  (∀ i : Fin n, Base (fun x => x i) (Pi.single i 1)) ∧
  (∀ h1 c1 h2 c2, Base h1 c1 → Base h2 c2 → Base (fun x => h1 x && h2 x) (c1 + c2)) ∧
  (∀ h1 c1 h2 c2, Base h1 c1 → Base h2 c2 → Base (fun x => h1 x || h2 x) (c1 + c2))

def pinsG (gs : List Gate) : List ℕ := gs.flatMap (fun g => g.inputs)

theorem pinsG_snoc (gs : List Gate) (g : Gate) : pinsG (gs ++ [g]) = pinsG gs ++ g.inputs := by
  simp [pinsG]

theorem pinsG_lt {n : ℕ} (gs : List Gate) (hgs : AO n gs) : ∀ a ∈ pinsG gs, a < n + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [pinsG]
  | append_singleton gs g ih =>
    obtain ⟨a, b, ha, hb, hin, -⟩ := AO_last hgs
    intro c hc
    rw [pinsG_snoc, hin] at hc
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    simp only [List.length_append, List.length_singleton]
    rcases hc with h | rfl | rfl
    · have := ih (AO_init hgs) c h
      omega
    · omega
    · omega

def shw (n s a : ℕ) : ℕ := if a < n then a else a + s

def shg (n s : ℕ) (g : Gate) : Gate := ⟨g.op, g.inputs.map (shw n s)⟩

theorem shw_inj (n s : ℕ) : Function.Injective (shw n s) := by
  intro a b h
  unfold shw at h
  split_ifs at h <;> omega

theorem R_none_eq (gs : List Gate) (x : List Bool) (k : ℕ) :
    R (fun _ => none) gs x k = val (fun _ => none) gs x k := rfl

theorem AO_shift {n : ℕ} (g1 g2 : List Gate) (h1 : AO n g1) (h2 : AO n g2) :
    AO n (g1 ++ g2.map (shg n g1.length)) := by
  induction g2 using List.reverseRecOn with
  | nil => simpa using h1
  | append_singleton g2 g ih =>
    obtain ⟨a, b, ha, hb, hin, hop⟩ := AO_last h2
    have e : g1 ++ (g2 ++ [g]).map (shg n g1.length) =
        (g1 ++ g2.map (shg n g1.length)) ++ [shg n g1.length g] := by simp
    rw [e]
    refine AO_snoc (ih (AO_init h2)) (shw n g1.length a) (shw n g1.length b) ?_ ?_ ?_ hop
    · simp only [List.length_append, List.length_map]
      unfold shw
      split_ifs <;> omega
    · simp only [List.length_append, List.length_map]
      unfold shw
      split_ifs <;> omega
    · simp [shg, hin]

theorem val_shift {n : ℕ} (g1 g2 : List Gate) (h2 : AO n g2) {x : List Bool} (hx : x.length = n) :
    ∀ k, k < n + g2.length →
      val (fun _ => none) (g1 ++ g2.map (shg n g1.length)) x (shw n g1.length k) =
        val (fun _ => none) g2 x k := by
  induction g2 using List.reverseRecOn with
  | nil =>
    intro k hk
    have hk' : k < n := by simpa using hk
    have e : shw n g1.length k = k := by simp [shw, hk']
    rw [e, val_input _ hx hk', val_input _ hx hk']
  | append_singleton g2 g ih =>
    obtain ⟨a, b, ha, hb, hin, hop⟩ := AO_last h2
    have ih := ih (AO_init h2)
    intro k hk
    have emid : g1 ++ (g2 ++ [g]).map (shg n g1.length) =
        (g1 ++ g2.map (shg n g1.length)) ++ [shg n g1.length g] := by simp
    rw [emid]
    have hlen : (g1 ++ g2.map (shg n g1.length)).length = g1.length + g2.length := by simp
    rcases Nat.lt_or_ge k (n + g2.length) with hlt | hge
    · have h3 : shw n g1.length k < n + (g1 ++ g2.map (shg n g1.length)).length := by
        rw [hlen]
        unfold shw
        split_ifs <;> omega
      rw [val_lt hx h3, val_lt hx hlt]
      exact ih k hlt
    · have hk' : k = n + g2.length := by simp at hk; omega
      subst hk'
      have e1 : shw n g1.length (n + g2.length) = n + (g1 ++ g2.map (shg n g1.length)).length := by
        rw [hlen]
        simp [shw]
        omega
      rw [e1, val_top hx, val_top hx]
      show g.op.eval ((g.inputs.map (shw n g1.length)).map _) = _
      rw [hin]
      simp only [List.map_cons, List.map_nil]
      rw [R_none_eq, R_none_eq, R_none_eq, R_none_eq, ih a ha, ih b hb]

theorem pins_shift (n s : ℕ) (g1 g2 : List Gate) :
    pinsG (g1 ++ g2.map (shg n s)) = pinsG g1 ++ (pinsG g2).map (shw n s) := by
  induction g2 using List.reverseRecOn with
  | nil => simp [pinsG]
  | append_singleton g2 g ih =>
    have e : g1 ++ (g2 ++ [g]).map (shg n s) = (g1 ++ g2.map (shg n s)) ++ [shg n s g] := by simp
    rw [e, pinsG_snoc, ih, pinsG_snoc]
    simp [shg]

theorem count_one (a k : ℕ) : [a].count k = if a = k then 1 else 0 := by
  by_cases h : a = k <;> simp [h]

theorem count_two (a b k : ℕ) : [a, b].count k = (if a = k then 1 else 0) + (if b = k then 1 else 0) := by
  by_cases h1 : a = k <;> by_cases h2 : b = k <;> simp [h1, h2]

def Tree (n : ℕ) (gs : List Gate) (o : ℕ) : Prop :=
  AO n gs ∧ o < n + gs.length ∧ ∀ j, j < gs.length → (pinsG gs ++ [o]).count (n + j) = 1

theorem comb {n : ℕ} (isAnd : Bool) (g1 : List Gate) (o1 : ℕ) (g2 : List Gate) (o2 : ℕ)
    (T1 : Tree n g1 o1) (T2 : Tree n g2 o2) :
    ∃ gs o, Tree n gs o ∧ gs.length = g1.length + g2.length + 1 ∧
      (∀ x : List Bool, x.length = n → val (fun _ => none) gs x o =
        (if isAnd = true then (val (fun _ => none) g1 x o1 && val (fun _ => none) g2 x o2)
          else (val (fun _ => none) g1 x o1 || val (fun _ => none) g2 x o2))) ∧
      ∀ i, i < n → (pinsG gs ++ [o]).count i = (pinsG g1 ++ [o1]).count i + (pinsG g2 ++ [o2]).count i := by
  obtain ⟨A1, ho1, t1⟩ := T1
  obtain ⟨A2, ho2, t2⟩ := T2
  obtain ⟨s, hs⟩ : ∃ s, s = g1.length := ⟨_, rfl⟩
  obtain ⟨mid, hmid⟩ : ∃ mid, mid = g1 ++ g2.map (shg n s) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : Gate, G = ⟨if isAnd = true then GateOp.and else GateOp.or, [o1, shw n s o2]⟩ := ⟨_, rfl⟩
  have hAmid : AO n mid := by rw [hmid, hs]; exact AO_shift g1 g2 A1 A2
  have hlen : mid.length = s + g2.length := by rw [hmid, hs]; simp
  have hso2 : shw n s o2 < n + mid.length := by
    rw [hlen]
    unfold shw
    split_ifs <;> omega
  have hAll : AO n (mid ++ [G]) := by
    refine AO_snoc hAmid o1 (shw n s o2) (by omega) hso2 (by rw [hG]) ?_
    rw [hG]
    cases isAnd <;> simp
  have hcnt : ∀ k, (pinsG (mid ++ [G]) ++ [n + mid.length]).count k =
      (pinsG g1).count k + ((pinsG g2).map (shw n s)).count k +
        ((if o1 = k then 1 else 0) + (if shw n s o2 = k then 1 else 0)) +
          (if n + mid.length = k then 1 else 0) := by
    intro k
    have e : pinsG (mid ++ [G]) = pinsG g1 ++ (pinsG g2).map (shw n s) ++ [o1, shw n s o2] := by
      rw [pinsG_snoc, hmid, pins_shift, hG]
    rw [e, List.count_append, List.count_append, List.count_append, count_two, count_one]
  have hsplit1 : ∀ k, (pinsG g1 ++ [o1]).count k = (pinsG g1).count k + (if o1 = k then 1 else 0) := by
    intro k; rw [List.count_append, count_one]
  have hsplit2 : ∀ k, (pinsG g2 ++ [o2]).count k = (pinsG g2).count k + (if o2 = k then 1 else 0) := by
    intro k; rw [List.count_append, count_one]
  have hmapsh : ∀ k2, ((pinsG g2).map (shw n s)).count (shw n s k2) = (pinsG g2).count k2 :=
    fun k2 => List.count_map_of_injective _ _ (shw_inj n s) _
  have hmap0 : ∀ k, n ≤ k → k < n + s → ((pinsG g2).map (shw n s)).count k = 0 := by
    intro k hk1 hk2
    apply List.count_eq_zero.mpr
    intro hm
    obtain ⟨a, -, ha⟩ := List.mem_map.mp hm
    unfold shw at ha
    split_ifs at ha <;> omega
  have h1zero : ∀ k, n + s ≤ k → (pinsG g1).count k = 0 := by
    intro k hk
    apply List.count_eq_zero.mpr
    intro hm
    have := pinsG_lt g1 A1 k hm
    omega
  have h2zero : ∀ k, n + g2.length ≤ k → (pinsG g2).count k = 0 := by
    intro k hk
    apply List.count_eq_zero.mpr
    intro hm
    have := pinsG_lt g2 A2 k hm
    omega
  refine ⟨mid ++ [G], n + mid.length, ⟨hAll, by simp, ?_⟩, by simp [hlen, hs], ?_, ?_⟩
  · intro j hj
    have hj' : j < s + g2.length + 1 := by simpa [hlen] using hj
    rw [hcnt]
    rcases Nat.lt_or_ge j s with hj1 | hj1
    · have c1 := t1 j (by omega)
      rw [hsplit1] at c1
      rw [hmap0 (n + j) (by omega) (by omega)]
      have h5 : shw n s o2 ≠ n + j := by unfold shw; split_ifs <;> omega
      have h6 : n + mid.length ≠ n + j := by omega
      simp only [h5, h6, ite_false]
      omega
    · rcases Nat.lt_or_ge j (s + g2.length) with hj2 | hj2
      · have c2 := t2 (j - s) (by omega)
        rw [hsplit2] at c2
        have e : n + j = shw n s (n + (j - s)) := by simp [shw]; omega
        rw [e, hmapsh, ← e, h1zero (n + j) (by omega)]
        have h5 : o1 ≠ n + j := by omega
        have h6 : n + mid.length ≠ n + j := by omega
        have h7 : (shw n s o2 = n + j) ↔ (o2 = n + (j - s)) := by
          rw [e]
          exact ⟨fun h => shw_inj n s h, fun h => by rw [h]⟩
        simp only [h5, h6, h7, ite_false]
        omega
      · have hjeq : j = s + g2.length := by omega
        subst hjeq
        have e : n + (s + g2.length) = shw n s (n + g2.length) := by simp [shw]; omega
        have h8 : ((pinsG g2).map (shw n s)).count (n + (s + g2.length)) = 0 := by
          rw [e, hmapsh]
          exact h2zero _ (le_refl _)
        rw [h8, h1zero _ (by omega)]
        have h5 : o1 ≠ n + (s + g2.length) := by omega
        have h6 : shw n s o2 ≠ n + (s + g2.length) := by unfold shw; split_ifs <;> omega
        have h7 : n + mid.length = n + (s + g2.length) := by omega
        simp only [h5, h6, h7, ite_false, ite_true]
  · intro x hx
    rw [val_top hx, hG]
    simp only [List.map_cons, List.map_nil]
    rw [R_none_eq, R_none_eq]
    have e1 : val (fun _ => none) mid x o1 = val (fun _ => none) g1 x o1 := by
      rw [hmid]
      exact val_stable g1 _ hx ho1
    have e2 : val (fun _ => none) mid x (shw n s o2) = val (fun _ => none) g2 x o2 := by
      rw [hmid, hs]
      exact val_shift g1 g2 A2 hx o2 ho2
    rw [e1, e2]
    cases isAnd
    · exact eval_or _ _
    · exact eval_and _ _
  · intro i hi
    rw [hcnt, hsplit1, hsplit2]
    have e : shw n s i = i := by simp [shw, hi]
    have h3 : ((pinsG g2).map (shw n s)).count i = (pinsG g2).count i := by
      have := hmapsh i
      rwa [e] at this
    have h7 : (shw n s o2 = i) ↔ (o2 = i) := by
      constructor
      · intro h
        rw [← e] at h
        exact shw_inj n s h
      · intro h
        rw [h, e]
    have h6 : n + mid.length ≠ i := by omega
    simp only [h3, h6, h7, ite_false]
    omega

def PF {n : ℕ} (h : (Fin n → Bool) → Bool) (c : Fin n → ℕ) : Prop :=
  (∃ b : Bool, ∀ x, h x = b) ∨ ∃ gs o, Tree n gs o ∧
    (∀ x : Fin n → Bool, val (fun _ => none) gs (List.ofFn x) o = h x) ∧
    (∀ i : Fin n, (pinsG gs ++ [o]).count i.val ≤ c i) ∧ gs.length + 1 ≤ ∑ i, c i

theorem PF_mono {n : ℕ} {h : (Fin n → Bool) → Bool} {c c' : Fin n → ℕ} (hc : ∀ i, c i ≤ c' i)
    (P : PF h c) : PF h c' := by
  rcases P with P | ⟨gs, o, T, hv, hcnt, hsz⟩
  · exact Or.inl P
  · exact Or.inr ⟨gs, o, T, hv, fun i => (hcnt i).trans (hc i),
      hsz.trans (Finset.sum_le_sum (fun i _ => hc i))⟩

theorem PF_congr {n : ℕ} {h h' : (Fin n → Bool) → Bool} {c : Fin n → ℕ} (hh : ∀ x, h x = h' x)
    (P : PF h c) : PF h' c := by
  have e : h = h' := funext hh
  rw [← e]
  exact P

theorem PF_tt {n : ℕ} (isAnd : Bool) (h1 : (Fin n → Bool) → Bool) (c1 : Fin n → ℕ)
    (h2 : (Fin n → Bool) → Bool) (c2 : Fin n → ℕ) (P1 : PF h1 c1) (P2 : PF h2 c2) :
    PF (fun x => if isAnd = true then (h1 x && h2 x) else (h1 x || h2 x)) (c1 + c2) := by
  rcases P1 with ⟨b1, hb1⟩ | ⟨g1, o1, T1, hv1, hc1, hz1⟩
  · cases isAnd <;> cases b1
    · exact PF_congr (fun x => by simp [hb1 x]) (PF_mono (fun i => by simp) P2)
    · exact Or.inl ⟨true, fun x => by simp [hb1 x]⟩
    · exact Or.inl ⟨false, fun x => by simp [hb1 x]⟩
    · exact PF_congr (fun x => by simp [hb1 x]) (PF_mono (fun i => by simp) P2)
  rcases P2 with ⟨b2, hb2⟩ | ⟨g2, o2, T2, hv2, hc2, hz2⟩
  · have P1 : PF h1 c1 := Or.inr ⟨g1, o1, T1, hv1, hc1, hz1⟩
    cases isAnd <;> cases b2
    · exact PF_congr (fun x => by simp [hb2 x]) (PF_mono (fun i => by simp) P1)
    · exact Or.inl ⟨true, fun x => by simp [hb2 x]⟩
    · exact Or.inl ⟨false, fun x => by simp [hb2 x]⟩
    · exact PF_congr (fun x => by simp [hb2 x]) (PF_mono (fun i => by simp) P1)
  obtain ⟨gs, o, T, hlen, hval, hcnt⟩ := comb isAnd g1 o1 g2 o2 T1 T2
  refine Or.inr ⟨gs, o, T, fun x => ?_, fun i => ?_, ?_⟩
  · rw [hval (List.ofFn x) (by simp), hv1, hv2]
  · rw [hcnt i.val i.isLt, Pi.add_apply]
    have := hc1 i
    have := hc2 i
    omega
  · have e : ∑ i, (c1 + c2) i = ∑ i, c1 i + ∑ i, c2 i := by simp [Finset.sum_add_distrib]
    rw [hlen, e]
    omega

theorem PF_closed (n : ℕ) : Closed (PF (n := n)) := by
  refine ⟨fun b c => Or.inl ⟨b, fun _ => rfl⟩, fun i => ?_, fun h1 c1 h2 c2 P1 P2 => ?_,
    fun h1 c1 h2 c2 P1 P2 => ?_⟩
  · refine Or.inr ⟨[], i.val, ⟨fun j g hj => by simp at hj, by simp, fun j hj => by simp at hj⟩, fun x => ?_,
      fun i' => ?_, ?_⟩
    · rw [val_input [] (by simp) i.isLt]
      simp [List.getD_eq_getElem?_getD]
    · by_cases h : i' = i
      · subst h; simp [pinsG]
      · have h2 : i.val ≠ i'.val := fun h3 => h (Fin.ext h3.symm)
        simp [pinsG, h2]
    · simp
  · exact PF_congr (fun x => by simp) (PF_tt true h1 c1 h2 c2 P1 P2)
  · exact PF_congr (fun x => by simp) (PF_tt false h1 c1 h2 c2 P1 P2)

theorem oneEach_len {n m : ℕ} (u : Fin n) (v : Fin m) :
    (PEqualNP.Represents.oneEach u v).length = n + m := by
  simp [PEqualNP.Represents.oneEach]

theorem oneEach_getD {n m : ℕ} (u : Fin n) (v : Fin m) (i : ℕ) :
    (PEqualNP.Represents.oneEach u v).getD i false = decide (i = u.val ∨ i = n + v.val) := by
  unfold PEqualNP.Represents.oneEach
  rcases Nat.lt_or_ge i n with h | h
  · have e1 : (List.ofFn (fun i : Fin n => decide (i = u)) ++
        List.ofFn (fun j : Fin m => decide (j = v))).getD i false = decide ((⟨i, h⟩ : Fin n) = u) := by
      rw [List.getD_append _ _ _ _ (by simpa using h)]
      simp [List.getD_eq_getElem?_getD, h]
    rw [e1]
    exact decide_eq_decide.mpr ⟨fun hh => Or.inl (by rw [← hh]), fun hh => by
      rcases hh with hh | hh
      · exact Fin.ext hh
      · omega⟩
  · rw [List.getD_append_right _ _ _ _ (by simpa using h)]
    simp only [List.length_ofFn]
    by_cases h2 : i - n < m
    · have e1 : (List.ofFn (fun j : Fin m => decide (j = v))).getD (i - n) false =
          decide ((⟨i - n, h2⟩ : Fin m) = v) := by
        simp [List.getD_eq_getElem?_getD, h2]
      rw [e1]
      exact decide_eq_decide.mpr ⟨fun hh => Or.inr (by rw [← hh]; simp; omega), fun hh => by
        rcases hh with hh | hh
        · have := u.isLt; omega
        · exact Fin.ext (by simp; omega)⟩
    · have e1 : (List.ofFn (fun j : Fin m => decide (j = v))).getD (i - n) false = false := by
        simp [List.getD_eq_getElem?_getD, h2]
      rw [e1]
      symm
      rw [decide_eq_false_iff_not]
      intro hh
      have := u.isLt
      have := v.isLt
      omega

theorem val_selfs {n : ℕ} {ρ : ℕ → Option Bool} {x : List Bool} (hx : x.length = n) (g : ℕ)
    (gs : List Gate) (hgs : AO n gs)
    (hρ : ∀ k v, ρ k = some v → k < g → k < n + gs.length → val (fun _ => none) gs x k = v) :
    ∀ k, k ≤ g → val ρ gs x k = val (fun _ => none) gs x k := by
  induction gs using List.reverseRecOn with
  | nil => intro k _; rfl
  | append_singleton gs gl ih =>
    have ih := ih (AO_init hgs) (fun k v h1 h2 h3 => by
      rw [← hρ k v h1 h2 (by simp; omega), val_lt hx h3])
    obtain ⟨a, b, ha, hb, hin, hop⟩ := AO_last hgs
    intro k hk
    rcases Nat.lt_trichotomy k (n + gs.length) with hlt | heq | hgt
    · rw [val_lt hx hlt, val_lt hx hlt]
      exact ih k hk
    · subst heq
      have hR : ∀ c, c < n + gs.length → R ρ gs x c = R (fun _ => none) gs x c := by
        intro c hc
        rw [R_none_eq]
        unfold R
        cases hρc : ρ c with
        | none => exact ih c (by omega)
        | some v =>
          have h5 := hρ c v hρc (by omega) (by simp; omega)
          rw [val_lt hx hc] at h5
          simp [h5]
      rw [val_top hx, val_top hx, hin]
      simp only [List.map_cons, List.map_nil]
      rw [hR a ha, hR b hb]
    · rw [val_ge hx (by simp; omega), val_ge hx (by simp; omega)]

theorem PF_bigor {n : ℕ} (hs : ℕ → (Fin n → Bool) → Bool) (cs : ℕ → Fin n → ℕ)
    (h0 : (Fin n → Bool) → Bool) (c0 : Fin n → ℕ) (P0 : PF h0 c0) (T : Finset ℕ) :
    (∀ g ∈ T, PF (hs g) (cs g)) →
      PF (fun z => h0 z || decide (∃ g, g ∈ T ∧ hs g z = true)) (c0 + ∑ g ∈ T, cs g) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    intro _
    refine PF_congr (fun z => by simp) (PF_mono (fun i => by simp) P0)
  | insert g T hg ih =>
    intro hT
    have h1 := ih (fun g' hg' => hT g' (Finset.mem_insert_of_mem hg'))
    have h2 := (PF_closed n).2.2.2 _ _ _ _ h1 (hT g (Finset.mem_insert_self g T))
    refine PF_congr (fun z => ?_) (PF_mono (fun i => ?_) h2)
    · apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      constructor
      · rintro ((h | ⟨g', hg', h⟩) | h)
        · exact Or.inl h
        · exact Or.inr ⟨g', Finset.mem_insert_of_mem hg', h⟩
        · exact Or.inr ⟨g, Finset.mem_insert_self g T, h⟩
      · rintro (h | ⟨g', hg', h⟩)
        · exact Or.inl (Or.inl h)
        · rcases Finset.mem_insert.mp hg' with rfl | h3
          · exact Or.inr h
          · exact Or.inl (Or.inr ⟨g', h3, h⟩)
    · rw [Finset.sum_insert hg]
      simp only [Pi.add_apply]
      omega

theorem list_ext_getD (l1 l2 : List Bool) (hl : l1.length = l2.length)
    (h : ∀ k, l1.getD k false = l2.getD k false) : l1 = l2 := by
  apply List.ext_getElem hl
  intro k h1 h2
  have h3 := h k
  simpa [List.getD_eq_getElem?_getD, h1, h2] using h3

theorem getD_ofFn {N : ℕ} (X : Fin N → Bool) (k : ℕ) (hk : k < N) :
    (List.ofFn X).getD k false = X ⟨k, hk⟩ := by
  simp [List.getD_eq_getElem?_getD, hk]

theorem getD_ofFn_ge {N : ℕ} (X : Fin N → Bool) (k : ℕ) (hk : N ≤ k) :
    (List.ofFn X).getD k false = false := by
  have h : ¬ k < N := by omega
  simp [List.getD_eq_getElem?_getD, h]

theorem wires_val (C : Circuit) (x : List Bool) (k : ℕ) :
    (C.wires x).getD k false = val (fun _ => none) C.gates x k := by
  unfold val
  rw [W_none C.gates C.output]

theorem R_lt {n : ℕ} {ρ : ℕ → Option Bool} {gs : List Gate} {g : Gate} {x : List Bool} (hx : x.length = n)
    {k : ℕ} (hk : k < n + gs.length) : R ρ (gs ++ [g]) x k = R ρ gs x k := by
  unfold R
  rw [val_lt hx hk]

theorem val_gate {n : ℕ} {ρ : ℕ → Option Bool} {x : List Bool} (hx : x.length = n) (gs : List Gate)
    (hgs : AO n gs) : ∀ (j : ℕ) (g : Gate), gs[j]? = some g →
      val ρ gs x (n + j) = g.op.eval (g.inputs.map fun a => R ρ gs x a) := by
  induction gs using List.reverseRecOn with
  | nil => intro j g hj; simp at hj
  | append_singleton gs gl ih =>
    have ih := ih (AO_init hgs)
    intro j g hj
    obtain ⟨hl, -⟩ := List.getElem?_eq_some_iff.mp hj
    have hl' : j < gs.length + 1 := by simpa using hl
    obtain ⟨a, b, ha, hb, hin, -⟩ := hgs j g hj
    rw [hin]
    simp only [List.map_cons, List.map_nil]
    rcases Nat.lt_or_ge j gs.length with h1 | h1
    · rw [List.getElem?_append_left h1] at hj
      rw [val_lt hx (by omega), ih j g hj, hin, R_lt hx (by omega), R_lt hx (by omega)]
      simp only [List.map_cons, List.map_nil]
    · have hjl : j = gs.length := by omega
      subst hjl
      simp at hj
      subst hj
      rw [val_top hx, hin]
      simp only [List.map_cons, List.map_nil]
      rw [R_lt hx ha, R_lt hx hb]

def gateOf (C : Circuit) (j : ℕ) : Gate := C.gates.getD j ⟨.or,[]⟩

theorem gate_spec {N : ℕ} (C : Circuit) (h : AO N C.gates) (j : ℕ) (hj : j < C.size) :
    ∃ a b, a < N+j ∧ b < N+j ∧ (gateOf C j).inputs = [a,b] ∧
      ((gateOf C j).op = .and ∨ (gateOf C j).op = .or) := by
  apply h j
  simp [gateOf,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (show j < C.gates.length from hj)]

def tally {M : ℕ} (N : ℕ) (C : Circuit) (F : Finset ℕ) (leaf : ℕ → Fin M → ℕ) (k : ℕ) : Fin M → ℕ :=
  if k < N then leaf k else
    let g := gateOf C (k-N)
    let a := g.inputs.getD 0 0
    let b := g.inputs.getD 1 0
    if _h : a < k ∧ b < k then
      (if a ∈ F then leaf a else tally N C F leaf a) +
      (if b ∈ F then leaf b else tally N C F leaf b)
    else 0
termination_by k
decreasing_by all_goals first | exact _h.1 | exact _h.2

def taken {M : ℕ} (N : ℕ) (C : Circuit) (F : Finset ℕ) (leaf : ℕ → Fin M → ℕ) (k : ℕ) :=
  if k ∈ F then leaf k else tally N C F leaf k

theorem tally_gate {M N : ℕ} (C : Circuit) (F : Finset ℕ) (leaf : ℕ → Fin M → ℕ) (j a b : ℕ)
    (ha : a < N+j) (hb : b < N+j) (hin : (gateOf C j).inputs = [a,b]) :
    tally N C F leaf (N+j) = taken N C F leaf a + taken N C F leaf b := by
  rw [tally]
  simp [Nat.not_lt_of_ge (Nat.le_add_right N j),hin,List.getD_eq_getElem?_getD,ha,hb,taken]

theorem tally_region {M N : ℕ} (C : Circuit) (hgs : AO N C.gates) (F : Finset ℕ)
    (leaf : ℕ → Fin M → ℕ) (input : (Fin M → Bool) → List Bool) (len : ∀ x, (input x).length=N)
    (ρ : (Fin M → Bool) → ℕ → Option Bool)
    (hin : ∀ k, k < N → PF (fun x => (input x).getD k false) (leaf k))
    (hc : ∀ k ∈ F, ∃ h : (Fin M → Bool) → Bool, PF h (leaf k) ∧ ∀ x, ρ x k = some (h x))
    (hn : ∀ k, k ∉ F → ∀ x, ρ x k = none) :
    ∀ k, k < N+C.size → PF (fun x => val (ρ x) C.gates (input x) k) (tally N C F leaf k) ∧
      PF (fun x => R (ρ x) C.gates (input x) k) (taken N C F leaf k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hlt
    have hp : PF (fun x => val (ρ x) C.gates (input x) k) (tally N C F leaf k) := by
      by_cases hlo : k < N
      · rw [tally,ite_eq_left hlo]
        exact PF_congr (fun x => (val_input C.gates (len x) hlo).symm) (hin k hlo)
      · let j := k-N
        have eq : N+j=k := by dsimp [j]; omega
        obtain ⟨a,b,ha,hb,hab,hop⟩ := gate_spec C hgs j (by omega)
        have pa := (ih a (by omega) (by omega)).2
        have pb := (ih b (by omega) (by omega)).2
        have he (x : Fin M → Bool) : val (ρ x) C.gates (input x) k =
            (gateOf C j).op.eval [R (ρ x) C.gates (input x) a,R (ρ x) C.gates (input x) b] := by
          rw [← eq,val_gate (len x) C.gates hgs j (gateOf C j) (by
            simp [gateOf,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (show j < C.gates.length by change j < C.size; omega)]),hab]
          rfl
        rw [← eq,tally_gate C F leaf j a b ha hb hab]
        rcases hop with hop | hop
        · exact PF_congr (fun x => by rw [eq,he,hop,eval_and]) ((PF_closed M).2.2.1 _ _ _ _ pa pb)
        · exact PF_congr (fun x => by rw [eq,he,hop,eval_or]) ((PF_closed M).2.2.2 _ _ _ _ pa pb)
    refine ⟨hp,?_⟩
    by_cases hk : k ∈ F
    · obtain ⟨H,pH,hh⟩ := hc k hk
      rw [taken,ite_eq_left hk]
      exact PF_congr (fun x => by simp [R,hh]) pH
    · rw [taken,ite_eq_right hk]
      exact PF_congr (fun x => by simp [R,hn k hk]) hp

theorem sum_gates (N : ℕ) (v r : ℕ → ℕ) (gs : List Gate)
    (h : ∀ j g, gs[j]? = some g → v (N+j) = (g.inputs.map r).sum) :
    ∑ j ∈ Finset.range gs.length, v (N+j) = ((pinsG gs).map r).sum := by
  induction gs using List.reverseRecOn with
  | nil => simp [pinsG]
  | append_singleton gs g ih =>
    have h1 := ih (fun j g' hj => h j g' (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hj).1]; exact hj))
    have h2 := h gs.length g (by simp)
    simp only [List.length_append,List.length_singleton,Finset.sum_range_succ,pinsG_snoc,
      List.map_append,List.sum_append,h1,h2]

theorem source_budget {M N : ℕ} (C : Circuit) (hao : AO N C.gates) (o : ℕ) (ho : o < N+C.size)
    (F : Finset ℕ) (hF : ∀ k ∈ F, N ≤ k ∧ k < N+C.size)
    (once : ∀ k, N ≤ k → k ∉ F → (pinsG C.gates ++ [o]).count k ≤ 1)
    (leaf : ℕ → Fin M → ℕ) (a : Fin M) :
    (taken N C F leaf o + ∑ k ∈ F, tally N C F leaf k) a ≤
      ((pinsG C.gates ++ [o]).map (fun k => leaf k a)).sum := by
  classical
  let p := pinsG C.gates ++ [o]
  let v := fun k => tally N C F leaf k a
  let r := fun k => taken N C F leaf k a
  let T := (Finset.Ico N (N+C.size)) \ F
  let internal := fun k => if k ∈ T then v k else 0
  have geq : ∑ j ∈ Finset.range C.size, v (N+j) = ((pinsG C.gates).map r).sum := by
    apply sum_gates
    intro j g hg
    have hj := (List.getElem?_eq_some_iff.mp hg).1
    have eq : gateOf C j = g := by simp [gateOf,List.getD_eq_getElem?_getD,hg]
    obtain ⟨i,l,hi,hl,hin,-⟩ := gate_spec C hao j hj
    dsimp only [v]
    rw [tally_gate C F leaf j i l hi hl hin,← eq,hin]
    simp [r]
  have tot : (p.map r).sum = ∑ k ∈ Finset.Ico N (N+C.size), v k + r o := by
    rw [Finset.sum_Ico_eq_sum_range]
    simp [p,add_comm,geq]
  have src : (p.map r).sum ≤ (p.map (fun k => leaf k a)).sum + (p.map internal).sum := by
    rw [← List.sum_map_add]
    apply List.sum_le_sum
    intro k hk
    by_cases hkF : k ∈ F
    · simp [r,taken,hkF]
    · by_cases hlow : k < N
      · simp only [r,taken,ite_eq_right hkF]
        rw [tally,ite_eq_left hlow]
        omega
      · have hlt : k < N+C.size := by
          rcases List.mem_append.mp hk with h | h
          · exact pinsG_lt _ hao k h
          · exact List.mem_singleton.mp h ▸ ho
        have hkT : k ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_Ico.mpr ⟨by omega,hlt⟩,hkF⟩
        simp [r,taken,hkF,internal,hkT,v]
  have used : (p.map internal).sum ≤ ∑ k ∈ T, v k := by
    rw [Finset.sum_list_map_count]
    calc ∑ k ∈ p.toFinset, p.count k • internal k ≤ ∑ k ∈ p.toFinset, (if k ∈ T then v k else 0) := by
          refine Finset.sum_le_sum (fun k _ => ?_)
          by_cases hm : k ∈ T
          · obtain ⟨hi,hf⟩ := Finset.mem_sdiff.mp hm
            have h1 := once k (Finset.mem_Ico.mp hi).1 hf
            change p.count k ≤ 1 at h1
            simpa [internal,hm,smul_eq_mul] using Nat.mul_le_mul_right (v k) h1
          · simp [internal,hm]
      _ ≤ _ := by
        rw [← Finset.sum_filter]
        exact Finset.sum_le_sum_of_subset (fun k hk => (Finset.mem_filter.mp hk).2)
  have sub : F ⊆ Finset.Ico N (N+C.size) := fun k hk => Finset.mem_Ico.mpr (hF k hk)
  have part := Finset.sum_sdiff sub (f := v)
  change (∑ k ∈ T, v k) + _ = _ at part
  change (taken N C F leaf o + ∑ k ∈ F, tally N C F leaf k) a ≤ (p.map _).sum
  simp only [Pi.add_apply,Finset.sum_apply]
  change r o + ∑ k ∈ F, v k ≤ _
  omega

def marked (N : ℕ) (forks : Finset ℕ) (s : ℕ) (gs : List Gate) : List Bool :=
  gs.foldl (fun (w : List Bool) g => w ++ [decide (w.length-N ∉ forks) &&
    g.inputs.any (fun u => w.getD u false)]) (List.ofFn (fun u : Fin N => decide (u.val=s)))

theorem mark_snoc (N : ℕ) (F : Finset ℕ) (s : ℕ) (gs : List Gate) (g : Gate) :
    marked N F s (gs++[g]) = marked N F s gs ++ [decide ((marked N F s gs).length-N ∉ F) &&
      g.inputs.any (fun u => (marked N F s gs).getD u false)] := by simp [marked,List.foldl_append]

theorem mark_len (N : ℕ) (F : Finset ℕ) (s : ℕ) (gs : List Gate) :
    (marked N F s gs).length = N+gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [marked]
  | append_singleton gs g ih => rw [mark_snoc]; simp [ih]; omega

theorem mark_agree {N s : ℕ} (forks : Finset ℕ) (ρ : ℕ → Option Bool)
    (cut : ∀ j ∈ forks, ρ (N+j) ≠ none) (X Y : List Bool) (hx : X.length=N) (hy : Y.length=N)
    (he : ∀ k, k ≠ s → X.getD k false = Y.getD k false) (gs : List Gate) (hao : AO N gs) :
    ∀ k, k < N+gs.length → (marked N forks s gs).getD k false = false → R ρ gs X k = R ρ gs Y k := by
  induction gs using List.reverseRecOn with
  | nil =>
    intro k hk hm
    have hlt : k < N := by simpa using hk
    have ne : k ≠ s := by
      simpa only [marked,List.foldl_nil,getD_ofFn _ _ hlt,decide_eq_false_iff_not] using hm
    simp only [R,val,W,List.foldl_nil,he k ne]
  | append_singleton gs g ih =>
    intro k hk hm
    by_cases lt : k < N+gs.length
    · rw [R_lt hx lt,R_lt hy lt]
      apply ih (AO_init hao) k lt
      rwa [mark_snoc,List.getD_append _ _ _ _ (by rw [mark_len]; exact lt)] at hm
    · have eq : k=N+gs.length := by simp at hk; omega
      subst k
      rw [mark_snoc,List.getD_append_right _ _ _ _ (by rw [mark_len]),mark_len] at hm
      simp only [Nat.sub_self,List.getD_cons_zero,Nat.add_sub_cancel_left] at hm
      by_cases hf : gs.length ∈ forks
      · have h := cut _ hf
        unfold R
        cases e : ρ (N+gs.length) <;> simp_all
      · have hany : g.inputs.any (fun u => (marked N forks s gs).getD u false) = false := by simpa [hf] using hm
        unfold R
        rw [val_top hx,val_top hy]
        congr 2
        apply List.map_congr_left
        intro a ha
        obtain ⟨i,j,hi,hj,hin,-⟩ := AO_last hao
        have hlt : a < N+gs.length := by rw [hin] at ha; simp at ha; rcases ha with rfl | rfl <;> assumption
        exact ih (AO_init hao) a hlt (by simpa using (List.any_eq_false.mp hany a ha))

def clamp (N : ℕ) (F : Finset ℕ) (σ : ℕ → Bool) (k : ℕ) : Option Bool :=
  if N ≤ k ∧ k-N ∈ F then some (σ (k-N)) else none

def alarm (N : ℕ) (C : Circuit) (F : Finset ℕ) (σ : ℕ → Bool) (X : List Bool) :=
  R (clamp N F σ) C.gates X C.output ||
    decide (∃ j ∈ F, σ j = false ∧ val (clamp N F σ) C.gates X (N+j) = true)

theorem alarm_erase {N s : ℕ} (C : Circuit) (hao : AO N C.gates) (ho : C.output < N+C.size)
    (F : Finset ℕ) (hF : ∀ j ∈ F, j < C.size) (σ : ℕ → Bool) (X Y : List Bool)
    (hx : X.length=N) (hy : Y.length=N) (he : ∀ k, k ≠ s → X.getD k false = Y.getD k false)
    (hm : (marked N F s C.gates).getD C.output false = false)
    (hroot : ∀ j ∈ F, σ j = false → (gateOf C j).inputs.any (fun u => (marked N F s C.gates).getD u false) = false) :
    alarm N C F σ X = alarm N C F σ Y := by
  have agree := mark_agree F (clamp N F σ) (fun j hj => by simp [clamp,hj]) X Y hx hy he C.gates hao
  unfold alarm
  rw [agree _ ho hm]
  congr 1
  apply decide_eq_decide.mpr
  have fixed (j : ℕ) (hj : j ∈ F) (hh : σ j = false) : val (clamp N F σ) C.gates X (N+j) =
      val (clamp N F σ) C.gates Y (N+j) := by
    have hget : C.gates[j]? = some (gateOf C j) := by
      simp [gateOf,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (show j < C.gates.length from hF _ hj)]
    rw [val_gate hx _ hao _ _ hget,val_gate hy _ hao _ _ hget]
    congr 1
    apply List.map_congr_left
    intro a ha
    have hlt := pinsG_lt C.gates hao a (by
      exact List.mem_flatMap.mpr ⟨_,List.mem_of_getElem? hget,ha⟩)
    exact agree a hlt (by simpa using (List.any_eq_false.mp (hroot j hj hh) a ha))
  constructor <;> rintro ⟨j,hj,hh,hv⟩
  · exact ⟨j,hj,hh,(fixed j hj hh) ▸ hv⟩
  · exact ⟨j,hj,hh,(fixed j hj hh).symm ▸ hv⟩

theorem alarm_true {N : ℕ} (C : Circuit) (hao : AO N C.gates) (ho : C.output < N+C.size)
    (F : Finset ℕ) (σ : ℕ → Bool) (X : List Bool) (hx : X.length=N) (he : C.eval X = true) :
    alarm N C F σ X = true := by
  by_contra! neg
  have hneg : alarm N C F σ X = false := by simpa using neg
  unfold alarm at hneg
  obtain ⟨hout,hn⟩ := Bool.or_eq_false_iff.mp hneg
  have no := of_decide_eq_false hn
  have mono (k : ℕ) : k < N+C.size → val (fun _ => none) C.gates X k = true →
      R (clamp N F σ) C.gates X k = true := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk hv
      have hc : val (clamp N F σ) C.gates X k = true := by
        by_cases hlow : k < N
        · rwa [val_input _ hx hlow,← val_input (ρ := fun _ => none) C.gates hx hlow]
        · let j := k-N
          have eq : N+j=k := by dsimp [j]; omega
          have hj : j < C.gates.length := by change j < C.size; omega
          have get : C.gates[j]? = some (gateOf C j) := by simp [gateOf,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj]
          obtain ⟨a,b,ha,hb,hab,hop⟩ := gate_spec C hao j hj
          have ia := ih a (by omega) (by omega)
          have ib := ih b (by omega) (by omega)
          rw [← eq,val_gate hx _ hao _ _ get,hab] at hv ⊢
          simp only [List.map_cons,List.map_nil,R_none_eq] at hv ⊢
          rcases hop with op | op
          · rw [op,eval_and,Bool.and_eq_true] at hv ⊢
            exact ⟨ia hv.1,ib hv.2⟩
          · rw [op,eval_or,Bool.or_eq_true] at hv ⊢
            exact Or.imp ia ib hv
      unfold R clamp
      split
      · rename_i h
        have eq : N+(k-N)=k := by omega
        cases e : σ (k-N) with
        | false => exact (no ⟨_,h.2,e,by rwa [eq]⟩).elim
        | true => rfl
      · exact hc
  have hv : val (fun _ => none) C.gates X C.output = true := by rw [← R_none_eq,R_none,he]
  exact Bool.noConfusion ((mono _ ho hv).symm.trans hout)

theorem alarm_self {N : ℕ} (C : Circuit) (hao : AO N C.gates) (ho : C.output < N+C.size)
    (F : Finset ℕ) (hF : ∀ j ∈ F, j < C.size) (σ : ℕ → Bool) (X : List Bool) (hx : X.length=N)
    (hs : ∀ j ∈ F, σ j = val (fun _ => none) C.gates X (N+j)) (he : C.eval X = false) :
    alarm N C F σ X = false := by
  have same := val_selfs (ρ := clamp N F σ) hx (N+C.size) C.gates hao (fun k v hv _ _ => by
    unfold clamp at hv
    split at hv
    · rename_i h
      have eq : N+(k-N)=k := by omega
      simpa only [Option.some.injEq,hs _ h.2,eq] using hv
    · contradiction)
  have eout : val (fun _ => none) C.gates X C.output = false := by rw [← R_none_eq,R_none,he]
  have rd : R (clamp N F σ) C.gates X C.output = false := by
    unfold R clamp
    split
    · rename_i h
      have eq : N+(C.output-N)=C.output := by omega
      simpa only [Option.getD_some,hs _ h.2,eq] using eout
    · exact (same _ ho.le).trans eout
  simp only [alarm,rd,Bool.false_or,decide_eq_false_iff_not]
  rintro ⟨j,hj,hsj,hv⟩
  have hlt := hF j hj
  rw [same _ (by omega),← hs j hj,hsj] at hv
  contradiction

def bank (n : ℕ) (flip : Bool) (i : ℕ) := if flip then n+i else i

def sourceWire {n s : ℕ} (flip : Bool) (a : Fin (n+2*s)) :=
  if a.val < n then bank n flip a.val else n+n+(a.val-n)

theorem source_inj (n s : ℕ) (flip : Bool) : Function.Injective (sourceWire (n := n) (s := s) flip) := by
  intro a b eq
  apply Fin.ext
  cases flip <;> simp only [sourceWire,bank,Bool.false_eq_true,ite_false,ite_true] at eq <;>
    split at eq <;> split at eq <;> omega

def enabled {n s : ℕ} (F : Finset ℕ) (a : Fin (n+2*s)) := a.val < n ∨ a.val-n ∈ F ∧ a.val-n < s

def chargeAt (n s : ℕ) (flip : Bool) (F : Finset ℕ) (k : ℕ) (a : Fin (n+2*s)) : ℕ :=
  if a.val < n ∨ a.val-n ∈ F ∧ a.val-n < s then (if sourceWire flip a = k then 1 else 0) else 0

noncomputable def sourceBit (n s : ℕ) (flip : Bool) (F : Finset ℕ) (k : ℕ) (z : Fin (n+2*s) → Bool) : Bool := by
  classical
  exact if h : ∃ a : Fin (n+2*s), enabled F a ∧ sourceWire flip a = k then z h.choose else false

theorem source_at {n s : ℕ} (flip : Bool) (F : Finset ℕ) (a : Fin (n+2*s)) (ha : enabled F a) (z : Fin (n+2*s) → Bool) :
    sourceBit n s flip F (sourceWire flip a) z = z a := by
  classical
  unfold sourceBit
  split
  · rename_i h
    rw [source_inj n s flip h.choose_spec.2]
  · rename_i h
    exact (h ⟨a,ha,rfl⟩).elim

theorem source_pf (n s : ℕ) (flip : Bool) (F : Finset ℕ) (k : ℕ) :
    PF (sourceBit n s flip F k) (chargeAt n s flip F k) := by
  classical
  by_cases ex : ∃ a : Fin (n+2*s), enabled F a ∧ sourceWire flip a = k
  · obtain ⟨a,ha,rfl⟩ := ex
    have eq : chargeAt n s flip F (sourceWire flip a) = Pi.single a 1 := by
      funext b
      by_cases h : b=a
      · subst b
        change a.val < n ∨ a.val-n ∈ F ∧ a.val-n < s at ha
        simp [chargeAt,ha]
      · have hne : sourceWire flip b ≠ sourceWire flip a := fun he => h (source_inj n s flip he)
        simp [chargeAt,hne,h]
    rw [eq]
    exact PF_congr (fun z => (source_at flip F a ha z).symm) ((PF_closed _).2.1 a)
  · exact Or.inl ⟨false,fun z => by simp [sourceBit,ex]⟩

theorem source_sum (n s : ℕ) (flip : Bool) (F : Finset ℕ) (p : List ℕ) (a : Fin (n+2*s)) :
    (p.map (fun k => chargeAt n s flip F k a)).sum =
      if a.val < n ∨ a.val-n ∈ F ∧ a.val-n < s then p.count (sourceWire flip a) else 0 := by
  induction p with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,ih,List.count_cons]
    by_cases he : a.val < n ∨ a.val-n ∈ F ∧ a.val-n < s <;> by_cases hx : sourceWire flip a = x <;>
      simp only [chargeAt,he,hx,ite_true,ite_false,beq_iff_eq,beq_self_eq_true,zero_add,add_zero] <;> grind

def guardCount (n s j : ℕ) (a : Fin (n+2*s)) : ℕ := if a.val=n+s+j then 1 else 0

def guardBit (n s j : ℕ) (z : Fin (n+2*s) → Bool) := (List.ofFn z).getD (n+s+j) false

theorem guard_pf (n s j : ℕ) (hj : j < s) : PF (guardBit n s j) (guardCount n s j) := by
  let a : Fin (n+2*s) := ⟨n+s+j,by omega⟩
  have eq : guardCount n s j = Pi.single a 1 := by
    funext b
    by_cases h : b=a
    · subst b; simp [guardCount,a]
    · have ne : b.val ≠ n+s+j := fun he => h (Fin.ext he)
      simp [guardCount,ne,h]
  rw [eq]
  exact PF_congr (fun z => (getD_ofFn z _ a.isLt).symm) ((PF_closed _).2.1 a)

noncomputable def inputBits (n s : ℕ) (flip : Bool) (F : Finset ℕ) (z : Fin (n+2*s) → Bool) :=
  List.ofFn (fun a : Fin (n+n) => sourceBit n s flip F a.val z)

def lifted (N : ℕ) (F : Finset ℕ) := F.image (fun j => N+j)

theorem mem_lifted (N k : ℕ) (F : Finset ℕ) : k ∈ lifted N F ↔ N ≤ k ∧ k-N ∈ F := by
  simp only [lifted,Finset.mem_image]
  constructor
  · rintro ⟨j,hj,rfl⟩
    simpa using hj
  · rintro ⟨hn,hj⟩
    exact ⟨_,hj,by omega⟩

noncomputable def symbolRho (n s : ℕ) (flip : Bool) (F : Finset ℕ) (z : Fin (n+2*s) → Bool) (k : ℕ) :=
  if k ∈ lifted (n+n) F then some (sourceBit n s flip F k z) else none

noncomputable def testTree (n : ℕ) (C : Circuit) (flip : Bool) (F : Finset ℕ) (z : Fin (n+2*C.size) → Bool) :=
  R (symbolRho n C.size flip F z) C.gates (inputBits n C.size flip F z) C.output ||
    decide (∃ j ∈ F, (guardBit n C.size j z &&
      val (symbolRho n C.size flip F z) C.gates (inputBits n C.size flip F z) (n+n+j)) = true)

theorem test_pf {n : ℕ} (C : Circuit) (hao : AO (n+n) C.gates) (ho : C.output < n+n+C.size)
    (flip : Bool) (F : Finset ℕ) (hF : ∀ j ∈ F, j < C.size)
    (once : ∀ k, n+n ≤ k → k ∉ lifted (n+n) F → (pinsG C.gates ++ [C.output]).count k ≤ 1) :
    ∃ c, PF (testTree n C flip F) c ∧ ∀ a : Fin (n+2*C.size), c a ≤
      (if a.val < n ∨ a.val-n ∈ F ∧ a.val-n < C.size then
        (pinsG C.gates ++ [C.output]).count (sourceWire flip a) else 0) +
        ∑ j ∈ F, guardCount n C.size j a := by
  classical
  let N := n+n
  let s := C.size
  let G := lifted N F
  let leaf := chargeAt n s flip F
  let ρ := symbolRho n s flip F
  let inp := inputBits n s flip F
  have hG (k : ℕ) (hk : k ∈ G) : N ≤ k ∧ k < N+C.size := by
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hk
    have := hF j hj
    omega
  have reg := tally_region C hao G leaf inp (fun _ => List.length_ofFn) ρ
    (fun k hk => PF_congr (fun z => (getD_ofFn _ k hk).symm) (source_pf n s flip F k))
    (fun k hk => ⟨_,source_pf n s flip F k,fun _ => by apply ite_eq_left; exact hk⟩)
    (fun k hk _ => by apply ite_eq_right; exact hk)
  have root := (reg _ ho).2
  let costs := fun j => guardCount n s j + tally N C G leaf (N+j)
  have gates : ∀ j ∈ F, PF (fun z => guardBit n s j z && val (ρ z) C.gates (inp z) (N+j)) (costs j) := by
    intro j hj
    have lt := hF j hj
    exact (PF_closed _).2.2.1 _ _ _ _ (guard_pf n s j lt) (reg _ (by omega)).1
  have pf := PF_bigor _ _ _ _ root F gates
  refine ⟨_,pf,fun a => ?_⟩
  have h := source_budget C hao C.output ho G hG once leaf a
  simp only [Pi.add_apply,Finset.sum_apply,costs,Finset.sum_add_distrib] at h ⊢
  rw [show G = F.image (fun j => N+j) from rfl,Finset.sum_image (fun x _ y _ h => by omega)] at h
  rw [show leaf = chargeAt n s flip F from rfl,source_sum] at h
  change taken N C G leaf C.output a + ((∑ j ∈ F, guardCount n s j a) +
    ∑ j ∈ F, tally N C G leaf (N+j) a) ≤ _
  dsimp only [G,leaf,N,s,lifted] at h ⊢
  omega

def encoding (s : ℕ) (S : Finset ℕ) (a : Fin (2*s)) :=
  if a.val < s then decide (a.val ∈ S) else decide (a.val-s ∉ S)

def packed {n : ℕ} (s : ℕ) (i : Fin n) (S : Finset ℕ) (a : Fin (n+2*s)) :=
  if h : a.val < n then decide (a.val=i.val) else encoding s S ⟨a.val-n,by omega⟩

theorem packed_list {n : ℕ} (s : ℕ) (i : Fin n) (S : Finset ℕ) :
    List.ofFn (packed s i S) = List.ofFn (fun u : Fin n => decide (u=i)) ++ List.ofFn (encoding s S) := by
  apply list_ext_getD
  · simp
  · intro k
    by_cases hk : k < n
    · rw [getD_ofFn _ _ (by omega), List.getD_append _ _ _ _ (by simpa using hk),getD_ofFn _ _ hk]
      simp [packed,hk,Fin.ext_iff]
    · rw [List.getD_append_right _ _ _ _ (by simpa using (show n ≤ k by omega)),List.length_ofFn]
      by_cases hall : k < n+2*s
      · rw [getD_ofFn _ _ hall,getD_ofFn _ _ (by omega)]
        simp [packed,hk]
      · rw [getD_ofFn_ge _ _ (by omega),getD_ofFn_ge _ _ (by omega)]

theorem packed_input {n s : ℕ} (flip : Bool) (F S : Finset ℕ) (i : Fin n) (k : ℕ) :
    (inputBits n s flip F (packed s i S)).getD k false = decide (k = bank n flip i.val) := by
  classical
  by_cases hlt : k < n+n
  · rw [inputBits,getD_ofFn _ _ hlt]
    change sourceBit n s flip F k (packed s i S) = _
    by_cases h : ∃ a : Fin (n+2*s), enabled F a ∧ sourceWire flip a = k
    · obtain ⟨a,ha,eq⟩ := h
      rw [← eq,source_at flip F a ha]
      have hlo : a.val < n := by
        by_contra! hn
        simp [sourceWire, Nat.not_lt_of_ge hn] at eq
        omega
      simp only [packed,hlo,↓reduceDIte,sourceWire]
      cases flip <;> simp [bank]
    · simp only [sourceBit,dite_eq_right h]
      symm
      apply decide_eq_false
      rintro rfl
      exact h ⟨⟨i.val,by omega⟩,Or.inl i.isLt,by simp [sourceWire,i.isLt]⟩
  · rw [inputBits,getD_ofFn_ge _ k (by omega)]
    symm
    apply decide_eq_false
    have hil := i.isLt
    cases flip <;> simp only [bank,Bool.false_eq_true,ite_false,ite_true] <;> omega

theorem test_packed {n : ℕ} (C : Circuit) (flip : Bool) (F S : Finset ℕ) (hf : ∀ j ∈ F, j < C.size) (i : Fin n) :
    testTree n C flip F (packed C.size i S) =
      alarm (n+n) C F (fun j => decide (j ∈ S)) (inputBits n C.size flip F (packed C.size i S)) := by
  let z := packed C.size i S
  have eq : symbolRho n C.size flip F z = clamp (n+n) F (fun j => decide (j ∈ S)) := by
    funext k
    by_cases hk : k ∈ lifted (n+n) F
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hk
      have lt := hf j hj
      let a : Fin (n+2*C.size) := ⟨n+j,by omega⟩
      have ha : enabled F a := by simp [enabled,a,hj,lt]
      have hw : sourceWire flip a = n+n+j := by simp [sourceWire,a]
      have key := source_at flip F a ha z
      rw [hw] at key
      simp only [symbolRho,hk,ite_true,clamp,Nat.le_add_right,Nat.add_sub_cancel_left,hj,and_self]
      rw [key]
      simp [z,packed,a,encoding,lt]
    · have hn := (mem_lifted _ _ _).not.mp hk
      simp [symbolRho,hk,clamp,hn]
  unfold testTree alarm
  simp only [show packed C.size i S = z from rfl,eq]
  congr 1
  apply decide_eq_decide.mpr
  have guard (j : ℕ) (hj : j ∈ F) : guardBit n C.size j z = decide (j ∉ S) := by
    have lt := hf j hj
    rw [guardBit,getD_ofFn _ _ (by omega)]
    simp [z,packed,encoding,Nat.not_lt_of_ge (show n ≤ n+C.size+j by omega),
      show n+C.size+j-n=C.size+j by omega,show ¬ C.size+j < C.size by omega]
  simp only [Bool.and_eq_true,decide_eq_false_iff_not]
  constructor <;> rintro ⟨j,hj,hg,hv⟩
  · rw [guard j hj,decide_eq_true_eq] at hg
    exact ⟨j,hj,hg,hv⟩
  · exact ⟨j,hj,by rw [guard j hj,decide_eq_true_eq]; exact hg,hv⟩

theorem covered_eval {n : ℕ} (C : Circuit) (hao : AO (n+n) C.gates) (ho : C.output < n+n+C.size)
    (hr : PEqualNP.Represents.Represents (fun i j : Fin n => decide (i ≠ j)) C)
    (F : Finset ℕ) (hf : ∀ j ∈ F, j < C.size) (flip : Bool) (i k : Fin n)
    (S : Finset ℕ) (hs : ∀ j ∈ F, decide (j ∈ S) = val (fun _ => none) C.gates (PEqualNP.Represents.oneEach k k) (n+n+j))
    (hm : (marked (n+n) F (bank n (!flip) k.val) C.gates).getD C.output false = false)
    (hg : ∀ j ∈ F, j ∉ S → (gateOf C j).inputs.any (fun a =>
      (marked (n+n) F (bank n (!flip) k.val) C.gates).getD a false) = false) :
    testTree n C flip F (packed C.size i S) = decide (i ≠ k) := by
  let X := if flip then PEqualNP.Represents.oneEach k i else PEqualNP.Represents.oneEach i k
  have hx : X.length = n+n := by cases flip <;> simp [X,oneEach_len]
  let Y := inputBits n C.size flip F (packed C.size i S)
  have he (a : ℕ) (h : a ≠ bank n (!flip) k.val) : X.getD a false = Y.getD a false := by
    rw [show Y.getD a false = _ from packed_input flip F S i a]
    cases flip <;> simp only [X,bank,Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_true,ite_false,oneEach_getD] at h ⊢ <;> simp [h]
  have eq := alarm_erase C hao ho F hf (fun j => decide (j ∈ S)) X Y hx List.length_ofFn he hm
    (fun j hj h => hg j hj (of_decide_eq_false h))
  rw [test_packed C flip F S hf i,← eq]
  by_cases ik : i=k
  · subst k
    have ex : X = PEqualNP.Represents.oneEach i i := by simp [X]
    rw [decide_eq_false (by simp : ¬ i ≠ i)]
    apply alarm_self C hao ho F hf _ _ hx
    · simpa only [ex] using hs
    · rw [ex,hr]; simp
  · rw [decide_eq_true ik]
    apply alarm_true C hao ho F _ _ hx
    cases flip
    · exact (hr i k).trans (decide_eq_true ik)
    · exact (hr k i).trans (decide_eq_true (Ne.symm ik))

theorem row_cost {n s : ℕ} (p : List ℕ) (flip : Bool) (F : Finset ℕ) (i : Fin n) :
    let a : Fin (n+2*s) := ⟨i.val,by omega⟩
    (if a.val < n ∨ a.val-n ∈ F ∧ a.val-n < s then p.count (sourceWire flip a) else 0) +
      ∑ j ∈ F, guardCount n s j a = p.count (bank n flip i.val) := by
  intro a
  have h : a.val < n := i.isLt
  have ne (j : ℕ) : a.val ≠ n+s+j := by omega
  simp [h,sourceWire,guardCount,ne,a]

theorem bank_cost (n s : ℕ) (p : List ℕ) (flip : Bool) (F : Finset ℕ)
    (hf : F ⊆ Finset.range s) (hs : ∀ j ∈ F, 1 ≤ p.count (n+n+j))
    (c : Fin (n+2*s) → ℕ)
    (hc : ∀ a : Fin (n+2*s), c a ≤
      (if a.val < n ∨ a.val-n ∈ F ∧ a.val-n < s then p.count (sourceWire flip a) else 0) +
        ∑ j ∈ F, guardCount n s j a) :
    ∑ a : Fin (2*s), c ⟨n+a.val,Nat.add_lt_add_left a.isLt n⟩ ≤
      (∑ j ∈ Finset.range s, (p.count (n+n+j)-1)) + 2*F.card := by
  classical
  let v := fun a : ℕ => if a ∈ F then p.count (n+n+a) else 0
  let g := fun a : ℕ => if a ∈ F then 1 else 0
  have h (a : Fin (2*s)) : c ⟨n+a.val,Nat.add_lt_add_left a.isLt n⟩ ≤ v a.val +
      (if s ≤ a.val then g (a.val-s) else 0) := by
    have h1 := hc ⟨n+a.val,Nat.add_lt_add_left a.isLt n⟩
    simp only [Nat.not_lt_of_ge (Nat.le_add_right n _),false_or,Nat.add_sub_cancel_left,
      sourceWire,ite_false,guardCount] at h1
    have hg : (∑ j ∈ F, if n+a.val=n+s+j then 1 else 0) = (if s ≤ a.val then g (a.val-s) else 0) := by
      by_cases hlow : s ≤ a.val
      · have he (j : ℕ) : n+a.val=n+s+j ↔ a.val-s=j := by omega
        simp [he,hlow,g]
      · have he (j : ℕ) : n+a.val ≠ n+s+j := by omega
        simp [he,hlow]
    rw [hg] at h1
    by_cases ha : a.val ∈ F
    · simpa only [ha,true_and,Finset.mem_range.mp (hf ha),ite_true,v] using h1
    · simpa only [ha,false_and,ite_false,v] using h1
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun a _ => h a)
  rw [Fin.sum_univ_eq_sum_range (fun a => v a + if s ≤ a then g (a-s) else 0)] at hsum
  rw [show Finset.range (2*s) = Finset.range (s+s) from congrArg Finset.range (two_mul _),Finset.sum_range_add] at hsum
  have left : (∑ a ∈ Finset.range s, (v a + if s ≤ a then g (a-s) else 0)) = ∑ a ∈ F, p.count (n+n+a) := by
    calc _ = ∑ a ∈ Finset.range s, v a := Finset.sum_congr rfl (fun a ha => by simp [Nat.not_le_of_gt (Finset.mem_range.mp ha)])
      _ = _ := by
        simp only [v,← Finset.sum_filter]
        congr 1
        ext a
        exact ⟨fun hh => (Finset.mem_filter.mp hh).2,fun hh => Finset.mem_filter.mpr ⟨hf hh,hh⟩⟩
  have right : (∑ a ∈ Finset.range s, (v (s+a) + if s ≤ s+a then g (s+a-s) else 0)) = F.card := by
    have hh (a : ℕ) : s+a ∉ F := fun h => by have := Finset.mem_range.mp (hf h); omega
    simp only [v,hh,ite_false,Nat.le_add_right,ite_true,Nat.add_sub_cancel_left,zero_add,g,← Finset.card_filter]
    congr 1
    ext a
    exact ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨hf h,h⟩⟩
  rw [left,right] at hsum
  have eq : (∑ a ∈ F, p.count (n+n+a)) = (∑ a ∈ F, (p.count (n+n+a)-1)) + F.card := by
    rw [Finset.card_eq_sum_ones (s := F),← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun a ha => by have := hs a ha; omega)
  have le := Finset.sum_le_sum_of_subset (f := fun a => p.count (n+n+a)-1) hf
  omega

theorem erase_bank {n : ℕ} (C : Circuit) (hC : PEqualNP.TopForm.IsAO2 (n+n) C) (ho : C.output < n+n+C.size)
    (hr : PEqualNP.Represents.Represents (fun i j : Fin n => decide (i ≠ j)) C)
    (F : Finset ℕ) (hF : F = (Finset.range C.size).filter (fun j => 2 ≤ (pinsG C.gates ++ [C.output]).count (n+n+j)))
    (sig : Fin n → Finset ℕ) (hsig : ∀ k, sig k = F.filter (fun j => (C.wires (PEqualNP.Represents.oneEach k k)).getD (n+n+j) false = true))
    (flip : Bool) (B : Finset (Fin n)) (hB : 2 ≤ B.card)
    (hm : ∀ k ∈ B, (marked (n+n) F (bank n (!flip) k.val) C.gates).getD C.output false = false)
    (hown : ∀ k ∈ B, ∀ j ∈ F, j ∉ sig k → (gateOf C j).inputs.any (fun a =>
      (marked (n+n) F (bank n (!flip) k.val) C.gates).getD a false) = false) :
    ∃ (D : Circuit) (enc : Fin n → Fin (2*C.size) → Bool),
      PEqualNP.TopForm.IsAO2 (n+2*C.size) D ∧ D.output < n+2*C.size+D.size ∧
      (∀ j : Fin D.size, (pinsG D.gates ++ [D.output]).count (n+2*C.size+j.val) = 1) ∧
      (∀ i : Fin n, (pinsG D.gates ++ [D.output]).count i.val ≤ (pinsG C.gates ++ [C.output]).count (bank n flip i.val)) ∧
      (∑ a : Fin (2*C.size), (pinsG D.gates ++ [D.output]).count (n+a.val)) ≤
        (∑ j ∈ Finset.range C.size, ((pinsG C.gates ++ [C.output]).count (n+n+j)-1)) + 2*F.card ∧
      ∀ i : Fin n, ∀ k ∈ B, D.eval (List.ofFn (fun u : Fin n => decide (u=i)) ++ List.ofFn (enc k)) = decide (i ≠ k) := by
  classical
  have hf (j : ℕ) : j ∈ F ↔ j < C.size ∧ 2 ≤ (pinsG C.gates ++ [C.output]).count (n+n+j) := by
    rw [hF,Finset.mem_filter,Finset.mem_range]
  have lt := fun j (hj : j ∈ F) => ((hf j).mp hj).1
  have one (k : ℕ) (hk : n+n ≤ k) (hn : k ∉ lifted (n+n) F) : (pinsG C.gates ++ [C.output]).count k ≤ 1 := by
    by_contra! hc
    have hh : k ∈ pinsG C.gates ++ [C.output] := List.count_pos_iff.mp (by omega)
    have hl : k < n+n+C.size := by
      rcases List.mem_append.mp hh with h | h
      · exact pinsG_lt _ (AO_of hC) k h
      · exact List.mem_singleton.mp h ▸ ho
    have he : n+n+(k-(n+n))=k := by omega
    exact hn ((mem_lifted _ _ _).mpr ⟨hk,(hf _).mpr ⟨by omega,by rwa [he]⟩⟩)
  have spec (i k : Fin n) (hk : k ∈ B) :
      testTree n C flip F (packed C.size i (sig k)) = decide (i ≠ k) := by
    apply covered_eval C (AO_of hC) ho hr F lt flip i k _ _ (hm k hk) (hown k hk)
    intro j hj
    rw [hsig, Bool.eq_iff_iff,decide_eq_true_eq,Finset.mem_filter]
    simp only [hj,true_and,wires_val]
  obtain ⟨c,pf,hc⟩ := test_pf C (AO_of hC) ho flip F lt one
  rcases pf with ⟨b,hb⟩ | ⟨gs,o,tree,eval,cnt,-⟩
  · obtain ⟨i,hi,k,hk,hne⟩ := Finset.one_lt_card.mp (by omega : 1 < B.card)
    have h1 := spec i k hk
    have h2 := spec k k hk
    rw [hb,decide_eq_true hne] at h1
    rw [hb,decide_eq_false (by simp : ¬ k ≠ k)] at h2
    exact Bool.noConfusion (h1.symm.trans h2)
  · obtain ⟨hao,hout,hgate⟩ := tree
    refine ⟨⟨gs,o⟩,fun k => encoding C.size (sig k),IsAO2_of hao,hout,fun j => hgate j j.isLt,?_,?_,?_⟩
    · intro i
      let a : Fin (n+2*C.size) := ⟨i.val,by omega⟩
      exact (cnt a).trans ((hc a).trans_eq (row_cost _ flip F i))
    · have h1 := Finset.sum_le_sum (s := Finset.univ) (fun a (_ : a ∈ (Finset.univ : Finset (Fin (2*C.size)))) =>
        cnt (⟨n+a.val,by omega⟩ : Fin (n+2*C.size)))
      exact h1.trans (bank_cost n C.size _ flip F (fun j hj => Finset.mem_range.mpr (lt j hj))
        (fun j hj => le_trans (by decide : 1 ≤ 2) ((hf j).mp hj).2) c hc)
    · intro i k hk
      rw [← packed_list]
      exact ((R_none ⟨gs,o⟩ _).symm.trans (R_none_eq gs _ o)).trans ((eval _).trans (spec i k hk))


end PEqualNP.Outside.L_lib_2553_aux

theorem PEqualNP.Outside.L_lib_2553 :
let pins := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
  C.gates.flatMap (fun g => g.inputs) ++ [C.output]
∀ (n : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), 2 ≤ n →
  PEqualNP.TopForm.IsAO2 (n+n) C → C.output < n+n+C.size →
  (∀ j : Fin C.size, 0 < (pins C).count (n+n+j.val)) →
  PEqualNP.Represents.Represents (fun (i j : Fin n) => decide (i ≠ j)) C →
  let forks := (Finset.range C.size).filter (fun j => 2 ≤ (pins C).count (n+n+j))
  let f := forks.card
  let e := ∑ j ∈ Finset.range C.size, ((pins C).count (n+n+j) - 1)
  let sig := fun (i : Fin n) => forks.filter (fun j =>
    (C.wires (PEqualNP.Represents.oneEach i i)).getD (n+n+j) false = true)
  let mark := fun (a : ℕ) =>
    C.gates.foldl (fun (w : List Bool) g =>
      w ++ [decide (w.length - (n+n) ∉ forks) &&
        g.inputs.any (fun u => w.getD u false)])
      (List.ofFn (fun u : Fin (n+n) => decide (u.val=a)))
  let owners := fun (a : ℕ) => forks.filter (fun j =>
    let g := C.gates.getD j ⟨PEqualNP.CircuitLowerBounds.GateOp.or, []⟩
    g.inputs.any (fun u => (mark a).getD u false))
  ∀ flip : Bool,
    let row := fun (i : Fin n) => if flip then n+i.val else i.val
    let col := fun (i : Fin n) => if flip then i.val else n+i.val
    let B := Finset.univ.filter (fun k : Fin n =>
      (mark (col k)).getD C.output false = false ∧ owners (col k) ⊆ sig k)
    2 ≤ B.card →
    ∃ (D : PEqualNP.CircuitLowerBounds.Circuit) (enc : Fin n → Fin (2*C.size) → Bool),
      PEqualNP.TopForm.IsAO2 (n+2*C.size) D ∧ D.output < n+2*C.size+D.size ∧
      (∀ j : Fin D.size, (pins D).count (n+2*C.size+j.val) = 1) ∧
      (∀ i : Fin n, (pins D).count i.val ≤ (pins C).count (row i)) ∧
      (∑ a : Fin (2*C.size), (pins D).count (n+a.val)) ≤ e+2*f ∧
      ∀ i : Fin n, ∀ k ∈ B, D.eval
        (List.ofFn (fun u : Fin n => decide (u=i)) ++ List.ofFn (enc k)) = decide (i ≠ k) := by
  intro pins n C _ hC ho _ hr forks f e sig mark owners flip row col B hB
  apply PEqualNP.Outside.L_lib_2553_aux.erase_bank C hC ho hr forks rfl sig (fun _ => rfl) flip B hB
  · intro k hk
    have hh := (Finset.mem_filter.mp hk).2.1
    cases flip <;> exact hh
  · intro k hk j hj hnot
    have hh := (Finset.mem_filter.mp hk).2.2
    have ex : j ∉ owners (col k) := fun hm => hnot (hh hm)
    cases flip <;> apply Bool.eq_false_iff.mpr <;> intro he <;> exact ex (Finset.mem_filter.mpr ⟨hj,he⟩)
