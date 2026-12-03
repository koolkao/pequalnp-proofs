import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2625_aux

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

theorem eval_and (p q : Bool) : GateOp.eval GateOp.and [p, q] = (p && q) := by simp [GateOp.eval]

theorem eval_or (p q : Bool) : GateOp.eval GateOp.or [p, q] = (p || q) := by simp [GateOp.eval]

def le2 (ρ ρ' : ℕ → Option Bool) : Prop := ∀ i, ρ i = ρ' i ∨ ρ i = some false ∨ ρ' i = some true

theorem R_of_val {ρ ρ' : ℕ → Option Bool} (hρ : le2 ρ ρ') {gs : List Gate} {x x' : List Bool}
    (hv : ∀ k, val ρ gs x k = true → val ρ' gs x' k = true) :
    ∀ k, R ρ gs x k = true → R ρ' gs x' k = true := by
  intro i hi
  unfold R at hi ⊢
  rcases hρ i with h | h | h
  · rw [← h]
    cases hri : ρ i with
    | none => rw [hri] at hi; exact hv i hi
    | some v => rw [hri] at hi; exact hi
  · rw [h] at hi
    simp at hi
  · rw [h]; rfl

theorem val_mono {n : ℕ} {ρ ρ' : ℕ → Option Bool} (hρ : le2 ρ ρ') {x x' : List Bool} (hx : x.length = n)
    (hx' : x'.length = n) (hxx : ∀ i, x.getD i false = true → x'.getD i false = true) (gs : List Gate)
    (hgs : AO n gs) : ∀ k, val ρ gs x k = true → val ρ' gs x' k = true := by
  induction gs using List.reverseRecOn with
  | nil => intro k hk; exact hxx k hk
  | append_singleton gs g ih =>
    have ih := ih (AO_init hgs)
    obtain ⟨a, b, -, -, hin, hop⟩ := AO_last hgs
    have hR := R_of_val hρ ih
    intro k hk
    rcases Nat.lt_trichotomy k (n + gs.length) with hlt | heq | hgt
    · rw [val_lt hx hlt] at hk
      rw [val_lt hx' hlt]
      exact ih k hk
    · subst heq
      rw [val_top hx, hin] at hk
      rw [val_top hx', hin]
      rcases hop with h | h
      · rw [h] at hk ⊢
        simp only [List.map_cons, List.map_nil, eval_and, Bool.and_eq_true] at hk ⊢
        exact ⟨hR a hk.1, hR b hk.2⟩
      · rw [h] at hk ⊢
        simp only [List.map_cons, List.map_nil, eval_or, Bool.or_eq_true] at hk ⊢
        exact hk.imp (hR a) (hR b)
    · rw [val_ge hx (by simp; omega)] at hk
      exact absurd hk (by simp)

theorem R_mono {n : ℕ} {ρ ρ' : ℕ → Option Bool} (hρ : le2 ρ ρ') {x x' : List Bool} (hx : x.length = n)
    (hx' : x'.length = n) (hxx : ∀ i, x.getD i false = true → x'.getD i false = true) (gs : List Gate)
    (hgs : AO n gs) : ∀ k, R ρ gs x k = true → R ρ' gs x' k = true :=
  R_of_val hρ (val_mono hρ hx hx' hxx gs hgs)

def cvs (n : ℕ) (F : Finset ℕ) (gs : List Gate) : List (Fin n → ℕ) :=
  gs.foldl (fun l g => l ++ [(g.inputs.map fun a => if a ∈ F then 0 else l.getD a 0).sum])
    (List.ofFn fun i : Fin n => Pi.single i 1)

def cv (n : ℕ) (F : Finset ℕ) (gs : List Gate) (k : ℕ) : Fin n → ℕ := (cvs n F gs).getD k 0

def ce (n : ℕ) (F : Finset ℕ) (gs : List Gate) (k : ℕ) : Fin n → ℕ := if k ∈ F then 0 else cv n F gs k

theorem cvs_snoc (n : ℕ) (F : Finset ℕ) (gs : List Gate) (g : Gate) :
    cvs n F (gs ++ [g]) = cvs n F gs ++ [(g.inputs.map fun a => ce n F gs a).sum] := by
  unfold cvs
  rw [List.foldl_append]
  rfl

theorem cvs_length (n : ℕ) (F : Finset ℕ) (gs : List Gate) : (cvs n F gs).length = n + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [cvs]
  | append_singleton gs g ih => rw [cvs_snoc]; simp [ih]; omega

theorem cv_lt {n : ℕ} {F : Finset ℕ} {gs : List Gate} {g : Gate} {k : ℕ} (hk : k < n + gs.length) :
    cv n F (gs ++ [g]) k = cv n F gs k := by
  unfold cv
  rw [cvs_snoc, List.getD_append _ _ _ _ (by rw [cvs_length]; omega)]

theorem cv_top {n : ℕ} {F : Finset ℕ} {gs : List Gate} {g : Gate} :
    cv n F (gs ++ [g]) (n + gs.length) = (g.inputs.map fun a => ce n F gs a).sum := by
  unfold cv
  rw [cvs_snoc, List.getD_append_right _ _ _ _ (by rw [cvs_length])]
  have e0 : n + gs.length - (cvs n F gs).length = 0 := by rw [cvs_length]; omega
  rw [e0, List.getD_cons_zero]

theorem cv_input {n : ℕ} {F : Finset ℕ} (gs : List Gate) {k : ℕ} (hk : k < n) :
    cv n F gs k = Pi.single (⟨k, hk⟩ : Fin n) 1 := by
  induction gs using List.reverseRecOn with
  | nil => simp [cv, cvs, List.getD_eq_getElem?_getD, hk]
  | append_singleton gs g ih => rw [cv_lt (by omega)]; exact ih

def Closed {n : ℕ} (Base : ((Fin n → Bool) → Bool) → (Fin n → ℕ) → Prop) : Prop :=
  (∀ (b : Bool) (c : Fin n → ℕ), Base (fun _ => b) c) ∧
  (∀ i : Fin n, Base (fun x => x i) (Pi.single i 1)) ∧
  (∀ h1 c1 h2 c2, Base h1 c1 → Base h2 c2 → Base (fun x => h1 x && h2 x) (c1 + c2)) ∧
  (∀ h1 c1 h2 c2, Base h1 c1 → Base h2 c2 → Base (fun x => h1 x || h2 x) (c1 + c2))

theorem region {n : ℕ} {Base : ((Fin n → Bool) → Bool) → (Fin n → ℕ) → Prop} (hB : Closed Base)
    (F : Finset ℕ) (ρ : ℕ → Option Bool) (gs : List Gate) (hgs : AO n gs) :
    ∀ k, k < n + gs.length → (∀ i, i < k → i ∈ F → ρ i ≠ none) →
      Base (fun x : Fin n → Bool => val ρ gs (List.ofFn x) k) (cv n F gs k) := by
  induction gs using List.reverseRecOn with
  | nil =>
    intro k hk _
    have hk' : k < n := by simpa using hk
    have e1 : (fun x : Fin n → Bool => val ρ [] (List.ofFn x) k) = fun x => x ⟨k, hk'⟩ := by
      funext x
      simp [val, W, List.getD_eq_getElem?_getD, hk']
    rw [e1, cv_input [] hk']
    exact hB.2.1 _
  | append_singleton gs g ih =>
    have ih := ih (AO_init hgs)
    obtain ⟨a, b, ha, hb, hin, hop⟩ := AO_last hgs
    intro k hk hF
    rcases Nat.lt_or_ge k (n + gs.length) with hlt | hge
    · have e1 : (fun x : Fin n → Bool => val ρ (gs ++ [g]) (List.ofFn x) k) =
          fun x => val ρ gs (List.ofFn x) k := by
        funext x
        exact val_lt (by simp) hlt
      rw [e1, cv_lt hlt]
      exact ih k hlt hF
    · have hkeq : k = n + gs.length := by simp at hk; omega
      subst hkeq
      have hrd : ∀ i, i < n + gs.length →
          Base (fun x : Fin n → Bool => R ρ gs (List.ofFn x) i) (ce n F gs i) := by
        intro i hi
        cases hri : ρ i with
        | some v =>
          have e : (fun x : Fin n → Bool => R ρ gs (List.ofFn x) i) = fun _ => v := by
            funext x; simp [R, hri]
          rw [e]
          exact hB.1 _ _
        | none =>
          have hiF : i ∉ F := fun h => hF i hi h hri
          have e : (fun x : Fin n → Bool => R ρ gs (List.ofFn x) i) =
              fun x => val ρ gs (List.ofFn x) i := by
            funext x; simp [R, hri]
          rw [e]
          have ece : ce n F gs i = cv n F gs i := by simp [ce, hiF]
          rw [ece]
          exact ih i hi (fun i' hi' => hF i' (by omega))
      have e2 : ([a, b].map fun a => ce n F gs a).sum = ce n F gs a + ce n F gs b := by simp
      rw [cv_top, hin, e2]
      rcases hop with h | h
      · have e1 : (fun x : Fin n → Bool => val ρ (gs ++ [g]) (List.ofFn x) (n + gs.length)) =
            fun x => (R ρ gs (List.ofFn x) a && R ρ gs (List.ofFn x) b) := by
          funext x
          rw [val_top (by simp), hin, h]
          exact eval_and _ _
        rw [e1]
        exact hB.2.2.1 _ _ _ _ (hrd a ha) (hrd b hb)
      · have e1 : (fun x : Fin n → Bool => val ρ (gs ++ [g]) (List.ofFn x) (n + gs.length)) =
            fun x => (R ρ gs (List.ofFn x) a || R ρ gs (List.ofFn x) b) := by
          funext x
          rw [val_top (by simp), hin, h]
          exact eval_or _ _
        rw [e1]
        exact hB.2.2.2 _ _ _ _ (hrd a ha) (hrd b hb)

theorem region_read {n : ℕ} {Base : ((Fin n → Bool) → Bool) → (Fin n → ℕ) → Prop} (hB : Closed Base)
    (F : Finset ℕ) (ρ : ℕ → Option Bool) (gs : List Gate) (hgs : AO n gs) (k : ℕ) (hk : k < n + gs.length)
    (hF : ∀ i, i ≤ k → i ∈ F → ρ i ≠ none) :
    Base (fun x : Fin n → Bool => R ρ gs (List.ofFn x) k) (ce n F gs k) := by
  cases hri : ρ k with
  | some v =>
    have e : (fun x : Fin n → Bool => R ρ gs (List.ofFn x) k) = fun _ => v := by
      funext x; simp [R, hri]
    rw [e]
    exact hB.1 _ _
  | none =>
    have hiF : k ∉ F := fun h => hF k (le_refl k) h hri
    have e : (fun x : Fin n → Bool => R ρ gs (List.ofFn x) k) = fun x => val ρ gs (List.ofFn x) k := by
      funext x; simp [R, hri]
    rw [e]
    have ece : ce n F gs k = cv n F gs k := by simp [ce, hiF]
    rw [ece]
    exact region hB F ρ gs hgs k hk (fun i hi => hF i (by omega))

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

def gw (n : ℕ) (F : Finset ℕ) (gs : List Gate) (i : Fin n) (a : ℕ) : ℕ :=
  if n ≤ a ∧ a ∉ F then cv n F gs a i else 0

theorem ce_split {n : ℕ} {F : Finset ℕ} (gs : List Gate) (hF : ∀ k ∈ F, n ≤ k) (i : Fin n) (a : ℕ) :
    ce n F gs a i = (if a = i.val then 1 else 0) + gw n F gs i a := by
  unfold ce gw
  by_cases haF : a ∈ F
  · have h1 := hF a haF
    have h2 : a ≠ i.val := by omega
    simp [haF, h2]
  · by_cases han : n ≤ a
    · have h2 : a ≠ i.val := by omega
      simp [haF, han, h2]
    · have han' : a < n := by omega
      rw [cv_input gs han']
      by_cases h2 : a = i.val
      · subst h2
        simp [haF]
      · have h3 : i ≠ ⟨a, han'⟩ := fun h => h2 (by rw [h])
        simp [haF, han, h2, h3]

theorem count_id {n : ℕ} {F : Finset ℕ} (hF : ∀ k ∈ F, n ≤ k) (gs : List Gate) (hgs : AO n gs) (i : Fin n) :
    ∑ m ∈ Finset.Ico n (n + gs.length), cv n F gs m i =
      (pinsG gs).count i.val + ((pinsG gs).map (gw n F gs i)).sum := by
  induction gs using List.reverseRecOn with
  | nil => simp [pinsG]
  | append_singleton gs g ih =>
    have ih := ih (AO_init hgs)
    obtain ⟨a, b, ha, hb, hin, -⟩ := AO_last hgs
    have hgw : ∀ c, c < n + gs.length → gw n F (gs ++ [g]) i c = gw n F gs i c := by
      intro c hc
      unfold gw
      rw [cv_lt hc]
    have e1 : ∑ m ∈ Finset.Ico n (n + (gs ++ [g]).length), cv n F (gs ++ [g]) m i =
        ∑ m ∈ Finset.Ico n (n + gs.length), cv n F gs m i + (ce n F gs a i + ce n F gs b i) := by
      have e0 : n + (gs ++ [g]).length = n + gs.length + 1 := by simp; omega
      rw [e0, Finset.sum_Ico_succ_top (by omega), cv_top, hin]
      congr 1
      · exact Finset.sum_congr rfl (fun m hm => by rw [cv_lt (Finset.mem_Ico.mp hm).2])
    have e2 : ((pinsG (gs ++ [g])).map (gw n F (gs ++ [g]) i)).sum =
        ((pinsG gs).map (gw n F gs i)).sum + (gw n F gs i a + gw n F gs i b) := by
      rw [pinsG_snoc, hin, List.map_append, List.sum_append]
      congr 1
      · exact congrArg List.sum (List.map_congr_left (fun c hc => hgw c (pinsG_lt gs (AO_init hgs) c hc)))
      · simp [hgw a ha, hgw b hb]
    have e3 : (pinsG (gs ++ [g])).count i.val =
        (pinsG gs).count i.val + ((if a = i.val then 1 else 0) + (if b = i.val then 1 else 0)) := by
      rw [pinsG_snoc, hin, List.count_append]
      congr 1
      by_cases h1 : a = i.val <;> by_cases h2 : b = i.val <;> simp [h1, h2]
    rw [e1, e2, e3, ih, ce_split gs hF i a, ce_split gs hF i b]
    omega

theorem count_le {n : ℕ} {F : Finset ℕ} (hF : ∀ k ∈ F, n ≤ k) (gs : List Gate) (hgs : AO n gs)
    (hFlt : ∀ k ∈ F, k < n + gs.length) (o : ℕ) (ho : o < n + gs.length)
    (h1 : ∀ k, n ≤ k → k ∉ F → (pinsG gs ++ [o]).count k ≤ 1) (i : Fin n) :
    (ce n F gs o + ∑ k ∈ F, cv n F gs k) i ≤ (pinsG gs ++ [o]).count i.val := by
  classical
  have hid := count_id hF gs hgs i
  obtain ⟨T, hT⟩ : ∃ T : Finset ℕ, T = (pinsG gs).toFinset.filter (fun a => n ≤ a ∧ a ∉ F) := ⟨_, rfl⟩
  obtain ⟨S3, hS3⟩ : ∃ S3 : Finset ℕ, S3 = if n ≤ o ∧ o ∉ F then {o} else ∅ := ⟨_, rfl⟩
  have hcG : ∀ k, n ≤ k → k ∉ F → (pinsG gs).count k + (if o = k then 1 else 0) ≤ 1 := by
    intro k hk hkF
    have h2 := h1 k hk hkF
    rw [List.count_append] at h2
    by_cases hok : o = k
    · subst hok; simpa using h2
    · simp [hok]; simp [hok] at h2; exact h2
  have hL : ((pinsG gs).map (gw n F gs i)).sum ≤ ∑ m ∈ T, cv n F gs m i := by
    rw [Finset.sum_list_map_count, hT, Finset.sum_filter]
    apply Finset.sum_le_sum
    intro m _
    unfold gw
    by_cases hc : n ≤ m ∧ m ∉ F
    · have h2 := hcG m hc.1 hc.2
      have h3 : (pinsG gs).count m ≤ 1 := by omega
      simp only [hc, and_self, ite_true, not_false_eq_true, smul_eq_mul]
      calc (pinsG gs).count m * cv n F gs m i ≤ 1 * cv n F gs m i := Nat.mul_le_mul_right _ h3
        _ = cv n F gs m i := one_mul _
    · simp [hc]
  have hgo : gw n F gs i o = ∑ m ∈ S3, cv n F gs m i := by
    unfold gw
    rw [hS3]
    by_cases hc : n ≤ o ∧ o ∉ F
    · simp [hc]
    · simp [hc]
  have hdFT : Disjoint F T := by
    rw [Finset.disjoint_left]
    intro k hk hkT
    rw [hT] at hkT
    exact (Finset.mem_filter.mp hkT).2.2 hk
  have hdS : Disjoint (F ∪ T) S3 := by
    rw [Finset.disjoint_left]
    intro k hk hk3
    rw [hS3] at hk3
    by_cases hc : n ≤ o ∧ o ∉ F
    · simp [hc] at hk3
      subst hk3
      rcases Finset.mem_union.mp hk with h | h
      · exact hc.2 h
      · rw [hT] at h
        have h4 : k ∈ pinsG gs := List.mem_toFinset.mp (Finset.mem_filter.mp h).1
        have h5 : 0 < (pinsG gs).count k := List.count_pos_iff.mpr h4
        have h6 := hcG k hc.1 hc.2
        simp at h6
        omega
    · simp [hc] at hk3
  have hsub : (F ∪ T) ∪ S3 ⊆ Finset.Ico n (n + gs.length) := by
    intro k hk
    rw [Finset.mem_Ico]
    rcases Finset.mem_union.mp hk with h | h
    · rcases Finset.mem_union.mp h with h | h
      · exact ⟨hF k h, hFlt k h⟩
      · rw [hT] at h
        exact ⟨(Finset.mem_filter.mp h).2.1, pinsG_lt gs hgs k (List.mem_toFinset.mp (Finset.mem_filter.mp h).1)⟩
    · rw [hS3] at h
      by_cases hc : n ≤ o ∧ o ∉ F
      · simp [hc] at h
        subst h
        exact ⟨hc.1, ho⟩
      · simp [hc] at h
  have hsum := Finset.sum_le_sum_of_subset (f := fun m => cv n F gs m i) hsub
  rw [Finset.sum_union hdS, Finset.sum_union hdFT] at hsum
  have e5 : (ce n F gs o + ∑ k ∈ F, cv n F gs k) i = ce n F gs o i + ∑ k ∈ F, cv n F gs k i := by
    simp [Finset.sum_apply]
  have e6 : (pinsG gs ++ [o]).count i.val = (pinsG gs).count i.val + (if o = i.val then 1 else 0) := by
    rw [List.count_append]
    by_cases h : o = i.val <;> simp [h]
  rw [e5, e6, ce_split gs hF i o, hgo]
  omega

theorem R_none_eq (gs : List Gate) (x : List Bool) (k : ℕ) :
    R (fun _ => none) gs x k = val (fun _ => none) gs x k := rfl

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

theorem forks_set {n : ℕ} (C : Circuit) (hC : PEqualNP.TopForm.IsAO2 n C) (hout : C.output < n + C.size) :
    ∃ F : Finset ℕ, (∀ k ∈ F, n ≤ k) ∧ (∀ k ∈ F, k < n + C.gates.length) ∧
      (∀ k, n ≤ k → k ∉ F → (pinsG C.gates ++ [C.output]).count k ≤ 1) ∧
      ∀ k ∈ F, ∃ j, j < C.size ∧ k = n + j ∧ 2 ≤ (pinsG C.gates ++ [C.output]).count (n + j) := by
  classical
  refine ⟨((Finset.range C.size).filter
    (fun j => 2 ≤ (pinsG C.gates ++ [C.output]).count (n + j))).image (fun j => n + j), ?_, ?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hk
    omega
  · intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    unfold Circuit.size at this
    omega
  · intro k hk hkF
    by_contra hc
    have h2 : 2 ≤ (pinsG C.gates ++ [C.output]).count k := by omega
    have hmem : k ∈ pinsG C.gates ++ [C.output] := List.count_pos_iff.mp (by omega)
    have hlt : k < n + C.size := by
      rcases List.mem_append.mp hmem with h | h
      · exact pinsG_lt C.gates (AO_of hC) k h
      · simp at h; omega
    apply hkF
    refine Finset.mem_image.mpr ⟨k - n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
    have e : n + (k - n) = k := by omega
    rw [e]
    exact h2
  · intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    exact ⟨j, Finset.mem_range.mp (Finset.mem_filter.mp hj).1, rfl, (Finset.mem_filter.mp hj).2⟩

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

theorem val_local {n : ℕ} {ρ ρ' : ℕ → Option Bool} {x : List Bool} (hx : x.length = n) (g : ℕ)
    (gs : List Gate) (hgs : AO n gs) (hρ : ∀ k, k < g → ρ k = ρ' k) :
    ∀ k, k ≤ g → val ρ gs x k = val ρ' gs x k := by
  induction gs using List.reverseRecOn with
  | nil => intro k _; rfl
  | append_singleton gs gl ih =>
    have ih := ih (AO_init hgs)
    obtain ⟨a, b, ha, hb, hin, hop⟩ := AO_last hgs
    intro k hk
    rcases Nat.lt_trichotomy k (n + gs.length) with hlt | heq | hgt
    · rw [val_lt hx hlt, val_lt hx hlt]
      exact ih k hk
    · subst heq
      have hR : ∀ c, c < n + gs.length → R ρ gs x c = R ρ' gs x c := by
        intro c hc
        unfold R
        rw [hρ c (by omega), ih c (by omega)]
      rw [val_top hx, val_top hx, hin]
      simp only [List.map_cons, List.map_nil]
      rw [hR a ha, hR b hb]
    · rw [val_ge hx (by simp; omega), val_ge hx (by simp; omega)]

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

def frz (N : ℕ) (forks S : Finset ℕ) (gs : List Gate) : List Bool :=
  gs.foldl (fun (w : List Bool) g => w ++ [if w.length - N ∈ forks then decide (w.length - N ∈ S)
    else g.op.eval (g.inputs.map (fun a => w.getD a false))]) (List.replicate N false)

def excS (N : ℕ) (forks : Finset ℕ) (gs : List Gate) (S : Finset ℕ) : Finset ℕ :=
  S.filter (fun j => (gs.getD j ⟨GateOp.or, []⟩).op.eval
    ((gs.getD j ⟨GateOp.or, []⟩).inputs.map (fun a => (frz N forks S gs).getD a false)) = false)

def rhoS (N : ℕ) (forks S : Finset ℕ) : ℕ → Option Bool :=
  fun k => if N ≤ k ∧ k - N ∈ forks then some (decide (k - N ∈ S)) else none

theorem frz_snoc (N : ℕ) (forks S : Finset ℕ) (gs : List Gate) (g : Gate) :
    frz N forks S (gs ++ [g]) = frz N forks S gs ++
      [if (frz N forks S gs).length - N ∈ forks then decide ((frz N forks S gs).length - N ∈ S)
        else g.op.eval (g.inputs.map (fun a => (frz N forks S gs).getD a false))] := by
  unfold frz
  rw [List.foldl_append]
  rfl

theorem frz_eq {N : ℕ} (forks S : Finset ℕ) (gs : List Gate) (hgs : AO N gs) :
    (frz N forks S gs).length = N + gs.length ∧ ∀ a, a < N + gs.length →
      (frz N forks S gs).getD a false = R (rhoS N forks S) gs (List.replicate N false) a := by
  have hz : (List.replicate N false).length = N := by simp
  induction gs using List.reverseRecOn with
  | nil =>
    refine ⟨by simp [frz], fun a ha => ?_⟩
    have ha' : a < N := by simpa using ha
    have h1 : rhoS N forks S a = none := by
      unfold rhoS
      have : ¬ (N ≤ a ∧ a - N ∈ forks) := by omega
      simp [this]
    unfold R
    rw [h1]
    rfl
  | append_singleton gs g ih =>
    obtain ⟨hl, hv⟩ := ih (AO_init hgs)
    obtain ⟨a', b', ha', hb', hin, -⟩ := AO_last hgs
    refine ⟨by rw [frz_snoc]; simp [hl]; omega, fun a ha => ?_⟩
    rw [frz_snoc]
    rcases Nat.lt_or_ge a (N + gs.length) with h1 | h1
    · rw [List.getD_append _ _ _ _ (by rw [hl]; exact h1), R_lt hz h1]
      exact hv a h1
    · have hae : a = N + gs.length := by simp at ha; omega
      subst hae
      rw [List.getD_append_right _ _ _ _ (by rw [hl])]
      have e0 : N + gs.length - (frz N forks S gs).length = 0 := by rw [hl]; omega
      have e1 : (frz N forks S gs).length - N = gs.length := by rw [hl]; omega
      rw [e0, List.getD_cons_zero, e1]
      unfold R
      by_cases hf : gs.length ∈ forks
      · have h2 : rhoS N forks S (N + gs.length) = some (decide (gs.length ∈ S)) := by
          unfold rhoS
          have e2 : N + gs.length - N = gs.length := by omega
          simp [e2, hf]
        rw [h2]
        simp [hf]
      · have h2 : rhoS N forks S (N + gs.length) = none := by
          unfold rhoS
          have e2 : N + gs.length - N = gs.length := by omega
          simp [e2, hf]
        rw [h2, val_top hz, hin]
        simp only [hf, ite_false, List.map_cons, List.map_nil, Option.getD_none]
        rw [hv a' ha', hv b' hb']

def BaseD {N : ℕ} (h : (Fin N → Bool) → Bool) (c : Fin N → ℕ) : Prop :=
  ∀ X X' : Fin N → Bool, (∀ k, c k ≠ 0 → X k = X' k) → h X = h X'

theorem BaseD_closed (N : ℕ) : Closed (BaseD (N := N)) := by
  refine ⟨fun b c X X' _ => rfl, fun k X X' h => ?_, fun h1 c1 h2 c2 P1 P2 X X' h => ?_,
    fun h1 c1 h2 c2 P1 P2 X X' h => ?_⟩
  · exact h k (by simp)
  · have e1 := P1 X X' (fun k hk => h k (by rw [Pi.add_apply]; omega))
    have e2 := P2 X X' (fun k hk => h k (by rw [Pi.add_apply]; omega))
    simp only [e1, e2]
  · have e1 := P1 X X' (fun k hk => h k (by rw [Pi.add_apply]; omega))
    have e2 := P2 X X' (fun k hk => h k (by rw [Pi.add_apply]; omega))
    simp only [e1, e2]

theorem ofFn_diag {n : ℕ} (i : Fin n) :
    List.ofFn (fun k : Fin (n + n) => decide (k.val = i.val ∨ k.val = n + i.val)) =
      PEqualNP.Represents.oneEach i i := by
  apply list_ext_getD
  · rw [oneEach_len]; simp
  · intro k
    rw [oneEach_getD]
    by_cases hk : k < n + n
    · rw [getD_ofFn _ k hk]
    · rw [getD_ofFn_ge _ k (by omega)]
      symm
      rw [decide_eq_false_iff_not]
      have := i.isLt
      omega

theorem exc_setup {n : ℕ} (C : Circuit) (hC : PEqualNP.TopForm.IsAO2 (n + n) C)
    (hout : C.output < n + n + C.size)
    (forks : Finset ℕ)
    (hforks : forks = (Finset.range C.size).filter
      (fun j => 2 ≤ (pinsG C.gates ++ [C.output]).count (n + n + j)))
    (sig : Fin n → Finset ℕ)
    (hsigd : ∀ i, sig i = forks.filter (fun j =>
      (C.wires (PEqualNP.Represents.oneEach i i)).getD (n + n + j) false = true)) :
    ∃ F : Finset ℕ, (∀ k ∈ F, n + n ≤ k) ∧ (∀ k ∈ F, k < n + n + C.gates.length) ∧
      (∀ k, n + n ≤ k → k ∉ F → (pinsG C.gates ++ [C.output]).count k ≤ 1) ∧
      (∀ k, k ∈ F ↔ n + n ≤ k ∧ k - (n + n) ∈ forks) ∧
      (∀ i j, j ∈ sig i ↔ j ∈ forks ∧
        val (fun _ => none) C.gates (PEqualNP.Represents.oneEach i i) (n + n + j) = true) ∧
      (∀ i j, j ∈ excS (n + n) forks C.gates (sig i) → j ∈ sig i) ∧
      (∀ i : Fin n, ∀ j ∈ excS (n + n) forks C.gates (sig i),
        1 ≤ cv (n + n) F C.gates (n + n + j) ⟨i.val, by omega⟩ +
          cv (n + n) F C.gates (n + n + j) ⟨n + i.val, by omega⟩) := by
  classical
  have hgs := AO_of hC
  obtain ⟨F, hFge, hFlt, hF1, hFf⟩ := forks_set C hC hout
  have hz : (List.replicate (n + n) false).length = n + n := by simp
  have hfm : ∀ j, j ∈ forks ↔ j < C.size ∧ 2 ≤ (pinsG C.gates ++ [C.output]).count (n + n + j) := by
    intro j
    rw [hforks, Finset.mem_filter, Finset.mem_range]
  have hFiff : ∀ k, k ∈ F ↔ n + n ≤ k ∧ k - (n + n) ∈ forks := by
    intro k
    constructor
    · intro hk
      obtain ⟨j, hj, rfl, h2⟩ := hFf k hk
      refine ⟨by omega, ?_⟩
      have e : n + n + j - (n + n) = j := by omega
      rw [e]
      exact (hfm j).mpr ⟨hj, h2⟩
    · rintro ⟨h1, h2⟩
      by_contra hc
      have h3 := hF1 k h1 hc
      have h4 := ((hfm _).mp h2).2
      have e : n + n + (k - (n + n)) = k := by omega
      rw [e] at h4
      omega
  have hsm : ∀ i j, j ∈ sig i ↔ j ∈ forks ∧
      val (fun _ => none) C.gates (PEqualNP.Represents.oneEach i i) (n + n + j) = true := by
    intro i j
    rw [hsigd, Finset.mem_filter, wires_val]
  have hρF : ∀ S k, k ∈ F → rhoS (n + n) forks S k ≠ none := by
    intro S k hk
    unfold rhoS
    simp [(hFiff k).mp hk]
  have hact : ∀ i k v, rhoS (n + n) forks (sig i) k = some v →
      val (fun _ => none) C.gates (PEqualNP.Represents.oneEach i i) k = v := by
    intro i k v hk
    unfold rhoS at hk
    by_cases hc : n + n ≤ k ∧ k - (n + n) ∈ forks
    · simp only [hc, and_self, ite_true, Option.some.injEq] at hk
      rw [← hk]
      have e : n + n + (k - (n + n)) = k := by omega
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq, hsm]
      rw [e]
      exact ⟨fun h => ⟨hc.2, h⟩, fun h => h.2⟩
    · simp [hc] at hk
  have hvs : ∀ i k, val (rhoS (n + n) forks (sig i)) C.gates (PEqualNP.Represents.oneEach i i) k =
      val (fun _ => none) C.gates (PEqualNP.Represents.oneEach i i) k := by
    intro i k
    exact val_selfs (oneEach_len i i) k C.gates hgs (fun k' v h1 _ _ => hact i k' v h1) k (le_refl k)
  have hexc : ∀ S j, j < C.size → (j ∈ excS (n + n) forks C.gates S ↔ j ∈ S ∧
      val (rhoS (n + n) forks S) C.gates (List.replicate (n + n) false) (n + n + j) = false) := by
    intro S j hj
    unfold excS
    rw [Finset.mem_filter]
    have hjg : C.gates[j]? = some (C.gates.getD j ⟨GateOp.or, []⟩) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    obtain ⟨a, b, ha, hb, hin, -⟩ := hgs j _ hjg
    have hfe := (frz_eq forks S C.gates hgs).2
    have hjl : j < C.gates.length := hj
    rw [val_gate hz C.gates hgs j _ hjg, hin]
    simp only [List.map_cons, List.map_nil]
    rw [hfe a (by omega), hfe b (by omega)]
  have hsub : ∀ i j, j ∈ excS (n + n) forks C.gates (sig i) → j ∈ sig i := by
    intro i j hj
    unfold excS at hj
    exact (Finset.mem_filter.mp hj).1
  have hlt : ∀ i j, j ∈ sig i → j < C.size := fun i j hj => ((hfm j).mp ((hsm i j).mp hj).1).1
  have hexcc : ∀ i : Fin n, ∀ j ∈ excS (n + n) forks C.gates (sig i),
      1 ≤ cv (n + n) F C.gates (n + n + j) ⟨i.val, by omega⟩ +
        cv (n + n) F C.gates (n + n + j) ⟨n + i.val, by omega⟩ := by
    intro i j hj
    have hjs := hsub i j hj
    have hjlt := hlt i j hjs
    have h0 := ((hexc (sig i) j hjlt).mp hj).2
    have h1 : val (rhoS (n + n) forks (sig i)) C.gates (PEqualNP.Represents.oneEach i i) (n + n + j) = true := by
      rw [hvs]
      exact ((hsm i j).mp hjs).2
    have hreg := region (BaseD_closed (n + n)) F (rhoS (n + n) forks (sig i)) C.gates hgs (n + n + j)
      (by unfold Circuit.size at hjlt; omega) (fun k _ hk => hρF _ k hk)
    by_contra hc
    have h2 := hreg (fun k : Fin (n + n) => decide (k.val = i.val ∨ k.val = n + i.val)) (fun _ => false)
      (fun k hk => by
        have h3 : ¬ (k.val = i.val ∨ k.val = n + i.val) := by
          rintro (h | h)
          · have e : k = ⟨i.val, by omega⟩ := Fin.ext h
            rw [e] at hk
            omega
          · have e : k = ⟨n + i.val, by omega⟩ := Fin.ext h
            rw [e] at hk
            omega
        simp [h3])
    simp only at h2
    rw [ofFn_diag, List.ofFn_const, h1, h0] at h2
    exact absurd h2 (by simp)
  exact ⟨F, hFge, hFlt, hF1, hFiff, hsm, hsub, hexcc⟩

theorem sig_equal {n : ℕ} (C : Circuit) (hC : PEqualNP.TopForm.IsAO2 (n + n) C)
    (hout : C.output < n + n + C.size)
    (forks : Finset ℕ)
    (hforks : forks = (Finset.range C.size).filter
      (fun j => 2 ≤ (pinsG C.gates ++ [C.output]).count (n + n + j)))
    (sig : Fin n → Finset ℕ)
    (hsigd : ∀ i, sig i = forks.filter (fun j =>
      (C.wires (PEqualNP.Represents.oneEach i i)).getD (n + n + j) false = true)) :
    ∀ i j : Fin n, excS (n + n) forks C.gates (sig i) = excS (n + n) forks C.gates (sig j) ↔ sig i = sig j := by
  classical
  have hgs := AO_of hC
  obtain ⟨F, hFge, hFlt, hF1, hFf⟩ := forks_set C hC hout
  have hz : (List.replicate (n + n) false).length = n + n := by simp
  have hfm : ∀ j, j ∈ forks ↔ j < C.size ∧ 2 ≤ (pinsG C.gates ++ [C.output]).count (n + n + j) := by
    intro j
    rw [hforks, Finset.mem_filter, Finset.mem_range]
  have hFiff : ∀ k, k ∈ F ↔ n + n ≤ k ∧ k - (n + n) ∈ forks := by
    intro k
    constructor
    · intro hk
      obtain ⟨j, hj, rfl, h2⟩ := hFf k hk
      refine ⟨by omega, ?_⟩
      have e : n + n + j - (n + n) = j := by omega
      rw [e]
      exact (hfm j).mpr ⟨hj, h2⟩
    · rintro ⟨h1, h2⟩
      by_contra hc
      have h3 := hF1 k h1 hc
      have h4 := ((hfm _).mp h2).2
      have e : n + n + (k - (n + n)) = k := by omega
      rw [e] at h4
      omega
  have hsm : ∀ i j, j ∈ sig i ↔ j ∈ forks ∧
      val (fun _ => none) C.gates (PEqualNP.Represents.oneEach i i) (n + n + j) = true := by
    intro i j
    rw [hsigd, Finset.mem_filter, wires_val]
  have hρF : ∀ S k, k ∈ F → rhoS (n + n) forks S k ≠ none := by
    intro S k hk
    unfold rhoS
    simp [(hFiff k).mp hk]
  have hact : ∀ i k v, rhoS (n + n) forks (sig i) k = some v →
      val (fun _ => none) C.gates (PEqualNP.Represents.oneEach i i) k = v := by
    intro i k v hk
    unfold rhoS at hk
    by_cases hc : n + n ≤ k ∧ k - (n + n) ∈ forks
    · simp only [hc, and_self, ite_true, Option.some.injEq] at hk
      rw [← hk]
      have e : n + n + (k - (n + n)) = k := by omega
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq, hsm]
      rw [e]
      exact ⟨fun h => ⟨hc.2, h⟩, fun h => h.2⟩
    · simp [hc] at hk
  have hvs : ∀ i k, val (rhoS (n + n) forks (sig i)) C.gates (PEqualNP.Represents.oneEach i i) k =
      val (fun _ => none) C.gates (PEqualNP.Represents.oneEach i i) k := by
    intro i k
    exact val_selfs (oneEach_len i i) k C.gates hgs (fun k' v h1 _ _ => hact i k' v h1) k (le_refl k)
  have hexc : ∀ S j, j < C.size → (j ∈ excS (n + n) forks C.gates S ↔ j ∈ S ∧
      val (rhoS (n + n) forks S) C.gates (List.replicate (n + n) false) (n + n + j) = false) := by
    intro S j hj
    unfold excS
    rw [Finset.mem_filter]
    have hjg : C.gates[j]? = some (C.gates.getD j ⟨GateOp.or, []⟩) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    obtain ⟨a, b, ha, hb, hin, -⟩ := hgs j _ hjg
    have hfe := (frz_eq forks S C.gates hgs).2
    have hjl : j < C.gates.length := hj
    rw [val_gate hz C.gates hgs j _ hjg, hin]
    simp only [List.map_cons, List.map_nil]
    rw [hfe a (by omega), hfe b (by omega)]
  have hsub : ∀ i j, j ∈ excS (n + n) forks C.gates (sig i) → j ∈ sig i := by
    intro i j hj
    unfold excS at hj
    exact (Finset.mem_filter.mp hj).1
  have hlt : ∀ i j, j ∈ sig i → j < C.size := fun i j hj => ((hfm j).mp ((hsm i j).mp hj).1).1
  have hhalf : ∀ (i j : Fin n) (m : ℕ),
      excS (n + n) forks C.gates (sig i) = excS (n + n) forks C.gates (sig j) →
      (∀ g, g < m → (g ∈ sig i ↔ g ∈ sig j)) → m ∈ sig i → m ∈ sig j := by
    intro i j m hE hlow hm
    have hmf := ((hsm i m).mp hm).1
    have hml := hlt i m hm
    by_cases hme : m ∈ excS (n + n) forks C.gates (sig i)
    · rw [hE] at hme
      exact hsub j m hme
    · have h1 : val (rhoS (n + n) forks (sig i)) C.gates (List.replicate (n + n) false) (n + n + m) = true := by
        cases hv : val (rhoS (n + n) forks (sig i)) C.gates (List.replicate (n + n) false) (n + n + m) with
        | true => rfl
        | false => exact absurd ((hexc (sig i) m hml).mpr ⟨hm, hv⟩) hme
      have h2 : val (rhoS (n + n) forks (sig j)) C.gates (List.replicate (n + n) false) (n + n + m) = true := by
        rw [← h1]
        refine val_local hz (n + n + m) C.gates hgs (fun k hk => ?_) _ (le_refl _)
        unfold rhoS
        by_cases hc : n + n ≤ k ∧ k - (n + n) ∈ forks
        · have h5 := hlow (k - (n + n)) (by omega)
          simp only [hc, and_self, ite_true, Option.some.injEq]
          exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; exact h5.symm)
        · simp [hc]
      have h3 := val_mono (ρ := rhoS (n + n) forks (sig j)) (fun _ => Or.inl rfl) hz (oneEach_len j j)
        (fun k hk => by
          have h6 : (List.replicate (n + n) false).getD k false = false := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
            split_ifs <;> rfl
          rw [h6] at hk
          exact absurd hk (by simp)) C.gates hgs _ h2
      rw [hvs] at h3
      exact (hsm j m).mpr ⟨hmf, h3⟩
  have hE2 : ∀ i j : Fin n, excS (n + n) forks C.gates (sig i) = excS (n + n) forks C.gates (sig j) ↔
      sig i = sig j := by
    intro i j
    constructor
    · intro hE
      have hall : ∀ m g, g < m → (g ∈ sig i ↔ g ∈ sig j) := by
        intro m
        induction m with
        | zero => intro g hg; omega
        | succ m ih =>
          intro g hg
          rcases Nat.lt_or_ge g m with h | h
          · exact ih g h
          · have hgm : g = m := by omega
            subst hgm
            exact ⟨hhalf i j g hE ih, hhalf j i g hE.symm (fun g' hg' => (ih g' hg').symm)⟩
      exact Finset.ext (fun g => hall (g + 1) g (by omega))
    · intro h
      rw [h]
  exact hE2

abbrev Mask := Bool × Bool × Bool × Bool

abbrev Table := Fin 8 → Bool

def sampleWord (w : ℕ) : Table := fun i => w.testBit i.val

def tables : Mask → List Table
  | ⟨false, false, false, false⟩ => [0, 255].map sampleWord
  | ⟨true, false, false, false⟩ => [0, 49, 255].map sampleWord
  | ⟨false, true, false, false⟩ => [0, 194, 255].map sampleWord
  | ⟨true, true, false, false⟩ => [0, 49, 194, 243, 255].map sampleWord
  | ⟨false, false, true, false⟩ => [0, 84, 255].map sampleWord
  | ⟨true, false, true, false⟩ => [0, 16, 49, 84, 117, 255].map sampleWord
  | ⟨false, true, true, false⟩ => [0, 64, 84, 194, 214, 255].map sampleWord
  | ⟨true, true, true, false⟩ => [0, 16, 49, 64, 80, 84, 113, 117, 194, 210, 214, 243, 247, 255].map sampleWord
  | ⟨false, false, false, true⟩ => [0, 168, 255].map sampleWord
  | ⟨true, false, false, true⟩ => [0, 32, 49, 168, 185, 255].map sampleWord
  | ⟨false, true, false, true⟩ => [0, 128, 168, 194, 234, 255].map sampleWord
  | ⟨true, true, false, true⟩ => [0, 32, 49, 128, 160, 168, 177, 185, 194, 226, 234, 243, 251, 255].map sampleWord
  | ⟨false, false, true, true⟩ => [0, 84, 168, 252, 255].map sampleWord
  | ⟨true, false, true, true⟩ => [0, 16, 32, 48, 49, 84, 116, 117, 168, 184, 185, 252, 253, 255].map sampleWord
  | ⟨false, true, true, true⟩ => [0, 64, 84, 128, 168, 192, 194, 212, 214, 232, 234, 252, 254, 255].map sampleWord
  | ⟨true, true, true, true⟩ => [0, 16, 32, 48, 49, 64, 80, 84, 96, 113, 116, 117, 128, 144, 160, 168, 177, 184, 185, 192, 194, 210, 212, 214, 226, 232, 234, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255].map sampleWord

def apart (m k : Mask) : Bool :=
  !(m.1 && k.1 || m.2.1 && k.2.1 || m.2.2.1 && k.2.2.1 || m.2.2.2 && k.2.2.2)

def joinMask (m k : Mask) : Mask :=
  ⟨m.1 || k.1, m.2.1 || k.2.1, m.2.2.1 || k.2.2.1, m.2.2.2 || k.2.2.2⟩

def combine (op : Bool) (a b : Table) : Table :=
  fun i => if op then a i && b i else a i || b i

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem table_join : ∀ (m k : Mask), apart m k = true → ∀ a ∈ tables m, ∀ b ∈ tables k,
    ∀ op : Bool, combine op a b ∈ tables (joinMask m k) := by
  have check : ∀ m k : Mask, apart m k = true →
      (tables m).all (fun a => (tables k).all (fun b =>
        decide (∀ op : Bool, combine op a b ∈ tables (joinMask m k)))) = true := by decide
  intro m k h a ha b hb
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (check m k h) a ha) b hb)

theorem table_const : ∀ (m : Mask) (b : Bool), (fun _ : Fin 8 => b) ∈ tables m := by decide

theorem table_corner : ∀ m : Mask, ∀ a ∈ tables m, a 0 = false → a 1 = false →
    a 2 = false → a 3 = false → a 4 = true → a 5 = true → a 6 = true → a 7 = true := by
  have check : ∀ m : Mask, (tables m).all (fun a => decide (a 0 = false → a 1 = false →
      a 2 = false → a 3 = false → a 4 = true → a 5 = true → a 6 = true → a 7 = true)) = true := by decide
  intro m a ha
  exact of_decide_eq_true (List.all_eq_true.mp (check m) a ha)

def rawMask {N : ℕ} (r s t u : Fin N) (c : Fin N → ℕ) : Mask :=
  ⟨decide (0 < c r), decide (0 < c s), decide (0 < c t), decide (0 < c u)⟩

def privateFour {N : ℕ} (r s t u : Fin N) (c : Fin N → ℕ) : Prop :=
  c r ≤ 1 ∧ c s ≤ 1 ∧ c t ≤ 1 ∧ c u ≤ 1

def queries {N : ℕ} (r s t u : Fin N) (i : Fin 8) (a : Fin N) : Bool :=
  (decide (a=r) && sampleWord 49 i) || (decide (a=s) && sampleWord 194 i) ||
  (decide (a=t) && sampleWord 84 i) || (decide (a=u) && sampleWord 168 i)

def LocalTable {N : ℕ} (r s t u : Fin N) (h : (Fin N → Bool) → Bool) (c : Fin N → ℕ) : Prop :=
  privateFour r s t u c → (fun i => h (queries r s t u i)) ∈ tables (rawMask r s t u c)

theorem mask_combine {N : ℕ} (r s t u : Fin N) (op : Bool)
    (h g : (Fin N → Bool) → Bool) (c k : Fin N → ℕ)
    (ph : LocalTable r s t u h c) (pg : LocalTable r s t u g k) :
    LocalTable r s t u (fun x => if op then h x && g x else h x || g x) (c+k) := by
  intro pv
  obtain ⟨h1,h2,h3,h4⟩ := pv
  simp only [Pi.add_apply] at h1 h2 h3 h4
  have ex := table_join (rawMask r s t u c) (rawMask r s t u k)
  have sep : apart (rawMask r s t u c) (rawMask r s t u k) = true := by
    simp [apart,rawMask]
    omega
  have mask : rawMask r s t u (c+k) = joinMask (rawMask r s t u c) (rawMask r s t u k) := by
    simp [rawMask,joinMask,Nat.pos_iff_ne_zero]
  rw [mask]
  exact ex sep _ (ph ⟨by omega,by omega,by omega,by omega⟩) _
    (pg ⟨by omega,by omega,by omega,by omega⟩) op

theorem table_closed {N : ℕ} (r s t u : Fin N)
    (rs : r ≠ s) (rt : r ≠ t) (ru : r ≠ u) (st : s ≠ t) (su : s ≠ u) (tu : t ≠ u) :
    Closed (LocalTable r s t u) := by
  refine ⟨fun b c _ => table_const _ b, ?_,fun a c b k => mask_combine r s t u true a b c k,
    fun a c b k => mask_combine r s t u false a b c k⟩
  intro i _
  by_cases i1 : i=r
  · subst i
    simpa [queries,rawMask,Pi.single_apply,rs,rs.symm,rt,rt.symm,ru,ru.symm] using
      (show sampleWord 49 ∈ tables ⟨true,false,false,false⟩ by decide)
  by_cases i2 : i=s
  · subst i
    simpa [queries,rawMask,Pi.single_apply,rs,rs.symm,st,st.symm,su,su.symm] using
      (show sampleWord 194 ∈ tables ⟨false,true,false,false⟩ by decide)
  by_cases i3 : i=t
  · subst i
    simpa [queries,rawMask,Pi.single_apply,rt,rt.symm,st,st.symm,tu,tu.symm] using
      (show sampleWord 84 ∈ tables ⟨false,false,true,false⟩ by decide)
  by_cases i4 : i=u
  · subst i
    simpa [queries,rawMask,Pi.single_apply,ru,ru.symm,su,su.symm,tu,tu.symm] using
      (show sampleWord 168 ∈ tables ⟨false,false,false,true⟩ by decide)
  simpa [queries,rawMask,Pi.single_apply,i1,i2,i3,i4,Ne.symm i1,Ne.symm i2,Ne.symm i3,Ne.symm i4] using
    (table_const (false,false,false,false) false)

def rowWire {n : ℕ} (i : Fin n) : Fin (n+n) := ⟨i.val,by omega⟩
def colWire {n : ℕ} (i : Fin n) : Fin (n+n) := ⟨n+i.val,by omega⟩
def point {N : ℕ} (a : Fin N) : Fin N → Bool := fun k => decide (k=a)
def pairBits {N : ℕ} (a b : Fin N) : Fin N → Bool := fun k => decide (k=a ∨ k=b)

theorem sample_pair {n : ℕ} (i j : Fin n) :
    List.ofFn (pairBits (rowWire i) (colWire j)) = PEqualNP.Represents.oneEach i j := by
  apply list_ext_getD
  · rw [oneEach_len]; simp
  · intro k
    rw [oneEach_getD]
    by_cases hk : k < n+n
    · rw [getD_ofFn _ k hk]
      simp only [pairBits, Fin.ext_iff,rowWire,colWire]
    · rw [getD_ofFn_ge _ k (by omega)]
      symm
      rw [decide_eq_false_iff_not]
      have := i.isLt
      have := j.isLt
      omega

theorem points_closed (N : ℕ) : Closed (n := N) (fun h _ => ∀ X Y : Fin N → Bool,
    (∀ k, X k = true → Y k = true) → h X = true → h Y = true) := by
  refine ⟨fun _ _ _ _ _ hb => hb,fun i _ _ h => h i,?_,?_⟩
  · intro _ _ _ _ h1 h2 X Y h
    simp only [Bool.and_eq_true]
    exact fun hh => ⟨h1 X Y h hh.1,h2 X Y h hh.2⟩
  · intro _ _ _ _ h1 h2 X Y h
    simp only [Bool.or_eq_true]
    exact Or.imp (h1 X Y h) (h2 X Y h)

def Formula {N : ℕ} (h : (Fin N → Bool) → Bool) (c : Fin N → ℕ) :=
  ∀ Base : ((Fin N → Bool) → Bool) → (Fin N → ℕ) → Prop, Closed Base → Base h c

theorem formula_or {N : ℕ} (hs : ℕ → (Fin N → Bool) → Bool) (cs : ℕ → Fin N → ℕ)
    (h0 : (Fin N → Bool) → Bool) (c0 : Fin N → ℕ) (P0 : Formula h0 c0) (T : Finset ℕ) :
    (∀ g ∈ T, Formula (hs g) (cs g)) →
      Formula (fun z => h0 z || decide (∃ g, g ∈ T ∧ hs g z = true)) (c0 + ∑ g ∈ T, cs g) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa [Formula] using fun (_ : ∀ g ∈ (∅ : Finset ℕ), Formula (hs g) (cs g)) => P0
  | insert g T hg ih =>
    intro hT Base hB
    have h1 := ih (fun v hv => hT v (Finset.mem_insert_of_mem hv)) Base hB
    have h2 := hB.2.2.2 _ _ _ _ h1 (hT g (Finset.mem_insert_self g T) Base hB)
    convert h2 using 1
    · funext x
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true,decide_eq_true_eq,Finset.mem_insert]
      grind
    · rw [Finset.sum_insert hg]
      ac_rfl

def adjacency {n : ℕ} (H : (Fin (n+n) → Bool) → Bool) (i j : Fin n) := H (pairBits (rowWire i) (colWire j))

theorem rectangle {n : ℕ} (H : (Fin (n+n) → Bool) → Bool) (c : Fin (n+n) → ℕ) (hF : Formula H c)
    (B : Finset (Fin n)) (hp : ∀ i ∈ B, c (rowWire i) ≤ 1 ∧ c (colWire i) ≤ 1)
    (hd : ∀ i ∈ B, adjacency H i i = false) :
    ∀ i ∈ B, ∀ k ∈ B, ∀ j ∈ B, ∀ l ∈ B,
      adjacency H i j = true → adjacency H i l = true → adjacency H k j = true → adjacency H k l = true := by
  have mono := hF _ (points_closed _)
  have singles (i : Fin n) (hi : i ∈ B) (a : Fin (n+n)) (ha : a = rowWire i ∨ a = colWire i) :
      H (point a) = false := by
    cases he : H (point a) with
    | false => rfl
    | true =>
      have h := mono _ (pairBits (rowWire i) (colWire i)) (fun x hx => by
        simp only [point,decide_eq_true_eq] at hx
        exact decide_eq_true (hx ▸ ha)) he
      exact absurd h (by change adjacency H i i ≠ true; rw [hd i hi]; decide)
  intro i hi k hk j hj l hl h1 h2 h3
  by_cases eq : i=k
  · simpa [← eq] using h2
  by_cases eq' : j=l
  · simpa [← eq'] using h3
  let r := rowWire i
  let s := rowWire k
  let t := colWire j
  let u := colWire l
  have rs : r ≠ s := fun e => eq (Fin.ext (congrArg (fun z : Fin (n+n) => z.val) e))
  have tu : t ≠ u := fun e => eq' (Fin.ext (Nat.add_left_cancel (congrArg Fin.val e)))
  have sep (a b : Fin n) : rowWire a ≠ colWire b := by
    intro e
    have he : a.val = n+b.val := congrArg Fin.val e
    omega
  have htab := hF _ (table_closed r s t u rs (sep i j) (sep i l) (sep k j) (sep k l) tu)
    ⟨(hp i hi).1,(hp k hk).1,(hp j hj).2,(hp l hl).2⟩
  have tab := table_corner _ _ htab
  have mat (x : Fin 8) : queries r s t u x =
      ![point r,point s,point t,point u,pairBits r t,pairBits r u,pairBits s t,pairBits s u] x := by
    funext a
    fin_cases x <;> simp [queries,sampleWord,point,pairBits,Nat.testBit]
  simp only [mat] at tab
  exact tab (singles i hi r (Or.inl rfl)) (singles k hk s (Or.inl rfl))
    (singles j hj t (Or.inr rfl)) (singles l hl u (Or.inr rfl)) h1 h2 h3

theorem directed_labels {n : ℕ} (B : Finset (Fin n)) (E : Fin n → Fin n → Bool)
    (hd : ∀ i ∈ B, E i i = false)
    (rect : ∀ i ∈ B, ∀ k ∈ B, ∀ j ∈ B, ∀ l ∈ B, E i j = true → E i l = true → E k j = true → E k l = true) :
    ∃ head tail : Fin n → ℕ, (∀ i ∈ B, head i ≠ tail i) ∧
      ∀ i ∈ B, ∀ j ∈ B, E i j = true → head i = tail j := by
  classical
  let rows (j : Fin n) := B.filter (fun i => E i j = true)
  let code (S : Finset (Fin n)) := if h : S.Nonempty then (S.min' h).val else n
  let head (i : Fin n) := code (B.filter (fun j => E i j = true))
  let tail (j : Fin n) := if h : (rows j).Nonempty then head ((rows j).min' h) else n+1
  have edge (i : Fin n) (hi : i ∈ B) (j : Fin n) (hj : j ∈ B) (hij : E i j = true) : head i = tail j := by
    have hn : (rows j).Nonempty := ⟨i,Finset.mem_filter.mpr ⟨hi,hij⟩⟩
    let k := (rows j).min' hn
    obtain ⟨hk,hkj⟩ := Finset.mem_filter.mp (Finset.min'_mem (rows j) hn)
    have eq : B.filter (fun l => E i l = true) = B.filter (fun l => E k l = true) := by
      ext l
      simp only [Finset.mem_filter]
      exact and_congr_right (fun hl => ⟨fun il => rect i hi k hk j hj l hl hij il hkj,
        fun kl => rect k hk i hi j hj l hl hkj kl hij⟩)
    simp only [tail,dite_eq_left hn]
    change head i = head k
    exact congrArg code eq
  refine ⟨head,tail,?_,edge⟩
  intro i hi he
  by_cases hn : (rows i).Nonempty
  · let k := (rows i).min' hn
    obtain ⟨hk,hki⟩ := Finset.mem_filter.mp (Finset.min'_mem (rows i) hn)
    have hkn : (B.filter (fun j => E k j = true)).Nonempty := ⟨i,Finset.mem_filter.mpr ⟨hi,hki⟩⟩
    let l := (B.filter (fun j => E k j = true)).min' hkn
    obtain ⟨hl,hkl⟩ := Finset.mem_filter.mp (Finset.min'_mem _ hkn)
    have he' : head i = head k := by simpa only [tail,dite_eq_left hn] using he
    have hel : head i = l.val := he'.trans (by simp only [head,code,dite_eq_left hkn]; rfl)
    by_cases hin : (B.filter (fun j => E i j = true)).Nonempty
    · have eq : (B.filter (fun j => E i j = true)).min' hin = l := Fin.ext (by simpa [head,code,hin] using hel)
      have hil := (Finset.mem_filter.mp (Finset.min'_mem _ hin)).2
      rw [eq] at hil
      have h := rect k hk i hi l hl i hi hkl hki hil
      rw [hd i hi] at h
      contradiction
    · simp [head,code,hin] at hel
      omega
  · simp [tail,hn] at he
    unfold head code at he
    split at he <;> omega

theorem common_formula {n : ℕ} (A : Fin n → Fin n → Bool) (C : Circuit) (hC : PEqualNP.TopForm.IsAO2 (n + n) C)
    (hout : C.output < n + n + C.size)
    (hrep : PEqualNP.Represents.Represents A C) (B : Finset (Fin n))
    (hd : ∀ i, A i i = false) (hB : B.Nonempty)
    (hsig : ∀ i ∈ B, ∀ j ∈ B, ∀ g, g < C.size → 2 ≤ (pinsG C.gates ++ [C.output]).count (n + n + g) →
      val (fun _ => none) C.gates (PEqualNP.Represents.oneEach i i) (n + n + g) =
        val (fun _ => none) C.gates (PEqualNP.Represents.oneEach j j) (n + n + g))
    (F : Finset ℕ) (hFge : ∀ k ∈ F, n + n ≤ k) (hFlt : ∀ k ∈ F, k < n + n + C.gates.length)
    (hF1 : ∀ k, n + n ≤ k → k ∉ F → (pinsG C.gates ++ [C.output]).count k ≤ 1)
    (hFf : ∀ k ∈ F, ∃ j, j < C.size ∧ k = n + n + j ∧ 2 ≤ (pinsG C.gates ++ [C.output]).count (n + n + j))
    (E : Finset ℕ) (hEF : E ⊆ F)
    (hEσ : ∀ g ∈ E, ∀ i ∈ B, val (fun _ => none) C.gates (PEqualNP.Represents.oneEach i i) g = true)
    (hEc : ∀ g ∈ E, ∀ i : Fin n, ∀ _hi : i ∈ B, 1 ≤ cv (n + n) F C.gates g ⟨i.val, by omega⟩ +
      cv (n + n) F C.gates g ⟨n + i.val, by omega⟩) :
    ∃ (H : (Fin (n+n) → Bool) → Bool) (c : Fin (n+n) → ℕ), Formula H c ∧
      (∀ i ∈ B, adjacency H i i = false) ∧ (∀ i ∈ B, ∀ j ∈ B, A i j = true → adjacency H i j = true) ∧
      (∀ a : Fin (n+n), c a ≤ (pinsG C.gates ++ [C.output]).count a.val) ∧
      ∀ i ∈ B, E.card + c (rowWire i) + c (colWire i) ≤
        (pinsG C.gates ++ [C.output]).count i.val + (pinsG C.gates ++ [C.output]).count (n+i.val) := by
  classical
  have hgs := AO_of hC
  obtain ⟨i0, hi0⟩ : ∃ i0, i0 ∈ B := hB
  obtain ⟨σ, hσ⟩ : ∃ σ : ℕ → Bool, ∀ k, σ k =
      val (fun _ => none) C.gates (PEqualNP.Represents.oneEach i0 i0) k := ⟨_, fun _ => rfl⟩
  have hσB : ∀ i ∈ B, ∀ k ∈ F, val (fun _ => none) C.gates (PEqualNP.Represents.oneEach i i) k = σ k := by
    intro i hi k hk
    obtain ⟨j, hj, rfl, h2⟩ := hFf k hk
    rw [hσ]
    exact hsig i hi i0 hi0 j hj h2
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℕ → Option Bool, ∀ k, ρ k = if k ∈ F then some (σ k) else none :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨F0, hF0⟩ : ∃ F0 : Finset ℕ, F0 = F.filter (fun g => σ g = false) := ⟨_, rfl⟩
  have hρF : ∀ k, k ∈ F → ρ k ≠ none := by
    intro k hk
    rw [hρ]
    simp [hk]
  obtain ⟨HX, hHX⟩ : ∃ HX : List Bool → Bool, ∀ X, HX X = (R ρ C.gates X C.output ||
      decide (∃ g, g ∈ F0 ∧ val ρ C.gates X g = true)) := ⟨_, fun _ => rfl⟩
  have hdiag : ∀ i ∈ B, HX (PEqualNP.Represents.oneEach i i) = false := by
    intro i hi
    have hxl := oneEach_len i i
    have hvs := val_selfs (ρ := ρ) hxl (n + n + C.gates.length) C.gates hgs (fun k v hk _ _ => by
      rw [hρ] at hk
      by_cases hkF : k ∈ F
      · simp only [hkF, ite_true, Option.some.injEq] at hk
        rw [← hk]
        exact hσB i hi k hkF
      · simp [hkF] at hk)
    have he : val (fun _ => none) C.gates (PEqualNP.Represents.oneEach i i) C.output = false := by
      rw [← R_none_eq, R_none, hrep]
      exact hd i
    have hRo : R ρ C.gates (PEqualNP.Represents.oneEach i i) C.output = false := by
      unfold R
      rw [hρ]
      by_cases hoF : C.output ∈ F
      · simp only [hoF, ite_true, Option.getD_some]
        rw [← hσB i hi _ hoF]
        exact he
      · simp only [hoF, ite_false, Option.getD_none]
        rw [hvs _ (by unfold Circuit.size at hout; omega)]
        exact he
    rw [hHX, hRo, Bool.false_or, decide_eq_false_iff_not]
    rintro ⟨g, hg, h⟩
    rw [hF0] at hg
    obtain ⟨hgF, hg0⟩ := Finset.mem_filter.mp hg
    have hlt := hFlt g hgF
    rw [hvs g (by omega), hσB i hi g hgF, hg0] at h
    exact absurd h (by simp)
  have hcross : ∀ i ∈ B, ∀ j ∈ B, A i j = true → HX (PEqualNP.Represents.oneEach i j) = true := by
    intro i hi j hj hij
    have hxl := oneEach_len i j
    have he : val (fun _ => none) C.gates (PEqualNP.Represents.oneEach i j) C.output = true := by
      rw [← R_none_eq, R_none, hrep]
      exact hij
    obtain ⟨Xc, hXc⟩ : ∃ Xc, Xc = PEqualNP.Represents.oneEach i j := ⟨_, rfl⟩
    rw [← hXc] at hxl he ⊢
    rw [hHX, Bool.or_eq_true, decide_eq_true_eq]
    by_cases hbad : ∃ g ∈ F, val (fun _ => none) C.gates Xc g = true ∧ σ g = false
    · right
      obtain ⟨T, hT⟩ : ∃ T : Finset ℕ, T = F.filter
          (fun g => val (fun _ => none) C.gates Xc g = true ∧ σ g = false) := ⟨_, rfl⟩
      have hTne : T.Nonempty := by
        obtain ⟨g, hg, h⟩ := hbad
        exact ⟨g, by rw [hT]; exact Finset.mem_filter.mpr ⟨hg, h⟩⟩
      obtain ⟨g, hgT, hgmin⟩ : ∃ g ∈ T, ∀ b ∈ T, g ≤ b :=
        ⟨T.min' hTne, Finset.min'_mem _ _, fun b hb => Finset.min'_le _ _ hb⟩
      rw [hT] at hgT
      obtain ⟨hgF, hgv, hgs0⟩ := Finset.mem_filter.mp hgT
      refine ⟨g, by rw [hF0]; exact Finset.mem_filter.mpr ⟨hgF, hgs0⟩, ?_⟩
      obtain ⟨ρ3, hρ3⟩ : ∃ ρ3 : ℕ → Option Bool, ∀ k, ρ3 k = if k < g then
          (if k ∈ F then some (val (fun _ => none) C.gates Xc k) else none) else ρ k := ⟨_, fun _ => rfl⟩
      have hle : le2 ρ3 ρ := by
        intro k
        rw [hρ3, hρ]
        by_cases hk : k < g
        · by_cases hkF : k ∈ F
          · simp only [hk, hkF, ite_true]
            cases hv : val (fun _ => none) C.gates Xc k with
            | false => right; left; rfl
            | true =>
              right; right
              have h5 : σ k = true := by
                by_contra hc
                have hkT : k ∈ T := by
                  rw [hT]
                  exact Finset.mem_filter.mpr ⟨hkF, hv, by simpa using hc⟩
                have := hgmin k hkT
                omega
              rw [h5]
          · left; simp [hk, hkF]
        · left; simp [hk]
      have h3 : val ρ3 C.gates Xc g = val (fun _ => none) C.gates Xc g :=
        val_selfs hxl g C.gates hgs (fun k v hk hkg _ => by
          rw [hρ3] at hk
          by_cases hkF : k ∈ F
          · simp only [hkg, hkF, ite_true, Option.some.injEq] at hk
            exact hk
          · simp [hkg, hkF] at hk) g (le_refl g)
      exact val_mono hle hxl hxl (fun _ h => h) C.gates hgs g (by rw [h3]; exact hgv)
    · left
      obtain ⟨ρ1, hρ1⟩ : ∃ ρ1 : ℕ → Option Bool, ∀ k, ρ1 k =
          if k ∈ F then some (val (fun _ => none) C.gates Xc k) else none := ⟨_, fun _ => rfl⟩
      have hle : le2 ρ1 ρ := by
        intro k
        rw [hρ1, hρ]
        by_cases hkF : k ∈ F
        · simp only [hkF, ite_true]
          cases hv : val (fun _ => none) C.gates Xc k with
          | false => right; left; rfl
          | true =>
            right; right
            have h5 : σ k = true := by
              by_contra hc
              exact hbad ⟨k, hkF, hv, by simpa using hc⟩
            rw [h5]
        · left; simp [hkF]
      have hvs := val_selfs (ρ := ρ1) hxl (n + n + C.gates.length) C.gates hgs (fun k v hk _ _ => by
        rw [hρ1] at hk
        by_cases hkF : k ∈ F
        · simp only [hkF, ite_true, Option.some.injEq] at hk
          exact hk
        · simp [hkF] at hk)
      have hR1 : R ρ1 C.gates Xc C.output = true := by
        unfold R
        rw [hρ1]
        by_cases hoF : C.output ∈ F
        · simp only [hoF, ite_true, Option.getD_some]
          exact he
        · simp only [hoF, ite_false, Option.getD_none]
          rw [hvs _ (by unfold Circuit.size at hout; omega)]
          exact he
      exact R_mono hle hxl hxl (fun _ h => h) C.gates hgs C.output hR1
  let c := ce (n+n) F C.gates C.output + ∑ g ∈ F0, cv (n+n) F C.gates g
  refine ⟨fun z => HX (List.ofFn z),c,?_,?_,?_,?_,?_⟩
  · have p0 : Formula (fun z => R ρ C.gates (List.ofFn z) C.output) (ce (n+n) F C.gates C.output) :=
      fun _ h => region_read h F ρ C.gates hgs C.output hout (fun i _ hi => hρF i hi)
    have pt : ∀ g ∈ F0, Formula (fun z => val ρ C.gates (List.ofFn z) g) (cv (n+n) F C.gates g) :=
      fun g hg _ h => region h F ρ C.gates hgs g (hFlt g (by rw [hF0] at hg; exact (Finset.mem_filter.mp hg).1))
        (fun i _ hi => hρF i hi)
    have hh := formula_or (fun g z => val ρ C.gates (List.ofFn z) g) (fun g => cv (n+n) F C.gates g)
      _ _ p0 F0 pt
    convert hh using 1
    funext z
    exact hHX _
  · intro i hi
    simpa only [adjacency,sample_pair] using hdiag i hi
  · intro i hi j hj hh
    simpa only [adjacency,sample_pair] using hcross i hi j hj hh
  · intro a
    have hh := count_le hFge C.gates hgs hFlt C.output hout hF1 a
    have sub := Finset.sum_le_sum_of_subset (f := fun g => cv (n+n) F C.gates g a)
      (show F0 ⊆ F by rw [hF0]; exact Finset.filter_subset _ _)
    simp only [c,Pi.add_apply,Finset.sum_apply] at hh ⊢
    omega
  · intro i hi
    have hcl2 := count_le hFge C.gates hgs hFlt C.output hout hF1
    have e1 := hcl2 ⟨i.val, by omega⟩
    have e2 := hcl2 ⟨n + i.val, by omega⟩
    have s1 : ∀ k : Fin (n + n), ∑ g ∈ F0, cv (n + n) F C.gates g k ≤ ∑ g ∈ F, cv (n + n) F C.gates g k :=
      fun k => Finset.sum_le_sum_of_subset (by rw [hF0]; exact Finset.filter_subset _ _)
    have hdis : Disjoint F0 E := by
      rw [Finset.disjoint_left]
      intro g hg0 hgE
      rw [hF0] at hg0
      have h7 := (Finset.mem_filter.mp hg0).2
      rw [hσ, hEσ g hgE i0 hi0] at h7
      exact absurd h7 (by simp)
    have s2 := Finset.sum_le_sum_of_subset (f := fun g => cv (n + n) F C.gates g ⟨i.val, by omega⟩ +
      cv (n + n) F C.gates g ⟨n + i.val, by omega⟩)
      (show F0 ∪ E ⊆ F from Finset.union_subset (by rw [hF0]; exact Finset.filter_subset _ _) hEF)
    rw [Finset.sum_union hdis] at s2
    have s3 : E.card ≤ ∑ g ∈ E, (cv (n + n) F C.gates g ⟨i.val, by omega⟩ +
        cv (n + n) F C.gates g ⟨n + i.val, by omega⟩) := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum (fun g hg => hEc g hg i hi)
    simp only [Finset.sum_add_distrib] at s2 s3
    simp only [rowWire,colWire,c,Pi.add_apply,Finset.sum_apply] at e1 e2 ⊢
    omega

theorem edge_charge {n : ℕ} (H : (Fin (n+n) → Bool) → Bool) (c : Fin (n+n) → ℕ) (hF : Formula H c)
    (i j : Fin n) (di : adjacency H i i = false) (dj : adjacency H j j = false) (edge : adjacency H i j = true) :
    0 < c (rowWire i) ∧ 0 < c (colWire j) := by
  have dep := hF _ (BaseD_closed _)
  have mono := hF _ (points_closed _)
  constructor
  · by_contra! he
    have eq := dep (pairBits (rowWire i) (colWire j)) (point (colWire j)) (fun a ha => by
      have ne : a ≠ rowWire i := by rintro rfl; omega
      simp [pairBits,point,ne])
    have ho := mono _ (pairBits (rowWire j) (colWire j)) (fun a ha => by
      simp only [point,decide_eq_true_eq] at ha
      exact decide_eq_true (Or.inr ha)) (eq ▸ edge : H (point (colWire j)) = true)
    exact absurd ho (by change adjacency H j j ≠ true; rw [dj]; decide)
  · by_contra! he
    have eq := dep (pairBits (rowWire i) (colWire j)) (point (rowWire i)) (fun a ha => by
      have ne : a ≠ colWire j := by rintro rfl; omega
      simp [pairBits,point,ne])
    have ho := mono _ (pairBits (rowWire i) (colWire i)) (fun a ha => by
      simp only [point,decide_eq_true_eq] at ha
      exact decide_eq_true (Or.inl ha)) (eq ▸ edge : H (point (rowWire i)) = true)
    exact absurd ho (by change adjacency H i i ≠ true; rw [di]; decide)

theorem solve {n : ℕ} (A : Fin n → Fin n → Bool) (C : Circuit) (hC : PEqualNP.TopForm.IsAO2 (n+n) C)
    (hout : C.output < n+n+C.size) (hrep : PEqualNP.Represents.Represents A C) (hd : ∀ i, A i i = false)
    (forks : Finset ℕ) (hforks : forks = (Finset.range C.size).filter
      (fun j => 2 ≤ (pinsG C.gates ++ [C.output]).count (n+n+j)))
    (sig : Fin n → Finset ℕ) (hsigd : ∀ i, sig i = forks.filter (fun j =>
      (C.wires (PEqualNP.Represents.oneEach i i)).getD (n+n+j) false = true))
    (D : Finset ℕ) (B : Finset (Fin n)) (hB : ∀ i ∈ B,
      (pinsG C.gates ++ [C.output]).count i.val ≤ 1 ∧ (pinsG C.gates ++ [C.output]).count (n+i.val) ≤ 1 ∧
      excS (n+n) forks C.gates (sig i) = D) :
    ∃ head tail : Fin n → ℕ, (∀ i ∈ B, head i ≠ tail i) ∧
      (∀ i ∈ B, ∀ j ∈ B, A i j = true → head i = tail j) ∧
      ∀ i ∈ B, D.card + (if (B.filter (fun j => A i j = true)).Nonempty then 1 else 0) +
        (if (B.filter (fun j => A j i = true)).Nonempty then 1 else 0) ≤
        (pinsG C.gates ++ [C.output]).count i.val + (pinsG C.gates ++ [C.output]).count (n+i.val) := by
  classical
  by_cases hn : B.Nonempty
  · obtain ⟨i0,hi0⟩ := hn
    obtain ⟨F,hFge,hFlt,hF1,hFiff,hsm,hsub,hexcc⟩ := exc_setup C hC hout forks hforks sig hsigd
    have hE2 := sig_equal C hC hout forks hforks sig hsigd
    have hBs : ∀ i ∈ B, sig i = sig i0 := fun i hi => (hE2 i i0).mp (((hB i hi).2.2).trans ((hB i0 hi0).2.2).symm)
    have hfm (j : ℕ) : j ∈ forks ↔ j < C.size ∧ 2 ≤ (pinsG C.gates ++ [C.output]).count (n+n+j) := by
      rw [hforks,Finset.mem_filter,Finset.mem_range]
    have hFf : ∀ k ∈ F, ∃ j, j < C.size ∧ k = n+n+j ∧ 2 ≤ (pinsG C.gates ++ [C.output]).count (n+n+j) := by
      intro k hk
      obtain ⟨hkN,hj⟩ := (hFiff k).mp hk
      obtain ⟨hlt,hc⟩ := (hfm _).mp hj
      exact ⟨_,hlt,by omega,hc⟩
    obtain ⟨H,c,hF,hdiag,hcross,hraw,hcharge⟩ := common_formula A C hC hout hrep B hd ⟨i0,hi0⟩
      (fun i hi j hj g hg h2 => by
        have hgf : g ∈ forks := (hfm g).mpr ⟨hg, h2⟩
        apply Bool.eq_iff_iff.mpr
        constructor
        · intro h
          have h5 : g ∈ sig i := (hsm i g).mpr ⟨hgf, h⟩
          rw [hBs i hi, ← hBs j hj] at h5
          exact ((hsm j g).mp h5).2
        · intro h
          have h5 : g ∈ sig j := (hsm j g).mpr ⟨hgf, h⟩
          rw [hBs j hj, ← hBs i hi] at h5
          exact ((hsm i g).mp h5).2)
      F hFge hFlt hF1 hFf ((excS (n + n) forks C.gates (sig i0)).image (fun j => n + n + j))
      (by
        intro k hk
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
        rw [hFiff]
        have e : n + n + j - (n + n) = j := by omega
        rw [e]
        exact ⟨by omega, ((hsm i0 j).mp (hsub i0 j hj)).1⟩)
      (by
        intro k hk i hi
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
        have h5 := hsub i0 j hj
        rw [← hBs i hi] at h5
        exact ((hsm i j).mp h5).2)
      (by
        intro k hk i hi
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
        rw [← hBs i hi] at hj
        exact hexcc i j hj)
    have rect := rectangle H c hF B (fun i hi => ⟨(hraw (rowWire i)).trans (hB i hi).1,
      (hraw (colWire i)).trans (hB i hi).2.1⟩) hdiag
    obtain ⟨head,tail,dis,links⟩ := directed_labels B (adjacency H) hdiag rect
    refine ⟨head,tail,dis,fun i hi j hj hh => links i hi j hj (hcross i hi j hj hh),?_⟩
    intro i hi
    have hh := hcharge i hi
    rw [Finset.card_image_of_injective _ (fun x y h => by omega), (hB i0 hi0).2.2] at hh
    have hrow : (if (B.filter (fun j => A i j = true)).Nonempty then 1 else 0) ≤ c (rowWire i) := by
      split
      · rename_i hn
        obtain ⟨j,hj⟩ := hn
        obtain ⟨hj,he⟩ := Finset.mem_filter.mp hj
        exact (edge_charge H c hF i j (hdiag i hi) (hdiag j hj) (hcross i hi j hj he)).1
      · exact Nat.zero_le _
    have hcol : (if (B.filter (fun j => A j i = true)).Nonempty then 1 else 0) ≤ c (colWire i) := by
      split
      · rename_i hn
        obtain ⟨j,hj⟩ := hn
        obtain ⟨hj,he⟩ := Finset.mem_filter.mp hj
        exact (edge_charge H c hF j i (hdiag j hj) (hdiag i hi) (hcross j hj i hi he)).2
      · exact Nat.zero_le _
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
    exact ⟨fun _ => 0,fun _ => 1,by simp,by simp,by simp⟩


end PEqualNP.Outside.L_lib_2625_aux

theorem PEqualNP.Outside.L_lib_2625 :
let pins := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
  C.gates.flatMap (fun g => g.inputs) ++ [C.output]
∀ (n : ℕ) (A : Fin n → Fin n → Bool) (C : PEqualNP.CircuitLowerBounds.Circuit), 2 ≤ n →
  PEqualNP.TopForm.IsAO2 (n+n) C → C.output < n+n+C.size →
  (∀ j : Fin C.size, 0 < (pins C).count (n+n+j.val)) →
  PEqualNP.Represents.Represents A C → (∀ i, A i i = false) →
  let forks := (Finset.range C.size).filter (fun j => 2 ≤ (pins C).count (n+n+j))
  let sig := fun (i : Fin n) => forks.filter (fun j =>
    (C.wires (PEqualNP.Represents.oneEach i i)).getD (n+n+j) false = true)
  let frozen := fun (S : Finset ℕ) =>
    C.gates.foldl (fun (w : List Bool) g =>
      let j := w.length - (n+n)
      let b := if j ∈ forks then decide (j ∈ S)
               else g.op.eval (g.inputs.map (fun a => w.getD a false))
      w ++ [b]) (List.replicate (n+n) false)
  let exc := fun (i : Fin n) => (sig i).filter (fun j =>
    let g := C.gates.getD j ⟨PEqualNP.CircuitLowerBounds.GateOp.or, []⟩
    g.op.eval (g.inputs.map (fun a => (frozen (sig i)).getD a false)) = false)
  ∀ D : Finset ℕ,
    let B := Finset.univ.filter (fun i : Fin n =>
      (pins C).count i.val ≤ 1 ∧ (pins C).count (n+i.val) ≤ 1 ∧ exc i = D)
    ∃ head tail : Fin n → ℕ,
      (∀ i ∈ B, head i ≠ tail i) ∧
      (∀ i ∈ B, ∀ j ∈ B, A i j = true → head i = tail j) ∧
      ∀ i ∈ B, D.card + (if (B.filter (fun j => A i j = true)).Nonempty then 1 else 0) +
        (if (B.filter (fun j => A j i = true)).Nonempty then 1 else 0) ≤
        (pins C).count i.val + (pins C).count (n+i.val) := by
  intro pins n A C _ hC hout _ hrep hd forks sig frozen exc D B
  apply PEqualNP.Outside.L_lib_2625_aux.solve A C hC hout hrep hd forks rfl sig (fun _ => rfl) D B
  intro i hi
  exact (Finset.mem_filter.mp hi).2
