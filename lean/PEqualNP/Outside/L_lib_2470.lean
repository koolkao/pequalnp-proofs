import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2470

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

theorem le2_upd (ρ : ℕ → Option Bool) (g : ℕ) :
    le2 (Function.update ρ g (some false)) (Function.update ρ g (some true)) := by
  intro i
  by_cases h : i = g
  · subst h; right; left; simp
  · left; rw [Function.update_of_ne h, Function.update_of_ne h]

theorem W_self {n : ℕ} {ρ : ℕ → Option Bool} {g : ℕ} (hg : ρ g = none) {x : List Bool} (hx : x.length = n)
    (v : Bool) (gs : List Gate) (hgs : AO n gs) (hv : g < n + gs.length → val ρ gs x g = v) :
    W (Function.update ρ g (some v)) gs x = W ρ gs x := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs gl ih =>
    obtain ⟨a, b, ha, hb, hin, hop⟩ := AO_last hgs
    have ih := ih (AO_init hgs) (fun h => by rw [← hv (by simp; omega), val_lt hx h])
    have hR : ∀ i, i < n + gs.length → R (Function.update ρ g (some v)) gs x i = R ρ gs x i := by
      intro i hi
      unfold R val
      rw [ih]
      by_cases hig : i = g
      · subst hig
        have h2 := hv (by simp; omega)
        rw [val_lt hx hi] at h2
        simp [hg, ← h2, val]
      · rw [Function.update_of_ne hig]
    rw [W_snoc, W_snoc, ih, hin]
    simp [hR a ha, hR b hb]

theorem R_self {n : ℕ} {ρ : ℕ → Option Bool} {g : ℕ} (hg : ρ g = none) {x : List Bool} (hx : x.length = n)
    (gs : List Gate) (hgs : AO n gs) (o : ℕ) :
    R (Function.update ρ g (some (val ρ gs x g))) gs x o = R ρ gs x o := by
  have hW := W_self hg hx (val ρ gs x g) gs hgs (fun _ => rfl)
  have hv : val (Function.update ρ g (some (val ρ gs x g))) gs x o = val ρ gs x o := by
    show (W _ gs x).getD o false = _
    rw [hW]
    rfl
  unfold R
  rw [hv]
  by_cases h : o = g
  · subst h; simp [hg]
  · rw [Function.update_of_ne h]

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

theorem ce_lt {n : ℕ} {F : Finset ℕ} {gs : List Gate} {g : Gate} {k : ℕ} (hk : k < n + gs.length) :
    ce n F (gs ++ [g]) k = ce n F gs k := by
  unfold ce
  rw [cv_lt hk]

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

theorem master {n : ℕ} {Base : ((Fin n → Bool) → Bool) → (Fin n → ℕ) → Prop}
    {Lvl : ℕ → ((Fin n → Bool) → Bool) → (Fin n → ℕ) → Prop} (hB : Closed Base)
    (h0 : ∀ h c, Base h c → Lvl 0 h c)
    (hstep : ∀ (m : ℕ) (h0 h1 T h : (Fin n → Bool) → Bool) (E cg : Fin n → ℕ), Lvl m h0 E → Lvl m h1 E →
      Base T cg → (∀ x, h0 x = true → h1 x = true) → (∀ x, h x = (h0 x || (T x && h1 x))) →
      Lvl (m + 1) h (E + cg))
    (gs : List Gate) (hgs : AO n gs) (F : Finset ℕ) (hF : ∀ k ∈ F, k < n + gs.length) (o : ℕ)
    (ho : o < n + gs.length) :
    ∀ (m : ℕ) (U : Finset ℕ), U.card = m → U ⊆ F → (∀ a ∈ U, ∀ b ∈ F, a < b → b ∈ U) →
      ∀ ρ : ℕ → Option Bool, (∀ k, ρ k ≠ none ↔ (k ∈ F ∧ k ∉ U)) →
      Lvl m (fun x => R ρ gs (List.ofFn x) o) (ce n F gs o + ∑ k ∈ U, cv n F gs k) := by
  intro m
  induction m with
  | zero =>
    intro U hU _ _ ρ hρ
    have hU0 : U = ∅ := Finset.card_eq_zero.mp hU
    subst hU0
    simp only [Finset.sum_empty, add_zero]
    exact h0 _ _ (region_read hB F ρ gs hgs o ho (fun i _ hi => (hρ i).mpr ⟨hi, by simp⟩))
  | succ m ih =>
    intro U hU hUF hup ρ hρ
    have hne : U.Nonempty := by rw [← Finset.card_pos]; omega
    obtain ⟨g, hgU, hgmin⟩ : ∃ g ∈ U, ∀ b ∈ U, g ≤ b :=
      ⟨U.min' hne, Finset.min'_mem _ _, fun b hb => Finset.min'_le _ _ hb⟩
    have hρg : ρ g = none := by
      by_contra hc
      exact ((hρ g).mp hc).2 hgU
    have hcard : (U.erase g).card = m := by rw [Finset.card_erase_of_mem hgU]; omega
    have hsub : U.erase g ⊆ F := (Finset.erase_subset _ _).trans hUF
    have hup' : ∀ a ∈ U.erase g, ∀ b ∈ F, a < b → b ∈ U.erase g := by
      intro a ha b hb hab
      have haU := Finset.mem_of_mem_erase ha
      have h1 := hgmin a haU
      exact Finset.mem_erase.mpr ⟨by omega, hup a haU b hb hab⟩
    have hρ' : ∀ v : Bool, ∀ k, Function.update ρ g (some v) k ≠ none ↔ (k ∈ F ∧ k ∉ U.erase g) := by
      intro v k
      by_cases hk : k = g
      · subst hk
        simp [hUF hgU]
      · rw [Function.update_of_ne hk, hρ k]
        simp [Finset.mem_erase, hk]
    have L0 := ih (U.erase g) hcard hsub hup' _ (hρ' false)
    have L1 := ih (U.erase g) hcard hsub hup' _ (hρ' true)
    have hT : Base (fun x : Fin n → Bool => val ρ gs (List.ofFn x) g) (cv n F gs g) :=
      region hB F ρ gs hgs g (hF g (hUF hgU)) (fun i hi hiF => (hρ i).mpr ⟨hiF, fun hiU => by
        have h1 := hgmin i hiU
        omega⟩)
    have hmono : ∀ x : Fin n → Bool, R (Function.update ρ g (some false)) gs (List.ofFn x) o = true →
        R (Function.update ρ g (some true)) gs (List.ofFn x) o = true := fun x hx =>
      R_mono (n := n) (le2_upd ρ g) (by simp) (by simp) (fun _ h => h) gs hgs o hx
    have key := hstep m _ _ _ (fun x => R ρ gs (List.ofFn x) o) _ _ L0 L1 hT hmono (by
      intro x
      have hs := R_self hρg (x := List.ofFn x) (n := n) (by simp) gs hgs o
      have hm := hmono x
      show R ρ gs (List.ofFn x) o = (R (Function.update ρ g (some false)) gs (List.ofFn x) o ||
        (val ρ gs (List.ofFn x) g && R (Function.update ρ g (some true)) gs (List.ofFn x) o))
      rw [← hs]
      cases val ρ gs (List.ofFn x) g with
      | false => simp
      | true =>
        revert hm
        cases R (Function.update ρ g (some false)) gs (List.ofFn x) o <;>
          cases R (Function.update ρ g (some true)) gs (List.ofFn x) o <;> simp)
    have e : ce n F gs o + ∑ k ∈ U, cv n F gs k =
        (ce n F gs o + ∑ k ∈ U.erase g, cv n F gs k) + cv n F gs g := by
      rw [add_assoc, Finset.sum_erase_add _ _ hgU]
    rw [e]
    exact key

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

def sg {n : ℕ} (i : Fin n) : Fin n → Bool := fun t => decide (t ∈ ({i} : Finset (Fin n)))

def pr {n : ℕ} (i j : Fin n) : Fin n → Bool := fun t => decide (t ∈ ({i, j} : Finset (Fin n)))

def Rej {n : ℕ} (h : (Fin n → Bool) → Bool) (I : Finset (Fin n)) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, i ≠ j → h (pr i j) = false

def Lv {n : ℕ} (a : ℚ) (m : ℕ) (h : (Fin n → Bool) → Bool) (c : Fin n → ℕ) : Prop :=
  ∀ P : Finset (Fin n), (∀ i ∈ P, h (sg i) = false) → ∀ w : Fin n → ℚ, (∀ i ∈ P, 0 ≤ w i) →
    ∃ I : Finset (Fin n), I ⊆ P ∧ Rej h I ∧ ∑ i ∈ P, w i * a ^ c i ≤ (1 + a) ^ m * ∑ i ∈ I, w i

def Bs {n : ℕ} (a : ℚ) (h : (Fin n → Bool) → Bool) (c : Fin n → ℕ) : Prop :=
  (∀ x, h x = true) ∨ (Lv a 0 h c ∧ ∀ i, h (sg i) = true → 1 ≤ c i)

theorem Lv_mono {n : ℕ} {a : ℚ} (ha0 : 0 < a) (ha1 : a ≤ 1) {m : ℕ} {h : (Fin n → Bool) → Bool}
    {c c' : Fin n → ℕ} (hc : ∀ i, c i ≤ c' i) (hL : Lv a m h c) : Lv a m h c' := by
  intro P hP w hw
  obtain ⟨I, hI, hr, hs⟩ := hL P hP w hw
  refine ⟨I, hI, hr, le_trans (Finset.sum_le_sum (fun i hi => ?_)) hs⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ha0.le ha1 (hc i)) (hw i hi)

theorem Bs_const {n : ℕ} {a : ℚ} (ha0 : 0 < a) (ha1 : a ≤ 1) (b : Bool) (c : Fin n → ℕ) :
    Bs a (fun _ => b) c := by
  cases b with
  | true => left; intro x; rfl
  | false =>
    right
    refine ⟨?_, fun i hi => absurd hi (by simp)⟩
    intro P _ w hw
    refine ⟨P, subset_refl P, fun _ _ _ _ _ => rfl, ?_⟩
    rw [pow_zero, one_mul]
    exact Finset.sum_le_sum (fun i hi => mul_le_of_le_one_right (hw i hi) (pow_le_one₀ ha0.le ha1))

theorem Bs_leaf {n : ℕ} (a : ℚ) (i0 : Fin n) : Bs a (fun x => x i0) (Pi.single i0 1) := by
  right
  refine ⟨?_, ?_⟩
  · intro P hP w _
    have hne : ∀ i ∈ P, i ≠ i0 := by
      intro i hi h
      have h2 := hP i hi
      subst h
      simp [sg] at h2
    refine ⟨P, subset_refl P, ?_, ?_⟩
    · intro i hi j hj _
      have h1 := hne i hi
      have h2 := hne j hj
      simp [pr, Ne.symm h1, Ne.symm h2]
    · rw [pow_zero, one_mul]
      refine le_of_eq (Finset.sum_congr rfl (fun i hi => ?_))
      simp [hne i hi]
  · intro i hi
    have h : i0 = i := by simpa [sg] using hi
    subst h
    simp

theorem Bs_or {n : ℕ} {a : ℚ} (ha0 : 0 < a) (h1 : (Fin n → Bool) → Bool) (c1 : Fin n → ℕ)
    (h2 : (Fin n → Bool) → Bool) (c2 : Fin n → ℕ) (B1 : Bs a h1 c1) (B2 : Bs a h2 c2) :
    Bs a (fun x => h1 x || h2 x) (c1 + c2) := by
  rcases B1 with t1 | ⟨L1, s1⟩
  · left; intro x; simp [t1 x]
  rcases B2 with t2 | ⟨L2, s2⟩
  · left; intro x; simp [t2 x]
  right
  refine ⟨?_, ?_⟩
  · intro P hP w hw
    have hP12 : ∀ i ∈ P, h1 (sg i) = false ∧ h2 (sg i) = false := by
      intro i hi
      have h : (h1 (sg i) || h2 (sg i)) = false := hP i hi
      rwa [Bool.or_eq_false_iff] at h
    obtain ⟨I1, hI1, r1, e1⟩ := L1 P (fun i hi => (hP12 i hi).1) (fun i => w i * a ^ c2 i)
      (fun i hi => mul_nonneg (hw i hi) (pow_nonneg ha0.le _))
    obtain ⟨I2, hI2, r2, e2⟩ := L2 I1 (fun i hi => (hP12 i (hI1 hi)).2) w (fun i hi => hw i (hI1 hi))
    refine ⟨I2, hI2.trans hI1, ?_, ?_⟩
    · intro i hi j hj hij
      show (h1 (pr i j) || h2 (pr i j)) = false
      rw [r1 i (hI2 hi) j (hI2 hj) hij, r2 i hi j hj hij]
      rfl
    · simp only [pow_zero, one_mul] at e1 e2 ⊢
      calc ∑ i ∈ P, w i * a ^ (c1 + c2) i = ∑ i ∈ P, w i * a ^ c2 i * a ^ c1 i :=
            Finset.sum_congr rfl (fun i _ => by rw [Pi.add_apply, pow_add]; ring)
        _ ≤ ∑ i ∈ I1, w i * a ^ c2 i := e1
        _ ≤ ∑ i ∈ I2, w i := e2
  · intro i hi
    have h : (h1 (sg i) || h2 (sg i)) = true := hi
    rw [Bool.or_eq_true] at h
    rw [Pi.add_apply]
    rcases h with h | h
    · have := s1 i h; omega
    · have := s2 i h; omega

theorem Bs_and {n : ℕ} {a : ℚ} (ha0 : 0 < a) (ha2 : a ≤ 1 / 2) (h1 : (Fin n → Bool) → Bool)
    (c1 : Fin n → ℕ) (h2 : (Fin n → Bool) → Bool) (c2 : Fin n → ℕ) (B1 : Bs a h1 c1) (B2 : Bs a h2 c2) :
    Bs a (fun x => h1 x && h2 x) (c1 + c2) := by
  classical
  have ha1 : a ≤ 1 := by linarith
  rcases B1 with t1 | ⟨L1, s1⟩
  · have e : (fun x => h1 x && h2 x) = h2 := by funext x; simp [t1 x]
    rw [e]
    rcases B2 with t2 | ⟨L2, s2⟩
    · left; exact t2
    · right
      exact ⟨Lv_mono ha0 ha1 (fun i => by simp) L2, fun i hi => by
        have := s2 i hi
        rw [Pi.add_apply]; omega⟩
  rcases B2 with t2 | ⟨L2, s2⟩
  · have e : (fun x => h1 x && h2 x) = h1 := by funext x; simp [t2 x]
    rw [e]
    right
    exact ⟨Lv_mono ha0 ha1 (fun i => by simp) L1, fun i hi => by
      have := s1 i hi
      rw [Pi.add_apply]; omega⟩
  right
  refine ⟨?_, fun i hi => ?_⟩
  · intro P hP w hw
    obtain ⟨I1, hI1, r1, e1⟩ := L1 (P.filter (fun i => h1 (sg i) = false))
      (fun i hi => (Finset.mem_filter.mp hi).2) w (fun i hi => hw i (Finset.mem_filter.mp hi).1)
    obtain ⟨I2, hI2, r2, e2⟩ := L2 (P.filter (fun i => h2 (sg i) = false))
      (fun i hi => (Finset.mem_filter.mp hi).2) w (fun i hi => hw i (Finset.mem_filter.mp hi).1)
    simp only [pow_zero, one_mul] at e1 e2 ⊢
    have hterm : ∀ i ∈ P, w i * a ^ (c1 + c2) i ≤
        (1 / 2) * ((if h1 (sg i) = false then w i * a ^ c1 i else 0) +
          (if h2 (sg i) = false then w i * a ^ c2 i else 0)) := by
      intro i hi
      have hwi := hw i hi
      have hp1 : a ^ c1 i ≤ 1 := pow_le_one₀ ha0.le ha1
      have hp2 : a ^ c2 i ≤ 1 := pow_le_one₀ ha0.le ha1
      have hq1 : 0 ≤ a ^ c1 i := pow_nonneg ha0.le _
      have hq2 : 0 ≤ a ^ c2 i := pow_nonneg ha0.le _
      have hh : (h1 (sg i) && h2 (sg i)) = false := hP i hi
      rw [Pi.add_apply, pow_add]
      split_ifs with hb1 hb2 hb2
      · nlinarith [mul_nonneg (mul_nonneg hwi hq1) (sub_nonneg.2 hp2),
          mul_nonneg (mul_nonneg hwi hq2) (sub_nonneg.2 hp1)]
      · have hb2' : h2 (sg i) = true := by simpa using hb2
        have hc2 := s2 i hb2'
        have hle : a ^ c2 i ≤ a := pow_le_of_le_one ha0.le ha1 (by omega)
        nlinarith [mul_nonneg (mul_nonneg hwi hq1) (sub_nonneg.2 (hle.trans ha2))]
      · have hb1' : h1 (sg i) = true := by simpa using hb1
        have hc1 := s1 i hb1'
        have hle : a ^ c1 i ≤ a := pow_le_of_le_one ha0.le ha1 (by omega)
        nlinarith [mul_nonneg (mul_nonneg hwi hq2) (sub_nonneg.2 (hle.trans ha2))]
      · have hb1' : h1 (sg i) = true := by simpa using hb1
        have hb2' : h2 (sg i) = true := by simpa using hb2
        rw [hb1', hb2'] at hh
        exact absurd hh (by simp)
    have hsum : ∑ i ∈ P, w i * a ^ (c1 + c2) i ≤
        (1 / 2) * ((∑ i ∈ P.filter (fun i => h1 (sg i) = false), w i * a ^ c1 i) +
          (∑ i ∈ P.filter (fun i => h2 (sg i) = false), w i * a ^ c2 i)) := by
      rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_le_sum hterm
    by_cases hc : ∑ i ∈ I2, w i ≤ ∑ i ∈ I1, w i
    · refine ⟨I1, hI1.trans (Finset.filter_subset _ _), ?_, by linarith⟩
      intro i hi j hj hij
      show (h1 (pr i j) && h2 (pr i j)) = false
      rw [r1 i hi j hj hij]
      rfl
    · refine ⟨I2, hI2.trans (Finset.filter_subset _ _), ?_, by linarith⟩
      intro i hi j hj hij
      show (h1 (pr i j) && h2 (pr i j)) = false
      rw [r2 i hi j hj hij]
      simp
  · have h : (h1 (sg i) && h2 (sg i)) = true := hi
    rw [Bool.and_eq_true] at h
    have := s1 i h.1
    rw [Pi.add_apply]
    omega

theorem Bs_closed {n : ℕ} {a : ℚ} (ha0 : 0 < a) (ha2 : a ≤ 1 / 2) : Closed (Bs (n := n) a) :=
  ⟨Bs_const ha0 (by linarith), Bs_leaf a, Bs_and ha0 ha2, Bs_or ha0⟩

theorem Lv_zero {n : ℕ} {a : ℚ} (h : (Fin n → Bool) → Bool) (c : Fin n → ℕ) (B : Bs a h c) : Lv a 0 h c := by
  rcases B with t | ⟨L, -⟩
  · intro P hP w _
    have hP0 : P = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro i hi
      have h1 := hP i hi
      rw [t] at h1
      exact absurd h1 (by simp)
    subst hP0
    exact ⟨∅, subset_refl _, fun i hi => absurd hi (by simp), by simp⟩
  · exact L

theorem Lv_step {n : ℕ} {a : ℚ} (ha0 : 0 < a) (ha1 : a ≤ 1) (m : ℕ) (h0 h1 T h : (Fin n → Bool) → Bool)
    (E cg : Fin n → ℕ) (L0 : Lv a m h0 E) (L1 : Lv a m h1 E) (B : Bs a T cg)
    (hle : ∀ x, h0 x = true → h1 x = true) (hsh : ∀ x, h x = (h0 x || (T x && h1 x))) :
    Lv a (m + 1) h (E + cg) := by
  classical
  intro P hP w hw
  have hpos : (0 : ℚ) ≤ (1 + a) ^ m := pow_nonneg (by linarith) _
  have h01 : ∀ x, h1 x = false → h0 x = false := by
    intro x hx
    have := hle x
    cases hb : h0 x with
    | false => rfl
    | true => rw [this hb] at hx; exact absurd hx (by simp)
  rcases B with tT | ⟨LT, sT⟩
  · have hh : ∀ x, h x = h1 x := by
      intro x
      rw [hsh x, tT x]
      have := hle x
      cases hb : h0 x with
      | false => simp
      | true => simp [this hb]
    obtain ⟨I, hI, r, e⟩ := L1 P (fun i hi => by rw [← hh]; exact hP i hi) w hw
    refine ⟨I, hI, fun i hi j hj hij => by rw [hh]; exact r i hi j hj hij, ?_⟩
    have hI0 : 0 ≤ ∑ i ∈ I, w i := Finset.sum_nonneg (fun i hi => hw i (hI hi))
    calc ∑ i ∈ P, w i * a ^ (E + cg) i ≤ ∑ i ∈ P, w i * a ^ E i :=
          Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one ha0.le ha1 (by simp)) (hw i hi))
      _ ≤ (1 + a) ^ m * ∑ i ∈ I, w i := e
      _ ≤ (1 + a) ^ (m + 1) * ∑ i ∈ I, w i := by
          rw [pow_succ]
          nlinarith [mul_nonneg hpos hI0, mul_nonneg (mul_nonneg hpos ha0.le) hI0]
  · have hP' : ∀ i ∈ P, h0 (sg i) = false ∧ (T (sg i) && h1 (sg i)) = false := by
      intro i hi
      have h2 := hP i hi
      rw [hsh, Bool.or_eq_false_iff] at h2
      exact h2
    obtain ⟨I', hI', r', e'⟩ := L0 (P.filter (fun i => T (sg i) = false))
      (fun i hi => (hP' i (Finset.mem_filter.mp hi).1).1) (fun i => w i * a ^ cg i)
      (fun i hi => mul_nonneg (hw i (Finset.mem_filter.mp hi).1) (pow_nonneg ha0.le _))
    obtain ⟨Ia, hIa, ra, ea⟩ := LT I' (fun i hi => (Finset.mem_filter.mp (hI' hi)).2) w
      (fun i hi => hw i (Finset.mem_filter.mp (hI' hi)).1)
    obtain ⟨Ib, hIb, rb, eb⟩ := L1 (P.filter (fun i => h1 (sg i) = false))
      (fun i hi => (Finset.mem_filter.mp hi).2) w (fun i hi => hw i (Finset.mem_filter.mp hi).1)
    simp only [pow_zero, one_mul] at ea
    have hA : ∑ i ∈ P.filter (fun i => T (sg i) = false), w i * a ^ (E + cg) i ≤
        (1 + a) ^ m * ∑ i ∈ Ia, w i := by
      calc ∑ i ∈ P.filter (fun i => T (sg i) = false), w i * a ^ (E + cg) i
          = ∑ i ∈ P.filter (fun i => T (sg i) = false), w i * a ^ cg i * a ^ E i :=
            Finset.sum_congr rfl (fun i _ => by rw [Pi.add_apply, pow_add]; ring)
        _ ≤ (1 + a) ^ m * ∑ i ∈ I', w i * a ^ cg i := e'
        _ ≤ (1 + a) ^ m * ∑ i ∈ Ia, w i := mul_le_mul_of_nonneg_left ea hpos
    have hB : ∑ i ∈ P.filter (fun i => ¬ T (sg i) = false), w i * a ^ (E + cg) i ≤
        a * ((1 + a) ^ m * ∑ i ∈ Ib, w i) := by
      calc ∑ i ∈ P.filter (fun i => ¬ T (sg i) = false), w i * a ^ (E + cg) i
          ≤ ∑ i ∈ P.filter (fun i => ¬ T (sg i) = false), a * (w i * a ^ E i) := by
            refine Finset.sum_le_sum (fun i hi => ?_)
            obtain ⟨hiP, hiT⟩ := Finset.mem_filter.mp hi
            have hT1 : T (sg i) = true := by simpa using hiT
            have hc := sT i hT1
            have hle2 : a ^ cg i ≤ a := pow_le_of_le_one ha0.le ha1 (by omega)
            have hq : 0 ≤ w i * a ^ E i := mul_nonneg (hw i hiP) (pow_nonneg ha0.le _)
            rw [Pi.add_apply, pow_add]
            nlinarith [mul_nonneg hq (sub_nonneg.2 hle2)]
        _ = a * ∑ i ∈ P.filter (fun i => ¬ T (sg i) = false), w i * a ^ E i := by rw [Finset.mul_sum]
        _ ≤ a * ∑ i ∈ P.filter (fun i => h1 (sg i) = false), w i * a ^ E i := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) ha0.le
            · intro i hi
              obtain ⟨hiP, hiT⟩ := Finset.mem_filter.mp hi
              have hT1 : T (sg i) = true := by simpa using hiT
              have h2 := (hP' i hiP).2
              rw [hT1] at h2
              exact Finset.mem_filter.mpr ⟨hiP, by simpa using h2⟩
            · intro i hi _
              exact mul_nonneg (hw i (Finset.mem_filter.mp hi).1) (pow_nonneg ha0.le _)
        _ ≤ a * ((1 + a) ^ m * ∑ i ∈ Ib, w i) := mul_le_mul_of_nonneg_left eb ha0.le
    have hsplit := Finset.sum_filter_add_sum_filter_not P (fun i => T (sg i) = false)
      (fun i => w i * a ^ (E + cg) i)
    have hIa0 : 0 ≤ ∑ i ∈ Ia, w i :=
      Finset.sum_nonneg (fun i hi => hw i (Finset.mem_filter.mp (hI' (hIa hi))).1)
    have hIb0 : 0 ≤ ∑ i ∈ Ib, w i :=
      Finset.sum_nonneg (fun i hi => hw i (Finset.mem_filter.mp (hIb hi)).1)
    by_cases hc : ∑ i ∈ Ib, w i ≤ ∑ i ∈ Ia, w i
    · refine ⟨Ia, (hIa.trans hI').trans (Finset.filter_subset _ _), ?_, ?_⟩
      · intro i hi j hj hij
        rw [hsh, r' i (hIa hi) j (hIa hj) hij, ra i hi j hj hij]
        rfl
      · rw [pow_succ]
        nlinarith [mul_nonneg (mul_nonneg hpos ha0.le) (sub_nonneg.2 hc)]
    · refine ⟨Ib, hIb.trans (Finset.filter_subset _ _), ?_, ?_⟩
      · intro i hi j hj hij
        have h3 := rb i hi j hj hij
        rw [hsh, h01 _ h3, h3]
        simp
      · rw [pow_succ]
        nlinarith [mul_nonneg hpos (sub_nonneg.2 (le_of_not_ge hc))]

theorem forks_le {n : ℕ} (C : Circuit) (hC : PEqualNP.TopForm.IsAO2 n C) (hout : C.output < n + C.size) :
    ∃ F : Finset ℕ, F.card = ((Finset.range C.size).filter
        (fun j => 2 ≤ (pinsG C.gates ++ [C.output]).count (n + j))).card ∧
      (∀ k ∈ F, n ≤ k) ∧ (∀ k ∈ F, k < n + C.gates.length) ∧
      ∀ k, n ≤ k → k ∉ F → (pinsG C.gates ++ [C.output]).count k ≤ 1 := by
  classical
  refine ⟨((Finset.range C.size).filter
    (fun j => 2 ≤ (pinsG C.gates ++ [C.output]).count (n + j))).image (fun j => n + j), ?_, ?_, ?_, ?_⟩
  · exact Finset.card_image_of_injective _ (fun x y h => by simpa using h)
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

theorem main {n : ℕ} (C : Circuit) (hC : PEqualNP.TopForm.IsAO2 n C) (hout : C.output < n + C.size)
    (a : ℚ) (ha0 : 0 < a) (ha2 : a ≤ 1 / 2) :
    Lv (n := n) a ((Finset.range C.size).filter
        (fun j => 2 ≤ (pinsG C.gates ++ [C.output]).count (n + j))).card
      (fun x : Fin n → Bool => C.eval (List.ofFn x))
      (fun i : Fin n => (pinsG C.gates ++ [C.output]).count i.val) := by
  obtain ⟨F, hFc, hFge, hFlt, hF1⟩ := forks_le C hC hout
  have hgs := AO_of hC
  have hm := master (Bs_closed ha0 ha2) Lv_zero (Lv_step ha0 (by linarith)) C.gates hgs F hFlt C.output hout
    F.card F rfl (subset_refl F) (fun _ _ b hb _ => hb) (fun _ => none) (fun k => by simp)
  have e : (fun x : Fin n → Bool => R (fun _ => none) C.gates (List.ofFn x) C.output) =
      fun x => C.eval (List.ofFn x) := by
    funext x
    exact R_none C _
  rw [e, hFc] at hm
  exact Lv_mono ha0 (by linarith) (count_le hFge C.gates hgs hFlt C.output hout hF1) hm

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

theorem ev_mono {n : ℕ} (C : Circuit) (hC : AO n C.gates) {x x' : List Bool} (hx : x.length = n)
    (hx' : x'.length = n) (h : ∀ i, x.getD i false = true → x'.getD i false = true) :
    C.eval x = true → C.eval x' = true := by
  intro he
  rw [← R_none C] at he ⊢
  exact R_mono (fun i => Or.inl rfl) hx hx' h C.gates hC C.output he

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

theorem idx_lt (n : ℕ) (k : Fin (n + n)) : (if k.val < n then k.val else k.val - n) < n := by
  have := k.isLt
  split_ifs <;> omega

def idx (n : ℕ) (k : Fin (n + n)) : Fin n := ⟨if k.val < n then k.val else k.val - n, idx_lt n k⟩

def emb (n : ℕ) (B : Finset (Fin n)) (z : Fin n → Bool) : Fin (n + n) → Bool :=
  fun k => z (idx n k) && decide (idx n k ∈ B)

def foldc {n : ℕ} (B : Finset (Fin n)) (c : Fin (n + n) → ℕ) : Fin n → ℕ :=
  fun i => if i ∈ B then c ⟨i.val, by omega⟩ + c ⟨n + i.val, by omega⟩ else 0

def BaseB {n : ℕ} (B : Finset (Fin n)) (h : (Fin (n + n) → Bool) → Bool) (c : Fin (n + n) → ℕ) : Prop :=
  PF (fun z : Fin n → Bool => h (emb n B z)) (foldc B c)

theorem foldc_add {n : ℕ} (B : Finset (Fin n)) (c1 c2 : Fin (n + n) → ℕ) :
    foldc B (c1 + c2) = foldc B c1 + foldc B c2 := by
  funext i
  unfold foldc
  by_cases hi : i ∈ B
  · simp [hi]; omega
  · simp [hi]

theorem BaseB_closed {n : ℕ} (B : Finset (Fin n)) : Closed (BaseB B) := by
  refine ⟨fun b c => Or.inl ⟨b, fun _ => rfl⟩, fun k => ?_, fun h1 c1 h2 c2 P1 P2 => ?_,
    fun h1 c1 h2 c2 P1 P2 => ?_⟩
  · unfold BaseB
    by_cases hk : idx n k ∈ B
    · refine PF_congr (h := fun z : Fin n → Bool => z (idx n k)) (fun z => by simp [emb, hk])
        (PF_mono (fun i => ?_) ((PF_closed n).2.1 (idx n k)))
      by_cases hi : i = idx n k
      · subst hi
        unfold foldc
        simp only [hk, ite_true, Pi.single_eq_same]
        have hkl := k.isLt
        by_cases hkn : k.val < n
        · have e : (⟨(idx n k).val, by omega⟩ : Fin (n + n)) = k := Fin.ext (by simp [idx, hkn])
          rw [e]
          simp
        · have e : (⟨n + (idx n k).val, by omega⟩ : Fin (n + n)) = k := Fin.ext (by simp [idx, hkn]; omega)
          rw [e]
          simp
      · simp [hi]
    · exact Or.inl ⟨false, fun z => by simp [emb, hk]⟩
  · unfold BaseB
    rw [foldc_add]
    exact (PF_closed n).2.2.1 _ _ _ _ P1 P2
  · unfold BaseB
    rw [foldc_add]
    exact (PF_closed n).2.2.2 _ _ _ _ P1 P2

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

theorem main69 {n : ℕ} (C : Circuit) (hC : PEqualNP.TopForm.IsAO2 (n + n) C)
    (hout : C.output < n + n + C.size)
    (hrep : PEqualNP.Represents.Represents (fun i j : Fin n => decide (i ≠ j)) C) (B : Finset (Fin n))
    (hB : 2 ≤ B.card)
    (hsig : ∀ i ∈ B, ∀ j ∈ B, ∀ g, g < C.size → 2 ≤ (pinsG C.gates ++ [C.output]).count (n + n + g) →
      val (fun _ => none) C.gates (PEqualNP.Represents.oneEach i i) (n + n + g) =
        val (fun _ => none) C.gates (PEqualNP.Represents.oneEach j j) (n + n + g)) :
    ∃ D : Circuit, PEqualNP.TopForm.IsAO2 n D ∧ D.output < n + D.size ∧
      (∀ j : Fin D.size, (pinsG D.gates ++ [D.output]).count (n + j.val) = 1) ∧
      (∀ x : Fin n → Bool, D.eval (List.ofFn x) = decide (2 ≤ (B.filter (fun i => x i = true)).card)) ∧
      ∀ i : Fin n, (pinsG D.gates ++ [D.output]).count i.val ≤
        (if i ∈ B then (pinsG C.gates ++ [C.output]).count i.val +
          (pinsG C.gates ++ [C.output]).count (n + i.val) else 0) := by
  classical
  have hgs := AO_of hC
  obtain ⟨F, hFge, hFlt, hF1, hFf⟩ := forks_set C hC hout
  obtain ⟨i0, hi0⟩ : ∃ i0, i0 ∈ B := Finset.card_pos.mp (by omega)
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
  have hcl := BaseB_closed B
  have P0 : BaseB B (fun X : Fin (n + n) → Bool => R ρ C.gates (List.ofFn X) C.output)
      (ce (n + n) F C.gates C.output) :=
    region_read hcl F ρ C.gates hgs C.output hout (fun i _ hi => hρF i hi)
  have PT : ∀ g ∈ F0, PF (fun z : Fin n → Bool => val ρ C.gates (List.ofFn (emb n B z)) g)
      (foldc B (cv (n + n) F C.gates g)) := by
    intro g hg
    rw [hF0] at hg
    exact region hcl F ρ C.gates hgs g (hFlt g (Finset.mem_filter.mp hg).1) (fun i _ hi => hρF i hi)
  obtain ⟨HX, hHX⟩ : ∃ HX : List Bool → Bool, ∀ X, HX X = (R ρ C.gates X C.output ||
      decide (∃ g, g ∈ F0 ∧ val ρ C.gates X g = true)) := ⟨_, fun _ => rfl⟩
  have PD : PF (fun z : Fin n → Bool => HX (List.ofFn (emb n B z)))
      (foldc B (ce (n + n) F C.gates C.output) + ∑ g ∈ F0, foldc B (cv (n + n) F C.gates g)) :=
    PF_congr (fun z => (hHX _).symm)
      (PF_bigor (fun g z => val ρ C.gates (List.ofFn (emb n B z)) g)
        (fun g => foldc B (cv (n + n) F C.gates g)) _ _ P0 F0 PT)
  have hembl : ∀ z : Fin n → Bool, (List.ofFn (emb n B z)).length = n + n := fun z => by simp
  have hmonoE : ∀ (X X' : List Bool), X.length = n + n → X'.length = n + n →
      (∀ k, X.getD k false = true → X'.getD k false = true) → HX X = true → HX X' = true := by
    intro X X' hX hX' hXX h
    rw [hHX, Bool.or_eq_true, decide_eq_true_eq] at h ⊢
    rcases h with h | ⟨g, hg, h⟩
    · exact Or.inl (R_mono (fun i => Or.inl rfl) hX hX' hXX C.gates hgs C.output h)
    · exact Or.inr ⟨g, hg, val_mono (fun i => Or.inl rfl) hX hX' hXX C.gates hgs g h⟩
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
      simp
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
  have hcross : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → HX (PEqualNP.Represents.oneEach i j) = true := by
    intro i hi j hj hij
    have hxl := oneEach_len i j
    have he : val (fun _ => none) C.gates (PEqualNP.Represents.oneEach i j) C.output = true := by
      rw [← R_none_eq, R_none, hrep]
      simp [hij]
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
  have hembg : ∀ (z : Fin n → Bool) (k : ℕ) (hk : k < n + n), (List.ofFn (emb n B z)).getD k false =
      (z (idx n ⟨k, hk⟩) && decide (idx n ⟨k, hk⟩ ∈ B)) := fun z k hk => getD_ofFn _ k hk
  have hlow : ∀ (z : Fin n → Bool) (i1 : Fin n), i1 ∈ B → (∀ i ∈ B, z i = true → i = i1) →
      HX (List.ofFn (emb n B z)) = false := by
    intro z i1 hi1 hz
    cases hc : HX (List.ofFn (emb n B z)) with
    | false => rfl
    | true =>
      have h2 := hmonoE _ _ (hembl z) (oneEach_len i1 i1) (fun k hk => ?_) hc
      · rw [hdiag i1 hi1] at h2
        exact absurd h2 (by simp)
      · by_cases hkn : k < n + n
        · rw [hembg z k hkn, Bool.and_eq_true, decide_eq_true_eq] at hk
          have h4 := hz _ hk.2 hk.1
          rw [oneEach_getD, decide_eq_true_eq]
          have h5 : (if k < n then k else k - n) = i1.val := congrArg Fin.val h4
          split_ifs at h5 <;> omega
        · rw [getD_ofFn_ge _ k (by omega)] at hk
          exact absurd hk (by simp)
  have hhigh : ∀ (z : Fin n → Bool) (i j : Fin n), i ∈ B → j ∈ B → i ≠ j → z i = true → z j = true →
      HX (List.ofFn (emb n B z)) = true := by
    intro z i j hi hj hij hzi hzj
    refine hmonoE _ _ (oneEach_len i j) (hembl z) (fun k hk => ?_) (hcross i hi j hj hij)
    rw [oneEach_getD, decide_eq_true_eq] at hk
    have hil := i.isLt
    have hjl := j.isLt
    have hkn : k < n + n := by omega
    rw [hembg z k hkn, Bool.and_eq_true, decide_eq_true_eq]
    rcases hk with hk | hk
    · have e : idx n ⟨k, hkn⟩ = i := Fin.ext (by
        show (if k < n then k else k - n) = i.val
        split_ifs <;> omega)
      rw [e]
      exact ⟨hzi, hi⟩
    · have e : idx n ⟨k, hkn⟩ = j := Fin.ext (by
        show (if k < n then k else k - n) = j.val
        split_ifs <;> omega)
      rw [e]
      exact ⟨hzj, hj⟩
  have hspec : ∀ x : Fin n → Bool, HX (List.ofFn (emb n B x)) =
      decide (2 ≤ (B.filter (fun i => x i = true)).card) := by
    intro x
    by_cases h2 : 2 ≤ (B.filter (fun i => x i = true)).card
    · rw [decide_eq_true h2]
      obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < (B.filter (fun i => x i = true)).card)
      exact hhigh x i j (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1 hij
        (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
    · rw [decide_eq_false h2]
      by_cases hne : (B.filter (fun i => x i = true)).Nonempty
      · obtain ⟨i1, hi1⟩ := hne
        refine hlow x i1 (Finset.mem_filter.mp hi1).1 (fun i hi hxi => ?_)
        by_contra hc
        exact h2 (Finset.one_lt_card.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hxi⟩, i1, hi1, hc⟩)
      · refine hlow x i0 hi0 (fun i hi hxi => ?_)
        exact absurd ⟨i, Finset.mem_filter.mpr ⟨hi, hxi⟩⟩ hne
  have hcnt' : ∀ i : Fin n, (foldc B (ce (n + n) F C.gates C.output) +
      ∑ g ∈ F0, foldc B (cv (n + n) F C.gates g)) i ≤
        (if i ∈ B then (pinsG C.gates ++ [C.output]).count i.val +
          (pinsG C.gates ++ [C.output]).count (n + i.val) else 0) := by
    intro i
    have hcl2 := count_le hFge C.gates hgs hFlt C.output hout hF1
    by_cases hi : i ∈ B
    · have e1 := hcl2 ⟨i.val, by omega⟩
      have e2 := hcl2 ⟨n + i.val, by omega⟩
      have s1 : ∀ k : Fin (n + n), ∑ g ∈ F0, cv (n + n) F C.gates g k ≤ ∑ g ∈ F, cv (n + n) F C.gates g k :=
        fun k => Finset.sum_le_sum_of_subset (by rw [hF0]; exact Finset.filter_subset _ _)
      have s1a := s1 ⟨i.val, by omega⟩
      have s1b := s1 ⟨n + i.val, by omega⟩
      simp only [Pi.add_apply, Finset.sum_apply] at e1 e2 ⊢
      simp only [foldc, hi, ite_true]
      rw [Finset.sum_add_distrib]
      omega
    · simp [foldc, hi, Finset.sum_apply]
  rcases PD with ⟨b, hb⟩ | ⟨gsD, oD, ⟨hA, ho, ht⟩, hv, hcnt, hsz⟩
  · exfalso
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < B.card)
    have h1 := hhigh (fun _ => true) i j hi hj hij rfl rfl
    have h0 := hlow (fun _ => false) i0 hi0 (fun i _ h => absurd h (by simp))
    have hb1 : HX (List.ofFn (emb n B fun _ => true)) = b := hb _
    have hb0 : HX (List.ofFn (emb n B fun _ => false)) = b := hb _
    rw [h1] at hb1
    rw [h0, ← hb1] at hb0
    exact absurd hb0 (by simp)
  · refine ⟨⟨gsD, oD⟩, IsAO2_of hA, ho, fun j => ht j.val j.isLt, fun x => ?_,
      fun i => (hcnt i).trans (hcnt' i)⟩
    have hvx : val (fun _ => none) gsD (List.ofFn x) oD = HX (List.ofFn (emb n B x)) := hv x
    rw [← hspec x, ← hvx, ← R_none_eq]
    exact (R_none ⟨gsD, oD⟩ _).symm

theorem bern (A M : ℚ) (hA : 0 ≤ A) (hM : 0 ≤ M) :
    ∀ k : ℕ, M ^ k * (((k : ℚ) + 1) * A - k * M) ≤ A ^ (k + 1) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := mul_le_mul_of_nonneg_left ih hA
    have h2 : 0 ≤ M ^ k * (((k : ℚ) + 1) * (A - M) ^ 2) := by positivity
    have e1 : M ^ (k + 1) * ((((k + 1 : ℕ) : ℚ) + 1) * A - ((k + 1 : ℕ) : ℚ) * M) =
        A * (M ^ k * (((k : ℚ) + 1) * A - k * M)) - M ^ k * (((k : ℚ) + 1) * (A - M) ^ 2) := by
      push_cast
      ring
    have e2 : A ^ (k + 1 + 1) = A * A ^ (k + 1) := by ring
    rw [e1, e2]
    linarith

theorem step1 (k : ℕ) (P s y : ℚ) (_hP : 0 ≤ P) (hs : 0 ≤ s) (hy : 0 ≤ y)
    (h : (k : ℚ) ^ k * P ≤ s ^ k) : ((k : ℚ) + 1) ^ (k + 1) * (P * y) ≤ (s + y) ^ (k + 1) := by
  rcases Nat.eq_zero_or_pos k with h0 | hk
  · subst h0
    simp at h
    simp
    nlinarith [mul_nonneg (sub_nonneg.2 h) hy]
  · have hkq : (0 : ℚ) < k := by exact_mod_cast hk
    have hb := bern ((s + y) * k) (s * ((k : ℚ) + 1)) (by positivity) (by positivity) k
    have e : ((k : ℚ) + 1) * ((s + y) * k) - k * (s * ((k : ℚ) + 1)) = k * ((k : ℚ) + 1) * y := by ring
    rw [e, mul_pow, mul_pow] at hb
    have hkp : (0 : ℚ) < (k : ℚ) ^ (k + 1) := by positivity
    refine le_of_mul_le_mul_right ?_ hkp
    calc ((k : ℚ) + 1) ^ (k + 1) * (P * y) * (k : ℚ) ^ (k + 1)
        = (((k : ℚ) + 1) ^ (k + 1) * y * k) * ((k : ℚ) ^ k * P) := by ring
      _ ≤ (((k : ℚ) + 1) ^ (k + 1) * y * k) * s ^ k := mul_le_mul_of_nonneg_left h (by positivity)
      _ = s ^ k * ((k : ℚ) + 1) ^ k * (k * ((k : ℚ) + 1) * y) := by ring
      _ ≤ (s + y) ^ (k + 1) * (k : ℚ) ^ (k + 1) := hb

theorem stepw (k : ℕ) (P s y : ℚ) (hP : 0 ≤ P) (hs : 0 ≤ s) (hy : 0 ≤ y)
    (h : (k : ℚ) ^ k * P ≤ s ^ k) :
    ∀ w : ℕ, (((k + w : ℕ) : ℚ)) ^ (k + w) * (P * y ^ w) ≤ (s + w * y) ^ (k + w) := by
  intro w
  induction w with
  | zero => simpa using h
  | succ w ih =>
    have h1 := step1 (k + w) (P * y ^ w) (s + w * y) y (by positivity) (by positivity) hy ih
    have e1 : (((k + (w + 1) : ℕ) : ℚ)) = (((k + w : ℕ) : ℚ)) + 1 := by push_cast; ring
    have e2 : P * y ^ (w + 1) = P * y ^ w * y := by ring
    have e3 : s + ((w + 1 : ℕ) : ℚ) * y = s + w * y + y := by push_cast; ring
    rw [e1, e2, e3]
    exact h1

theorem wamgm {ι : Type} (w : ι → ℕ) (z : ι → ℚ) (T : Finset ι) :
    (∀ y ∈ T, 0 ≤ z y) →
      (((∑ y ∈ T, w y : ℕ) : ℚ)) ^ (∑ y ∈ T, w y) * ∏ y ∈ T, z y ^ w y ≤
        (∑ y ∈ T, (w y : ℚ) * z y) ^ (∑ y ∈ T, w y) := by
  classical
  induction T using Finset.induction_on with
  | empty => intro _; simp
  | insert a T ha ih =>
    intro hz
    have ih := ih (fun y hy => hz y (Finset.mem_insert_of_mem hy))
    have hza := hz a (Finset.mem_insert_self a T)
    have hP : 0 ≤ ∏ y ∈ T, z y ^ w y :=
      Finset.prod_nonneg (fun y hy => pow_nonneg (hz y (Finset.mem_insert_of_mem hy)) _)
    have hs : 0 ≤ ∑ y ∈ T, (w y : ℚ) * z y :=
      Finset.sum_nonneg (fun y hy => mul_nonneg (Nat.cast_nonneg _) (hz y (Finset.mem_insert_of_mem hy)))
    have h1 := stepw (∑ y ∈ T, w y) _ _ (z a) hP hs hza ih (w a)
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.sum_insert ha, add_comm (w a),
      mul_comm (z a ^ w a), add_comm ((w a : ℚ) * z a)]
    exact h1

theorem kraft_pow {ι : Type} (B : Finset ι) (q : ι → ℕ) (_hb : 0 < B.card)
    (h : ∑ i ∈ B, (1 / 2 : ℚ) ^ q i ≤ 1) : B.card ^ B.card ≤ 2 ^ ∑ i ∈ B, q i := by
  have h1 := wamgm (fun _ => 1) (fun i => (1 / 2 : ℚ) ^ q i) B (fun i _ => by positivity)
  simp only [pow_one, Nat.cast_one, one_mul, Finset.sum_const, smul_eq_mul, mul_one] at h1
  have hs0 : (0 : ℚ) ≤ ∑ i ∈ B, (1 / 2 : ℚ) ^ q i := Finset.sum_nonneg (fun i _ => by positivity)
  have h2 : (∑ i ∈ B, (1 / 2 : ℚ) ^ q i) ^ B.card ≤ 1 := pow_le_one₀ hs0 h
  rw [Finset.prod_pow_eq_pow_sum] at h1
  have h3 : ((B.card : ℚ)) ^ B.card * (1 / 2) ^ (∑ i ∈ B, q i) ≤ 1 := h1.trans h2
  have h4 : ((B.card : ℚ)) ^ B.card ≤ (2 : ℚ) ^ (∑ i ∈ B, q i) := by
    have hp : (0 : ℚ) < (2 : ℚ) ^ (∑ i ∈ B, q i) := by positivity
    have h5 := mul_le_mul_of_nonneg_right h3 hp.le
    have e : (1 / 2 : ℚ) ^ (∑ i ∈ B, q i) * (2 : ℚ) ^ (∑ i ∈ B, q i) = 1 := by
      rw [← mul_pow]
      norm_num
    rw [mul_assoc, e, mul_one, one_mul] at h5
    exact h5
  exact_mod_cast h4

theorem class_pow {κ : Type} (T : Finset κ) (b : κ → ℕ) (hb : ∀ y ∈ T, 0 < b y) (N : ℕ)
    (hN : ∑ y ∈ T, b y = N) : N ^ N ≤ T.card ^ N * ∏ y ∈ T, b y ^ b y := by
  have h1 := wamgm b (fun y => ((b y : ℚ))⁻¹) T (fun y _ => by positivity)
  rw [hN] at h1
  have e : ∑ y ∈ T, (b y : ℚ) * ((b y : ℚ))⁻¹ = T.card := by
    rw [Finset.sum_congr rfl (fun y hy => mul_inv_cancel₀ (by
      have := hb y hy
      exact_mod_cast this.ne'))]
    simp
  rw [e] at h1
  have hP : (0 : ℚ) < ∏ y ∈ T, ((b y : ℚ)) ^ (b y) :=
    Finset.prod_pos (fun y hy => pow_pos (by exact_mod_cast hb y hy) _)
  have e2 : (∏ y ∈ T, (((b y : ℚ))⁻¹) ^ (b y)) * ∏ y ∈ T, ((b y : ℚ)) ^ (b y) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one (fun y hy => ?_)
    rw [← mul_pow, inv_mul_cancel₀ (by
      have := hb y hy
      exact_mod_cast this.ne'), one_pow]
  have h3 : (N : ℚ) ^ N ≤ (T.card : ℚ) ^ N * ∏ y ∈ T, ((b y : ℚ)) ^ (b y) := by
    have h5 := mul_le_mul_of_nonneg_right h1 hP.le
    rw [mul_assoc, e2, mul_one] at h5
    exact h5
  exact_mod_cast h3

theorem kraft_class {n : ℕ} (C : Circuit) (hC : PEqualNP.TopForm.IsAO2 (n + n) C)
    (hout : C.output < n + n + C.size)
    (hrep : PEqualNP.Represents.Represents (fun i j : Fin n => decide (i ≠ j)) C) (B : Finset (Fin n))
    (hB : 2 ≤ B.card)
    (hsig : ∀ i ∈ B, ∀ j ∈ B, ∀ g, g < C.size → 2 ≤ (pinsG C.gates ++ [C.output]).count (n + n + g) →
      val (fun _ => none) C.gates (PEqualNP.Represents.oneEach i i) (n + n + g) =
        val (fun _ => none) C.gates (PEqualNP.Represents.oneEach j j) (n + n + g)) :
    ∑ i ∈ B, (1 / 2 : ℚ) ^ ((pinsG C.gates ++ [C.output]).count i.val +
      (pinsG C.gates ++ [C.output]).count (n + i.val)) ≤ 1 := by
  classical
  obtain ⟨D, hD, hDo, hDt, hDe, hDc⟩ := main69 C hC hout hrep B hB hsig
  have hm := main D hD hDo (1 / 2) (by norm_num) (by norm_num)
  have hf : ((Finset.range D.size).filter
      (fun j => 2 ≤ (pinsG D.gates ++ [D.output]).count (n + j))).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j hj
    have h5 := hDt ⟨j, Finset.mem_range.mp hj⟩
    simp only at h5
    omega
  rw [hf] at hm
  obtain ⟨I, hI, hrej, hsum⟩ := hm B (fun i hi => by
    show D.eval (List.ofFn (sg i)) = false
    rw [hDe, decide_eq_false_iff_not]
    intro h2
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp
      (by omega : 1 < (B.filter (fun t => sg i t = true)).card)
    have ea : a = i := by simpa [sg] using (Finset.mem_filter.mp ha).2
    have eb : b = i := by simpa [sg] using (Finset.mem_filter.mp hb).2
    exact hab (ea.trans eb.symm)) (fun _ => 1) (fun _ _ => by norm_num)
  have hI1 : I.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro i hi j hj
    by_contra hij
    have h5 : D.eval (List.ofFn (pr i j)) = false := hrej i hi j hj hij
    rw [hDe, decide_eq_false_iff_not] at h5
    apply h5
    have h6 : 1 < (B.filter (fun t => pr i j t = true)).card :=
      Finset.one_lt_card.mpr ⟨i, Finset.mem_filter.mpr ⟨hI hi, by simp [pr]⟩, j,
        Finset.mem_filter.mpr ⟨hI hj, by simp [pr]⟩, hij⟩
    omega
  calc ∑ i ∈ B, (1 / 2 : ℚ) ^ ((pinsG C.gates ++ [C.output]).count i.val +
        (pinsG C.gates ++ [C.output]).count (n + i.val))
      ≤ ∑ i ∈ B, (1 : ℚ) * (1 / 2) ^ ((pinsG D.gates ++ [D.output]).count i.val) := by
        refine Finset.sum_le_sum (fun i hi => ?_)
        rw [one_mul]
        have h6 := hDc i
        simp only [hi, ite_true] at h6
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h6
    _ ≤ (1 + 1 / 2) ^ 0 * ∑ i ∈ I, (1 : ℚ) := hsum
    _ ≤ 1 := by
        simp only [pow_zero, one_mul, Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast hI1

theorem main70 {n : ℕ} (C : Circuit) (hC : PEqualNP.TopForm.IsAO2 (n + n) C)
    (hout : C.output < n + n + C.size)
    (hrep : PEqualNP.Represents.Represents (fun i j : Fin n => decide (i ≠ j)) C)
    (sig : Fin n → Finset ℕ)
    (hsigm : ∀ i g, g ∈ sig i ↔ (g < C.size ∧ 2 ≤ (pinsG C.gates ++ [C.output]).count (n + n + g)) ∧
      (C.wires (PEqualNP.Represents.oneEach i i)).getD (n + n + g) false = true) :
    (∏ i : Fin n, (Finset.univ.filter (fun j => sig i = sig j)).card) ≤
        2 ^ (∑ i : Fin n, ((pinsG C.gates ++ [C.output]).count i.val +
          (pinsG C.gates ++ [C.output]).count (n + i.val))) ∧
      n ^ n ≤ (Finset.univ.image sig).card ^ n *
        2 ^ (∑ i : Fin n, ((pinsG C.gates ++ [C.output]).count i.val +
          (pinsG C.gates ++ [C.output]).count (n + i.val))) := by
  classical
  obtain ⟨q, hq⟩ : ∃ q : Fin n → ℕ, ∀ i, q i = (pinsG C.gates ++ [C.output]).count i.val +
      (pinsG C.gates ++ [C.output]).count (n + i.val) := ⟨_, fun _ => rfl⟩
  simp only [← hq]
  obtain ⟨fib, hfib⟩ : ∃ fib : Finset ℕ → Finset (Fin n), ∀ y, fib y = Finset.univ.filter (fun i => sig i = y) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : Finset (Finset ℕ), T = Finset.univ.image sig := ⟨_, rfl⟩
  rw [← hT]
  have hmaps : ∀ i ∈ (Finset.univ : Finset (Fin n)), sig i ∈ T := fun i _ => by
    rw [hT]; exact Finset.mem_image_of_mem sig (Finset.mem_univ i)
  have hval : ∀ i j, sig i = sig j → ∀ g, g < C.size →
      2 ≤ (pinsG C.gates ++ [C.output]).count (n + n + g) →
      val (fun _ => none) C.gates (PEqualNP.Represents.oneEach i i) (n + n + g) =
        val (fun _ => none) C.gates (PEqualNP.Represents.oneEach j j) (n + n + g) := by
    intro i j hij g hg h2
    rw [← wires_val, ← wires_val]
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro h
      have h5 : g ∈ sig i := (hsigm i g).mpr ⟨⟨hg, h2⟩, h⟩
      rw [hij] at h5
      exact ((hsigm j g).mp h5).2
    · intro h
      have h5 : g ∈ sig j := (hsigm j g).mpr ⟨⟨hg, h2⟩, h⟩
      rw [← hij] at h5
      exact ((hsigm i g).mp h5).2
  have hpos : ∀ y ∈ T, 0 < (fib y).card := by
    intro y hy
    rw [hT] at hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.card_pos.mpr ⟨i, by rw [hfib]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
  have hK : ∀ y ∈ T, ∑ i ∈ fib y, (1 / 2 : ℚ) ^ q i ≤ 1 := by
    intro y hy
    by_cases h2 : 2 ≤ (fib y).card
    · have h5 := kraft_class C hC hout hrep (fib y) h2 (fun i hi j hj => by
        rw [hfib] at hi hj
        exact hval i j ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm))
      simpa only [← hq] using h5
    · have h1 : (fib y).card = 1 := by have := hpos y hy; omega
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
      rw [hi, Finset.sum_singleton]
      exact pow_le_one₀ (by norm_num) (by norm_num)
  have hpow : ∀ y ∈ T, (fib y).card ^ (fib y).card ≤ 2 ^ ∑ i ∈ fib y, q i :=
    fun y hy => kraft_pow (fib y) q (hpos y hy) (hK y hy)
  have hcls : ∀ y, ∀ i ∈ fib y, (Finset.univ.filter (fun j => sig i = sig j)).card = (fib y).card := by
    intro y i hi
    rw [hfib] at hi ⊢
    have h5 := (Finset.mem_filter.mp hi).2
    congr 1
    exact Finset.filter_congr (fun j _ => by rw [h5]; exact eq_comm)
  have e1 : ∏ i : Fin n, (Finset.univ.filter (fun j => sig i = sig j)).card =
      ∏ y ∈ T, (fib y).card ^ (fib y).card := by
    rw [← Finset.prod_fiberwise_of_maps_to hmaps]
    refine Finset.prod_congr rfl (fun y _ => ?_)
    rw [← hfib, Finset.prod_congr rfl (hcls y), Finset.prod_const]
  have e2 : (2 : ℕ) ^ (∑ i : Fin n, q i) = ∏ y ∈ T, 2 ^ ∑ i ∈ fib y, q i := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_fiberwise_of_maps_to hmaps]
    refine Finset.prod_congr rfl (fun y _ => ?_)
    rw [← hfib, Finset.prod_pow_eq_pow_sum]
  have hP : ∏ y ∈ T, (fib y).card ^ (fib y).card ≤ 2 ^ (∑ i : Fin n, q i) := by
    rw [e2]
    exact Finset.prod_le_prod hpow
  refine ⟨by rw [e1]; exact hP, ?_⟩
  have hsumc : ∑ y ∈ T, (fib y).card = n := by
    have h5 := Finset.card_eq_sum_card_fiberwise hmaps
    rw [Finset.card_univ, Fintype.card_fin] at h5
    calc ∑ y ∈ T, (fib y).card = ∑ b ∈ T, (Finset.univ.filter (fun a => sig a = b)).card :=
          Finset.sum_congr rfl (fun y _ => by rw [hfib])
      _ = n := h5.symm
  exact (class_pow T (fun y => (fib y).card) hpos n hsumc).trans (Nat.mul_le_mul_left _ hP)

end PEqualNP.Outside.L_lib_2470

theorem PEqualNP.Outside.L_lib_2470 :
let pins := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
  C.gates.flatMap (fun g => g.inputs) ++ [C.output]
∀ (n : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), 2 ≤ n →
  PEqualNP.TopForm.IsAO2 (n+n) C → C.output < n+n+C.size →
  (∀ j : Fin C.size, 0 < (pins C).count (n+n+j.val)) →
  PEqualNP.Represents.Represents (fun (i j : Fin n) => decide (i ≠ j)) C →
  let forks := (Finset.range C.size).filter (fun j => 2 ≤ (pins C).count (n+n+j))
  let sig := fun (i : Fin n) => forks.filter (fun j =>
    (C.wires (PEqualNP.Represents.oneEach i i)).getD (n+n+j) false = true)
  let H := (Finset.univ.image sig).card
  let R := ∑ i : Fin n, ((pins C).count i.val + (pins C).count (n+i.val))
  (∏ i : Fin n, (Finset.univ.filter (fun j => sig i = sig j)).card) ≤ 2^R ∧
    n^n ≤ H^n * 2^R := by
  dsimp only
  intro n C _ hC hout _ hrep
  exact PEqualNP.Outside.L_lib_2470.main70 C hC hout hrep _ (fun i g => by
    simp only [Finset.mem_filter, Finset.mem_range]
    exact Iff.rfl)

