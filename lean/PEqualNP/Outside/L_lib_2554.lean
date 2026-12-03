import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2554_aux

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

theorem main69E {n : ℕ} (C : Circuit) (hC : PEqualNP.TopForm.IsAO2 (n + n) C)
    (hout : C.output < n + n + C.size)
    (hrep : PEqualNP.Represents.Represents (fun i j : Fin n => decide (i ≠ j)) C) (B : Finset (Fin n))
    (hB : 2 ≤ B.card)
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
    ∃ D : Circuit, PEqualNP.TopForm.IsAO2 n D ∧ D.output < n + D.size ∧
      (∀ j : Fin D.size, (pinsG D.gates ++ [D.output]).count (n + j.val) = 1) ∧
      (∀ x : Fin n → Bool, D.eval (List.ofFn x) = decide (2 ≤ (B.filter (fun i => x i = true)).card)) ∧
      ∀ i : Fin n, (pinsG D.gates ++ [D.output]).count i.val ≤
        (if i ∈ B then (pinsG C.gates ++ [C.output]).count i.val +
          (pinsG C.gates ++ [C.output]).count (n + i.val) - E.card else 0) := by
  classical
  have hgs := AO_of hC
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
          (pinsG C.gates ++ [C.output]).count (n + i.val) - E.card else 0) := by
    intro i
    have hcl2 := count_le hFge C.gates hgs hFlt C.output hout hF1
    by_cases hi : i ∈ B
    · have e1 := hcl2 ⟨i.val, by omega⟩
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
      simp only [Pi.add_apply, Finset.sum_apply] at e1 e2 ⊢
      simp only [foldc, hi, ite_true]
      rw [Finset.sum_add_distrib]
      apply Nat.le_sub_of_add_le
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

theorem main04 {n : ℕ} (C : Circuit) (hC : PEqualNP.TopForm.IsAO2 (n + n) C)
    (hout : C.output < n + n + C.size)
    (hrep : PEqualNP.Represents.Represents (fun i j : Fin n => decide (i ≠ j)) C)
    (forks : Finset ℕ)
    (hforks : forks = (Finset.range C.size).filter
      (fun j => 2 ≤ (pinsG C.gates ++ [C.output]).count (n + n + j)))
    (sig : Fin n → Finset ℕ)
    (hsigd : ∀ i, sig i = forks.filter (fun j =>
      (C.wires (PEqualNP.Represents.oneEach i i)).getD (n + n + j) false = true)) :
    (∀ i : Fin n, (excS (n + n) forks C.gates (sig i)).card ≤
      (pinsG C.gates ++ [C.output]).count i.val + (pinsG C.gates ++ [C.output]).count (n + i.val)) ∧
    (∀ i j : Fin n, excS (n + n) forks C.gates (sig i) = excS (n + n) forks C.gates (sig j) ↔
      sig i = sig j) ∧
    ∀ B : Finset (Fin n), 2 ≤ B.card →
      (∀ i ∈ B, ∀ j ∈ B, excS (n + n) forks C.gates (sig i) = excS (n + n) forks C.gates (sig j)) →
      ∃ D : Circuit, PEqualNP.TopForm.IsAO2 n D ∧ D.output < n + D.size ∧
        (∀ j : Fin D.size, (pinsG D.gates ++ [D.output]).count (n + j.val) = 1) ∧
        (∀ x : Fin n → Bool, D.eval (List.ofFn x) =
          decide (2 ≤ (B.filter (fun i => x i = true)).card)) ∧
        ∀ i : Fin n, (pinsG D.gates ++ [D.output]).count i.val ≤
          (if i ∈ B then (pinsG C.gates ++ [C.output]).count i.val +
            (pinsG C.gates ++ [C.output]).count (n + i.val) -
              (excS (n + n) forks C.gates (sig i)).card else 0) := by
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
  have hcl := count_le hFge C.gates hgs hFlt C.output hout hF1
  have hE1 : ∀ i : Fin n, (excS (n + n) forks C.gates (sig i)).card ≤
      (pinsG C.gates ++ [C.output]).count i.val + (pinsG C.gates ++ [C.output]).count (n + i.val) := by
    intro i
    have e1 : ce (n + n) F C.gates C.output ⟨i.val, by omega⟩ +
        ∑ g ∈ F, cv (n + n) F C.gates g ⟨i.val, by omega⟩ ≤ (pinsG C.gates ++ [C.output]).count i.val := by
      simpa [Finset.sum_apply] using hcl ⟨i.val, by omega⟩
    have e2 : ce (n + n) F C.gates C.output ⟨n + i.val, by omega⟩ +
        ∑ g ∈ F, cv (n + n) F C.gates g ⟨n + i.val, by omega⟩ ≤
          (pinsG C.gates ++ [C.output]).count (n + i.val) := by
      simpa [Finset.sum_apply] using hcl ⟨n + i.val, by omega⟩
    have hsubF : (excS (n + n) forks C.gates (sig i)).image (fun j => n + n + j) ⊆ F := by
      intro k hk
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
      rw [hFiff]
      have e : n + n + j - (n + n) = j := by omega
      rw [e]
      exact ⟨by omega, ((hsm i j).mp (hsub i j hj)).1⟩
    have s2 := Finset.sum_le_sum_of_subset (f := fun g => cv (n + n) F C.gates g ⟨i.val, by omega⟩ +
      cv (n + n) F C.gates g ⟨n + i.val, by omega⟩) hsubF
    rw [Finset.sum_image (fun x _ y _ h => by omega)] at s2
    have s3 : (excS (n + n) forks C.gates (sig i)).card ≤
        ∑ j ∈ excS (n + n) forks C.gates (sig i), (cv (n + n) F C.gates (n + n + j) ⟨i.val, by omega⟩ +
          cv (n + n) F C.gates (n + n + j) ⟨n + i.val, by omega⟩) := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum (fun j hj => hexcc i j hj)
    simp only [Finset.sum_add_distrib] at s2 s3
    omega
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
  refine ⟨hE1, hE2, ?_⟩
  intro B hB hBE
  obtain ⟨i0, hi0⟩ : ∃ i0, i0 ∈ B := Finset.card_pos.mp (by omega)
  have hBs : ∀ i ∈ B, sig i = sig i0 := fun i hi => (hE2 i i0).mp (hBE i hi i0 hi0)
  obtain ⟨D, d1, d2, d3, d4, d5⟩ := main69E C hC hout hrep B hB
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
  refine ⟨D, d1, d2, d3, d4, fun i => ?_⟩
  have h7 := d5 i
  by_cases hi : i ∈ B
  · simp only [hi, ite_true] at h7 ⊢
    rw [Finset.card_image_of_injective _ (fun x y h => by omega)] at h7
    rw [hBs i hi]
    exact h7
  · simp only [hi, ite_false] at h7 ⊢
    exact h7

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

theorem iso {N : ℕ} (F : Finset ℕ) (hF : ∀ k ∈ F, N ≤ k) (a : Fin N) (X X' : List Bool)
    (hX : X.length = N) (hX' : X'.length = N)
    (hXX : ∀ k, k ≠ a.val → X.getD k false = X'.getD k false)
    (hmono : ∀ k, X.getD k false = true → X'.getD k false = true) (gs : List Gate) (hgs : AO N gs)
    (hroot : ∀ g ∈ F, g < N + gs.length → 1 ≤ cv N F gs g a → val (fun _ => none) gs X g = true) :
    ∀ k, k < N + gs.length → (k ∈ F ∨ cv N F gs k a = 0) →
      val (fun _ => none) gs X k = val (fun _ => none) gs X' k := by
  induction gs using List.reverseRecOn with
  | nil =>
    intro k hk ho
    have hk' : k < N := by simpa using hk
    have hkF : k ∉ F := fun h2 => by have := hF k h2; omega
    rcases ho with ho | ho
    · exact absurd ho hkF
    · rw [cv_input [] hk'] at ho
      have h1 : k ≠ a.val := by
        intro h3
        subst h3
        simp at ho
      exact hXX k h1
  | append_singleton gs g ih =>
    have ih := ih (AO_init hgs) (fun g' hg' hlt h1 => by
      have h2 := hroot g' hg' (by simp; omega) (by rw [cv_lt hlt]; exact h1)
      rwa [val_lt hX hlt] at h2)
    obtain ⟨a', b', ha', hb', hin, hop⟩ := AO_last hgs
    intro k hk ho
    rcases Nat.lt_or_ge k (N + gs.length) with hlt | hge
    · rw [val_lt hX hlt, val_lt hX' hlt]
      refine ih k hlt ?_
      rcases ho with ho | ho
      · exact Or.inl ho
      · rw [cv_lt hlt] at ho; exact Or.inr ho
    · have hkeq : k = N + gs.length := by simp at hk; omega
      subst hkeq
      by_cases hc : cv N F (gs ++ [g]) (N + gs.length) a = 0
      · rw [cv_top, hin] at hc
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Pi.add_apply, add_zero] at hc
        have hout : ∀ c, ce N F gs c a = 0 → (c ∈ F ∨ cv N F gs c a = 0) := by
          intro c h1
          by_cases hcF : c ∈ F
          · exact Or.inl hcF
          · unfold ce at h1
            simp only [hcF, ite_false] at h1
            exact Or.inr h1
        have Wa := ih a' ha' (hout a' (by omega))
        have Wb := ih b' hb' (hout b' (by omega))
        rw [val_top hX, val_top hX', hin]
        simp only [List.map_cons, List.map_nil]
        rw [R_none_eq, R_none_eq, R_none_eq, R_none_eq, Wa, Wb]
      · have hkF : N + gs.length ∈ F := by
          rcases ho with ho | ho
          · exact ho
          · exact absurd ho hc
        have h1 := hroot _ hkF (by simp) (by omega)
        have h2 := val_mono (ρ := fun _ => none) (fun _ => Or.inl rfl) hX hX' hmono (gs ++ [g]) hgs _ h1
        rw [h1, h2]

theorem main05 {n : ℕ} (C : Circuit) (hn : 2 ≤ n) (hC : PEqualNP.TopForm.IsAO2 (n + n) C)
    (hout : C.output < n + n + C.size)
    (hrep : PEqualNP.Represents.Represents (fun i j : Fin n => decide (i ≠ j)) C)
    (forks : Finset ℕ)
    (hforks : forks = (Finset.range C.size).filter
      (fun j => 2 ≤ (pinsG C.gates ++ [C.output]).count (n + n + j)))
    (sig : Fin n → Finset ℕ)
    (hsigd : ∀ i, sig i = forks.filter (fun j =>
      (C.wires (PEqualNP.Represents.oneEach i i)).getD (n + n + j) false = true)) :
    ∀ i : Fin n, (pinsG C.gates ++ [C.output]).count i.val +
        (pinsG C.gates ++ [C.output]).count (n + i.val) = (excS (n + n) forks C.gates (sig i)).card →
      ∃ P Q : Finset ℕ, P.Nonempty ∧ Q.Nonempty ∧ Disjoint P Q ∧
        P ∪ Q = excS (n + n) forks C.gates (sig i) ∧
        P.card = (pinsG C.gates ++ [C.output]).count i.val ∧
        Q.card = (pinsG C.gates ++ [C.output]).count (n + i.val) ∧
        ∀ k : Fin n, k ≠ i → (¬ P ⊆ sig k) ∧ (¬ Q ⊆ sig k) := by
  classical
  intro i hq
  have hgs := AO_of hC
  obtain ⟨F, hFge, hFlt, hF1, hFiff, hsm, hsub, hexcc⟩ := exc_setup C hC hout forks hforks sig hsigd
  have hcl := count_le hFge C.gates hgs hFlt C.output hout hF1
  obtain ⟨a, ha⟩ : ∃ a : Fin (n + n), a.val = i.val := ⟨⟨i.val, by omega⟩, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Fin (n + n), b.val = n + i.val := ⟨⟨n + i.val, by omega⟩, rfl⟩
  have hab : ∀ c : Fin (n + n), c.val = i.val → c = a := fun c h => Fin.ext (h.trans ha.symm)
  have hbb : ∀ c : Fin (n + n), c.val = n + i.val → c = b := fun c h => Fin.ext (h.trans hb.symm)
  obtain ⟨E, hE⟩ : ∃ E, E = excS (n + n) forks C.gates (sig i) := ⟨_, rfl⟩
  rw [← hE] at hq ⊢
  have ht1 : ∀ j ∈ E, 1 ≤ cv (n + n) F C.gates (n + n + j) a + cv (n + n) F C.gates (n + n + j) b := by
    intro j hj
    rw [hE] at hj
    have h1 := hexcc i j hj
    rw [hab ⟨i.val, by omega⟩ rfl, hbb ⟨n + i.val, by omega⟩ rfl] at h1
    exact h1
  have e1 : ce (n + n) F C.gates C.output a + ∑ g ∈ F, cv (n + n) F C.gates g a ≤
      (pinsG C.gates ++ [C.output]).count i.val := by
    have h1 := hcl a
    rw [ha] at h1
    simpa [Finset.sum_apply] using h1
  have e2 : ce (n + n) F C.gates C.output b + ∑ g ∈ F, cv (n + n) F C.gates g b ≤
      (pinsG C.gates ++ [C.output]).count (n + i.val) := by
    have h1 := hcl b
    rw [hb] at h1
    simpa [Finset.sum_apply] using h1
  have hsubF : E.image (fun j => n + n + j) ⊆ F := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    rw [hFiff]
    have e : n + n + j - (n + n) = j := by omega
    rw [e]
    rw [hE] at hj
    exact ⟨by omega, ((hsm i j).mp (hsub i j hj)).1⟩
  have hinj : ∀ x ∈ E, ∀ y ∈ E, n + n + x = n + n + y → x = y := fun x _ y _ h => by omega
  have s2 := Finset.sum_le_sum_of_subset (f := fun g => cv (n + n) F C.gates g a + cv (n + n) F C.gates g b)
    hsubF
  rw [Finset.sum_image hinj] at s2
  have s3 : E.card ≤ ∑ j ∈ E, (cv (n + n) F C.gates (n + n + j) a + cv (n + n) F C.gates (n + n + j) b) := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum (fun j hj => ht1 j hj)
  have lE : ∑ j ∈ E, (cv (n + n) F C.gates (n + n + j) a + cv (n + n) F C.gates (n + n + j) b) =
      ∑ j ∈ E, cv (n + n) F C.gates (n + n + j) a + ∑ j ∈ E, cv (n + n) F C.gates (n + n + j) b :=
    Finset.sum_add_distrib
  have lF : ∑ g ∈ F, (cv (n + n) F C.gates g a + cv (n + n) F C.gates g b) =
      ∑ g ∈ F, cv (n + n) F C.gates g a + ∑ g ∈ F, cv (n + n) F C.gates g b := Finset.sum_add_distrib
  have hsumE : ∑ j ∈ E, (cv (n + n) F C.gates (n + n + j) a + cv (n + n) F C.gates (n + n + j) b) = E.card := by
    omega
  have hsumF : ∑ g ∈ F, (cv (n + n) F C.gates g a + cv (n + n) F C.gates g b) = E.card := by
    omega
  have hceo : ce (n + n) F C.gates C.output a = 0 ∧ ce (n + n) F C.gates C.output b = 0 := by
    constructor <;> omega
  have hFa : ∑ g ∈ F, cv (n + n) F C.gates g a = (pinsG C.gates ++ [C.output]).count i.val := by omega
  have hFb : ∑ g ∈ F, cv (n + n) F C.gates g b = (pinsG C.gates ++ [C.output]).count (n + i.val) := by omega
  have ht : ∀ j ∈ E, cv (n + n) F C.gates (n + n + j) a + cv (n + n) F C.gates (n + n + j) b = 1 := by
    have h0 : ∑ j ∈ E, (cv (n + n) F C.gates (n + n + j) a + cv (n + n) F C.gates (n + n + j) b - 1) = 0 := by
      have h1 : ∑ j ∈ E, (cv (n + n) F C.gates (n + n + j) a + cv (n + n) F C.gates (n + n + j) b - 1) +
          ∑ j ∈ E, 1 = ∑ j ∈ E, (cv (n + n) F C.gates (n + n + j) a + cv (n + n) F C.gates (n + n + j) b) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun j hj => by have := ht1 j hj; omega)
      rw [hsumE, ← Finset.card_eq_sum_ones] at h1
      omega
    intro j hj
    have h1 := (Finset.sum_eq_zero_iff.mp h0) j hj
    have h2 := ht1 j hj
    omega
  have hz0 : ∀ g ∈ F, g ∉ E.image (fun j => n + n + j) →
      cv (n + n) F C.gates g a + cv (n + n) F C.gates g b = 0 := by
    have h1 := Finset.sum_sdiff (f := fun g => cv (n + n) F C.gates g a + cv (n + n) F C.gates g b) hsubF
    rw [Finset.sum_image hinj, hsumE, hsumF] at h1
    have h2 : ∑ g ∈ F \ E.image (fun j => n + n + j),
        (cv (n + n) F C.gates g a + cv (n + n) F C.gates g b) = 0 := by omega
    intro g hg hng
    exact (Finset.sum_eq_zero_iff.mp h2) g (Finset.mem_sdiff.mpr ⟨hg, hng⟩)
  have hcard : ∀ c : Fin (n + n), (∀ j ∈ E, cv (n + n) F C.gates (n + n + j) c ≤ 1) →
      (∀ g ∈ F, g ∉ E.image (fun j => n + n + j) → cv (n + n) F C.gates g c = 0) →
      (E.filter (fun j => cv (n + n) F C.gates (n + n + j) c = 1)).card = ∑ g ∈ F, cv (n + n) F C.gates g c := by
    intro c h1 h2
    rw [Finset.card_filter, ← Finset.sum_subset hsubF (fun g hg hng => h2 g hg hng), Finset.sum_image hinj]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have := h1 j hj
    split_ifs <;> omega
  have key : ∀ (c : Fin (n + n)) (X' : List Bool) (k : Fin n), X'.length = n + n →
      (∀ t, t ≠ c.val → (PEqualNP.Represents.oneEach k k).getD t false = X'.getD t false) →
      (∀ t, (PEqualNP.Represents.oneEach k k).getD t false = true → X'.getD t false = true) →
      ce (n + n) F C.gates C.output c = 0 → C.eval X' = true →
      (∀ j ∈ E, cv (n + n) F C.gates (n + n + j) c ≤ 1) →
      (∀ g ∈ F, g ∉ E.image (fun j => n + n + j) → cv (n + n) F C.gates g c = 0) →
      ¬ (E.filter (fun j => cv (n + n) F C.gates (n + n + j) c = 1)) ⊆ sig k := by
    intro c X' k hX' hXX hmono hco hev h1 h2 hsubk
    have hio := iso F hFge c (PEqualNP.Represents.oneEach k k) X' (oneEach_len k k) hX' hXX hmono C.gates hgs
      (fun g hg _ hcg => by
        by_cases hgE : g ∈ E.image (fun j => n + n + j)
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hgE
          have h3 := h1 j hj
          have h4 : j ∈ sig k := hsubk (Finset.mem_filter.mpr ⟨hj, by omega⟩)
          exact ((hsm k j).mp h4).2
        · have := h2 g hg hgE
          omega) C.output hout (by
        by_cases hoF : C.output ∈ F
        · exact Or.inl hoF
        · right
          unfold ce at hco
          simpa [hoF] using hco)
    have h5 : val (fun _ => none) C.gates (PEqualNP.Represents.oneEach k k) C.output = false := by
      rw [← R_none_eq, R_none, hrep]
      simp
    rw [h5, ← R_none_eq, R_none, hev] at hio
    exact absurd hio (by simp)
  have hta : ∀ j ∈ E, cv (n + n) F C.gates (n + n + j) a ≤ 1 := fun j hj => by have := ht j hj; omega
  have htb : ∀ j ∈ E, cv (n + n) F C.gates (n + n + j) b ≤ 1 := fun j hj => by have := ht j hj; omega
  have hza : ∀ g ∈ F, g ∉ E.image (fun j => n + n + j) → cv (n + n) F C.gates g a = 0 :=
    fun g hg hng => by have := hz0 g hg hng; omega
  have hzb : ∀ g ∈ F, g ∉ E.image (fun j => n + n + j) → cv (n + n) F C.gates g b = 0 :=
    fun g hg hng => by have := hz0 g hg hng; omega
  have hPk : ∀ k : Fin n, k ≠ i →
      ¬ (E.filter (fun j => cv (n + n) F C.gates (n + n + j) a = 1)) ⊆ sig k := by
    intro k hk
    have hkl := k.isLt
    have hil := i.isLt
    refine key a (List.ofFn (fun t : Fin (n + n) => decide (t.val = k.val ∨ t.val = n + k.val ∨ t.val = i.val)))
      k (by simp) (fun t ht => ?_) (fun t ht => ?_) hceo.1 ?_ hta hza
    · rw [oneEach_getD]
      by_cases htn : t < n + n
      · rw [getD_ofFn _ t htn]
        apply decide_eq_decide.mpr
        rw [ha] at ht
        simp only
        omega
      · rw [getD_ofFn_ge _ t (by omega), decide_eq_false_iff_not]
        omega
    · rw [oneEach_getD, decide_eq_true_eq] at ht
      have htn : t < n + n := by omega
      rw [getD_ofFn _ t htn, decide_eq_true_eq]
      simp only
      omega
    · refine ev_mono C hgs (oneEach_len i k) (by simp) (fun t ht => ?_) (by rw [hrep]; simp [Ne.symm hk])
      rw [oneEach_getD, decide_eq_true_eq] at ht
      have htn : t < n + n := by omega
      rw [getD_ofFn _ t htn, decide_eq_true_eq]
      simp only
      omega
  have hQk : ∀ k : Fin n, k ≠ i →
      ¬ (E.filter (fun j => cv (n + n) F C.gates (n + n + j) b = 1)) ⊆ sig k := by
    intro k hk
    have hkl := k.isLt
    have hil := i.isLt
    refine key b (List.ofFn (fun t : Fin (n + n) => decide (t.val = k.val ∨ t.val = n + k.val ∨ t.val = n + i.val)))
      k (by simp) (fun t ht => ?_) (fun t ht => ?_) hceo.2 ?_ htb hzb
    · rw [oneEach_getD]
      by_cases htn : t < n + n
      · rw [getD_ofFn _ t htn]
        apply decide_eq_decide.mpr
        rw [hb] at ht
        simp only
        omega
      · rw [getD_ofFn_ge _ t (by omega), decide_eq_false_iff_not]
        omega
    · rw [oneEach_getD, decide_eq_true_eq] at ht
      have htn : t < n + n := by omega
      rw [getD_ofFn _ t htn, decide_eq_true_eq]
      simp only
      omega
    · refine ev_mono C hgs (oneEach_len k i) (by simp) (fun t ht => ?_) (by rw [hrep]; simp [hk])
      rw [oneEach_getD, decide_eq_true_eq] at ht
      have htn : t < n + n := by omega
      rw [getD_ofFn _ t htn, decide_eq_true_eq]
      simp only
      omega
  obtain ⟨k0, hk0⟩ : ∃ k0 : Fin n, k0 ≠ i := by
    by_cases h0 : i.val = 0
    · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this; omega⟩
  refine ⟨E.filter (fun j => cv (n + n) F C.gates (n + n + j) a = 1),
    E.filter (fun j => cv (n + n) F C.gates (n + n + j) b = 1), ?_, ?_, ?_, ?_, ?_, ?_,
    fun k hk => ⟨hPk k hk, hQk k hk⟩⟩
  · by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    exact hPk k0 hk0 (by rw [hne]; exact Finset.empty_subset _)
  · by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    exact hQk k0 hk0 (by rw [hne]; exact Finset.empty_subset _)
  · rw [Finset.disjoint_left]
    intro j h1 h2
    have h3 := ht j (Finset.mem_filter.mp h1).1
    have h4 := (Finset.mem_filter.mp h1).2
    have h5 := (Finset.mem_filter.mp h2).2
    omega
  · ext j
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hj
      have h3 := ht j hj
      by_cases h4 : cv (n + n) F C.gates (n + n + j) a = 1
      · exact Or.inl ⟨hj, h4⟩
      · exact Or.inr ⟨hj, by omega⟩
  · rw [hcard a hta hza, hFa]
  · rw [hcard b htb hzb, hFb]

theorem pinsG_length {n : ℕ} (gs : List Gate) (hgs : AO n gs) : (pinsG gs).length = 2 * gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [pinsG]
  | append_singleton gs g ih =>
    obtain ⟨a, b, -, -, hin, -⟩ := AO_last hgs
    rw [pinsG_snoc, hin, List.length_append, ih (AO_init hgs)]
    simp
    omega

theorem length_count (N : ℕ) (l : List ℕ) (hl : ∀ a ∈ l, a < N) :
    l.length = ∑ k ∈ Finset.range N, l.count k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ih := ih (fun b hb => hl b (List.mem_cons_of_mem a hb))
    have ha := hl a (List.mem_cons_self)
    have e : ∀ k, (a :: l).count k = l.count k + (if k = a then 1 else 0) := by
      intro k
      by_cases h : k = a
      · subst h; simp
      · have h' : a ≠ k := fun h2 => h h2.symm
        simp [h, h']
    simp only [e, Finset.sum_add_distrib, List.length_cons]
    rw [← ih]
    simp [Finset.mem_range, ha]

theorem val_unread {n : ℕ} (a : ℕ) (_ha : a < n) (X X' : List Bool) (hX : X.length = n) (hX' : X'.length = n)
    (hXX : ∀ k, k ≠ a → X.getD k false = X'.getD k false) (gs : List Gate) (hgs : AO n gs)
    (hcnt : (pinsG gs).count a = 0) :
    ∀ k, k ≠ a → val (fun _ => none) gs X k = val (fun _ => none) gs X' k := by
  induction gs using List.reverseRecOn with
  | nil => intro k hk; exact hXX k hk
  | append_singleton gs g ih =>
    obtain ⟨a', b', ha', hb', hin, hop⟩ := AO_last hgs
    rw [pinsG_snoc, List.count_append, hin, count_two] at hcnt
    have ih := ih (AO_init hgs) (by omega)
    have h1 : a' ≠ a := by
      intro h
      rw [h] at hcnt
      simp at hcnt
    have h2 : b' ≠ a := by
      intro h
      rw [h] at hcnt
      simp at hcnt
    intro k hk
    rcases Nat.lt_trichotomy k (n + gs.length) with hlt | heq | hgt
    · rw [val_lt hX hlt, val_lt hX' hlt]
      exact ih k hk
    · subst heq
      rw [val_top hX, val_top hX', hin]
      simp only [List.map_cons, List.map_nil]
      rw [R_none_eq, R_none_eq, R_none_eq, R_none_eq, ih a' h1, ih b' h2]
    · rw [val_ge hX (by simp; omega), val_ge hX' (by simp; omega)]

theorem kraft_exc {n : ℕ} (C : Circuit) (hC : PEqualNP.TopForm.IsAO2 (n + n) C)
    (hout : C.output < n + n + C.size)
    (hrep : PEqualNP.Represents.Represents (fun i j : Fin n => decide (i ≠ j)) C)
    (forks : Finset ℕ)
    (hforks : forks = (Finset.range C.size).filter
      (fun j => 2 ≤ (pinsG C.gates ++ [C.output]).count (n + n + j)))
    (sig : Fin n → Finset ℕ)
    (hsigd : ∀ i, sig i = forks.filter (fun j =>
      (C.wires (PEqualNP.Represents.oneEach i i)).getD (n + n + j) false = true))
    (B : Finset (Fin n)) (hB : 2 ≤ B.card)
    (hBE : ∀ i ∈ B, ∀ j ∈ B, excS (n + n) forks C.gates (sig i) = excS (n + n) forks C.gates (sig j)) :
    ∑ i ∈ B, (1 / 2 : ℚ) ^ ((pinsG C.gates ++ [C.output]).count i.val +
      (pinsG C.gates ++ [C.output]).count (n + i.val) - (excS (n + n) forks C.gates (sig i)).card) ≤ 1 := by
  classical
  obtain ⟨D, hD, hDo, hDt, hDe, hDc⟩ := (main04 C hC hout hrep forks hforks sig hsigd).2.2 B hB hBE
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
        (pinsG C.gates ++ [C.output]).count (n + i.val) - (excS (n + n) forks C.gates (sig i)).card)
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

theorem main06 {n : ℕ} (C : Circuit) (hn : 2 ≤ n) (hC : PEqualNP.TopForm.IsAO2 (n + n) C)
    (hout : C.output < n + n + C.size)
    (htrim : ∀ j : Fin C.size, 0 < (pinsG C.gates ++ [C.output]).count (n + n + j.val))
    (hrep : PEqualNP.Represents.Represents (fun i j : Fin n => decide (i ≠ j)) C)
    (f : ℕ) (hf : f = ((Finset.range C.size).filter
      (fun j => 2 ≤ (pinsG C.gates ++ [C.output]).count (n + n + j))).card)
    (q : Fin n → ℕ) (hq : ∀ i, q i = (pinsG C.gates ++ [C.output]).count i.val +
      (pinsG C.gates ++ [C.output]).count (n + i.val)) :
    (∀ t : ℕ, 2 ≤ t →
      (Finset.univ.filter (fun i : Fin n => q i ≤ t)).card ≤
          (∑ j ∈ Finset.range t, f.choose j * 2 ^ (t - j)) + (∑ a ∈ Finset.Icc 1 (t / 2), f.choose a) ∧
        (t + 1) * n + f ≤ C.size + 1 + (t - 1) *
          ((∑ j ∈ Finset.range t, f.choose j * 2 ^ (t - j)) + (∑ a ∈ Finset.Icc 1 (t / 2), f.choose a))) ∧
    (C.size < 4 * n → n + f ≤ 48 + 27 * f + 15 * f.choose 2 + 6 * f.choose 3) := by
  classical
  have hgs := AO_of hC
  obtain ⟨forks, hforks⟩ : ∃ forks : Finset ℕ, forks = (Finset.range C.size).filter
      (fun j => 2 ≤ (pinsG C.gates ++ [C.output]).count (n + n + j)) := ⟨_, rfl⟩
  obtain ⟨sig, hsigd⟩ : ∃ sig : Fin n → Finset ℕ, ∀ i, sig i = forks.filter (fun j =>
      (C.wires (PEqualNP.Represents.oneEach i i)).getD (n + n + j) false = true) := ⟨_, fun _ => rfl⟩
  obtain ⟨hE1, hE2, -⟩ := main04 C hC hout hrep forks hforks sig hsigd
  have h05 := main05 C hn hC hout hrep forks hforks sig hsigd
  obtain ⟨E, hE⟩ : ∃ E : Fin n → Finset ℕ, ∀ i, E i = excS (n + n) forks C.gates (sig i) := ⟨_, fun _ => rfl⟩
  simp only [← hE, ← hq] at hE1 hE2 h05
  have hfc : forks.card = f := by rw [hf, hforks]
  have hEsig : ∀ i, E i ⊆ sig i := by
    intro i
    rw [hE]
    unfold excS
    exact Finset.filter_subset _ _
  have hsigf : ∀ i, sig i ⊆ forks := by
    intro i
    rw [hsigd]
    exact Finset.filter_subset _ _
  have hfib : ∀ (t : ℕ) (S : Finset ℕ), S.card < t →
      (Finset.univ.filter (fun i : Fin n => E i = S ∧ q i ≤ t)).card ≤ 2 ^ (t - S.card) := by
    intro t S hS
    obtain ⟨B, hBd⟩ : ∃ B : Finset (Fin n), B = Finset.univ.filter (fun i => E i = S) := ⟨_, rfl⟩
    have hsub : Finset.univ.filter (fun i : Fin n => E i = S ∧ q i ≤ t) ⊆ B := by
      intro i hi
      rw [hBd]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.1⟩
    by_cases hB : 2 ≤ B.card
    · have hk := kraft_exc C hC hout hrep forks hforks sig hsigd B hB (fun i hi j hj => by
        rw [hBd] at hi hj
        rw [← hE, ← hE, (Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2])
      simp only [← hE, ← hq] at hk
      have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => E i = S ∧ q i ≤ t), (1 / 2 : ℚ) ^ (t - S.card) ≤ 1 := by
        calc ∑ i ∈ Finset.univ.filter (fun i : Fin n => E i = S ∧ q i ≤ t), (1 / 2 : ℚ) ^ (t - S.card)
            ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => E i = S ∧ q i ≤ t), (1 / 2 : ℚ) ^ (q i - (E i).card) := by
              refine Finset.sum_le_sum (fun i hi => ?_)
              obtain ⟨-, h3, h4⟩ := Finset.mem_filter.mp hi
              rw [h3]
              exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          _ ≤ ∑ i ∈ B, (1 / 2 : ℚ) ^ (q i - (E i).card) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)
          _ ≤ 1 := hk
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      have hp : (0 : ℚ) < (2 : ℚ) ^ (t - S.card) := by positivity
      have h2 := mul_le_mul_of_nonneg_right h1 hp.le
      have e : (1 / 2 : ℚ) ^ (t - S.card) * (2 : ℚ) ^ (t - S.card) = 1 := by
        rw [← mul_pow]
        norm_num
      rw [mul_assoc, e, mul_one, one_mul] at h2
      exact_mod_cast h2
    · have h1 := Finset.card_le_card hsub
      have h2 : 1 ≤ 2 ^ (t - S.card) := Nat.one_le_two_pow
      omega
  have hq2 : ∀ i : Fin n, 2 ≤ q i := by
    intro i
    have hil := i.isLt
    obtain ⟨k, hk⟩ : ∃ k : Fin n, k ≠ i := by
      by_cases h0 : i.val = 0
      · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this; omega⟩
      · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this; omega⟩
    have hkl := k.isLt
    have key : ∀ (a : ℕ) (X X' : List Bool), a < n + n → X.length = n + n → X'.length = n + n →
        (∀ t, t ≠ a → X.getD t false = X'.getD t false) → C.eval X = true →
        (∀ t, X'.getD t false = true → (PEqualNP.Represents.oneEach k k).getD t false = true) →
        1 ≤ (pinsG C.gates ++ [C.output]).count a := by
      intro a X X' ha hX hX' hXX hev hle
      by_contra hc
      have h0 : (pinsG C.gates ++ [C.output]).count a = 0 := by omega
      rw [List.count_append, count_one] at h0
      have hoa : C.output ≠ a := by
        intro h
        rw [h] at h0
        simp at h0
      have h1 := val_unread a ha X X' hX hX' hXX C.gates hgs (by omega) C.output hoa
      rw [← R_none_eq, R_none, ← R_none_eq, R_none, hev] at h1
      have h2 := ev_mono C hgs hX' (oneEach_len k k) hle h1.symm
      rw [hrep] at h2
      simp at h2
    have r1 := key i.val (PEqualNP.Represents.oneEach i k)
      (List.ofFn (fun t : Fin (n + n) => decide (t.val = n + k.val))) (by omega) (oneEach_len i k) (by simp)
      (fun t ht => by
        rw [oneEach_getD]
        by_cases htn : t < n + n
        · rw [getD_ofFn _ t htn]
          apply decide_eq_decide.mpr
          simp only
          omega
        · rw [getD_ofFn_ge _ t (by omega), decide_eq_false_iff_not]
          omega) (by rw [hrep]; simp [Ne.symm hk]) (fun t ht => by
        by_cases htn : t < n + n
        · rw [getD_ofFn _ t htn, decide_eq_true_eq] at ht
          rw [oneEach_getD, decide_eq_true_eq]
          exact Or.inr ht
        · rw [getD_ofFn_ge _ t (by omega)] at ht
          exact absurd ht (by simp))
    have r2 := key (n + i.val) (PEqualNP.Represents.oneEach k i)
      (List.ofFn (fun t : Fin (n + n) => decide (t.val = k.val))) (by omega) (oneEach_len k i) (by simp)
      (fun t ht => by
        rw [oneEach_getD]
        by_cases htn : t < n + n
        · rw [getD_ofFn _ t htn]
          apply decide_eq_decide.mpr
          simp only
          omega
        · rw [getD_ofFn_ge _ t (by omega), decide_eq_false_iff_not]
          omega) (by rw [hrep]; simp [hk]) (fun t ht => by
        by_cases htn : t < n + n
        · rw [getD_ofFn _ t htn, decide_eq_true_eq] at ht
          rw [oneEach_getD, decide_eq_true_eq]
          exact Or.inl ht
        · rw [getD_ofFn_ge _ t (by omega)] at ht
          exact absurd ht (by simp))
    rw [hq]
    omega
  have hpl : ∀ a ∈ pinsG C.gates ++ [C.output], a < n + n + C.gates.length := by
    intro a ha
    rcases List.mem_append.mp ha with h | h
    · exact pinsG_lt C.gates hgs a h
    · simp at h; rw [h]; exact hout
  have htot : ∑ i : Fin n, q i + ∑ j ∈ Finset.range C.gates.length,
      (pinsG C.gates ++ [C.output]).count (n + n + j) = 2 * C.gates.length + 1 := by
    have h1 := length_count (n + n + C.gates.length) _ hpl
    rw [Finset.sum_range_add, Finset.sum_range_add, List.length_append, pinsG_length C.gates hgs,
      List.length_singleton] at h1
    have e : ∑ i : Fin n, q i = ∑ x ∈ Finset.range n, (pinsG C.gates ++ [C.output]).count x +
        ∑ x ∈ Finset.range n, (pinsG C.gates ++ [C.output]).count (n + x) := by
      rw [← Finset.sum_add_distrib, ← Fin.sum_univ_eq_sum_range
        (fun x => (pinsG C.gates ++ [C.output]).count x + (pinsG C.gates ++ [C.output]).count (n + x)) n]
      exact Finset.sum_congr rfl (fun i _ => hq i)
    omega
  have hfk : C.gates.length + f ≤
      ∑ j ∈ Finset.range C.gates.length, (pinsG C.gates ++ [C.output]).count (n + n + j) := by
    have h1 : ∑ j ∈ Finset.range C.gates.length,
        (1 + if 2 ≤ (pinsG C.gates ++ [C.output]).count (n + n + j) then 1 else 0) ≤
          ∑ j ∈ Finset.range C.gates.length, (pinsG C.gates ++ [C.output]).count (n + n + j) := by
      refine Finset.sum_le_sum (fun j hj => ?_)
      have h2 := htrim ⟨j, Finset.mem_range.mp hj⟩
      simp only at h2
      split_ifs <;> omega
    rw [Finset.sum_add_distrib, ← Finset.card_filter] at h1
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at h1
    rw [hf]
    exact h1
  have hA : ∀ t : ℕ, 2 ≤ t →
      (Finset.univ.filter (fun i : Fin n => q i ≤ t)).card ≤
          (∑ j ∈ Finset.range t, f.choose j * 2 ^ (t - j)) + (∑ a ∈ Finset.Icc 1 (t / 2), f.choose a) := by
    intro t ht
    obtain ⟨L, hL⟩ : ∃ L : Finset (Fin n), L = Finset.univ.filter (fun i => q i ≤ t) := ⟨_, rfl⟩
    rw [← hL]
    have hLq : ∀ i ∈ L, q i ≤ t := fun i hi => by rw [hL] at hi; exact (Finset.mem_filter.mp hi).2
    have hsplit := Finset.card_filter_add_card_filter_not (s := L) (p := fun i => (E i).card < t)
    have h1 : (L.filter (fun i => (E i).card < t)).card ≤ ∑ j ∈ Finset.range t, f.choose j * 2 ^ (t - j) := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun i => (E i).card) (t := Finset.range t)
        (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)]
      refine Finset.sum_le_sum (fun j hj => ?_)
      have hjt := Finset.mem_range.mp hj
      rw [Finset.card_eq_sum_card_fiberwise (f := E) (t := Finset.powersetCard j forks) (fun i hi => by
        exact Finset.mem_powersetCard.mpr ⟨(hEsig i).trans (hsigf i), (Finset.mem_filter.mp hi).2⟩)]
      have h3 : ∀ S ∈ Finset.powersetCard j forks,
          (((L.filter (fun i => (E i).card < t)).filter (fun i => (E i).card = j)).filter
            (fun i => E i = S)).card ≤ 2 ^ (t - j) := by
        intro S hS
        have hSc := (Finset.mem_powersetCard.mp hS).2
        have h4 := hfib t S (by omega)
        rw [hSc] at h4
        refine le_trans (Finset.card_le_card ?_) h4
        intro i hi
        obtain ⟨hi1, hi2⟩ := Finset.mem_filter.mp hi
        have hiL := (Finset.mem_filter.mp (Finset.mem_filter.mp hi1).1).1
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi2, hLq i hiL⟩
      have h5 := Finset.sum_le_card_nsmul _ _ _ h3
      rw [Finset.card_powersetCard, hfc, smul_eq_mul] at h5
      exact h5
    have h2 : (L.filter (fun i => ¬ (E i).card < t)).card ≤ ∑ a ∈ Finset.Icc 1 (t / 2), f.choose a := by
      have hex : ∀ i : Fin n, ∃ A : Finset ℕ, i ∈ L.filter (fun i => ¬ (E i).card < t) →
          (A ⊆ E i ∧ 1 ≤ A.card ∧ A.card ≤ t / 2 ∧ ∀ k : Fin n, k ≠ i → ¬ A ⊆ sig k) := by
        intro i
        by_cases hi : i ∈ L.filter (fun i => ¬ (E i).card < t)
        · obtain ⟨hiL, hiE⟩ := Finset.mem_filter.mp hi
          have h3 := hE1 i
          have h4 := hLq i hiL
          obtain ⟨P, Q, hP, hQ, hdis, hun, -, -, hk⟩ := h05 i (by omega)
          have hc : P.card + Q.card = (E i).card := by
            rw [← hun, Finset.card_union_of_disjoint hdis]
          by_cases hpq : P.card ≤ Q.card
          · exact ⟨P, fun _ => ⟨by rw [← hun]; exact Finset.subset_union_left, Finset.card_pos.mpr hP,
              by omega, fun k hki => (hk k hki).1⟩⟩
          · exact ⟨Q, fun _ => ⟨by rw [← hun]; exact Finset.subset_union_right, Finset.card_pos.mpr hQ,
              by omega, fun k hki => (hk k hki).2⟩⟩
        · exact ⟨∅, fun h => absurd h hi⟩
      choose A hA using hex
      have h3 : (L.filter (fun i => ¬ (E i).card < t)).card ≤
          ((Finset.Icc 1 (t / 2)).biUnion (fun a => Finset.powersetCard a forks)).card := by
        refine Finset.card_le_card_of_injOn A ?_ ?_
        · intro i hi
          obtain ⟨a1, a2, a3, -⟩ := hA i hi
          exact Finset.mem_biUnion.mpr ⟨(A i).card, Finset.mem_Icc.mpr ⟨a2, a3⟩,
            Finset.mem_powersetCard.mpr ⟨(a1.trans (hEsig i)).trans (hsigf i), rfl⟩⟩
        · intro i hi k hk hik
          by_contra hne
          obtain ⟨-, -, -, a4⟩ := hA i hi
          obtain ⟨b1, -, -, -⟩ := hA k hk
          have hik' : A i = A k := hik
          exact a4 k (fun h => hne h.symm) (by rw [hik']; exact b1.trans (hEsig k))
      refine h3.trans (Finset.card_biUnion_le.trans ?_)
      exact le_of_eq (Finset.sum_congr rfl (fun a _ => by rw [Finset.card_powersetCard, hfc]))
    omega
  have hBt : ∀ t : ℕ, 2 ≤ t → (t + 1) * n + f ≤ C.size + 1 + (t - 1) *
      ((∑ j ∈ Finset.range t, f.choose j * 2 ^ (t - j)) + (∑ a ∈ Finset.Icc 1 (t / 2), f.choose a)) := by
    intro t ht
    have hAt := hA t ht
    obtain ⟨U, hU⟩ : ∃ U, U = (∑ j ∈ Finset.range t, f.choose j * 2 ^ (t - j)) +
        (∑ a ∈ Finset.Icc 1 (t / 2), f.choose a) := ⟨_, rfl⟩
    rw [← hU] at hAt ⊢
    have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun i => q i ≤ t)
    rw [Finset.card_univ, Fintype.card_fin] at hsplit
    have hsum : ∑ i : Fin n, (if q i ≤ t then 2 else t + 1) ≤ ∑ i : Fin n, q i :=
      Finset.sum_le_sum (fun i _ => by
        have := hq2 i
        split_ifs <;> omega)
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul] at hsum
    have e1 : (t + 1) * n = (t + 1) * (Finset.univ.filter (fun i : Fin n => q i ≤ t)).card +
        (t + 1) * (Finset.univ.filter (fun i : Fin n => ¬ q i ≤ t)).card := by
      rw [← Nat.mul_add, hsplit]
    have e2 : (t + 1) * (Finset.univ.filter (fun i : Fin n => q i ≤ t)).card =
        (t - 1) * (Finset.univ.filter (fun i : Fin n => q i ≤ t)).card +
          2 * (Finset.univ.filter (fun i : Fin n => q i ≤ t)).card := by
      rw [← Nat.add_mul]
      congr 1
      omega
    have e3 : (t - 1) * (Finset.univ.filter (fun i : Fin n => q i ≤ t)).card ≤ (t - 1) * U :=
      Nat.mul_le_mul_left _ hAt
    have e4 : (Finset.univ.filter (fun i : Fin n => q i ≤ t)).card * 2 =
        2 * (Finset.univ.filter (fun i : Fin n => q i ≤ t)).card := Nat.mul_comm _ _
    have e5 : (Finset.univ.filter (fun i : Fin n => ¬ q i ≤ t)).card * (t + 1) =
        (t + 1) * (Finset.univ.filter (fun i : Fin n => ¬ q i ≤ t)).card := Nat.mul_comm _ _
    unfold Circuit.size
    omega
  refine ⟨fun t ht => ⟨hA t ht, hBt t ht⟩, fun hs => ?_⟩
  have h4 := hBt 4 (by norm_num)
  have eI : Finset.Icc 1 (4 / 2) = ({1, 2} : Finset ℕ) := by decide
  rw [eI] at h4
  simp [Finset.sum_range_succ] at h4
  omega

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

def fixed {n : ℕ} (g : Fin n → Bool) := ∃ b : Bool, g = fun _ => b

def mergeFn {n : ℕ} (op : Bool) (g h : Fin n → Bool) := fun y => if op then g y && h y else g y || h y

theorem merge_comm {n : ℕ} (op : Bool) (g h : Fin n → Bool) : mergeFn op g h = mergeFn op h g := by
  funext y; cases op <;> simp [mergeFn,Bool.and_comm,Bool.or_comm]

theorem merge_fixed {n : ℕ} (op : Bool) (g h : Fin n → Bool) (hf : fixed g) (hn : ¬fixed (mergeFn op g h)) :
    mergeFn op g h = h := by
  obtain ⟨b,rfl⟩ := hf
  cases op <;> cases b
  · exact funext (fun y => by simp [mergeFn])
  · exact (hn ⟨true,funext (fun y => by simp [mergeFn])⟩).elim
  · exact (hn ⟨false,funext (fun y => by simp [mergeFn])⟩).elim
  · exact funext (fun y => by simp [mergeFn])

def respBound (m : ℕ) := 2*m-1

theorem merge_profiles {n : ℕ} (op : Bool) (g h : Fin n → Bool) (S T : Finset (Fin n → Bool))
    (m l : ℕ) (hm : S.card ≤ respBound m) (hl : T.card ≤ respBound l)
    (hg : ¬ fixed g → g ∈ S) (hh : ¬ fixed h → h ∈ T) :
    ∃ U : Finset (Fin n → Bool), U.card ≤ respBound (m+l) ∧
      (∀ a, (¬ fixed a → a ∈ S) → ¬ fixed (mergeFn op a h) → mergeFn op a h ∈ U) ∧
      (∀ b, (¬ fixed b → b ∈ T) → ¬ fixed (mergeFn op g b) → mergeFn op g b ∈ U) := by
  classical
  by_cases sm : m=0
  · have se : S = ∅ := Finset.card_eq_zero.mp (by simpa [sm,respBound] using hm)
    have allfixed (a : Fin n → Bool) (ha : ¬fixed a → a ∈ S) : fixed a := by
      by_contra hn
      simpa [se] using ha hn
    refine ⟨T,by simpa [sm] using hl,?_,?_⟩
    · intro a ha hn
      have e := merge_fixed op a h (allfixed a ha) hn
      rw [e] at hn ⊢
      exact hh hn
    · intro b hb hn
      have e := merge_fixed op g b (allfixed g hg) hn
      rw [e] at hn ⊢
      exact hb hn
  by_cases sl : l=0
  · have se : T = ∅ := Finset.card_eq_zero.mp (by simpa [sl,respBound] using hl)
    have allfixed (a : Fin n → Bool) (ha : ¬fixed a → a ∈ T) : fixed a := by
      by_contra hn
      simpa [se] using ha hn
    refine ⟨S,by simpa [sl] using hm,?_,?_⟩
    · intro a ha hn
      rw [merge_comm] at hn ⊢
      have e := merge_fixed op h a (allfixed h hh) hn
      rw [e] at hn ⊢
      exact ha hn
    · intro b hb hn
      rw [merge_comm] at hn ⊢
      have e := merge_fixed op b g (allfixed b hb) hn
      rw [e] at hn ⊢
      exact hg hn
  let p (a : Fin n → Bool) := if a=g then g else mergeFn op a h
  let q (b : Fin n → Bool) := if b=h then h else mergeFn op g b
  let U := insert (mergeFn op g h) ((S.image p) ∪ (T.image q))
  have orig : mergeFn op g h ∈ U := Finset.mem_insert_self _ _
  have lp (a : Fin n → Bool) (ha : a ∈ S) : p a ∈ U :=
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem p ha))
  have rp (b : Fin n → Bool) (hb : b ∈ T) : q b ∈ U :=
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem q hb))
  refine ⟨U,?_,?_,?_⟩
  · have h1 := Finset.card_insert_le (mergeFn op g h) ((S.image p) ∪ (T.image q))
    have h2 := Finset.card_union_le (S.image p) (T.image q)
    have h3 := Finset.card_image_le (s := S) (f := p)
    have h4 := Finset.card_image_le (s := T) (f := q)
    dsimp only [U,respBound] at *
    omega
  · intro a ha hn
    by_cases eq : a=g
    · rwa [eq]
    by_cases hf : fixed a
    · have e := merge_fixed op a h hf hn
      rw [e] at hn ⊢
      simpa [q] using rp h (hh hn)
    · simpa [p,eq] using lp a (ha hf)
  · intro b hb hn
    by_cases eq : b=h
    · rwa [eq]
    by_cases hf : fixed b
    · have e := merge_comm op g b
      rw [e] at hn ⊢
      have e2 := merge_fixed op b g hf hn
      rw [e2] at hn ⊢
      simpa [p] using lp g (hg hn)
    · simpa [q,eq] using rp b (hb hf)

def rawIndex (n w : ℕ) (i : Fin n) : Fin (n+w) := ⟨i.val,by omega⟩
def extraIndex (n w : ℕ) (i : Fin w) : Fin (n+w) := ⟨n+i.val,Nat.add_lt_add_left i.isLt _⟩
def extraReads {n w : ℕ} (c : Fin (n+w) → ℕ) := ∑ j : Fin w, c (extraIndex n w j)

def profileInput {n w : ℕ} (e : Fin n → Fin w → Bool) (i : Option (Fin n)) (y : Fin n) (a : Fin (n+w)) :=
  if ha : a.val < n then decide (i = some ⟨a.val,ha⟩) else e y ⟨a.val-n,by omega⟩

def profile {n w : ℕ} (e : Fin n → Fin w → Bool) (h : (Fin (n+w) → Bool) → Bool) (i : Option (Fin n)) :=
  fun y => h (profileInput e i y)

def ProfileProp {n w : ℕ} (e : Fin n → Fin w → Bool) (h : (Fin (n+w) → Bool) → Bool) (c : Fin (n+w) → ℕ) :=
  BaseD h c ∧ ∃ S : Finset (Fin n → Bool), S.card ≤ respBound (extraReads c) ∧
    (¬ fixed (profile e h none) → profile e h none ∈ S) ∧
    ∀ i : Fin n, c (rawIndex n w i) ≤ 1 → ¬ fixed (profile e h (some i)) → profile e h (some i) ∈ S

theorem unread_profile {n w : ℕ} (e : Fin n → Fin w → Bool) (h : (Fin (n+w) → Bool) → Bool)
    (c : Fin (n+w) → ℕ) (hd : BaseD h c) (i : Fin n) (hz : c (rawIndex n w i)=0) : profile e h (some i)=profile e h none := by
  funext y
  apply hd
  intro a ha
  have ne : a ≠ rawIndex n w i := fun eq => ha (eq ▸ hz)
  by_cases hlo : a.val < n
  · have neq : i ≠ ⟨a.val,hlo⟩ := fun eq => ne (Fin.ext (congrArg (fun t : Fin n => t.val) eq.symm))
    simp [profileInput,hlo,neq]
  · simp [profileInput,hlo]

theorem profile_op {n w : ℕ} (e : Fin n → Fin w → Bool) (op : Bool) (h k : (Fin (n+w) → Bool) → Bool)
    (c d : Fin (n+w) → ℕ) (hp : ProfileProp e h c) (kp : ProfileProp e k d) :
    ProfileProp e (fun x => if op then h x && k x else h x || k x) (c+d) := by
  obtain ⟨dh,S,hS,hs,hr⟩ := hp
  obtain ⟨dk,T,hT,ht,kr⟩ := kp
  obtain ⟨U,hU,L,R⟩ := merge_profiles op _ _ S T _ _ hS hT hs ht
  refine ⟨?_,U,by simpa [extraReads,Finset.sum_add_distrib] using hU,L _ hs,?_⟩
  · cases op
    · exact (BaseD_closed _).2.2.2 _ _ _ _ dh dk
    · exact (BaseD_closed _).2.2.1 _ _ _ _ dh dk
  · intro i hi
    change (¬ fixed (mergeFn op (profile e h (some i)) (profile e k (some i))) → _)
    change _ → mergeFn op (profile e h (some i)) (profile e k (some i)) ∈ U
    change c _ + d _ ≤ 1 at hi
    by_cases hz : c (rawIndex n w i)=0
    · rw [unread_profile e h c dh i hz]
      exact R _ (kr i (by omega))
    · have eq : d (rawIndex n w i)=0 := by omega
      rw [unread_profile e k d dk i eq]
      exact L _ (hr i (by omega))

theorem profiles_closed {n w : ℕ} (e : Fin n → Fin w → Bool) : Closed (ProfileProp e) := by
  classical
  refine ⟨?_,?_,fun h c k d => profile_op e true h k c d,fun h c k d => profile_op e false h k c d⟩
  · intro b c
    exact ⟨(BaseD_closed _).1 b c,∅,by simp,fun hn => (hn ⟨b,rfl⟩).elim,
      fun _ _ hn => (hn ⟨b,rfl⟩).elim⟩
  · intro a
    refine ⟨(BaseD_closed _).2.1 a,?_⟩
    by_cases hlo : a.val < n
    · refine ⟨∅,by simp,fun hn => (hn ⟨false,?_⟩).elim,fun i _ hn => (hn ⟨decide (i=⟨a.val,hlo⟩),?_⟩).elim⟩ <;>
        funext y <;> simp [profile,profileInput,hlo]
    · let j : Fin w := ⟨a.val-n,by omega⟩
      have eq : extraIndex n w j = a := Fin.ext (by dsimp [extraIndex,j]; omega)
      have hl : 1 ≤ extraReads (n := n) (w := w) (Pi.single a 1) := by
        unfold extraReads
        apply le_trans _ (Finset.single_le_sum (f := fun t => (Pi.single a 1 : Fin (n+w) → ℕ) (extraIndex n w t))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
        simp [eq]
      refine ⟨{fun y => e y j},by simp [respBound]; omega,?_,?_⟩
      · intro _
        apply Finset.mem_singleton.mpr
        funext y
        simp [profile,profileInput,hlo,j]
      · intro i _ _
        apply Finset.mem_singleton.mpr
        funext y
        simp [profile,profileInput,hlo,j]

theorem profile_list {n w : ℕ} (e : Fin n → Fin w → Bool) (i y : Fin n) :
    List.ofFn (profileInput e (some i) y) =
      List.ofFn (fun u : Fin n => decide (u=i)) ++ List.ofFn (e y) := by
  apply list_ext_getD
  · simp
  · intro k
    by_cases hk : k < n
    · rw [getD_ofFn _ _ (by omega),List.getD_append _ _ _ _ (by simpa using hk),getD_ofFn _ _ hk]
      simp [profileInput,hk,eq_comm]
    · rw [List.getD_append_right _ _ _ _ (by simpa using (show n ≤ k by omega)),List.length_ofFn]
      by_cases ht : k < n+w
      · rw [getD_ofFn _ _ ht,getD_ofFn _ _ (by omega)]
        simp [profileInput,hk]
      · rw [getD_ofFn_ge _ _ (by omega),getD_ofFn_ge _ _ (by omega)]

theorem tree_profiles {n w : ℕ} (D : Circuit) (tr : Tree (n+w) D.gates D.output)
    (B : Finset (Fin n)) (hB : 2 ≤ B.card) (enc : Fin n → Fin w → Bool)
    (read : ∀ i ∈ B, (pinsG D.gates ++ [D.output]).count i.val ≤ 1)
    (spec : ∀ i : Fin n, ∀ k ∈ B, D.eval (List.ofFn (fun u : Fin n => decide (u=i)) ++ List.ofFn (enc k)) = decide (i ≠ k)) :
    B.card ≤ 2*(∑ a : Fin w, (pinsG D.gates ++ [D.output]).count (n+a.val)) := by
  classical
  obtain ⟨hao,ho,trim⟩ := tr
  let N := n+w
  let H := fun z : Fin N → Bool => R (fun _ => none) D.gates (List.ofFn z) D.output
  let c := ce N ∅ D.gates D.output
  have hp : ProfileProp enc H c := region_read (profiles_closed enc) ∅ (fun _ => none) D.gates hao D.output ho (by simp)
  obtain ⟨-,V,hV,-,hmem⟩ := hp
  have cnt (a : Fin N) : c a ≤ (pinsG D.gates ++ [D.output]).count a.val := by
    have h := count_le (F := ∅) (by simp) D.gates hao (by simp) D.output ho (fun k hk _ => by
      by_cases hl : k < N+D.gates.length
      · have e := trim (k-N) (by omega)
        rw [show N+(k-N)=k by omega] at e
        omega
      · have h0 : k ∉ pinsG D.gates ++ [D.output] := by
          intro hm
          rcases List.mem_append.mp hm with hh | hh
          · have := pinsG_lt _ hao k hh; omega
          · have := List.mem_singleton.mp hh; omega
        simp [List.count_eq_zero_of_not_mem h0]) a
    simpa [c] using h
  have eval (i k : Fin n) (hk : k ∈ B) : profile enc H (some i) k = decide (i ≠ k) := by
    unfold profile H
    rw [R_none,profile_list,spec i k hk]
  have pt (i : Fin n) (hi : i ∈ B) : profile enc H (some i) ∈ V := by
    apply hmem i ((cnt (rawIndex n w i)).trans (read i hi))
    rintro ⟨b,hb⟩
    obtain ⟨k,hk,hki⟩ := Finset.exists_mem_ne (s := B) (by omega : 1 < B.card) i
    have v1 := eval i i hi
    have v2 := eval i k hk
    rw [hb] at v1 v2
    simp [Ne.symm hki] at v1 v2
    cases b <;> contradiction
  have hcard := Finset.card_le_card_of_injOn (fun i => profile enc H (some i)) (s := B) (t := V)
    (fun i hi => pt i hi) (fun i hi j _ hh => by
      by_contra ne
      have e : profile enc H (some i) i = profile enc H (some j) i := congrFun hh i
      rw [eval i i hi,eval j i hi,decide_eq_true (Ne.symm ne)] at e
      simp at e)
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun a _ => cnt (extraIndex n w a))
  change extraReads c ≤ ∑ a : Fin w, (pinsG D.gates ++ [D.output]).count (n+a.val) at sum
  dsimp only [respBound] at hV
  omega

theorem mark_ce {N : ℕ} (forks : Finset ℕ) (F : Finset ℕ)
    (hF : ∀ k, k ∈ F ↔ N ≤ k ∧ k-N ∈ forks) (s : Fin N) (gs : List Gate) (hao : AO N gs) :
    ∀ k, k < N+gs.length → ((marked N forks s.val gs).getD k false = true ↔ 0 < ce N F gs k s) := by
  induction gs using List.reverseRecOn with
  | nil =>
    intro k hk
    have hlt : k < N := by simpa using hk
    have hf : k ∉ F := fun h => by have := ((hF k).mp h).1; omega
    simp only [marked,List.foldl_nil,getD_ofFn _ _ hlt,decide_eq_true_eq,ce,hf,ite_false,cv_input [] hlt]
    by_cases he : k=s.val
    · have e : (⟨k,hlt⟩ : Fin N)=s := Fin.ext he
      simp [he]
    · have e : s ≠ ⟨k,hlt⟩ := fun h => he (congrArg Fin.val h.symm)
      simp [he,e]
  | append_singleton gs g ih =>
    intro k hk
    by_cases hlt : k < N+gs.length
    · rw [mark_snoc,List.getD_append _ _ _ _ (by rw [mark_len]; exact hlt),ce_lt hlt]
      exact ih (AO_init hao) k hlt
    · have eq : k=N+gs.length := by simp at hk; omega
      subst k
      rw [mark_snoc,List.getD_append_right _ _ _ _ (by rw [mark_len]),mark_len]
      simp only [Nat.sub_self,List.getD_cons_zero,Nat.add_sub_cancel_left]
      have hf : N+gs.length ∈ F ↔ gs.length ∈ forks := by rw [hF]; simp
      by_cases h : gs.length ∈ forks
      · simp [h,ce,hf.mpr h]
      · obtain ⟨a,b,ha,hb,hin,-⟩ := AO_last hao
        simp only [h,not_false_eq_true,decide_true,Bool.true_and,ce,ite_eq_right (hf.not.mpr h),cv_top,hin,
          List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,Pi.add_apply,List.any_cons,List.any_nil,
          Bool.or_false,Bool.or_eq_true,ih (AO_init hao) a ha,ih (AO_init hao) b hb]
        omega

theorem cv_gate {N : ℕ} (F : Finset ℕ) (gs : List Gate) (hao : AO N gs) :
    ∀ j g, gs[j]? = some g → cv N F gs (N+j) = (g.inputs.map (fun a => ce N F gs a)).sum := by
  induction gs using List.reverseRecOn with
  | nil => simp
  | append_singleton gs gl ih =>
    intro j g hj
    obtain ⟨hl,-⟩ := List.getElem?_eq_some_iff.mp hj
    have hlt : j < gs.length+1 := by simpa using hl
    obtain ⟨a,b,ha,hb,hin,-⟩ := hao j g hj
    by_cases h : j < gs.length
    · rw [List.getElem?_append_left h] at hj
      rw [cv_lt (by omega),ih (AO_init hao) j g hj,hin]
      simp only [List.map_cons,List.map_nil,ce_lt (show a < N+gs.length by omega),ce_lt (show b < N+gs.length by omega)]
    · have he : j=gs.length := by omega
      subst j
      simp at hj
      subst g
      rw [cv_top,hin]
      simp only [List.map_cons,List.map_nil,ce_lt ha,ce_lt hb]

def owner {N : ℕ} (gs : List Gate) (forks F : Finset ℕ) (a : Fin N) :=
  forks.filter (fun j => 0 < cv N F gs (N+j) a)

def bankWire {n : ℕ} (flip : Bool) (i : Fin n) : Fin (n+n) :=
  ⟨bank n flip i.val,by cases flip <;> simp [bank]; omega⟩

theorem light_bank {n : ℕ} (C : Circuit) (hC : PEqualNP.TopForm.IsAO2 (n+n) C) (ho : C.output < n+n+C.size)
    (hr : PEqualNP.Represents.Represents (fun i j : Fin n => decide (i ≠ j)) C)
    (forks F : Finset ℕ) (hforks : forks = (Finset.range C.size).filter (fun j => 2 ≤ (pinsG C.gates ++ [C.output]).count (n+n+j)))
    (hF : ∀ k, k ∈ F ↔ n+n ≤ k ∧ k-(n+n) ∈ forks)
    (sig : Fin n → Finset ℕ) (hsig : ∀ k, sig k = forks.filter (fun j => (C.wires (PEqualNP.Represents.oneEach k k)).getD (n+n+j) false = true))
    (flip : Bool) (B : Finset (Fin n)) (hB : ∀ i ∈ B,
      ce (n+n) F C.gates C.output (bankWire (!flip) i) = 0 ∧ owner C.gates forks F (bankWire (!flip) i) ⊆ sig i ∧
      (pinsG C.gates ++ [C.output]).count (bank n flip i.val) ≤ 1) :
    B.card ≤ 1+2*((∑ j ∈ Finset.range C.size, ((pinsG C.gates ++ [C.output]).count (n+n+j)-1))+2*forks.card) := by
  by_cases small : 2 ≤ B.card
  · obtain ⟨D,enc,hao,hout,ht,hrd,haux,hev⟩ := erase_bank C hC ho hr forks hforks sig hsig flip B small (by
      intro k hk
      change (marked (n+n) forks (bankWire (!flip) k).val C.gates).getD C.output false = false
      exact Bool.eq_false_iff.mpr (fun ht => by have h := (mark_ce forks F hF (bankWire (!flip) k) C.gates (AO_of hC) C.output ho).mp ht; rw [(hB k hk).1] at h; omega)) (by
      intro k hk j hj hn
      have hjlt : j < C.size := by rw [hforks] at hj; exact Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      have hget : C.gates[j]? = some (gateOf C j) := by
        simp [gateOf,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (show j<C.gates.length from hjlt)]
      obtain ⟨a,b,ha,hb,hin,-⟩ := gate_spec C (AO_of hC) j hjlt
      have hcv : ¬ 0 < cv (n+n) F C.gates (n+n+j) (bankWire (!flip) k) :=
        fun hh => hn ((hB k hk).2.1 (Finset.mem_filter.mpr ⟨hj,hh⟩))
      rw [cv_gate F C.gates (AO_of hC) j _ hget,hin] at hcv
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,Pi.add_apply] at hcv
      rw [hin,List.any_cons,List.any_cons,List.any_nil,Bool.or_false,Bool.or_eq_false_iff]
      have ma := mark_ce forks F hF (bankWire (!flip) k) C.gates (AO_of hC)
      constructor
      · apply Bool.eq_false_iff.mpr
        intro hh
        have := (ma a (by change a < n+n+C.size; omega)).mp hh
        omega
      · apply Bool.eq_false_iff.mpr
        intro hh
        have := (ma b (by change b < n+n+C.size; omega)).mp hh
        omega)
    have he := tree_profiles D ⟨AO_of hao,hout,fun j hj => ht ⟨j,hj⟩⟩ B small enc
      (fun i hi => (hrd i).trans (hB i hi).2.2) hev
    omega
  · omega

theorem exclusive {n : ℕ} (C : Circuit) (hgs : AO (n+n) C.gates) (hout : C.output < n+n+C.size)
    (hrep : PEqualNP.Represents.Represents (fun i j : Fin n => decide (i ≠ j)) C)
    (forks F : Finset ℕ) (hF : ∀ k, k ∈ F ↔ n+n ≤ k ∧ k-(n+n) ∈ forks)
    (sig : Fin n → Finset ℕ) (hsm : ∀ i j, j ∈ sig i ↔ j ∈ forks ∧
      val (fun _ => none) C.gates (PEqualNP.Represents.oneEach i i) (n+n+j) = true)
    (flip : Bool) (i k : Fin n) (ne : k ≠ i) (hco : ce (n+n) F C.gates C.output (bankWire flip i) = 0) :
    ¬ owner C.gates forks F (bankWire flip i) ⊆ sig k := by
  let a := bankWire flip i
  let X := List.ofFn (fun t : Fin (n+n) => decide (t.val=k.val ∨ t.val=n+k.val ∨ t.val=a.val))
  have av : a.val = bank n flip i.val := rfl
  intro sub
  have isolated := iso F (fun g hg => ((hF g).mp hg).1) a (PEqualNP.Represents.oneEach k k) X (oneEach_len k k)
    (by simp [X]) (fun t ht => by
      rw [oneEach_getD]
      by_cases htn : t < n+n
      · rw [getD_ofFn _ t htn]
        apply decide_eq_decide.mpr
        simp only
        omega
      · rw [getD_ofFn_ge _ t (by omega),decide_eq_false_iff_not]
        omega) (fun t ht => by
      rw [oneEach_getD,decide_eq_true_eq] at ht
      rw [getD_ofFn _ t (by omega),decide_eq_true_eq]
      simp only
      omega) C.gates hgs (fun g hg _ hh => by
        obtain ⟨hge,hj⟩ := (hF g).mp hg
        have e : n+n+(g-(n+n))=g := by omega
        have hs := (hsm k _).mp (sub (Finset.mem_filter.mpr ⟨hj,by rwa [e]⟩))
        simpa only [e] using hs.2) C.output hout (by
      by_cases h : C.output ∈ F
      · exact Or.inl h
      · exact Or.inr (by simpa [ce,h] using hco))
  have ev : C.eval X = true := by
    cases flip
    · refine ev_mono C hgs (oneEach_len i k) (by simp [X]) (fun t ht => ?_) ((hrep i k).trans (decide_eq_true (Ne.symm ne)))
      rw [oneEach_getD,decide_eq_true_eq] at ht
      rw [getD_ofFn _ t (by omega),decide_eq_true_eq]
      simp only [bank,Bool.false_eq_true,ite_false] at av
      simp only
      omega
    · refine ev_mono C hgs (oneEach_len k i) (by simp [X]) (fun t ht => ?_) ((hrep k i).trans (decide_eq_true ne))
      rw [oneEach_getD,decide_eq_true_eq] at ht
      rw [getD_ofFn _ t (by omega),decide_eq_true_eq]
      simp only [bank,ite_true] at av
      simp only
      omega
  rw [← R_none_eq,R_none,← R_none_eq,R_none,hrep,ev] at isolated
  simp at isolated

theorem side_charge (T E : Finset ℕ) (hE : E ⊆ T) (x y : ℕ → ℕ) (a b p q t : ℕ)
    (hx : a + ∑ j ∈ T, x j ≤ p) (hy : b + ∑ j ∈ T, y j ≤ q)
    (pos : ∀ j ∈ E, 1 ≤ x j + y j) (ht : p+q ≤ t) (he : t-1 ≤ E.card) :
    (a=0 ∧ T.filter (fun j => 0 < x j) ⊆ E) ∨ (b=0 ∧ T.filter (fun j => 0 < y j) ⊆ E) := by
  have hxy : E.card ≤ (∑ j ∈ E, x j) + ∑ j ∈ E, y j := by
    rw [Finset.card_eq_sum_ones,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum pos
  have xp := Finset.sum_sdiff hE (f := x)
  have yp := Finset.sum_sdiff hE (f := y)
  have zero (z : ℕ → ℕ) (h : ∑ j ∈ T \ E, z j = 0) : T.filter (fun j => 0 < z j) ⊆ E := by
    intro j hj
    obtain ⟨hj,hpos⟩ := Finset.mem_filter.mp hj
    by_contra hn
    have := Finset.sum_eq_zero_iff.mp h j (Finset.mem_sdiff.mpr ⟨hj,hn⟩)
    omega
  by_cases hz : a+(∑ j ∈ T \ E, x j)=0
  · exact Or.inl ⟨by omega,zero x (by omega)⟩
  · exact Or.inr ⟨by omega,zero y (by omega)⟩

theorem cover_count {n : ℕ} (hn : 2 ≤ n) (T : Finset ℕ) (sig : Fin n → Finset ℕ)
    (side : Bool → Fin n → Finset ℕ) (out reads : Bool → Fin n → ℕ)
    (sub : ∀ i, sig i ⊆ T) (cost : ∀ b i, (side b i).card ≤ reads b i)
    (unique : ∀ b i k, k ≠ i → out b i=0 → ¬ side b i ⊆ sig k)
    (K t : ℕ) (bad : ∀ b : Bool, (Finset.univ.filter (fun i : Fin n =>
      out b i=0 ∧ side b i ⊆ sig i ∧ reads (!b) i ≤ 1)).card ≤ K)
    (I : Finset (Fin n)) (cover : ∀ i ∈ I, ∃ b : Bool, out b i=0 ∧ side b i ⊆ sig i ∧ reads b i + reads (!b) i ≤ t) :
    I.card ≤ (∑ a ∈ Finset.Icc 1 (t-2), T.card.choose a) + 2*K := by
  classical
  let L (b : Bool) := Finset.univ.filter (fun i : Fin n => out b i=0 ∧ side b i ⊆ sig i ∧ reads (!b) i ≤ 1)
  let J := I \ (L false ∪ L true)
  have ex (i : Fin n) : ∃ P : Finset ℕ, i ∈ J → P ⊆ sig i ∧ 1 ≤ P.card ∧ P.card ≤ t-2 ∧ ∀ k, k ≠ i → ¬ P ⊆ sig k := by
    by_cases hi : i ∈ J
    · obtain ⟨hiI,hiL⟩ := Finset.mem_sdiff.mp hi
      obtain ⟨b,ho,hs,hr⟩ := cover i hiI
      have hne : i ∉ L b := by
        intro hh
        cases b
        · exact hiL (Finset.mem_union_left _ hh)
        · exact hiL (Finset.mem_union_right _ hh)
      have hbig : 2 ≤ reads (!b) i := by
        by_contra! h
        exact hne (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ho,hs,by omega⟩)
      have hcost := cost b i
      have exk := Finset.exists_mem_ne (s := (Finset.univ : Finset (Fin n))) (by simpa using (show 1<n by omega)) i
      obtain ⟨k,-,hki⟩ := exk
      have hp : (side b i).Nonempty := by
        by_contra hh
        exact unique b i k hki ho (by rw [Finset.not_nonempty_iff_eq_empty.mp hh]; exact Finset.empty_subset _)
      exact ⟨side b i,fun _ => ⟨hs,Finset.card_pos.mpr hp,by omega,fun k hk => unique b i k hk ho⟩⟩
    · exact ⟨∅,fun h => (hi h).elim⟩
  choose P hP using ex
  have card := Finset.card_le_card_of_injOn P (s := J)
    (t := (Finset.Icc 1 (t-2)).biUnion (fun a => Finset.powersetCard a T)) (fun i hi => by
      obtain ⟨s,h1,h2,-⟩ := hP i hi
      exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_Icc.mpr ⟨h1,h2⟩,Finset.mem_powersetCard.mpr ⟨s.trans (sub i),rfl⟩⟩)
    (fun i hi k hk eq => by
      by_contra ne
      exact (hP i hi).2.2.2 k (Ne.symm ne) (eq ▸ (hP k hk).1))
  have jle := card.trans Finset.card_biUnion_le
  simp only [Finset.card_powersetCard] at jle
  have hI := Finset.card_sdiff_add_card_inter I (L false ∪ L true)
  have hL := Finset.card_le_card (Finset.inter_subset_right (s₁ := I) (s₂ := L false ∪ L true))
  have hl := Finset.card_union_le (L false) (L true)
  have b0 : (L false).card ≤ K := bad false
  have b1 : (L true).card ≤ K := bad true
  change J.card+_=_ at hI
  omega

theorem sharper {n : ℕ} (C : Circuit) (hn : 2 ≤ n) (hC : PEqualNP.TopForm.IsAO2 (n + n) C)
    (hout : C.output < n + n + C.size)
    (htrim : ∀ j : Fin C.size, 0 < (pinsG C.gates ++ [C.output]).count (n + n + j.val))
    (hrep : PEqualNP.Represents.Represents (fun i j : Fin n => decide (i ≠ j)) C)
    (f : ℕ) (hf : f = ((Finset.range C.size).filter
      (fun j => 2 ≤ (pinsG C.gates ++ [C.output]).count (n + n + j))).card)
    (q : Fin n → ℕ) (hq : ∀ i, q i = (pinsG C.gates ++ [C.output]).count i.val +
      (pinsG C.gates ++ [C.output]).count (n + i.val))
    (e : ℕ) (he : e = ∑ j ∈ Finset.range C.size, ((pinsG C.gates ++ [C.output]).count (n+n+j)-1)) :
  let U := fun (d : ℕ) => (∑ j ∈ Finset.range d, f.choose j * 2^(d-j)) +
    (∑ a ∈ Finset.Icc 1 (d/2), f.choose a)
  (∀ t : ℕ, 3 ≤ t →
    let V := (∑ j ∈ Finset.range (t-1), f.choose j * 2^(t-j)) +
      (∑ a ∈ Finset.Icc 1 (t-2), f.choose a)
    (Finset.univ.filter (fun i : Fin n => q i ≤ t)).card ≤ V+2+8*f+4*e ∧
      (C.size < t*n → n ≤ V+2+8*f+4*(t-2)*U (t-1))) ∧
  (C.size < 4*n → n ≤ 82+57*f+21*f.choose 2) := by
  classical
  have hgs := AO_of hC
  obtain ⟨forks, hforks⟩ : ∃ forks : Finset ℕ, forks = (Finset.range C.size).filter
      (fun j => 2 ≤ (pinsG C.gates ++ [C.output]).count (n + n + j)) := ⟨_, rfl⟩
  obtain ⟨sig, hsigd⟩ : ∃ sig : Fin n → Finset ℕ, ∀ i, sig i = forks.filter (fun j =>
      (C.wires (PEqualNP.Represents.oneEach i i)).getD (n + n + j) false = true) := ⟨_, fun _ => rfl⟩
  obtain ⟨hE1, hE2, -⟩ := main04 C hC hout hrep forks hforks sig hsigd
  have h05 := main05 C hn hC hout hrep forks hforks sig hsigd
  obtain ⟨E, hE⟩ : ∃ E : Fin n → Finset ℕ, ∀ i, E i = excS (n + n) forks C.gates (sig i) := ⟨_, fun _ => rfl⟩
  simp only [← hE, ← hq] at hE1 hE2 h05
  have hfc : forks.card = f := by rw [hf, hforks]
  have hEsig : ∀ i, E i ⊆ sig i := by
    intro i
    rw [hE]
    unfold excS
    exact Finset.filter_subset _ _
  have hsigf : ∀ i, sig i ⊆ forks := by
    intro i
    rw [hsigd]
    exact Finset.filter_subset _ _
  have hfib : ∀ (t : ℕ) (S : Finset ℕ), S.card < t →
      (Finset.univ.filter (fun i : Fin n => E i = S ∧ q i ≤ t)).card ≤ 2 ^ (t - S.card) := by
    intro t S hS
    obtain ⟨B, hBd⟩ : ∃ B : Finset (Fin n), B = Finset.univ.filter (fun i => E i = S) := ⟨_, rfl⟩
    have hsub : Finset.univ.filter (fun i : Fin n => E i = S ∧ q i ≤ t) ⊆ B := by
      intro i hi
      rw [hBd]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.1⟩
    by_cases hB : 2 ≤ B.card
    · have hk := kraft_exc C hC hout hrep forks hforks sig hsigd B hB (fun i hi j hj => by
        rw [hBd] at hi hj
        rw [← hE, ← hE, (Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2])
      simp only [← hE, ← hq] at hk
      have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => E i = S ∧ q i ≤ t), (1 / 2 : ℚ) ^ (t - S.card) ≤ 1 := by
        calc ∑ i ∈ Finset.univ.filter (fun i : Fin n => E i = S ∧ q i ≤ t), (1 / 2 : ℚ) ^ (t - S.card)
            ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => E i = S ∧ q i ≤ t), (1 / 2 : ℚ) ^ (q i - (E i).card) := by
              refine Finset.sum_le_sum (fun i hi => ?_)
              obtain ⟨-, h3, h4⟩ := Finset.mem_filter.mp hi
              rw [h3]
              exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          _ ≤ ∑ i ∈ B, (1 / 2 : ℚ) ^ (q i - (E i).card) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)
          _ ≤ 1 := hk
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      have hp : (0 : ℚ) < (2 : ℚ) ^ (t - S.card) := by positivity
      have h2 := mul_le_mul_of_nonneg_right h1 hp.le
      have e : (1 / 2 : ℚ) ^ (t - S.card) * (2 : ℚ) ^ (t - S.card) = 1 := by
        rw [← mul_pow]
        norm_num
      rw [mul_assoc, e, mul_one, one_mul] at h2
      exact_mod_cast h2
    · have h1 := Finset.card_le_card hsub
      have h2 : 1 ≤ 2 ^ (t - S.card) := Nat.one_le_two_pow
      omega
  have hq2 : ∀ i : Fin n, 2 ≤ q i := by
    intro i
    have hil := i.isLt
    obtain ⟨k, hk⟩ : ∃ k : Fin n, k ≠ i := by
      by_cases h0 : i.val = 0
      · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this; omega⟩
      · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this; omega⟩
    have hkl := k.isLt
    have key : ∀ (a : ℕ) (X X' : List Bool), a < n + n → X.length = n + n → X'.length = n + n →
        (∀ t, t ≠ a → X.getD t false = X'.getD t false) → C.eval X = true →
        (∀ t, X'.getD t false = true → (PEqualNP.Represents.oneEach k k).getD t false = true) →
        1 ≤ (pinsG C.gates ++ [C.output]).count a := by
      intro a X X' ha hX hX' hXX hev hle
      by_contra hc
      have h0 : (pinsG C.gates ++ [C.output]).count a = 0 := by omega
      rw [List.count_append, count_one] at h0
      have hoa : C.output ≠ a := by
        intro h
        rw [h] at h0
        simp at h0
      have h1 := val_unread a ha X X' hX hX' hXX C.gates hgs (by omega) C.output hoa
      rw [← R_none_eq, R_none, ← R_none_eq, R_none, hev] at h1
      have h2 := ev_mono C hgs hX' (oneEach_len k k) hle h1.symm
      rw [hrep] at h2
      simp at h2
    have r1 := key i.val (PEqualNP.Represents.oneEach i k)
      (List.ofFn (fun t : Fin (n + n) => decide (t.val = n + k.val))) (by omega) (oneEach_len i k) (by simp)
      (fun t ht => by
        rw [oneEach_getD]
        by_cases htn : t < n + n
        · rw [getD_ofFn _ t htn]
          apply decide_eq_decide.mpr
          simp only
          omega
        · rw [getD_ofFn_ge _ t (by omega), decide_eq_false_iff_not]
          omega) (by rw [hrep]; simp [Ne.symm hk]) (fun t ht => by
        by_cases htn : t < n + n
        · rw [getD_ofFn _ t htn, decide_eq_true_eq] at ht
          rw [oneEach_getD, decide_eq_true_eq]
          exact Or.inr ht
        · rw [getD_ofFn_ge _ t (by omega)] at ht
          exact absurd ht (by simp))
    have r2 := key (n + i.val) (PEqualNP.Represents.oneEach k i)
      (List.ofFn (fun t : Fin (n + n) => decide (t.val = k.val))) (by omega) (oneEach_len k i) (by simp)
      (fun t ht => by
        rw [oneEach_getD]
        by_cases htn : t < n + n
        · rw [getD_ofFn _ t htn]
          apply decide_eq_decide.mpr
          simp only
          omega
        · rw [getD_ofFn_ge _ t (by omega), decide_eq_false_iff_not]
          omega) (by rw [hrep]; simp [hk]) (fun t ht => by
        by_cases htn : t < n + n
        · rw [getD_ofFn _ t htn, decide_eq_true_eq] at ht
          rw [oneEach_getD, decide_eq_true_eq]
          exact Or.inl ht
        · rw [getD_ofFn_ge _ t (by omega)] at ht
          exact absurd ht (by simp))
    rw [hq]
    omega
  have hpl : ∀ a ∈ pinsG C.gates ++ [C.output], a < n + n + C.gates.length := by
    intro a ha
    rcases List.mem_append.mp ha with h | h
    · exact pinsG_lt C.gates hgs a h
    · simp at h; rw [h]; exact hout
  have htot : ∑ i : Fin n, q i + ∑ j ∈ Finset.range C.gates.length,
      (pinsG C.gates ++ [C.output]).count (n + n + j) = 2 * C.gates.length + 1 := by
    have h1 := length_count (n + n + C.gates.length) _ hpl
    rw [Finset.sum_range_add, Finset.sum_range_add, List.length_append, pinsG_length C.gates hgs,
      List.length_singleton] at h1
    have e : ∑ i : Fin n, q i = ∑ x ∈ Finset.range n, (pinsG C.gates ++ [C.output]).count x +
        ∑ x ∈ Finset.range n, (pinsG C.gates ++ [C.output]).count (n + x) := by
      rw [← Finset.sum_add_distrib, ← Fin.sum_univ_eq_sum_range
        (fun x => (pinsG C.gates ++ [C.output]).count x + (pinsG C.gates ++ [C.output]).count (n + x)) n]
      exact Finset.sum_congr rfl (fun i _ => hq i)
    omega
  have gate_tot : ∑ j ∈ Finset.range C.size, (pinsG C.gates ++ [C.output]).count (n+n+j) = C.size + e := by
    rw [he]
    calc _ = ∑ j ∈ Finset.range C.size, (1 + ((pinsG C.gates ++ [C.output]).count (n+n+j)-1)) := by
                refine Finset.sum_congr rfl (fun j hj => ?_)
                have h := htrim ⟨j,Finset.mem_range.mp hj⟩
                simp only at h
                omega
      _ = _ := by simp [Finset.sum_add_distrib]
  change (∑ i, q i) + (∑ j ∈ Finset.range C.size, _) = 2*C.size+1 at htot
  rw [gate_tot] at htot
  let U := fun d : ℕ => (∑ j ∈ Finset.range d, f.choose j * 2^(d-j)) + ∑ a ∈ Finset.Icc 1 (d/2), f.choose a
  let V := fun t : ℕ => (∑ j ∈ Finset.range (t-1), f.choose j * 2^(t-j)) + ∑ a ∈ Finset.Icc 1 (t-2), f.choose a
  have rough := main06 C hn hC hout htrim hrep f hf q hq
  obtain ⟨F,hFge,hFlt,hF1,hFiff,hsm,hsub,hexcc⟩ := exc_setup C hC hout forks hforks sig hsigd
  let side := fun b (i : Fin n) => owner C.gates forks F (bankWire b i)
  let out := fun b (i : Fin n) => ce (n+n) F C.gates C.output (bankWire b i)
  let count := fun b (i : Fin n) => (pinsG C.gates ++ [C.output]).count (bank n b i.val)
  let w := fun b (i : Fin n) (j : ℕ) => cv (n+n) F C.gates (n+n+j) (bankWire b i)
  have eqF : F = forks.image (fun j => n+n+j) := by
    ext k
    rw [hFiff,← mem_lifted]
    rfl
  have bud (b : Bool) (i : Fin n) : out b i + ∑ j ∈ forks, w b i j ≤ count b i := by
    have h := count_le hFge C.gates hgs hFlt C.output hout hF1 (bankWire b i)
    simp only [Pi.add_apply,Finset.sum_apply] at h
    conv at h => lhs; rhs; rw [eqF, Finset.sum_image (fun x _ y _ h => by omega)]
    change out b i + ∑ j ∈ forks, cv (n+n) (forks.image (fun j => n+n+j)) C.gates (n+n+j) (bankWire b i) ≤ _ at h
    simpa only [← eqF,w,count,bankWire] using h
  have cost (b : Bool) (i : Fin n) : (side b i).card ≤ count b i := by
    have h := bud b i
    have hh : (side b i).card ≤ ∑ j ∈ forks, w b i j := by
      rw [show side b i = forks.filter (fun j => 0 < w b i j) from rfl,Finset.card_filter]
      exact Finset.sum_le_sum (fun j _ => by split_ifs <;> omega)
    omega
  have ub (b : Bool) : (Finset.univ.filter (fun i : Fin n => out b i = 0 ∧ side b i ⊆ sig i ∧ count (!b) i ≤ 1)).card ≤ 1+2*(e+2*f) := by
    rw [he,← hfc]
    apply light_bank C hC hout hrep forks F hforks hFiff sig hsigd (!b)
    intro i hi
    simpa only [Bool.not_not] using (Finset.mem_filter.mp hi).2
  have sharp (t : ℕ) (ht : 3 ≤ t) : (Finset.univ.filter (fun i : Fin n => q i ≤ t)).card ≤ V t + 2+8*f+4*e := by
    let L := Finset.univ.filter (fun i : Fin n => q i ≤ t)
    have hLq : ∀ i ∈ L, q i ≤ t := fun i hi => (Finset.mem_filter.mp hi).2
    have split := Finset.card_filter_add_card_filter_not (s := L) (p := fun i => (E i).card < t-1)
    have h1 : (L.filter (fun i => (E i).card < t-1)).card ≤ ∑ j ∈ Finset.range (t-1), f.choose j * 2 ^ (t - j) := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun i => (E i).card) (t := Finset.range (t-1))
        (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)]
      refine Finset.sum_le_sum (fun j hj => ?_)
      have hjt := Finset.mem_range.mp hj
      rw [Finset.card_eq_sum_card_fiberwise (f := E) (t := Finset.powersetCard j forks) (fun i hi => by
        exact Finset.mem_powersetCard.mpr ⟨(hEsig i).trans (hsigf i), (Finset.mem_filter.mp hi).2⟩)]
      have h3 : ∀ S ∈ Finset.powersetCard j forks,
          (((L.filter (fun i => (E i).card < t-1)).filter (fun i => (E i).card = j)).filter
            (fun i => E i = S)).card ≤ 2 ^ (t - j) := by
        intro S hS
        have hSc := (Finset.mem_powersetCard.mp hS).2
        have h4 := hfib t S (by omega)
        rw [hSc] at h4
        refine le_trans (Finset.card_le_card ?_) h4
        intro i hi
        obtain ⟨hi1, hi2⟩ := Finset.mem_filter.mp hi
        have hiL := (Finset.mem_filter.mp (Finset.mem_filter.mp hi1).1).1
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi2, hLq i hiL⟩
      have h5 := Finset.sum_le_card_nsmul _ _ _ h3
      rw [Finset.card_powersetCard, hfc, smul_eq_mul] at h5
      exact h5
    have high := cover_count hn forks sig side out count hsigf cost
      (fun b i k hk hz => exclusive C hgs hout hrep forks F hFiff sig hsm b i k hk hz)
      (1+2*(e+2*f)) t ub (L.filter (fun i => ¬ (E i).card < t-1)) (fun i hi => by
        obtain ⟨hi,hh⟩ := Finset.mem_filter.mp hi
        have hqi := hLq i hi
        have eq : count false i + count true i = q i := (hq i).symm
        have pos (j : ℕ) (hj : j ∈ E i) : 1 ≤ w false i j + w true i j := by
          rw [hE] at hj
          exact hexcc i j hj
        have dir := side_charge forks (E i) ((hEsig i).trans (hsigf i)) _ _ _ _ _ _ t
          (bud false i) (bud true i) pos (by omega) (by omega)
        rcases dir with h | h
        · exact ⟨false,h.1,h.2.trans (hEsig i),by simpa only [Bool.not_false,eq] using hqi⟩
        · exact ⟨true,h.1,h.2.trans (hEsig i),by change count true i + count false i ≤ t; omega⟩)
    rw [hfc] at high
    change L.card ≤ V t + 2+8*f+4*e
    dsimp only [V]
    omega
  have second (t : ℕ) (ht : 3 ≤ t) (small : C.size < t*n) : n ≤ V t + 2+8*f+4*(t-2)*U (t-1) := by
    let A := Finset.univ.filter (fun i : Fin n => q i ≤ t-1)
    let H := Finset.univ.filter (fun i : Fin n => t < q i)
    let T := Finset.univ.filter (fun i : Fin n => q i ≤ t)
    have ra : A.card ≤ U (t-1) := (rough.1 (t-1) (by omega)).1
    have rh : T.card ≤ V t + 2+8*f+4*e := sharp t ht
    have eq : T.card + H.card = n := by
      simpa only [Finset.card_univ,Fintype.card_fin,not_le,T,H] using
        (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (p := fun i => q i ≤ t))
    have hsum : (∑ i : Fin n, (t + (if t < q i then 1 else 0))) ≤
        ∑ i : Fin n, (q i + (if q i ≤ t-1 then t-2 else 0)) := by
      exact Finset.sum_le_sum (fun i _ => by have := hq2 i; split_ifs <;> omega)
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,
      Finset.sum_ite,mul_one] at hsum
    change n*t + H.card ≤ (∑ i, q i) + A.card*(t-2) at hsum
    have hmul := Nat.mul_le_mul_left (t-2) ra
    rw [Nat.mul_comm n t, Nat.mul_comm A.card (t-2)] at hsum
    rw [Nat.mul_assoc 4]
    omega
  refine ⟨fun t ht => ⟨sharp t ht,second t ht⟩,fun hs => ?_⟩
  have h4 := second 4 (by omega) hs
  have eq2 : Finset.Icc 1 (4-2) = ({1,2} : Finset ℕ) := by decide
  have eq1 : Finset.Icc 1 ((4-1)/2) = ({1} : Finset ℕ) := by decide
  simp only [V,U,eq2,eq1] at h4
  norm_num [Finset.sum_range_succ] at h4
  omega


end PEqualNP.Outside.L_lib_2554_aux

theorem PEqualNP.Outside.L_lib_2554 :
let pins := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
  C.gates.flatMap (fun g => g.inputs) ++ [C.output]
∀ (n : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), 2 ≤ n →
  PEqualNP.TopForm.IsAO2 (n+n) C → C.output < n+n+C.size →
  (∀ j : Fin C.size, 0 < (pins C).count (n+n+j.val)) →
  PEqualNP.Represents.Represents (fun (i j : Fin n) => decide (i ≠ j)) C →
  let forks := (Finset.range C.size).filter (fun j => 2 ≤ (pins C).count (n+n+j))
  let q := fun (i : Fin n) => (pins C).count i.val + (pins C).count (n+i.val)
  let f := forks.card
  let e := ∑ j ∈ Finset.range C.size, ((pins C).count (n+n+j) - 1)
  let U := fun (d : ℕ) => (∑ j ∈ Finset.range d, f.choose j * 2^(d-j)) +
    (∑ a ∈ Finset.Icc 1 (d/2), f.choose a)
  (∀ t : ℕ, 3 ≤ t →
    let V := (∑ j ∈ Finset.range (t-1), f.choose j * 2^(t-j)) +
      (∑ a ∈ Finset.Icc 1 (t-2), f.choose a)
    (Finset.univ.filter (fun i : Fin n => q i ≤ t)).card ≤ V+2+8*f+4*e ∧
      (C.size < t*n → n ≤ V+2+8*f+4*(t-2)*U (t-1))) ∧
  (C.size < 4*n → n ≤ 82+57*f+21*f.choose 2) := by
  intro pins n C hn hC hout htrim hr forks q f e
  exact PEqualNP.Outside.L_lib_2554_aux.sharper C hn hC hout htrim hr f rfl q (fun _ => rfl) e rfl
