import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_60886

open PEqualNP.CircuitLowerBounds

def W (gs : List Gate) (x : List Bool) : List Bool := Circuit.wires ⟨gs, 0⟩ x

theorem W_nil (x : List Bool) : W [] x = x := rfl

theorem W_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
    W (gs ++ [g]) x = W gs x ++ [g.op.eval (g.inputs.map fun i => (W gs x).getD i false)] := by
  simp [W, Circuit.wires, List.foldl_append]

theorem W_length (gs : List Gate) (x : List Bool) : (W gs x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [W_nil]
  | append_singleton gs g ih => rw [W_snoc]; simp [ih]; omega

theorem W_prefix (gs ex : List Gate) (x : List Bool) : ∃ t, W (gs ++ ex) x = W gs x ++ t := by
  induction ex using List.reverseRecOn with
  | nil => exact ⟨[], by simp⟩
  | append_singleton ex g ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t ++ [g.op.eval (g.inputs.map fun i => (W (gs ++ ex) x).getD i false)], ?_⟩
    rw [← List.append_assoc, W_snoc, ht, List.append_assoc]

theorem W_stable (gs ex : List Gate) (x : List Bool) (j : ℕ) (hj : j < x.length + gs.length) :
    (W (gs ++ ex) x).getD j false = (W gs x).getD j false := by
  obtain ⟨t, ht⟩ := W_prefix gs ex x
  rw [ht, List.getD_append _ _ _ _ (by rw [W_length]; exact hj)]

theorem W_input (ex : List Gate) (x : List Bool) (b : ℕ) (hb : b < x.length) :
    (W ex x).getD b false = x.getD b false := by
  simpa [W_nil] using W_stable [] ex x b (by simpa using hb)

theorem top_val (gs : List Gate) (g : Gate) (x : List Bool) :
    (W (gs ++ [g]) x).getD (x.length + gs.length) false =
      g.op.eval (g.inputs.map fun i => (W gs x).getD i false) := by
  rw [W_snoc, List.getD_append_right _ _ _ _ (by rw [W_length])]
  have e0 : x.length + gs.length - (W gs x).length = 0 := by rw [W_length]; omega
  rw [e0, List.getD_cons_zero]

theorem W_append (pre gs : List Gate) (x : List Bool) : W (pre ++ gs) x = W gs (W pre x) := by
  simp [W, Circuit.wires, List.foldl_append]

def OK (N : ℕ) (gs : List Gate) : Prop :=
  ∀ j (h : j < gs.length), (gs[j].op = GateOp.and ∨ gs[j].op = GateOp.or ∨ gs[j].op = GateOp.not) ∧ gs[j].inputs.length ≤ 2 ∧
    ∀ i ∈ gs[j].inputs, i < N + j

theorem OK_nil (N : ℕ) : OK N [] := by
  intro j h
  simp at h

theorem OK_snoc (N : ℕ) (gs : List Gate) (op : GateOp)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (u v : ℕ)
    (hok : OK N gs) (hu : u < N + gs.length) (hv : v < N + gs.length) : OK N (gs ++ [⟨op, [u, v]⟩]) := by
  intro j h
  by_cases hj : j < gs.length
  · rw [List.getElem_append_left hj]
    exact hok j hj
  · have e : j = gs.length := by
      rw [List.length_append, List.length_singleton] at h
      omega
    subst e
    rw [List.getElem_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem_cons_zero]
    refine ⟨hop, by simp, ?_⟩
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact hu
    · exact hv

theorem OK_ops (N : ℕ) (gs : List Gate) (hok : OK N gs) :
    ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧
    g.inputs.length ≤ 2 := by
  intro g hg
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
  exact ⟨(hok j hj).1, (hok j hj).2.1⟩

theorem and_eval (l : List Bool) : GateOp.and.eval l = true ↔ ∀ b ∈ l, b = true := by
  simp [GateOp.eval]

theorem or_eval (l : List Bool) : GateOp.or.eval l = true ↔ ∃ b ∈ l, b = true := by
  simp [GateOp.eval]

theorem eval_step (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) (a b : Bool) (r : List Bool) :
    op.eval (op.eval [a, b] :: r) = op.eval (a :: b :: r) := by
  rcases hop with rfl | rfl
  · simp [GateOp.eval, Bool.and_assoc]
  · simp [GateOp.eval, Bool.or_assoc]

theorem chain (N : ℕ) (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) :
    ∀ (l : List ℕ) (gs : List Gate) (w0 : ℕ), OK N gs → w0 < N + gs.length →
      (∀ t ∈ l, t < N + gs.length) →
      ∃ (ext : List Gate) (w : ℕ), OK N (gs ++ ext) ∧ ext.length = l.length ∧ w < N + gs.length + ext.length ∧
        (∀ g ∈ ext, g.op = op) ∧ ∀ x : List Bool, x.length = N →
          (W (gs ++ ext) x).getD w false = op.eval ((w0 :: l).map fun t => (W gs x).getD t false) := by
  intro l
  induction l with
  | nil =>
    intro gs w0 hok hw0 _
    refine ⟨[], w0, by simpa using hok, rfl, by simpa using hw0, by simp, ?_⟩
    intro x _
    rcases hop with rfl | rfl <;> simp [GateOp.eval]
  | cons t l ih =>
    intro gs w0 hok hw0 hl
    have ht : t < N + gs.length := hl t (by simp)
    have hop3 : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not := by
      rcases hop with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    obtain ⟨ext, w, hok', hlen, hw, hex, hv⟩ := ih (gs ++ [⟨op, [w0, t]⟩]) (N + gs.length)
      (OK_snoc N gs op hop3 w0 t hok hw0 ht) (by simp)
      (fun t' ht' => by
        have := hl t' (List.mem_cons_of_mem _ ht')
        rw [List.length_append, List.length_singleton]
        omega)
    have eapp : gs ++ [⟨op, [w0, t]⟩] ++ ext = gs ++ (⟨op, [w0, t]⟩ :: ext) := by simp
    refine ⟨⟨op, [w0, t]⟩ :: ext, w, by rw [← eapp]; exact hok', by simp [hlen], ?_, ?_, ?_⟩
    · rw [List.length_append, List.length_singleton] at hw
      rw [List.length_cons]
      omega
    · intro g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · rfl
      · exact hex g hg
    · intro x hx
      rw [← eapp, hv x hx]
      have htop := top_val gs ⟨op, [w0, t]⟩ x
      rw [hx] at htop
      have hmap : (l.map fun t' => (W (gs ++ [⟨op, [w0, t]⟩]) x).getD t' false) =
          l.map fun t' => (W gs x).getD t' false := by
        apply List.map_congr_left
        intro t' ht'
        exact W_stable gs _ x t' (by rw [hx]; exact hl t' (List.mem_cons_of_mem _ ht'))
      rw [List.map_cons, htop, hmap]
      simp only [List.map_cons, List.map_nil]
      exact eval_step op hop _ _ _

theorem multi (N : ℕ) (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) {ι : Type} [DecidableEq ι]
    (L : ι → List ℕ) : ∀ (T : Finset ι) (gs : List Gate) (c0 : ℕ), OK N gs → c0 < N + gs.length →
      (∀ a ∈ T, ∀ t ∈ L a, t < N + gs.length) →
      ∃ (ext : List Gate) (wire : ι → ℕ), OK N (gs ++ ext) ∧ ext.length = ∑ a ∈ T, (L a).length ∧
        (∀ g ∈ ext, g.op = op) ∧ ∀ a ∈ T, wire a < N + gs.length + ext.length ∧ ∀ x : List Bool, x.length = N →
          (W (gs ++ ext) x).getD (wire a) false = op.eval ((c0 :: L a).map fun t => (W gs x).getD t false) := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro gs c0 hok _ _
    exact ⟨[], fun _ => 0, by simpa using hok, by simp, by simp, by simp⟩
  | insert a T ha ih =>
    intro gs c0 hok hc hL
    obtain ⟨ext, wire, hok1, hlen1, hex1, hw1⟩ := ih gs c0 hok hc
      (fun a' ha' => hL a' (Finset.mem_insert_of_mem ha'))
    obtain ⟨ext2, w, hok2, hlen2, hw, hex2, hv⟩ := chain N op hop (L a) (gs ++ ext) c0 hok1
      (by rw [List.length_append]; omega)
      (fun t ht => by
        have := hL a (Finset.mem_insert_self a T) t ht
        rw [List.length_append]
        omega)
    refine ⟨ext ++ ext2, Function.update wire a w, by rw [← List.append_assoc]; exact hok2, ?_, ?_, ?_⟩
    · rw [Finset.sum_insert ha, List.length_append, hlen1, hlen2]
      omega
    · intro g hg
      rcases List.mem_append.mp hg with h | h
      · exact hex1 g h
      · exact hex2 g h
    · intro a' ha'
      by_cases e : a' = a
      · subst e
        rw [Function.update_self]
        refine ⟨by rw [List.length_append] at hw ⊢; omega, ?_⟩
        intro x hx
        rw [← List.append_assoc, hv x hx]
        congr 1
        apply List.map_congr_left
        intro t ht
        refine W_stable gs ext x t ?_
        rw [hx]
        rcases List.mem_cons.mp ht with rfl | ht
        · exact hc
        · exact hL a' (Finset.mem_insert_self a' T) t ht
      · rw [Function.update_of_ne e]
        obtain ⟨hb, hv'⟩ := hw1 a' (Finset.mem_of_mem_insert_of_ne ha' e)
        refine ⟨by rw [List.length_append]; omega, ?_⟩
        intro x hx
        rw [← List.append_assoc, W_stable (gs ++ ext) ext2 x (wire a') (by
          rw [hx, List.length_append]
          omega), hv' x hx]

theorem wmono : ∀ gs : List Gate, (∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or) →
    ∀ x y : List Bool, x.length = y.length → (∀ t, x.getD t false = true → y.getD t false = true) →
    ∀ t, (W gs x).getD t false = true → (W gs y).getD t false = true := by
  intro gs
  induction gs using List.reverseRecOn with
  | nil =>
    intro _ x y _ hxy t
    simpa [W_nil] using hxy t
  | append_singleton gs g ih =>
    intro hops x y hlen hxy t
    have ih' := ih (fun g' hg' => hops g' (List.mem_append_left _ hg')) x y hlen hxy
    have hl : (W gs x).length = (W gs y).length := by rw [W_length, W_length, hlen]
    rw [W_snoc, W_snoc]
    by_cases ht : t < (W gs x).length
    · rw [List.getD_append _ _ _ _ ht, List.getD_append _ _ _ _ (hl ▸ ht)]
      exact ih' t
    · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega), hl]
      by_cases h0 : t - (W gs y).length = 0
      · rw [h0, List.getD_cons_zero, List.getD_cons_zero]
        rcases hops g (by simp) with hg | hg
        · rw [hg, and_eval, and_eval]
          intro h b hb
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
          exact ih' i (h _ (List.mem_map.mpr ⟨i, hi, rfl⟩))
        · rw [hg, or_eval, or_eval]
          rintro ⟨b, hb, hbt⟩
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
          exact ⟨_, List.mem_map.mpr ⟨i, hi, rfl⟩, ih' i hbt⟩
      · obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero h0
        rw [hd]
        simp

theorem ncApp (G T : List Gate) (a b c : ℕ) : PEqualNP.NotBracket.notCount ⟨G ++ T, a⟩ =
    PEqualNP.NotBracket.notCount ⟨G, b⟩ + PEqualNP.NotBracket.notCount ⟨T, c⟩ := by
  simp [PEqualNP.NotBracket.notCount, List.filter_append]

theorem ncOneNot (g : Gate) (a : ℕ) (h : g.op = GateOp.not) :
    PEqualNP.NotBracket.notCount ⟨[g], a⟩ = 1 := by
  simp [PEqualNP.NotBracket.notCount, h]

theorem ncOneOther (g : Gate) (a : ℕ) (h : g.op ≠ GateOp.not) :
    PEqualNP.NotBracket.notCount ⟨[g], a⟩ = 0 := by
  simp [PEqualNP.NotBracket.notCount, h]

theorem nc_zero (gs : List Gate) (a : ℕ) (h : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or) :
    PEqualNP.NotBracket.notCount ⟨gs, a⟩ = 0 := by
  induction gs with
  | nil => simp [PEqualNP.NotBracket.notCount]
  | cons g gs ih =>
    have e := ncApp [g] gs a a a
    rw [List.singleton_append] at e
    rw [e, ih (fun g' hg' => h g' (List.mem_cons_of_mem _ hg')),
      ncOneOther g a (by rcases h g (by simp) with h' | h' <;> simp [h'])]

theorem nc_pos (gs : List Gate) (g : Gate) (hg : g ∈ gs) (h : g.op = GateOp.not) :
    1 ≤ PEqualNP.NotBracket.notCount ⟨gs, 0⟩ := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hg
  have e1 := ncApp s (g :: t) 0 0 0
  have e2 := ncApp [g] t 0 0 0
  rw [List.singleton_append] at e2
  rw [e1, e2, ncOneNot g 0 h]
  omega

theorem split_not : ∀ gs : List Gate,
    (∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) →
    PEqualNP.NotBracket.notCount ⟨gs, 0⟩ ≤ 1 →
    (∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or) ∨
    ∃ (pre : List Gate) (g : Gate) (suf : List Gate), gs = pre ++ g :: suf ∧ g.op = GateOp.not ∧
      (∀ g' ∈ pre, g'.op = GateOp.and ∨ g'.op = GateOp.or) ∧
      (∀ g' ∈ suf, g'.op = GateOp.and ∨ g'.op = GateOp.or) := by
  intro gs
  induction gs with
  | nil =>
    intro _ _
    left
    simp
  | cons g gs ih =>
    intro hops hnc
    have e := ncApp [g] gs 0 0 0
    rw [List.singleton_append] at e
    have hops' : ∀ g' ∈ gs, g'.op = GateOp.and ∨ g'.op = GateOp.or ∨ g'.op = GateOp.not :=
      fun g' hg' => hops g' (List.mem_cons_of_mem _ hg')
    by_cases hg : g.op = GateOp.not
    · rw [e, ncOneNot g 0 hg] at hnc
      right
      refine ⟨[], g, gs, rfl, hg, by simp, ?_⟩
      intro g' hg'
      rcases hops' g' hg' with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · have := nc_pos gs g' hg' h
        omega
    · rw [e, ncOneOther g 0 hg] at hnc
      have hgao : g.op = GateOp.and ∨ g.op = GateOp.or := by
        rcases hops g (by simp) with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd h hg
      rcases ih hops' (by omega) with h | ⟨pre, g0, suf, rfl, h1, h2, h3⟩
      · left
        intro g' hg'
        rcases List.mem_cons.mp hg' with rfl | hg'
        · exact hgao
        · exact h g' hg'
      · right
        refine ⟨g :: pre, g0, suf, rfl, h1, ?_, h3⟩
        intro g' hg'
        rcases List.mem_cons.mp hg' with rfl | hg'
        · exact hgao
        · exact h2 g' hg'

theorem mono_split (pre suf : List Gate) (g : Gate)
    (hpre : ∀ g' ∈ pre, g'.op = GateOp.and ∨ g'.op = GateOp.or)
    (hsuf : ∀ g' ∈ suf, g'.op = GateOp.and ∨ g'.op = GateOp.or)
    (x y : List Bool) (hlen : x.length = y.length)
    (hxy : ∀ t, x.getD t false = true → y.getD t false = true)
    (htop : (W (pre ++ [g]) x).getD (x.length + pre.length) false = true →
      (W (pre ++ [g]) y).getD (x.length + pre.length) false = true) :
    ∀ t, (W (pre ++ g :: suf) x).getD t false = true → (W (pre ++ g :: suf) y).getD t false = true := by
  have e : pre ++ g :: suf = (pre ++ [g]) ++ suf := by simp
  rw [e, W_append (pre ++ [g]) suf x, W_append (pre ++ [g]) suf y]
  apply wmono suf hsuf
  · rw [W_length, W_length, hlen]
  · intro t
    by_cases ht : t < x.length + pre.length
    · rw [W_stable pre [g] x t ht, W_stable pre [g] y t (hlen ▸ ht)]
      exact wmono pre hpre x y hlen hxy t
    · by_cases ht2 : t = x.length + pre.length
      · subst ht2
        exact htop
      · intro h
        rw [List.getD_eq_default _ _ (by
          rw [W_length, List.length_append, List.length_singleton]
          omega)] at h
        exact absurd h (by simp)

theorem anti_top (pre : List Gate) (g : Gate) (hg : g.op = GateOp.not)
    (hpre : ∀ g' ∈ pre, g'.op = GateOp.and ∨ g'.op = GateOp.or)
    (x y : List Bool) (hlen : x.length = y.length)
    (hxy : ∀ t, x.getD t false = true → y.getD t false = true) :
    (W (pre ++ [g]) y).getD (x.length + pre.length) false = true →
      (W (pre ++ [g]) x).getD (x.length + pre.length) false = true := by
  have h1 := top_val pre g x
  have h2 := top_val pre g y
  rw [← hlen] at h2
  rw [h1, h2, hg]
  cases hin : g.inputs with
  | nil => simp [GateOp.eval]
  | cons r rs =>
    simp only [GateOp.eval, List.map_cons, List.headD_cons]
    intro h
    cases hx : (W pre x).getD r false
    · rfl
    · have := wmono pre hpre x y hlen hxy r hx
      rw [this] at h
      exact absurd h (by simp)

theorem OK_not (N : ℕ) (gs : List Gate) (u : ℕ) (hok : OK N gs) (hu : u < N + gs.length) :
    OK N (gs ++ [⟨GateOp.not, [u]⟩]) := by
  intro j h
  by_cases hj : j < gs.length
  · rw [List.getElem_append_left hj]
    exact hok j hj
  · have e : j = gs.length := by
      rw [List.length_append, List.length_singleton] at h
      omega
    subst e
    rw [List.getElem_append_right (Nat.le_refl _)]
    refine ⟨by simp, by simp, ?_⟩
    intro i hi
    simp at hi
    rw [hi]
    exact hu

theorem MF {α : Type} [Fintype α] {ι : Type} [DecidableEq ι] (T : Finset ι)
    (f : ι → α → Bool) (inp : α → List Bool) (N : ℕ) (hlen : ∀ x, (inp x).length = N)
    (gs : List Gate) (hok : OK N gs) (cF cT : ℕ) (hcF : cF < N + gs.length) (hcT : cT < N + gs.length)
    (hF : ∀ x, (W gs (inp x)).getD cF false = false) (hT : ∀ x, (W gs (inp x)).getD cT false = true)
    (live : α → Prop)
    (hmono : ∀ i ∈ T, ∀ x y, live x → live y → f i x = true →
      (∀ t, t < N + gs.length → (W gs (inp x)).getD t false = true → (W gs (inp y)).getD t false = true) →
      f i y = true) :
    ∃ (ext : List Gate) (wire : ι → ℕ), OK N (gs ++ ext) ∧
      (∀ g ∈ ext, g.op = GateOp.and ∨ g.op = GateOp.or) ∧
      ∀ i ∈ T, wire i < N + gs.length + ext.length ∧
        ∀ x, live x → (W (gs ++ ext) (inp x)).getD (wire i) false = f i x := by
  classical
  obtain ⟨ext1, w1, hok1, -, hop1, hw1⟩ := multi N GateOp.and (Or.inl rfl)
    (fun a : α => (List.range (N + gs.length)).filter (fun t => (W gs (inp a)).getD t false))
    Finset.univ gs cT hok hcT (by
      intro a _ t ht
      exact List.mem_range.mp (List.mem_filter.mp ht).1)
  obtain ⟨ext2, w2, hok2, -, hop2, hw2⟩ := multi N GateOp.or (Or.inr rfl)
    (fun i : ι => ((Finset.univ.filter (fun a : α => live a ∧ f i a = true)).toList).map w1)
    T (gs ++ ext1) cF hok1 (by rw [List.length_append]; omega) (by
      intro i _ t ht
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp ht
      have := (hw1 a (Finset.mem_univ a)).1
      rw [List.length_append]
      omega)
  refine ⟨ext1 ++ ext2, w2, by rw [← List.append_assoc]; exact hok2, ?_, ?_⟩
  · intro g hg
    rcases List.mem_append.mp hg with h | h
    · exact Or.inl (hop1 g h)
    · exact Or.inr (hop2 g h)
  · intro i hi
    obtain ⟨hb, hv⟩ := hw2 i hi
    refine ⟨by rw [List.length_append] at hb ⊢; omega, ?_⟩
    intro x hx
    rw [← List.append_assoc, hv (inp x) (hlen x), Bool.eq_iff_iff, or_eval]
    constructor
    · rintro ⟨b, hb', hbt⟩
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hb'
      rcases List.mem_cons.mp ht with rfl | ht
      · rw [W_stable gs ext1 _ _ (by rw [hlen]; exact hcF), hF] at hbt
        exact absurd hbt (by simp)
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
        have ha' := Finset.mem_filter.mp (Finset.mem_toList.mp ha)
        rw [(hw1 a (Finset.mem_univ a)).2 (inp x) (hlen x), and_eval] at hbt
        refine hmono i hi a x ha'.2.1 hx ha'.2.2 ?_
        intro t htlt hta
        exact hbt _ (List.mem_map.mpr ⟨t, List.mem_cons_of_mem _
          (List.mem_filter.mpr ⟨List.mem_range.mpr htlt, hta⟩), rfl⟩)
    · intro hfx
      refine ⟨_, List.mem_map.mpr ⟨w1 x, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x,
        Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, hfx⟩), rfl⟩), rfl⟩, ?_⟩
      rw [(hw1 x (Finset.mem_univ x)).2 (inp x) (hlen x), and_eval]
      intro b hb'
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hb'
      rcases List.mem_cons.mp ht with rfl | ht
      · exact hT x
      · exact (List.mem_filter.mp ht).2

theorem ONE {α : Type} [Fintype α] {ι : Type} [DecidableEq ι] (T : Finset ι)
    (f : ι → α → Bool) (inp : α → List Bool) (N : ℕ) (hlen : ∀ x, (inp x).length = N)
    (cF cT : ℕ) (hcF : cF < N) (hcT : cT < N)
    (hF : ∀ x, (inp x).getD cF false = false) (hT : ∀ x, (inp x).getD cT false = true)
    (live : α → Prop)
    (hE : ∀ i ∈ T, ∀ x y, live x → live y →
      (∀ t, t < N → (inp x).getD t false = true → (inp y).getD t false = true) →
      (∀ t, t < N → (inp y).getD t false = true → (inp x).getD t false = true) →
      f i x = true → f i y = true)
    (hC : ∀ i ∈ T, ∀ z x y, live z → live x → live y →
      (∀ t, t < N → (inp z).getD t false = true → (inp x).getD t false = true) →
      ¬ (∀ t, t < N → (inp x).getD t false = true → (inp z).getD t false = true) →
      (∀ t, t < N → (inp x).getD t false = true → (inp y).getD t false = true) →
      f i x = true → f i y = true) :
    ∃ (gs : List Gate) (wire : ι → ℕ), OK N gs ∧ PEqualNP.NotBracket.notCount ⟨gs, 0⟩ ≤ 1 ∧
      (∀ g ∈ gs, g.op = GateOp.not → g.inputs.length = 1) ∧
      ∀ i ∈ T, wire i < N + gs.length ∧
        ∀ x, live x → (W gs (inp x)).getD (wire i) false = f i x := by
  classical
  obtain ⟨le, hle⟩ : ∃ le : α → α → Prop, ∀ x y, le x y ↔
      ∀ t, t < N → (inp x).getD t false = true → (inp y).getD t false = true := ⟨_, fun _ _ => Iff.rfl⟩
  have letr : ∀ x y z, le x y → le y z → le x z := by
    intro x y z h1 h2
    rw [hle] at h1 h2 ⊢
    exact fun t ht h => h2 t ht (h1 t ht h)
  obtain ⟨g, hg⟩ : ∃ g : α → Bool, ∀ x, g x = true ↔ ∃ z, live z ∧ le z x ∧ ¬ le x z :=
    ⟨fun x => decide (∃ z, live z ∧ le z x ∧ ¬ le x z), fun x => decide_eq_true_iff⟩
  obtain ⟨ext1, w1, hok1, hop1, hw1⟩ := MF ({()} : Finset Unit) (fun _ => g) inp N hlen [] (OK_nil N)
    cF cT (by simpa using hcF) (by simpa using hcT) (fun x => by rw [W_nil]; exact hF x)
    (fun x => by rw [W_nil]; exact hT x) live (by
      intro _ _ x y _ _ hgx hw
      rw [hg] at hgx ⊢
      obtain ⟨z, hz, hzx, hxz⟩ := hgx
      have hxy : le x y := by
        rw [hle]
        intro t ht h
        exact hw t (by simpa using ht) h
      exact ⟨z, hz, letr z x y hzx hxy, fun hyz => hxz (letr x y z hxy hyz)⟩)
  rw [List.nil_append] at hok1
  obtain ⟨hwg, hvg⟩ := hw1 () (Finset.mem_singleton_self _)
  simp only [List.length_nil, Nat.add_zero, List.nil_append] at hwg hvg
  have hok2 : OK N (ext1 ++ [⟨GateOp.not, [w1 ()]⟩]) := OK_not N ext1 (w1 ()) hok1 hwg
  have htop : ∀ x, live x → (W (ext1 ++ [⟨GateOp.not, [w1 ()]⟩]) (inp x)).getD (N + ext1.length) false =
      !(g x) := by
    intro x hx
    have h := top_val ext1 ⟨GateOp.not, [w1 ()]⟩ (inp x)
    rw [hlen] at h
    rw [h, ← hvg x hx]
    simp [GateOp.eval]
  obtain ⟨ext2, w2, hok3, hop2, hw2⟩ := MF T f inp N hlen (ext1 ++ [⟨GateOp.not, [w1 ()]⟩]) hok2
    cF cT (by omega) (by omega)
    (fun x => by rw [W_input _ _ _ (by rw [hlen]; exact hcF)]; exact hF x)
    (fun x => by rw [W_input _ _ _ (by rw [hlen]; exact hcT)]; exact hT x) live (by
      intro i hi x y hx hy hfx hw
      have hxy : le x y := by
        rw [hle]
        intro t ht h
        have := hw t (by omega)
        rw [W_input _ _ _ (by rw [hlen]; exact ht), W_input _ _ _ (by rw [hlen]; exact ht)] at this
        exact this h
      by_cases hyx : le y x
      · exact hE i hi x y hx hy ((hle x y).mp hxy) ((hle y x).mp hyx) hfx
      · have hgy : g y = true := (hg y).mpr ⟨x, hx, hxy, hyx⟩
        have h1 := hw (N + ext1.length) (by rw [List.length_append, List.length_singleton]; omega)
        rw [htop x hx, htop y hy, hgy] at h1
        have hgx : g x = true := by
          cases hgx : g x
          · rw [hgx] at h1
            exact absurd (h1 rfl) (by simp)
          · rfl
        obtain ⟨z, hz, hzx, hxz⟩ := (hg x).mp hgx
        exact hC i hi z x y hz hx hy ((hle z x).mp hzx) (fun h => hxz ((hle x z).mpr h))
          ((hle x y).mp hxy) hfx)
  refine ⟨ext1 ++ [⟨GateOp.not, [w1 ()]⟩] ++ ext2, w2, hok3, ?_, ?_, ?_⟩
  · have e1 := ncApp (ext1 ++ [Gate.mk GateOp.not [w1 ()]]) ext2 0 0 0
    have e2 := ncApp ext1 [Gate.mk GateOp.not [w1 ()]] 0 0 0
    have e3 := ncOneNot (Gate.mk GateOp.not [w1 ()]) 0 rfl
    rw [e1, e2, nc_zero ext1 0 hop1, nc_zero ext2 0 hop2, e3]
  · intro g0 hg0 hop
    rcases List.mem_append.mp hg0 with h | h
    · rcases List.mem_append.mp h with h | h
      · rcases hop1 g0 h with h' | h' <;> rw [h'] at hop <;> exact absurd hop (by simp)
      · rw [List.mem_singleton.mp h]
        rfl
    · rcases hop2 g0 h with h' | h' <;> rw [h'] at hop <;> exact absurd hop (by simp)
  · intro i hi
    refine ⟨?_, (hw2 i hi).2⟩
    have := (hw2 i hi).1
    simp only [List.length_append] at this ⊢
    omega

theorem LB3 (gs : List Gate) (hops : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not)
    (hnc : PEqualNP.NotBracket.notCount ⟨gs, 0⟩ ≤ 1)
    (a b c : List Bool) (hab : a.length = b.length) (hbc : b.length = c.length)
    (mab : ∀ t, a.getD t false = true → b.getD t false = true)
    (mbc : ∀ t, b.getD t false = true → c.getD t false = true)
    (t1 t2 : ℕ) (h1a : (W gs a).getD t1 false = true) (h1b : (W gs b).getD t1 false = false)
    (h2b : (W gs b).getD t2 false = true) (h2c : (W gs c).getD t2 false = false) : False := by
  rcases split_not gs hops hnc with h0 | ⟨pre, g, suf, rfl, hg, hpre, hsuf⟩
  · have := wmono gs h0 a b hab mab t1 h1a
    rw [h1b] at this
    exact absurd this (by simp)
  · by_cases hN : (W (pre ++ [g]) a).getD (a.length + pre.length) false = true →
        (W (pre ++ [g]) b).getD (a.length + pre.length) false = true
    · have := mono_split pre suf g hpre hsuf a b hab mab hN t1 h1a
      rw [h1b] at this
      exact absurd this (by simp)
    · have hNb : (W (pre ++ [g]) b).getD (b.length + pre.length) false = true →
          (W (pre ++ [g]) c).getD (b.length + pre.length) false = true := by
        intro hb
        exfalso
        apply hN
        intro _
        rw [hab]
        exact hb
      have := mono_split pre suf g hpre hsuf b c hbc mbc hNb t2 h2b
      rw [h2c] at this
      exact absurd this (by simp)

theorem inp_get {α : Type} (L : List (α → Bool)) (x : α) (t : ℕ) (ht : t < L.length) :
    (L.map (fun f => f x)).getD t false = L[t] x := by
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact ht), List.getElem_map]

theorem le_of_mem {α : Type} (L : List (α → Bool)) (x y : α) (h : ∀ f ∈ L, f x = true → f y = true) :
    ∀ t, (L.map (fun f => f x)).getD t false = true → (L.map (fun f => f y)).getD t false = true := by
  intro t
  by_cases ht : t < L.length
  · rw [inp_get L x t ht, inp_get L y t ht]
    exact h _ (List.getElem_mem ht)
  · rw [List.getD_eq_default _ _ (by rw [List.length_map]; omega)]
    simp

theorem mem_of_le {α : Type} (L : List (α → Bool)) (x y : α)
    (h : ∀ t, t < L.length → (L.map (fun f => f x)).getD t false = true →
      (L.map (fun f => f y)).getD t false = true) :
    ∀ f ∈ L, f x = true → f y = true := by
  intro f hf
  obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hf
  have := h t ht
  rwa [inp_get L x t ht, inp_get L y t ht] at this

theorem idx {α : Type} (L : List (α → Bool)) (f : α → Bool) (hf : f ∈ L) :
    ∃ t, t < L.length ∧ ∀ x, (L.map (fun f => f x)).getD t false = f x := by
  obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hf
  exact ⟨t, ht, fun x => inp_get L x t ht⟩

def IsIn (n : ℕ) (S : Finset (Fin n)) (L : List (Finset (Fin n) → Bool)) : Prop :=
  (∀ f ∈ L, (∀ x, f x = false) ∨ (∀ x, f x = true) ∨ (∃ i, ∀ x, (f x = true ↔ i ∈ x)) ∨
    ∃ i ∈ S, ∀ x, (f x = true ↔ i ∉ x)) ∧
  (∃ f ∈ L, ∀ x, f x = false) ∧ (∃ f ∈ L, ∀ x, f x = true) ∧
  (∀ i, ∃ f ∈ L, ∀ x, (f x = true ↔ i ∈ x)) ∧
  ∀ i ∈ S, ∃ f ∈ L, ∀ x, (f x = true ↔ i ∉ x)

def Acc (n : ℕ) (L : List (Finset (Fin n) → Bool)) (live : Finset (Fin n) → Prop) (p : ℕ) : Prop :=
  ∃ C : Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
    (∀ g ∈ C.gates, g.op = GateOp.not → g.inputs.length = 1) ∧ PEqualNP.NotBracket.notCount C ≤ 1 ∧
    C.size ≤ p ∧ C.output < L.length + C.size ∧ ∀ i : Fin n, ∃ j < L.length + C.size,
      ∀ x, live x → ((C.wires (L.map (fun f => f x))).getD j false = true ↔ i ∉ x)

theorem Acc_mono {n : ℕ} {L : List (Finset (Fin n) → Bool)} {live : Finset (Fin n) → Prop} {p q : ℕ}
    (h : Acc n L live p) (hpq : p ≤ q) : Acc n L live q := by
  obtain ⟨C, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨C, h1, h2, h3, h4, h5.trans hpq, h6⟩

theorem Acc_live {n : ℕ} {L : List (Finset (Fin n) → Bool)} {live live' : Finset (Fin n) → Prop} {p : ℕ}
    (h : Acc n L live p) (hl : ∀ x, live' x → live x) : Acc n L live' p := by
  obtain ⟨C, h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨C, h1, h2, h3, h4, h5, h6, fun i => ?_⟩
  obtain ⟨j, hj, hv⟩ := h7 i
  exact ⟨j, hj, fun x hx => hv x (hl x hx)⟩

theorem pack {n : ℕ} (L : List (Finset (Fin n) → Bool)) (gs : List Gate) (hok : OK L.length gs)
    (hnc : PEqualNP.NotBracket.notCount ⟨gs, 0⟩ ≤ 1)
    (hn1 : ∀ g ∈ gs, g.op = GateOp.not → g.inputs.length = 1) (hpos : 0 < L.length)
    (live : Finset (Fin n) → Prop)
    (hw : ∀ i : Fin n, ∃ j < L.length + gs.length, ∀ x, live x →
      ((W gs (L.map (fun f => f x))).getD j false = true ↔ i ∉ x)) : Acc n L live gs.length := by
  have hops := OK_ops _ gs hok
  refine ⟨⟨gs, 0⟩, ?_, ?_, hn1, hnc, Nat.le_refl _, ?_, hw⟩
  · intro g hg
    refine ⟨?_, (hops g hg).2⟩
    rcases (hops g hg).1 with h | h | h <;> simp [h]
  · intro j hj i hi
    have hj' : j < gs.length := hj
    have e : PEqualNP.MetaComplexity.NestedCover.gateAt ⟨gs, 0⟩ j = gs[j] := by
      show gs.getD j _ = gs[j]
      rw [List.getD_eq_getElem _ _ hj']
    rw [e] at hi
    exact (hok j hj').2.2 i hi
  · show 0 < L.length + gs.length
    omega

theorem zero_ub {n : ℕ} (S : Finset (Fin n)) (L : List (Finset (Fin n) → Bool)) (hL : IsIn n S L)
    (live : Finset (Fin n) → Prop)
    (h : ∀ i, i ∈ S ∨ ∃ c : Bool, ∀ x, live x → (i ∉ x ↔ c = true)) : Acc n L live 0 := by
  obtain ⟨hcl, ⟨fF, hfF, hF⟩, ⟨fT, hfT, hT⟩, hbit, hneg⟩ := hL
  have hpos : 0 < L.length := List.length_pos_of_mem hfF
  refine pack L [] (OK_nil _) (by simp [PEqualNP.NotBracket.notCount]) (by simp) hpos live ?_
  intro i
  rcases h i with hi | ⟨c, hc⟩
  · obtain ⟨f, hf, hfv⟩ := hneg i hi
    obtain ⟨t, ht, hv⟩ := idx L f hf
    exact ⟨t, by simpa using ht, fun x _ => by rw [W_nil, hv]; exact hfv x⟩
  · cases c
    · obtain ⟨t, ht, hv⟩ := idx L fF hfF
      refine ⟨t, by simpa using ht, fun x hx => ?_⟩
      rw [W_nil, hv, hF]
      simpa using hc x hx
    · obtain ⟨t, ht, hv⟩ := idx L fT hfT
      refine ⟨t, by simpa using ht, fun x hx => ?_⟩
      rw [W_nil, hv, hT]
      simpa using hc x hx

theorem one_ub {n : ℕ} (S : Finset (Fin n)) (L : List (Finset (Fin n) → Bool)) (hL : IsIn n S L)
    (live : Finset (Fin n) → Prop) (i : Fin n) (h : ∀ j, j ∉ S → j = i) : Acc n L live 1 := by
  obtain ⟨hcl, ⟨fF, hfF, hF⟩, ⟨fT, hfT, hT⟩, hbit, hneg⟩ := hL
  have hpos : 0 < L.length := List.length_pos_of_mem hfF
  obtain ⟨fb, hfb, hb⟩ := hbit i
  obtain ⟨tb, htb, hvb⟩ := idx L fb hfb
  have hok : OK L.length ([] ++ [Gate.mk GateOp.not [tb]]) :=
    OK_not _ [] tb (OK_nil _) (by simpa using htb)
  rw [List.nil_append] at hok
  refine pack L [Gate.mk GateOp.not [tb]] hok (by rw [ncOneNot _ 0 rfl]) ?_ hpos live ?_
  · intro g hg _
    rw [List.mem_singleton.mp hg]
    rfl
  · intro k
    by_cases hk : k ∈ S
    · obtain ⟨f, hf, hfv⟩ := hneg k hk
      obtain ⟨t, ht, hv⟩ := idx L f hf
      refine ⟨t, by simp; omega, fun x _ => ?_⟩
      rw [W_input _ _ _ (by rw [List.length_map]; exact ht), hv]
      exact hfv x
    · have hki := h k hk
      subst hki
      refine ⟨L.length, by simp, fun x _ => ?_⟩
      have ht := top_val [] (Gate.mk GateOp.not [tb]) (L.map (fun f => f x))
      rw [List.nil_append, List.length_map, List.length_nil, Nat.add_zero, W_nil] at ht
      rw [ht]
      simp only [GateOp.eval, List.map_cons, List.map_nil, List.headD_cons]
      rw [hvb, Bool.not_eq_true', ← Bool.not_eq_true, hb]

theorem IN_mono {n : ℕ} (S : Finset (Fin n)) (L : List (Finset (Fin n) → Bool)) (hL : IsIn n S L)
    (x y : Finset (Fin n)) (hxy : x ⊆ y) (hS : ∀ k ∈ S, k ∈ y → k ∈ x) :
    ∀ f ∈ L, f x = true → f y = true := by
  intro f hf hfx
  rcases hL.1 f hf with h | h | ⟨k, h⟩ | ⟨k, hk, h⟩
  · rw [h] at hfx
    exact absurd hfx (by simp)
  · exact h y
  · exact (h y).mpr (hxy ((h x).mp hfx))
  · exact (h y).mpr (fun hky => (h x).mp hfx (hS k hk hky))

theorem zero_lb {n : ℕ} [DecidableEq (Fin n)] (S : Finset (Fin n)) (L : List (Finset (Fin n) → Bool))
    (hL : IsIn n S L) (live : Finset (Fin n) → Prop) (i : Fin n) (hi : i ∉ S)
    (x : Finset (Fin n)) (hix : i ∉ x) (hx : live x) (hx' : live (insert i x)) : ¬ Acc n L live 0 := by
  rintro ⟨C, -, -, -, -, hsz, -, hw⟩
  have hs0 : C.size = 0 := Nat.le_zero.mp hsz
  have hg : C.gates = [] := List.length_eq_zero_iff.mp hs0
  obtain ⟨t, ht, hv⟩ := hw i
  rw [hs0, Nat.add_zero] at ht
  have e : ∀ y, C.wires (L.map (fun f => f y)) = L.map (fun f => f y) := by
    intro y
    show W C.gates _ = _
    rw [hg, W_nil]
  have h1 := hv x hx
  have h2 := hv (insert i x) hx'
  rw [e, inp_get L _ t ht] at h1 h2
  have hf1 : L[t] x = true := h1.mpr hix
  have hf2 : ¬ L[t] (insert i x) = true := fun h => (h2.mp h) (Finset.mem_insert_self i x)
  rcases hL.1 _ (List.getElem_mem ht) with h | h | ⟨k, h⟩ | ⟨k, hk, h⟩
  · rw [h] at hf1
    exact absurd hf1 (by simp)
  · exact hf2 (h _)
  · exact hf2 ((h _).mpr (Finset.mem_insert_of_mem ((h x).mp hf1)))
  · have hkx := (h x).mp hf1
    apply hf2
    rw [h]
    intro hk'
    rcases Finset.mem_insert.mp hk' with e' | hk'
    · exact hi (e' ▸ hk)
    · exact hkx hk'

theorem pair_lb {n : ℕ} [DecidableEq (Fin n)] (S : Finset (Fin n)) (L : List (Finset (Fin n) → Bool))
    (hL : IsIn n S L) (live : Finset (Fin n) → Prop) (p : ℕ) (i j : Fin n) (hi : i ∉ S) (hj : j ∉ S)
    (hij : i ≠ j) (x : Finset (Fin n)) (hix : i ∉ x) (hjx : j ∉ x) (hx : live x)
    (ht : live (insert i (insert j x))) (hm : live (insert i x) ∨ live (insert j x)) :
    ¬ Acc n L live p := by
  rintro ⟨C, hfan, -, -, hnc, -, -, hw⟩
  have hops3 : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not := by
    intro g hg
    have h1 := (hfan g hg).1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
    exact h1
  have hnc' : PEqualNP.NotBracket.notCount ⟨C.gates, 0⟩ ≤ 1 := hnc
  obtain ⟨ti, -, hvi⟩ := hw i
  obtain ⟨tj, -, hvj⟩ := hw j
  have key : ∀ (a b c : Finset (Fin n)) (t1 t2 : ℕ), a ⊆ b → b ⊆ c → (∀ k ∈ S, k ∈ b → k ∈ a) →
      (∀ k ∈ S, k ∈ c → k ∈ b) →
      (W C.gates (L.map (fun f => f a))).getD t1 false = true →
      ¬ (W C.gates (L.map (fun f => f b))).getD t1 false = true →
      (W C.gates (L.map (fun f => f b))).getD t2 false = true →
      ¬ (W C.gates (L.map (fun f => f c))).getD t2 false = true → False := by
    intro a b c t1 t2 hab hbc sab sbc h1 h2 h3 h4
    exact LB3 C.gates hops3 hnc' _ _ _ (by simp) (by simp)
      (le_of_mem L a b (IN_mono S L hL a b hab sab)) (le_of_mem L b c (IN_mono S L hL b c hbc sbc))
      t1 t2 h1 (by simpa using h2) h3 (by simpa using h4)
  have hSi : ∀ k ∈ S, k ≠ i := fun k hk e => hi (e ▸ hk)
  have hSj : ∀ k ∈ S, k ≠ j := fun k hk e => hj (e ▸ hk)
  have s1 : ∀ k ∈ S, k ∈ insert i x → k ∈ x := by
    intro k hk hk'
    rcases Finset.mem_insert.mp hk' with e | h
    · exact absurd e (hSi k hk)
    · exact h
  have s2 : ∀ k ∈ S, k ∈ insert j x → k ∈ x := by
    intro k hk hk'
    rcases Finset.mem_insert.mp hk' with e | h
    · exact absurd e (hSj k hk)
    · exact h
  have s3 : ∀ k ∈ S, k ∈ insert i (insert j x) → k ∈ x := by
    intro k hk hk'
    rcases Finset.mem_insert.mp hk' with e | h
    · exact absurd e (hSi k hk)
    · exact s2 k hk h
  rcases hm with hm | hm
  · refine key x (insert i x) (insert i (insert j x)) ti tj (Finset.subset_insert _ _)
      (Finset.insert_subset_insert _ (Finset.subset_insert _ _)) s1
      (fun k hk h => Finset.mem_insert_of_mem (s3 k hk h)) ((hvi x hx).mpr hix) ?_ ?_ ?_
    · intro h
      exact (hvi _ hm).mp h (Finset.mem_insert_self _ _)
    · refine (hvj _ hm).mpr ?_
      intro h
      rcases Finset.mem_insert.mp h with e | h
      · exact hij e.symm
      · exact hjx h
    · intro h
      exact (hvj _ ht).mp h (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  · refine key x (insert j x) (insert i (insert j x)) tj ti (Finset.subset_insert _ _)
      (Finset.subset_insert _ _) s2
      (fun k hk h => Finset.mem_insert_of_mem (s3 k hk h)) ((hvj x hx).mpr hjx) ?_ ?_ ?_
    · intro h
      exact (hvj _ hm).mp h (Finset.mem_insert_self _ _)
    · refine (hvi _ hm).mpr ?_
      intro h
      rcases Finset.mem_insert.mp h with e | h
      · exact hij e
      · exact hix h
    · intro h
      exact (hvi _ ht).mp h (Finset.mem_insert_self _ _)

theorem chain_shape {n : ℕ} [DecidableEq (Fin n)] (S : Finset (Fin n)) (i j : Fin n)
    (hS : ∀ k, k ∈ S ↔ k ≠ i ∧ k ≠ j) (z x y : Finset (Fin n)) (hzx : z ⊆ x) (hxy : x ⊆ y)
    (szx : ∀ k ∈ S, k ∈ x → k ∈ z) (sxy : ∀ k ∈ S, k ∈ y → k ∈ x) (hix : i ∉ x) (hiy : i ∈ y)
    (hne : ∃ r, r ∈ x ∧ r ∉ z) : i ∉ z ∧ j ∉ z ∧ x = insert j z ∧ y = insert i (insert j z) := by
  obtain ⟨r, hrx, hrz⟩ := hne
  have hrS : r ∉ S := fun h => hrz (szx r h hrx)
  have hrj : r = j := by
    by_contra hrj
    have hri : r ≠ i := fun e => hix (e ▸ hrx)
    exact hrS ((hS r).mpr ⟨hri, hrj⟩)
  rw [hrj] at hrx hrz
  have hiz : i ∉ z := fun h => hix (hzx h)
  refine ⟨hiz, hrz, ?_, ?_⟩
  · ext k
    rw [Finset.mem_insert]
    constructor
    · intro hk
      by_cases hkj : k = j
      · exact Or.inl hkj
      · have hki : k ≠ i := fun e => hix (e ▸ hk)
        exact Or.inr (szx k ((hS k).mpr ⟨hki, hkj⟩) hk)
    · rintro (e | hk)
      · rw [e]
        exact hrx
      · exact hzx hk
  · ext k
    rw [Finset.mem_insert, Finset.mem_insert]
    constructor
    · intro hk
      by_cases hki : k = i
      · exact Or.inl hki
      · by_cases hkj : k = j
        · exact Or.inr (Or.inl hkj)
        · exact Or.inr (Or.inr (szx k ((hS k).mpr ⟨hki, hkj⟩) (sxy k ((hS k).mpr ⟨hki, hkj⟩) hk)))
    · rintro (e | e | hk)
      · rw [e]
        exact hiy
      · rw [e]
        exact hxy hrx
      · exact hxy (hzx hk)

theorem pair_ub {n : ℕ} [DecidableEq (Fin n)] (S : Finset (Fin n)) (L : List (Finset (Fin n) → Bool))
    (hL : IsIn n S L) (live : Finset (Fin n) → Prop) (i j : Fin n)
    (hS : ∀ k, k ∈ S ↔ k ≠ i ∧ k ≠ j)
    (hdead : ∀ x, i ∉ x → j ∉ x →
      ¬ (live x ∧ live (insert i (insert j x)) ∧ (live (insert i x) ∨ live (insert j x)))) :
    ∃ p, Acc n L live p := by
  obtain ⟨hcl, ⟨fF, hfF, hF⟩, ⟨fT, hfT, hT⟩, hbit, hneg⟩ := id hL
  have hpos : 0 < L.length := List.length_pos_of_mem hfF
  obtain ⟨cF, hcF, hvF⟩ := idx L fF hfF
  obtain ⟨cT, hcT, hvT⟩ := idx L fT hfT
  have hsub : ∀ x y : Finset (Fin n), (∀ t, t < L.length → (L.map (fun f => f x)).getD t false = true →
      (L.map (fun f => f y)).getD t false = true) → x ⊆ y ∧ ∀ k ∈ S, k ∈ y → k ∈ x := by
    intro x y h
    have hm := mem_of_le L x y h
    refine ⟨fun k hk => ?_, fun k hk hky => ?_⟩
    · obtain ⟨f, hf, hfv⟩ := hbit k
      exact (hfv y).mp (hm f hf ((hfv x).mpr hk))
    · obtain ⟨f, hf, hfv⟩ := hneg k hk
      by_contra hkx
      exact (hfv y).mp (hm f hf ((hfv x).mpr hkx)) hky
  obtain ⟨gs, wire, hok, hnc, hn1, hw⟩ := ONE (Finset.univ : Finset (Fin n))
    (fun k x => !decide (k ∈ x))
    (fun x => L.map (fun f => f x)) L.length (fun x => List.length_map _) cF cT hcF hcT
    (fun x => by rw [hvF]; exact hF x) (fun x => by rw [hvT]; exact hT x) live (by
      intro k _ x y _ _ h1 h2 hfx
      have e : x = y := Finset.Subset.antisymm (hsub x y h1).1 (hsub y x h2).1
      rw [← e]
      exact hfx) (by
      intro k _ z x y hz hx hy hzx hnxz hxy hfx
      obtain ⟨zx, szx⟩ := hsub z x hzx
      obtain ⟨xy, sxy⟩ := hsub x y hxy
      have hkx : k ∉ x := by simpa using hfx
      by_contra hfy
      have hky : k ∈ y := by simpa using hfy
      have hne : ∃ r, r ∈ x ∧ r ∉ z := by
        by_contra hno
        push Not at hno
        apply hnxz
        intro t _
        exact le_of_mem L x z (IN_mono S L hL x z hno (fun k _ hkz => zx hkz)) t
      have hkS : k ∉ S := fun h => hkx (sxy k h hky)
      have hk2 : k = i ∨ k = j := by
        by_contra h
        push Not at h
        exact hkS ((hS k).mpr h)
      rcases hk2 with e | e
      · rw [e] at hkx hky
        obtain ⟨h1, h2, e1, e2⟩ := chain_shape S i j hS z x y zx xy szx sxy hkx hky hne
        rw [e1] at hx
        rw [e2] at hy
        exact hdead z h1 h2 ⟨hz, hy, Or.inr hx⟩
      · rw [e] at hkx hky
        obtain ⟨h1, h2, e1, e2⟩ := chain_shape S j i (fun r => by rw [hS, and_comm]) z x y zx xy szx sxy
          hkx hky hne
        rw [e1] at hx
        rw [e2, Finset.insert_comm] at hy
        exact hdead z h2 h1 ⟨hz, hy, Or.inl hx⟩)
  refine ⟨gs.length, pack L gs hok hnc hn1 hpos live (fun k => ?_)⟩
  obtain ⟨hb, hv⟩ := hw k (Finset.mem_univ k)
  refine ⟨wire k, hb, fun x hx => ?_⟩
  rw [hv x hx]
  simp

theorem part1 {n : ℕ} (S : Finset (Fin n)) (L : List (Finset (Fin n) → Bool)) (hL : IsIn n S L) (p : ℕ) :
    Acc n L (fun _ => True) p ↔
      ((∀ i, i ∈ S) ∨ ((∃ i, i ∉ S ∧ ∀ j, j ∉ S → j = i) ∧ 1 ≤ p)) := by
  classical
  constructor
  · intro h
    by_cases hall : ∀ i, i ∈ S
    · exact Or.inl hall
    · right
      push Not at hall
      obtain ⟨i, hi⟩ := hall
      by_cases h2 : ∃ j, j ∉ S ∧ j ≠ i
      · obtain ⟨j, hj, hji⟩ := h2
        exact absurd h (pair_lb S L hL _ p i j hi hj (Ne.symm hji) ∅ (by simp) (by simp) trivial trivial
          (Or.inl trivial))
      · push Not at h2
        refine ⟨⟨i, hi, h2⟩, ?_⟩
        by_contra hp
        have hp0 : p = 0 := by omega
        subst hp0
        exact zero_lb S L hL _ i hi ∅ (by simp) trivial trivial h
  · rintro (h | ⟨⟨i, hi, h⟩, hp⟩)
    · exact Acc_mono (zero_ub S L hL _ (fun i => Or.inl (h i))) (Nat.zero_le _)
    · exact Acc_mono (one_ub S L hL _ i h) hp

theorem FIB {β : Type} [Fintype β] [DecidableEq β] (π : β → β) (A : Finset β) (hπ : ∀ y, π y ∈ A)
    (lost b : β → ℕ) (h : ∀ x ∈ A, b x ≤ ∑ y ∈ Finset.univ.filter (fun y => π y = x), lost y) :
    ∑ x ∈ A, b x ≤ ∑ y, lost y :=
  (Finset.sum_le_sum h).trans (le_of_eq (Finset.sum_fiberwise_of_maps_to (fun y _ => hπ y) lost))

theorem KILL {β : Type} [Fintype β] [DecidableEq β] (π : β → β) (A : Finset β) (hπ : ∀ y, π y ∈ A)
    (K : β → Finset β) (w : β → ℕ) :
    ∑ y, (if y ∈ K (π y) then w y else 0) ≤ ∑ x ∈ A, ∑ y ∈ K x, w y := by
  rw [← Finset.sum_fiberwise_of_maps_to (fun y _ => hπ y) (fun y => if y ∈ K (π y) then w y else 0)]
  apply Finset.sum_le_sum
  intro x _
  have e : ∑ y ∈ Finset.univ.filter (fun y => π y = x), (if y ∈ K (π y) then w y else 0) =
      ∑ y ∈ (Finset.univ.filter (fun y => π y = x)).filter (fun y => y ∈ K x), w y :=
    calc ∑ y ∈ Finset.univ.filter (fun y => π y = x), (if y ∈ K (π y) then w y else 0)
        = ∑ y ∈ Finset.univ.filter (fun y => π y = x), (if y ∈ K x then w y else 0) :=
          Finset.sum_congr rfl (fun y hy => by rw [(Finset.mem_filter.mp hy).2])
      _ = _ := (Finset.sum_filter _ _).symm
  rw [e]
  apply Finset.sum_le_sum_of_subset
  intro y hy
  exact (Finset.mem_filter.mp hy).2

theorem base_eqs {n : ℕ} [DecidableEq (Fin n)] (i j : Fin n) (hij : i ≠ j) (x : Finset (Fin n))
    (hix : i ∉ x) (hjx : j ∉ x) :
    (x.erase i).erase j = x ∧ ((insert i x).erase i).erase j = x ∧ ((insert j x).erase i).erase j = x ∧
      ((insert i (insert j x)).erase i).erase j = x := by
  have hij' : i ∉ insert j x := by
    intro h
    rcases Finset.mem_insert.mp h with e | h
    · exact hij e
    · exact hix h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Finset.erase_eq_of_notMem hix, Finset.erase_eq_of_notMem hjx]
  · rw [Finset.erase_insert hix, Finset.erase_eq_of_notMem hjx]
  · rw [Finset.erase_eq_of_notMem hij', Finset.erase_insert hjx]
  · rw [Finset.erase_insert hij', Finset.erase_insert hjx]

theorem mids_ne {n : ℕ} [DecidableEq (Fin n)] (i j : Fin n) (hij : i ≠ j) (x : Finset (Fin n))
    (hix : i ∉ x) : insert i x ≠ insert j x := by
  intro e
  have h : i ∈ insert j x := e ▸ Finset.mem_insert_self i x
  rcases Finset.mem_insert.mp h with e' | h
  · exact hij e'
  · exact hix h

theorem edge_suff {n : ℕ} [DecidableEq (Fin n)] (i : Fin n) (A : Finset (Finset (Fin n)))
    (hA : ∀ x, x ∈ A ↔ i ∉ x) (w lost : Finset (Fin n) → ℕ) (u : ℕ) (hu : ∑ x, lost x ≤ u)
    (hc : u < ∑ x ∈ A, min (w x) (w (insert i x))) :
    ∃ x, i ∉ x ∧ lost x < w x ∧ lost (insert i x) < w (insert i x) := by
  by_contra hno
  push Not at hno
  have := FIB (fun y : Finset (Fin n) => y.erase i) A (fun y => (hA _).mpr (Finset.notMem_erase i y)) lost
    (fun x => min (w x) (w (insert i x))) (by
      intro x hx
      have hix := (hA x).mp hx
      have m0 : lost x ≤ ∑ y ∈ Finset.univ.filter (fun y : Finset (Fin n) => y.erase i = x), lost y :=
        Finset.single_le_sum (f := lost) (fun _ _ => Nat.zero_le _)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.erase_eq_of_notMem hix⟩)
      have m1 : lost (insert i x) ≤
          ∑ y ∈ Finset.univ.filter (fun y : Finset (Fin n) => y.erase i = x), lost y :=
        Finset.single_le_sum (f := lost) (fun _ _ => Nat.zero_le _)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.erase_insert hix⟩)
      by_cases h1 : lost x < w x
      · have h2 := hno x hix h1
        exact (Nat.min_le_right _ _).trans (h2.trans m1)
      · exact (Nat.min_le_left _ _).trans ((Nat.le_of_not_lt h1).trans m0))
  omega

theorem square_suff {n : ℕ} [DecidableEq (Fin n)] (i j : Fin n) (hij : i ≠ j)
    (B : Finset (Finset (Fin n))) (hB : ∀ x, x ∈ B ↔ i ∉ x ∧ j ∉ x) (w lost : Finset (Fin n) → ℕ)
    (u : ℕ) (hu : ∑ x, lost x ≤ u)
    (hc : u < ∑ x ∈ B, min (min (w x) (w (insert i (insert j x)))) (w (insert i x) + w (insert j x))) :
    ∃ x, i ∉ x ∧ j ∉ x ∧ lost x < w x ∧ lost (insert i (insert j x)) < w (insert i (insert j x)) ∧
      (lost (insert i x) < w (insert i x) ∨ lost (insert j x) < w (insert j x)) := by
  by_contra hno
  push Not at hno
  have := FIB (fun y : Finset (Fin n) => (y.erase i).erase j) B
    (fun y => (hB _).mpr ⟨fun h => Finset.notMem_erase i y (Finset.mem_of_mem_erase h),
      Finset.notMem_erase j _⟩) lost
    (fun x => min (min (w x) (w (insert i (insert j x)))) (w (insert i x) + w (insert j x))) (by
      intro x hx
      obtain ⟨hix, hjx⟩ := (hB x).mp hx
      obtain ⟨e0, e1, e2, e3⟩ := base_eqs i j hij x hix hjx
      have m0 : lost x ≤
          ∑ y ∈ Finset.univ.filter (fun y : Finset (Fin n) => (y.erase i).erase j = x), lost y :=
        Finset.single_le_sum (f := lost) (fun _ _ => Nat.zero_le _)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e0⟩)
      have m3 : lost (insert i (insert j x)) ≤
          ∑ y ∈ Finset.univ.filter (fun y : Finset (Fin n) => (y.erase i).erase j = x), lost y :=
        Finset.single_le_sum (f := lost) (fun _ _ => Nat.zero_le _)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e3⟩)
      have m12 : lost (insert i x) + lost (insert j x) ≤
          ∑ y ∈ Finset.univ.filter (fun y : Finset (Fin n) => (y.erase i).erase j = x), lost y := by
        rw [← Finset.sum_pair (mids_ne i j hij x hix)]
        apply Finset.sum_le_sum_of_subset
        intro y hy
        rcases Finset.mem_insert.mp hy with e | hy
        · rw [e]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e1⟩
        · rw [Finset.mem_singleton.mp hy]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e2⟩
      by_cases h1 : lost x < w x
      · by_cases h2 : lost (insert i (insert j x)) < w (insert i (insert j x))
        · have h3 := hno x hix hjx h1 h2
          exact (Nat.min_le_right _ _).trans ((Nat.add_le_add h3.1 h3.2).trans m12)
        · exact ((Nat.min_le_left _ _).trans (Nat.min_le_right _ _)).trans ((Nat.le_of_not_lt h2).trans m3)
      · exact ((Nat.min_le_left _ _).trans (Nat.min_le_left _ _)).trans ((Nat.le_of_not_lt h1).trans m0))
  omega

theorem edge_nec {n : ℕ} [DecidableEq (Fin n)] (i : Fin n) (A : Finset (Finset (Fin n)))
    (hA : ∀ x, x ∈ A ↔ i ∉ x) (w : Finset (Fin n) → ℕ) :
    ∃ lost : Finset (Fin n) → ℕ, (∀ x, lost x ≤ w x) ∧
      ∑ x, lost x ≤ ∑ x ∈ A, min (w x) (w (insert i x)) ∧
      ∀ x, i ∉ x → ¬ (lost x < w x ∧ lost (insert i x) < w (insert i x)) := by
  obtain ⟨K, hK⟩ : ∃ K : Finset (Fin n) → Finset (Finset (Fin n)), ∀ x, K x =
      if w x ≤ w (insert i x) then {x} else {insert i x} := ⟨_, fun _ => rfl⟩
  refine ⟨fun y => if y ∈ K (y.erase i) then w y else 0, ?_, ?_, ?_⟩
  · intro x
    dsimp only
    split_ifs <;> omega
  · refine (KILL (fun y : Finset (Fin n) => y.erase i) A
      (fun y => (hA _).mpr (Finset.notMem_erase i y)) K w).trans ?_
    apply Finset.sum_le_sum
    intro x _
    rw [hK]
    split_ifs with h
    · rw [Finset.sum_singleton]
      exact Nat.le_min.mpr ⟨Nat.le_refl _, h⟩
    · rw [Finset.sum_singleton]
      exact Nat.le_min.mpr ⟨by omega, Nat.le_refl _⟩
  · rintro x hix ⟨h1, h2⟩
    dsimp only at h1 h2
    rw [Finset.erase_eq_of_notMem hix, hK] at h1
    rw [Finset.erase_insert hix, hK] at h2
    by_cases h : w x ≤ w (insert i x)
    · simp [h] at h1
    · simp [h] at h2

theorem square_nec {n : ℕ} [DecidableEq (Fin n)] (i j : Fin n) (hij : i ≠ j)
    (B : Finset (Finset (Fin n))) (hB : ∀ x, x ∈ B ↔ i ∉ x ∧ j ∉ x) (w : Finset (Fin n) → ℕ) :
    ∃ lost : Finset (Fin n) → ℕ, (∀ x, lost x ≤ w x) ∧
      ∑ x, lost x ≤ ∑ x ∈ B,
        min (min (w x) (w (insert i (insert j x)))) (w (insert i x) + w (insert j x)) ∧
      ∀ x, i ∉ x → j ∉ x → ¬ (lost x < w x ∧
        lost (insert i (insert j x)) < w (insert i (insert j x)) ∧
        (lost (insert i x) < w (insert i x) ∨ lost (insert j x) < w (insert j x))) := by
  obtain ⟨K, hK⟩ : ∃ K : Finset (Fin n) → Finset (Finset (Fin n)), ∀ x, K x =
      if w x ≤ w (insert i (insert j x)) ∧ w x ≤ w (insert i x) + w (insert j x) then {x}
      else if w (insert i (insert j x)) ≤ w (insert i x) + w (insert j x) then {insert i (insert j x)}
      else {insert i x, insert j x} := ⟨_, fun _ => rfl⟩
  refine ⟨fun y => if y ∈ K ((y.erase i).erase j) then w y else 0, ?_, ?_, ?_⟩
  · intro x
    dsimp only
    split_ifs <;> omega
  · refine (KILL (fun y : Finset (Fin n) => (y.erase i).erase j) B
      (fun y => (hB _).mpr ⟨fun h => Finset.notMem_erase i y (Finset.mem_of_mem_erase h),
        Finset.notMem_erase j _⟩) K w).trans ?_
    apply Finset.sum_le_sum
    intro x hx
    obtain ⟨hix, hjx⟩ := (hB x).mp hx
    rw [hK]
    split_ifs with h h'
    · rw [Finset.sum_singleton]
      omega
    · rw [Finset.sum_singleton]
      omega
    · rw [Finset.sum_pair (mids_ne i j hij x hix)]
      omega
  · rintro x hix hjx ⟨h1, h2, h3⟩
    obtain ⟨e0, e1, e2, e3⟩ := base_eqs i j hij x hix hjx
    dsimp only at h1 h2 h3
    rw [e0, hK] at h1
    rw [e3, hK] at h2
    rw [e1, e2, hK] at h3
    by_cases h : w x ≤ w (insert i (insert j x)) ∧ w x ≤ w (insert i x) + w (insert j x)
    · simp [h] at h1
    · by_cases h' : w (insert i (insert j x)) ≤ w (insert i x) + w (insert j x)
      · simp [h, h'] at h2
      · simp [h, h'] at h3

theorem nec_pair {n : ℕ} [DecidableEq (Fin n)] (Lf : Finset (Fin n) → List (Finset (Fin n) → Bool))
    (hL : ∀ S, IsIn n S (Lf S)) (w lost : Finset (Fin n) → ℕ) (i j : Fin n) (hij : i ≠ j)
    (hdead : ∀ x, i ∉ x → j ∉ x → ¬ (lost x < w x ∧
        lost (insert i (insert j x)) < w (insert i (insert j x)) ∧
        (lost (insert i x) < w (insert i x) ∨ lost (insert j x) < w (insert j x))))
    (hk : ∀ (S : Finset (Fin n)) (p : ℕ),
      Acc n (Lf S) (fun x => lost x < w x) p ↔ Acc n (Lf S) (fun _ => True) p) : False := by
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin n), ∀ k, k ∈ S ↔ k ≠ i ∧ k ≠ j :=
    ⟨Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j), fun k => by simp⟩
  obtain ⟨p, hp⟩ := pair_ub S (Lf S) (hL S) (fun x => lost x < w x) i j hS hdead
  have := (hk S p).mp hp
  rw [part1 S _ (hL S)] at this
  rcases this with h | ⟨⟨k, hk1, hk2⟩, _⟩
  · exact ((hS i).mp (h i)).1 rfl
  · have hi : i ∉ S := fun h => ((hS i).mp h).1 rfl
    have hj : j ∉ S := fun h => ((hS j).mp h).2 rfl
    exact hij ((hk2 i hi).trans (hk2 j hj).symm)

theorem part2 {n : ℕ} [DecidableEq (Fin n)] (Lf : Finset (Fin n) → List (Finset (Fin n) → Bool))
    (hL : ∀ S, IsIn n S (Lf S)) (w : Finset (Fin n) → ℕ) (u : ℕ)
    (A : Fin n → Finset (Finset (Fin n))) (hA : ∀ i x, x ∈ A i ↔ i ∉ x)
    (B : Fin n → Fin n → Finset (Finset (Fin n))) (hB : ∀ i j x, x ∈ B i j ↔ i ∉ x ∧ j ∉ x) :
    (∀ lost : Finset (Fin n) → ℕ, (∀ x, lost x ≤ w x) → (∑ x, lost x) ≤ u →
      ∀ (S : Finset (Fin n)) (p : ℕ),
        (Acc n (Lf S) (fun x => lost x < w x) p ↔ Acc n (Lf S) (fun _ => True) p)) ↔
    ((∀ i : Fin n, u < ∑ x ∈ A i, min (w x) (w (insert i x))) ∧
      ∀ i j : Fin n, i ≠ j → u < ∑ x ∈ B i j,
        min (min (w x) (w (insert i (insert j x)))) (w (insert i x) + w (insert j x))) := by
  constructor
  · intro hk
    have hsq : ∀ i j : Fin n, i ≠ j → u < ∑ x ∈ B i j,
        min (min (w x) (w (insert i (insert j x)))) (w (insert i x) + w (insert j x)) := by
      intro i j hij
      by_contra hle
      obtain ⟨lost, h1, h2, h3⟩ := square_nec i j hij (B i j) (hB i j) w
      exact nec_pair Lf hL w lost i j hij h3 (hk lost h1 (h2.trans (Nat.le_of_not_lt hle)))
    refine ⟨?_, hsq⟩
    intro i
    by_contra hle
    obtain ⟨lost, h1, h2, h3⟩ := edge_nec i (A i) (hA i) w
    have hk' := hk lost h1 (h2.trans (Nat.le_of_not_lt hle))
    by_cases hj : ∃ j, j ≠ i
    · obtain ⟨j, hji⟩ := hj
      refine nec_pair Lf hL w lost i j (Ne.symm hji) ?_ hk'
      rintro x hix hjx ⟨hx, ht, hm⟩
      rcases hm with hm | hm
      · exact h3 x hix ⟨hx, hm⟩
      · refine h3 (insert j x) ?_ ⟨hm, ht⟩
        intro h
        rcases Finset.mem_insert.mp h with e | h
        · exact hji e.symm
        · exact hix h
    · push Not at hj
      have hacc : Acc n (Lf ∅) (fun x => lost x < w x) 0 := by
        refine zero_ub ∅ _ (hL ∅) _ (fun k => Or.inr ?_)
        by_cases h0 : lost ∅ < w ∅
        · refine ⟨true, fun x hx => ⟨fun _ => rfl, fun _ hkx => ?_⟩⟩
          have e : x = insert i ∅ := by
            ext r
            rw [hj r, Finset.mem_insert]
            constructor
            · intro _
              exact Or.inl rfl
            · intro _
              rw [← hj k]
              exact hkx
          rw [e] at hx
          exact h3 ∅ (Finset.notMem_empty i) ⟨h0, hx⟩
        · refine ⟨false, fun x hx => ⟨fun hkx => ?_, fun h => absurd h (by simp)⟩⟩
          exfalso
          have e : x = ∅ := by
            ext r
            rw [hj r, ← hj k]
            simp [hkx]
          rw [e] at hx
          exact h0 hx
      have := (hk' ∅ 0).mp hacc
      rw [part1 ∅ _ (hL ∅)] at this
      rcases this with h | ⟨_, h⟩
      · exact absurd (h i) (by simp)
      · omega
  · rintro ⟨he, hs⟩ lost hlw hlu S p
    constructor
    · intro hacc
      rw [part1 S _ (hL S)]
      by_cases hall : ∀ i, i ∈ S
      · exact Or.inl hall
      · right
        push Not at hall
        obtain ⟨i, hi⟩ := hall
        by_cases h2 : ∃ j, j ∉ S ∧ j ≠ i
        · obtain ⟨j, hj, hji⟩ := h2
          obtain ⟨x, hix, hjx, hx, ht, hm⟩ := square_suff i j (Ne.symm hji) (B i j) (hB i j) w lost u hlu
            (hs i j (Ne.symm hji))
          exact absurd hacc (pair_lb S _ (hL S) _ p i j hi hj (Ne.symm hji) x hix hjx hx ht hm)
        · push Not at h2
          refine ⟨⟨i, hi, h2⟩, ?_⟩
          by_contra hp
          have hp0 : p = 0 := by omega
          subst hp0
          obtain ⟨x, hix, hx, hx'⟩ := edge_suff i (A i) (hA i) w lost u hlu (he i)
          exact zero_lb S _ (hL S) _ i hi x hix hx hx' hacc
    · intro hacc
      exact Acc_live hacc (fun _ _ => trivial)

def Crit (n : ℕ) [DecidableEq (Fin n)] (k : ℕ) (A : Fin n → Finset (Finset (Fin n)))
    (B : Fin n → Fin n → Finset (Finset (Fin n))) (w : Finset (Fin n) → ℕ) : Prop :=
  (∀ i, k ≤ ∑ x ∈ A i, min (w x) (w (insert i x))) ∧
  ∀ i j, i ≠ j → k ≤ ∑ x ∈ B i j,
    min (min (w x) (w (insert i (insert j x)))) (w (insert i x) + w (insert j x))

def tog {n : ℕ} [DecidableEq (Fin n)] (l : Fin n) (x : Finset (Fin n)) : Finset (Fin n) :=
  if l ∈ x then x.erase l else insert l x

theorem tog_tog {n : ℕ} [DecidableEq (Fin n)] (l : Fin n) (x : Finset (Fin n)) : tog l (tog l x) = x := by
  unfold tog
  by_cases h : l ∈ x
  · simp [h, Finset.insert_erase h]
  · simp [h, Finset.erase_insert h]

theorem tog_mem {n : ℕ} [DecidableEq (Fin n)] (l : Fin n) (x : Finset (Fin n)) (r : Fin n) (hr : r ≠ l) :
    r ∈ tog l x ↔ r ∈ x := by
  unfold tog
  by_cases h : l ∈ x <;> simp [h, hr, Finset.mem_erase, Finset.mem_insert]

theorem tog_par {n : ℕ} [DecidableEq (Fin n)] (l : Fin n) (x : Finset (Fin n)) :
    (tog l x).card % 2 ≠ x.card % 2 := by
  unfold tog
  by_cases h : l ∈ x
  · simp only [h, ↓reduceIte]
    rw [Finset.card_erase_of_mem h]
    have := Finset.card_pos.mpr ⟨l, h⟩
    omega
  · simp only [h, ↓reduceIte]
    rw [Finset.card_insert_of_notMem h]
    omega

theorem par_sum {n : ℕ} [DecidableEq (Fin n)] (l : Fin n) (B : Finset (Finset (Fin n)))
    (hB : ∀ x ∈ B, tog l x ∈ B) (e o : ℕ) :
    2 * ∑ x ∈ B, (if x.card % 2 = 0 then e else o) = B.card * (e + o) := by
  have h1 : ∑ x ∈ B, (if (tog l x).card % 2 = 0 then e else o) =
      ∑ x ∈ B, (if x.card % 2 = 0 then e else o) :=
    Finset.sum_nbij' (tog l) (tog l) hB hB (fun x _ => tog_tog l x) (fun x _ => tog_tog l x)
      (fun x _ => rfl)
  have h2 : ∑ x ∈ B, ((if (tog l x).card % 2 = 0 then e else o) + (if x.card % 2 = 0 then e else o)) =
      ∑ x ∈ B, (e + o) := by
    apply Finset.sum_congr rfl
    intro x _
    have := tog_par l x
    split_ifs <;> omega
  rw [Finset.sum_add_distrib, h1, Finset.sum_const, smul_eq_mul] at h2
  omega

theorem cardA {n : ℕ} [DecidableEq (Fin n)] (i : Fin n) (A : Finset (Finset (Fin n)))
    (hA : ∀ x, x ∈ A ↔ i ∉ x) : A.card = 2 ^ (n - 1) := by
  have e : A = (Finset.univ.erase i).powerset := by
    ext x
    rw [hA, Finset.mem_powerset, Finset.subset_erase]
    simp
  rw [e, Finset.card_powerset, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin]

theorem cardB {n : ℕ} [DecidableEq (Fin n)] (i j : Fin n) (hij : i ≠ j) (B : Finset (Finset (Fin n)))
    (hB : ∀ x, x ∈ B ↔ i ∉ x ∧ j ∉ x) : B.card = 2 ^ (n - 2) := by
  have e : B = ((Finset.univ.erase i).erase j).powerset := by
    ext x
    rw [hB, Finset.mem_powerset, Finset.subset_erase, Finset.subset_erase]
    simp
  have hc : (((Finset.univ : Finset (Fin n)).erase i).erase j).card = n - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  rw [e, Finset.card_powerset, hc]

theorem THIRD {n : ℕ} (hn : 3 ≤ n) (a b : Fin n) : ∃ l, l ≠ a ∧ l ≠ b := by
  have h : ({a, b} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Finset.card_le_two (by omega)
  obtain ⟨l, -, hl⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
  exact ⟨l, hl.1, hl.2⟩

theorem pattern {n : ℕ} [DecidableEq (Fin n)] (hn : 3 ≤ n) (w : Finset (Fin n) → ℕ)
    (h : ∀ i j, i ≠ j → ∀ x, i ∉ x → j ∉ x → w x = w (insert i (insert j x))) :
    ∃ e o, ∀ x : Finset (Fin n), w x = if x.card % 2 = 0 then e else o := by
  obtain ⟨i0⟩ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine ⟨w ∅, w {i0}, ?_⟩
  have key : ∀ m, ∀ x : Finset (Fin n), x.card = m →
      w x = if x.card % 2 = 0 then w ∅ else w {i0} := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro x hx
      by_cases h0 : m = 0
      · have e : x = ∅ := Finset.card_eq_zero.mp (hx.trans h0)
        rw [e]
        simp
      by_cases h1 : m = 1
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (hx.trans h1)
        have goal : w {a} = w {i0} := by
          by_cases ha : a = i0
          · rw [ha]
          · obtain ⟨l, hla, hl0⟩ := THIRD hn a i0
            have e1 := h i0 l (Ne.symm hl0) {a} (by simp [Ne.symm ha]) (by simp [hla])
            have e2 := h a l (Ne.symm hla) {i0} (by simp [ha]) (by simp [hl0])
            have e3 : insert i0 (insert l ({a} : Finset (Fin n))) = insert a (insert l {i0}) := by
              ext r
              simp only [Finset.mem_insert, Finset.mem_singleton]
              tauto
            rw [e1, e3, ← e2]
        rw [goal]
        simp
      · have hm : 2 ≤ m := by omega
        obtain ⟨i, hi⟩ : ∃ i, i ∈ x := Finset.card_pos.mp (by omega)
        obtain ⟨j, hj⟩ : ∃ j, j ∈ x.erase i :=
          Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hi]; omega)
        have hji : j ≠ i := Finset.ne_of_mem_erase hj
        have ex : insert i (insert j ((x.erase i).erase j)) = x := by
          rw [Finset.insert_erase hj, Finset.insert_erase hi]
        have hc : ((x.erase i).erase j).card = m - 2 := by
          rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem hi]
          omega
        have h3 := ih (m - 2) (by omega) _ hc
        have e := h i j (Ne.symm hji) ((x.erase i).erase j) (by simp) (by simp)
        rw [ex] at e
        have hpar : (m - 2) % 2 = m % 2 := by omega
        rw [← e, h3, hc, hx, hpar]
  exact fun x => key _ x rfl

def cf {n : ℕ} (a b c : Fin n) (y : Finset (Fin n)) : ℕ :=
  if a ∈ y ∧ b ∈ y then (if c ∈ y then 1 else 3)
  else if a ∉ y ∧ b ∉ y then (if c ∈ y then 3 else 1) else 0

theorem cf_sum {n : ℕ} (i j l : Fin n) (y : Finset (Fin n)) :
    cf i j l y + cf i l j y + cf j l i y = 3 := by
  unfold cf
  by_cases hi : i ∈ y <;> by_cases hj : j ∈ y <;> by_cases hl : l ∈ y <;> simp [hi, hj, hl]

theorem pairR {n : ℕ} [DecidableEq (Fin n)] (w : Finset (Fin n) → ℕ) (a b c : Fin n) (hab : a ≠ b)
    (hca : c ≠ a) (hcb : c ≠ b) (B : Finset (Finset (Fin n))) (hB : ∀ x, x ∈ B ↔ a ∉ x ∧ b ∉ x) :
    ∑ x ∈ B, (if c ∈ x then 3 * w x + w (insert a (insert b x))
      else w x + 3 * w (insert a (insert b x))) ≤ ∑ y, w y * cf a b c y := by
  refine FIB (fun y : Finset (Fin n) => (y.erase a).erase b) B
    (fun y => (hB _).mpr ⟨fun h => Finset.notMem_erase a y (Finset.mem_of_mem_erase h),
      Finset.notMem_erase b _⟩) (fun y => w y * cf a b c y) _ ?_
  intro x hx
  obtain ⟨hax, hbx⟩ := (hB x).mp hx
  obtain ⟨e0, -, -, e3⟩ := base_eqs a b hab x hax hbx
  have hne : x ≠ insert a (insert b x) := by
    intro e
    apply hax
    rw [e]
    exact Finset.mem_insert_self _ _
  have hsub : ∑ y ∈ ({x, insert a (insert b x)} : Finset (Finset (Fin n))), w y * cf a b c y ≤
      ∑ y ∈ Finset.univ.filter (fun y : Finset (Fin n) => (y.erase a).erase b = x),
        w y * cf a b c y := by
    apply Finset.sum_le_sum_of_subset
    intro y hy
    rcases Finset.mem_insert.mp hy with e | hy
    · rw [e]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e0⟩
    · rw [Finset.mem_singleton.mp hy]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e3⟩
  rw [Finset.sum_pair hne] at hsub
  refine le_trans (le_of_eq ?_) hsub
  have c1 : cf a b c x = if c ∈ x then 3 else 1 := by
    unfold cf
    simp [hax, hbx]
  have c2 : cf a b c (insert a (insert b x)) = if c ∈ x then 1 else 3 := by
    unfold cf
    simp [hca, hcb]
  rw [c1, c2]
  split_ifs <;> ring

theorem cube {n : ℕ} [DecidableEq (Fin n)] (w : Finset (Fin n) → ℕ) (k : ℕ) (i j l : Fin n)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (Bij Bil Bjl : Finset (Finset (Fin n)))
    (hBij : ∀ x, x ∈ Bij ↔ i ∉ x ∧ j ∉ x) (hBil : ∀ x, x ∈ Bil ↔ i ∉ x ∧ l ∉ x)
    (hBjl : ∀ x, x ∈ Bjl ↔ j ∉ x ∧ l ∉ x)
    (h1 : k ≤ ∑ x ∈ Bij, min (min (w x) (w (insert i (insert j x)))) (w (insert i x) + w (insert j x)))
    (h2 : k ≤ ∑ x ∈ Bil, min (min (w x) (w (insert i (insert l x)))) (w (insert i x) + w (insert l x)))
    (h3 : k ≤ ∑ x ∈ Bjl, min (min (w x) (w (insert j (insert l x)))) (w (insert j x) + w (insert l x))) :
    4 * k ≤ ∑ x, w x ∧ ((∑ x, w x) = 4 * k → ∀ x, i ∉ x → j ∉ x →
      w x = w (insert i (insert j x)) ∧ w x ≤ w (insert i x) + w (insert j x)) := by
  have term : ∀ (a b c : Fin n) (x : Finset (Fin n)),
      4 * min (min (w x) (w (insert a (insert b x)))) (w (insert a x) + w (insert b x)) ≤
        (if c ∈ x then 3 * w x + w (insert a (insert b x))
          else w x + 3 * w (insert a (insert b x))) := by
    intro a b c x
    have q1 := (Nat.min_le_left (min (w x) (w (insert a (insert b x))))
      (w (insert a x) + w (insert b x))).trans (Nat.min_le_left _ _)
    have q2 := (Nat.min_le_left (min (w x) (w (insert a (insert b x))))
      (w (insert a x) + w (insert b x))).trans (Nat.min_le_right _ _)
    split_ifs <;> omega
  have r1 := pairR w i j l hij (Ne.symm hil) (Ne.symm hjl) Bij hBij
  have r2 := pairR w i l j hil (Ne.symm hij) hjl Bil hBil
  have r3 := pairR w j l i hjl hij hil Bjl hBjl
  have s1 := Finset.sum_le_sum (fun x (_ : x ∈ Bij) => term i j l x)
  have s2 := Finset.sum_le_sum (fun x (_ : x ∈ Bil) => term i l j x)
  have s3 := Finset.sum_le_sum (fun x (_ : x ∈ Bjl) => term j l i x)
  rw [← Finset.mul_sum] at s1 s2 s3
  have tot : ∑ y, w y * cf i j l y + ∑ y, w y * cf i l j y + ∑ y, w y * cf j l i y = 3 * ∑ y, w y := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [← Nat.mul_add, ← Nat.mul_add, cf_sum, Nat.mul_comm]
  refine ⟨by omega, ?_⟩
  intro hm x hix hjx
  have heq : ∑ x ∈ Bij, 4 * min (min (w x) (w (insert i (insert j x)))) (w (insert i x) + w (insert j x)) =
      ∑ x ∈ Bij, (if l ∈ x then 3 * w x + w (insert i (insert j x))
        else w x + 3 * w (insert i (insert j x))) := by
    rw [← Finset.mul_sum]
    omega
  have ht := (Finset.sum_eq_sum_iff_of_le (fun x _ => term i j l x)).mp heq x ((hBij x).mpr ⟨hix, hjx⟩)
  have q1 := (Nat.min_le_left (min (w x) (w (insert i (insert j x))))
    (w (insert i x) + w (insert j x))).trans (Nat.min_le_left _ _)
  have q2 := (Nat.min_le_left (min (w x) (w (insert i (insert j x))))
    (w (insert i x) + w (insert j x))).trans (Nat.min_le_right _ _)
  have q3 := Nat.min_le_right (min (w x) (w (insert i (insert j x)))) (w (insert i x) + w (insert j x))
  split_ifs at ht <;> omega

theorem edge2 {n : ℕ} [DecidableEq (Fin n)] (w : Finset (Fin n) → ℕ) (i : Fin n)
    (A : Finset (Finset (Fin n))) (hA : ∀ x, x ∈ A ↔ i ∉ x) :
    2 * ∑ x ∈ A, min (w x) (w (insert i x)) ≤ ∑ x, w x := by
  rw [Finset.mul_sum]
  refine FIB (fun y : Finset (Fin n) => y.erase i) A (fun y => (hA _).mpr (Finset.notMem_erase i y)) w _ ?_
  intro x hx
  have hix := (hA x).mp hx
  have hne : x ≠ insert i x := by
    intro e
    apply hix
    rw [e]
    exact Finset.mem_insert_self _ _
  have hsub : ∑ y ∈ ({x, insert i x} : Finset (Finset (Fin n))), w y ≤
      ∑ y ∈ Finset.univ.filter (fun y : Finset (Fin n) => y.erase i = x), w y := by
    apply Finset.sum_le_sum_of_subset
    intro y hy
    rcases Finset.mem_insert.mp hy with e | hy
    · rw [e]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.erase_eq_of_notMem hix⟩
    · rw [Finset.mem_singleton.mp hy]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.erase_insert hix⟩
  rw [Finset.sum_pair hne] at hsub
  have q1 := Nat.min_le_left (w x) (w (insert i x))
  have q2 := Nat.min_le_right (w x) (w (insert i x))
  show 2 * min (w x) (w (insert i x)) ≤ _
  omega

theorem square3 {n : ℕ} [DecidableEq (Fin n)] (w : Finset (Fin n) → ℕ) (i j : Fin n) (hij : i ≠ j)
    (B : Finset (Finset (Fin n))) (hB : ∀ x, x ∈ B ↔ i ∉ x ∧ j ∉ x) :
    3 * ∑ x ∈ B, min (min (w x) (w (insert i (insert j x)))) (w (insert i x) + w (insert j x)) ≤
      ∑ x, w x := by
  rw [Finset.mul_sum]
  refine FIB (fun y : Finset (Fin n) => (y.erase i).erase j) B
    (fun y => (hB _).mpr ⟨fun h => Finset.notMem_erase i y (Finset.mem_of_mem_erase h),
      Finset.notMem_erase j _⟩) w _ ?_
  intro x hx
  obtain ⟨hix, hjx⟩ := (hB x).mp hx
  obtain ⟨e0, e1, e2, e3⟩ := base_eqs i j hij x hix hjx
  have n1 : x ∉ ({insert i (insert j x), insert i x, insert j x} : Finset (Finset (Fin n))) := by
    intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with e | e | e
    · apply hix
      rw [e]
      exact Finset.mem_insert_self _ _
    · apply hix
      rw [e]
      exact Finset.mem_insert_self _ _
    · apply hjx
      rw [e]
      exact Finset.mem_insert_self _ _
  have n2 : insert i (insert j x) ∉ ({insert i x, insert j x} : Finset (Finset (Fin n))) := by
    intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with e | e
    · have hj' : j ∈ insert i x := by
        rw [← e]
        simp
      rcases Finset.mem_insert.mp hj' with h' | h'
      · exact hij h'.symm
      · exact hjx h'
    · have hi' : i ∈ insert j x := by
        rw [← e]
        simp
      rcases Finset.mem_insert.mp hi' with h' | h'
      · exact hij h'
      · exact hix h'
  have hsub : ∑ y ∈ ({x, insert i (insert j x), insert i x, insert j x} : Finset (Finset (Fin n))), w y ≤
      ∑ y ∈ Finset.univ.filter (fun y : Finset (Fin n) => (y.erase i).erase j = x), w y := by
    apply Finset.sum_le_sum_of_subset
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with e | e | e | e
    · rw [e]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e0⟩
    · rw [e]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e3⟩
    · rw [e]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e1⟩
    · rw [e]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e2⟩
  rw [Finset.sum_insert n1, Finset.sum_insert n2, Finset.sum_pair (mids_ne i j hij x hix)] at hsub
  have q1 := (Nat.min_le_left (min (w x) (w (insert i (insert j x))))
    (w (insert i x) + w (insert j x))).trans (Nat.min_le_left _ _)
  have q2 := (Nat.min_le_left (min (w x) (w (insert i (insert j x))))
    (w (insert i x) + w (insert j x))).trans (Nat.min_le_right _ _)
  have q3 := Nat.min_le_right (min (w x) (w (insert i (insert j x)))) (w (insert i x) + w (insert j x))
  show 3 * min (min (w x) (w (insert i (insert j x)))) (w (insert i x) + w (insert j x)) ≤ _
  omega

theorem pow3 {n : ℕ} (hn : 3 ≤ n) :
    2 ^ n = 8 * 2 ^ (n - 3) ∧ 2 ^ (n - 1) = 4 * 2 ^ (n - 3) ∧ 2 ^ (n - 2) = 2 * 2 ^ (n - 3) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have e1 : m + 3 - 3 = m := by omega
  have e2 : m + 3 - 1 = m + 2 := by omega
  have e3 : m + 3 - 2 = m + 1 := by omega
  rw [e1, e2, e3]
  refine ⟨by ring, by ring, by ring⟩

theorem pat_ins {n : ℕ} [DecidableEq (Fin n)] (e o : ℕ) (x : Finset (Fin n)) (i : Fin n) (hi : i ∉ x) :
    (if (insert i x).card % 2 = 0 then e else o) = if x.card % 2 = 0 then o else e := by
  rw [Finset.card_insert_of_notMem hi]
  split_ifs <;> first | rfl | omega

theorem patgood {n : ℕ} [DecidableEq (Fin n)] (hn : 3 ≤ n) (k e o : ℕ) (hk : k = 2 ^ (n - 3) * (e + o))
    (h1 : e ≤ 2 * o) (h2 : o ≤ 2 * e) (A : Fin n → Finset (Finset (Fin n)))
    (hA : ∀ i x, x ∈ A i ↔ i ∉ x) (B : Fin n → Fin n → Finset (Finset (Fin n)))
    (hB : ∀ i j x, x ∈ B i j ↔ i ∉ x ∧ j ∉ x) :
    Crit n k A B (fun x => if x.card % 2 = 0 then e else o) ∧
      ∑ x : Finset (Fin n), (if x.card % 2 = 0 then e else o) = 4 * k := by
  obtain ⟨p8, p4, p2⟩ := pow3 hn
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i
    have hterm : ∀ x ∈ A i, min (if x.card % 2 = 0 then e else o)
        (if (insert i x).card % 2 = 0 then e else o) = min e o := by
      intro x hx
      rw [pat_ins e o x i ((hA i x).mp hx)]
      split_ifs
      · rfl
      · exact Nat.min_comm o e
    show k ≤ ∑ x ∈ A i, min (if x.card % 2 = 0 then e else o)
      (if (insert i x).card % 2 = 0 then e else o)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, cardA i (A i) (hA i), p4, hk]
    have hm : e + o ≤ 4 * min e o := by
      rcases Nat.le_total e o with h | h
      · rw [Nat.min_eq_left h]
        omega
      · rw [Nat.min_eq_right h]
        omega
    calc 2 ^ (n - 3) * (e + o) ≤ 2 ^ (n - 3) * (4 * min e o) := Nat.mul_le_mul_left _ hm
      _ = 4 * 2 ^ (n - 3) * min e o := by ring
  · intro i j hij
    obtain ⟨l, hli, hlj⟩ := THIRD hn i j
    have hterm : ∀ x ∈ B i j, min (min (if x.card % 2 = 0 then e else o)
        (if (insert i (insert j x)).card % 2 = 0 then e else o))
        ((if (insert i x).card % 2 = 0 then e else o) + (if (insert j x).card % 2 = 0 then e else o)) =
        (if x.card % 2 = 0 then e else o) := by
      intro x hx
      obtain ⟨hix, hjx⟩ := (hB i j x).mp hx
      have hji : i ∉ insert j x := by
        intro h
        rcases Finset.mem_insert.mp h with h' | h'
        · exact hij h'
        · exact hix h'
      rw [pat_ins e o (insert j x) i hji, pat_ins o e x j hjx, pat_ins e o x j hjx, pat_ins e o x i hix]
      split_ifs
      · rw [Nat.min_self, Nat.min_eq_left (by omega)]
      · rw [Nat.min_self, Nat.min_eq_left (by omega)]
    show k ≤ ∑ x ∈ B i j, min (min (if x.card % 2 = 0 then e else o)
        (if (insert i (insert j x)).card % 2 = 0 then e else o))
        ((if (insert i x).card % 2 = 0 then e else o) + (if (insert j x).card % 2 = 0 then e else o))
    rw [Finset.sum_congr rfl hterm]
    have hp := par_sum l (B i j) (fun x hx => by
      rw [hB] at hx ⊢
      rw [tog_mem l x i (Ne.symm hli), tog_mem l x j (Ne.symm hlj)]
      exact hx) e o
    rw [cardB i j hij _ (hB i j), p2] at hp
    have h2k : 2 * ∑ x ∈ B i j, (if x.card % 2 = 0 then e else o) = 2 * k := by
      rw [hp, hk]
      ring
    omega
  · have l : Fin n := ⟨0, by omega⟩
    have hp := par_sum l Finset.univ (fun x _ => Finset.mem_univ _) e o
    rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin, p8] at hp
    have h2k : 2 * ∑ x : Finset (Fin n), (if x.card % 2 = 0 then e else o) = 2 * (4 * k) := by
      rw [hp, hk]
      ring
    omega

theorem tight {n : ℕ} [DecidableEq (Fin n)] (hn : 3 ≤ n) (k : ℕ) (A : Fin n → Finset (Finset (Fin n)))
    (B : Fin n → Fin n → Finset (Finset (Fin n))) (hB : ∀ i j x, x ∈ B i j ↔ i ∉ x ∧ j ∉ x)
    (w : Finset (Fin n) → ℕ) (hc : Crit n k A B w) (hm : ∑ x, w x = 4 * k) :
    ∃ e o : ℕ, k = 2 ^ (n - 3) * (e + o) ∧ e ≤ 2 * o ∧ o ≤ 2 * e ∧
      ∀ x : Finset (Fin n), w x = if x.card % 2 = 0 then e else o := by
  obtain ⟨p8, p4, p2⟩ := pow3 hn
  have hsym : ∀ i j, i ≠ j → ∀ x, i ∉ x → j ∉ x →
      w x = w (insert i (insert j x)) ∧ w x ≤ w (insert i x) + w (insert j x) := by
    intro i j hij
    obtain ⟨l, hli, hlj⟩ := THIRD hn i j
    exact (cube w k i j l hij (Ne.symm hli) (Ne.symm hlj) (B i j) (B i l) (B j l) (hB i j) (hB i l)
      (hB j l) (hc.2 i j hij) (hc.2 i l (Ne.symm hli)) (hc.2 j l (Ne.symm hlj))).2 hm
  obtain ⟨e, o, hpat⟩ := pattern hn w (fun i j hij x hix hjx => (hsym i j hij x hix hjx).1)
  have i0 : Fin n := ⟨0, by omega⟩
  obtain ⟨j0, hj0, -⟩ := THIRD hn i0 i0
  obtain ⟨l0, hl1, hl2⟩ := THIRD hn i0 j0
  refine ⟨e, o, ?_, ?_, ?_, hpat⟩
  · have hp := par_sum l0 Finset.univ (fun x _ => Finset.mem_univ _) e o
    rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin, p8] at hp
    have hs : ∑ x : Finset (Fin n), (if x.card % 2 = 0 then e else o) = 4 * k := by
      rw [← hm]
      exact Finset.sum_congr rfl (fun x _ => (hpat x).symm)
    rw [hs] at hp
    have h8 : 8 * k = 8 * (2 ^ (n - 3) * (e + o)) := by
      rw [← Nat.mul_assoc]
      omega
    omega
  · have h := (hsym i0 j0 (Ne.symm hj0) ∅ (by simp) (by simp)).2
    rw [hpat, hpat, hpat] at h
    simp at h
    omega
  · have h := (hsym i0 j0 (Ne.symm hj0) {l0} (by simp [Ne.symm hl1]) (by simp [Ne.symm hl2])).2
    rw [hpat, hpat, hpat, Finset.card_insert_of_notMem (by simp [Ne.symm hl1]),
      Finset.card_insert_of_notMem (by simp [Ne.symm hl2]), Finset.card_singleton] at h
    simp at h
    omega

def w2 (k : ℕ) (x : Finset (Fin 2)) : ℕ := if (0 : Fin 2) ∈ x ∧ (1 : Fin 2) ∉ x then 0 else k

theorem w2_sum (k : ℕ) : ∑ x, w2 k x = 3 * k := by
  have h : ∀ x, w2 k x = (if (0 : Fin 2) ∈ x ∧ (1 : Fin 2) ∉ x then 0 else 1) * k := by
    intro x
    unfold w2
    split_ifs <;> simp
  simp only [h, ← Finset.sum_mul]
  congr 1

theorem main {n : ℕ} [DecidableEq (Fin n)] (k : ℕ) (hk : 0 < k) (A : Fin n → Finset (Finset (Fin n)))
    (hA : ∀ i x, x ∈ A i ↔ i ∉ x) (B : Fin n → Fin n → Finset (Finset (Fin n)))
    (hB : ∀ i j x, x ∈ B i j ↔ i ∉ x ∧ j ∉ x) :
    (n ≤ 2 → (∃ w, Crit n k A B w ∧ ∑ x, w x = (if n = 0 then 0 else (n + 1) * k)) ∧
      ∀ w, Crit n k A B w → (if n = 0 then 0 else (n + 1) * k) ≤ ∑ x, w x) ∧
    (3 ≤ n → (∀ w, Crit n k A B w → 4 * k ≤ ∑ x, w x) ∧
      (∀ w, (Crit n k A B w ∧ ∑ x, w x = 4 * k) ↔ ∃ e o : ℕ, k = 2 ^ (n - 3) * (e + o) ∧ e ≤ 2 * o ∧
        o ≤ 2 * e ∧ ∀ x : Finset (Fin n), w x = (if x.card % 2 = 0 then e else o)) ∧
      ((∃ w, Crit n k A B w ∧ ∑ x, w x = 4 * k) ↔ 2 ^ (n - 3) ∣ k ∧ 2 * 2 ^ (n - 3) ≤ k)) := by
  refine ⟨fun hn => ?_, fun hn => ?_⟩
  · obtain rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    · exact ⟨⟨fun _ => 0, ⟨fun i => i.elim0, fun i => i.elim0⟩, by simp⟩, fun w _ => by simp⟩
    · refine ⟨⟨fun _ => k, ⟨fun i => ?_, fun i j hij => absurd (Subsingleton.elim i j) hij⟩, ?_⟩,
        fun w hw => ?_⟩
      · refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          ((hA i ∅).mpr (Finset.notMem_empty i)))
        simp
      · simp [Finset.card_univ]
      · have h1 := edge2 w 0 (A 0) (hA 0)
        have h2 := hw.1 0
        split_ifs <;> omega
    · have hcases : ∀ i : Fin 2, i = 0 ∨ i = 1 := by
        intro i
        fin_cases i <;> simp
      refine ⟨⟨w2 k, ⟨fun i => ?_, fun i j hij => ?_⟩, ?_⟩, fun w hw => ?_⟩
      · rcases hcases i with rfl | rfl
        · refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
            ((hA 0 {1}).mpr (by simp)))
          simp [w2]
        · refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
            ((hA 1 ∅).mpr (by simp)))
          simp [w2]
      · rcases hcases i with rfl | rfl <;> rcases hcases j with rfl | rfl
        · exact absurd rfl hij
        · refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
            ((hB 0 1 ∅).mpr (by simp)))
          simp [w2]
        · refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
            ((hB 1 0 ∅).mpr (by simp)))
          simp [w2]
        · exact absurd rfl hij
      · rw [w2_sum]
        norm_num
      · have h1 := square3 w 0 1 Fin.zero_ne_one (B 0 1) (hB 0 1)
        have h2 := hw.2 0 1 Fin.zero_ne_one
        split_ifs <;> omega
  · have i0 : Fin n := ⟨0, by omega⟩
    obtain ⟨j0, hj0, -⟩ := THIRD hn i0 i0
    obtain ⟨l0, hl1, hl2⟩ := THIRD hn i0 j0
    have ha : ∀ w, Crit n k A B w → 4 * k ≤ ∑ x, w x := fun w hw =>
      (cube w k i0 j0 l0 (Ne.symm hj0) (Ne.symm hl1) (Ne.symm hl2) (B i0 j0) (B i0 l0) (B j0 l0)
        (hB i0 j0) (hB i0 l0) (hB j0 l0) (hw.2 i0 j0 (Ne.symm hj0)) (hw.2 i0 l0 (Ne.symm hl1))
        (hw.2 j0 l0 (Ne.symm hl2))).1
    have hb : ∀ w : Finset (Fin n) → ℕ, (Crit n k A B w ∧ ∑ x, w x = 4 * k) ↔
        ∃ e o : ℕ, k = 2 ^ (n - 3) * (e + o) ∧ e ≤ 2 * o ∧ o ≤ 2 * e ∧
          ∀ x : Finset (Fin n), w x = (if x.card % 2 = 0 then e else o) := by
      intro w
      constructor
      · rintro ⟨h1, h2⟩
        exact tight hn k A B hB w h1 h2
      · rintro ⟨e, o, hk', h1, h2, hp⟩
        have hw : w = fun x => if x.card % 2 = 0 then e else o := funext hp
        rw [hw]
        exact patgood hn k e o hk' h1 h2 A hA B hB
    refine ⟨ha, hb, ?_⟩
    constructor
    · rintro ⟨w, h⟩
      obtain ⟨e, o, hk', h1, h2, -⟩ := (hb w).mp h
      refine ⟨⟨e + o, hk'⟩, ?_⟩
      have h2eo : 2 ≤ e + o := by
        by_contra hlt
        have he : e = 0 := by omega
        have ho : o = 0 := by omega
        rw [he, ho] at hk'
        simp at hk'
        omega
      rw [hk']
      calc 2 * 2 ^ (n - 3) = 2 ^ (n - 3) * 2 := Nat.mul_comm _ _
        _ ≤ 2 ^ (n - 3) * (e + o) := Nat.mul_le_mul_left _ h2eo
    · rintro ⟨⟨m, hm⟩, h2q⟩
      have hq : 0 < 2 ^ (n - 3) := Nat.two_pow_pos _
      have hm2 : 2 ≤ m := by
        rw [hm] at h2q
        by_contra hlt
        have h1 : m ≤ 1 := by omega
        have h3 := Nat.mul_le_mul_left (2 ^ (n - 3)) h1
        omega
      refine ⟨fun x => if x.card % 2 = 0 then m / 2 else m - m / 2,
        (hb _).mpr ⟨m / 2, m - m / 2, ?_, by omega, by omega, fun x => rfl⟩⟩
      rw [hm]
      congr 1
      omega

theorem Crit_mono {n : ℕ} [DecidableEq (Fin n)] {k k' : ℕ} {A : Fin n → Finset (Finset (Fin n))}
    {B : Fin n → Fin n → Finset (Finset (Fin n))} {w : Finset (Fin n) → ℕ}
    (h : Crit n k' A B w) (hk : k ≤ k') : Crit n k A B w :=
  ⟨fun i => hk.trans (h.1 i), fun i j hij => hk.trans (h.2 i j hij)⟩

theorem min_add (a b c d : ℕ) : min a b + min c d ≤ min (a + c) (b + d) :=
  Nat.le_min.mpr ⟨Nat.add_le_add (Nat.min_le_left _ _) (Nat.min_le_left _ _),
    Nat.add_le_add (Nat.min_le_right _ _) (Nat.min_le_right _ _)⟩

theorem Crit_add {n : ℕ} [DecidableEq (Fin n)] {a b : ℕ} {A : Fin n → Finset (Finset (Fin n))}
    {B : Fin n → Fin n → Finset (Finset (Fin n))} {w1 w2 : Finset (Fin n) → ℕ}
    (h1 : Crit n a A B w1) (h2 : Crit n b A B w2) : Crit n (a + b) A B (fun x => w1 x + w2 x) := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · refine (Nat.add_le_add (h1.1 i) (h2.1 i)).trans ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun x _ => min_add _ _ _ _)
  · refine (Nat.add_le_add (h1.2 i j hij) (h2.2 i j hij)).trans ?_
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x _
    refine (min_add _ _ _ _).trans ?_
    have e : w1 (insert i x) + w1 (insert j x) + (w2 (insert i x) + w2 (insert j x)) =
        w1 (insert i x) + w2 (insert i x) + (w1 (insert j x) + w2 (insert j x)) := by omega
    rw [e]
    exact Nat.le_min.mpr ⟨(Nat.min_le_left _ _).trans (min_add _ _ _ _), Nat.min_le_right _ _⟩

theorem Crit_const {n : ℕ} [DecidableEq (Fin n)] (k : ℕ) (A : Fin n → Finset (Finset (Fin n)))
    (hA : ∀ i x, x ∈ A i ↔ i ∉ x) (B : Fin n → Fin n → Finset (Finset (Fin n)))
    (hB : ∀ i j x, x ∈ B i j ↔ i ∉ x ∧ j ∉ x) : Crit n k A B (fun _ => k) := by
  refine ⟨fun i => ?_, fun i j _ => ?_⟩
  · refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      ((hA i ∅).mpr (Finset.notMem_empty i)))
    simp
  · refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      ((hB i j ∅).mpr ⟨Finset.notMem_empty i, Finset.notMem_empty j⟩))
    simp

theorem cubeS {n : ℕ} [DecidableEq (Fin n)] (w : Finset (Fin n) → ℕ) (k : ℕ) (i j l : Fin n)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (Bij Bil Bjl : Finset (Finset (Fin n)))
    (hBij : ∀ x, x ∈ Bij ↔ i ∉ x ∧ j ∉ x) (hBil : ∀ x, x ∈ Bil ↔ i ∉ x ∧ l ∉ x)
    (hBjl : ∀ x, x ∈ Bjl ↔ j ∉ x ∧ l ∉ x)
    (h1 : k ≤ ∑ x ∈ Bij, min (min (w x) (w (insert i (insert j x)))) (w (insert i x) + w (insert j x)))
    (h2 : k ≤ ∑ x ∈ Bil, min (min (w x) (w (insert i (insert l x)))) (w (insert i x) + w (insert l x)))
    (h3 : k ≤ ∑ x ∈ Bjl, min (min (w x) (w (insert j (insert l x)))) (w (insert j x) + w (insert l x))) :
    ∀ x, i ∉ x → j ∉ x →
      w x + 12 * k ≤ w (insert i (insert j x)) + 3 * ∑ y, w y ∧
      w (insert i (insert j x)) + 12 * k ≤ w x + 3 * ∑ y, w y ∧
      min (w x) (w (insert i (insert j x))) + 4 * k ≤ w (insert i x) + w (insert j x) + ∑ y, w y := by
  have term : ∀ (a b c : Fin n) (x : Finset (Fin n)),
      4 * min (min (w x) (w (insert a (insert b x)))) (w (insert a x) + w (insert b x)) ≤
        (if c ∈ x then 3 * w x + w (insert a (insert b x))
          else w x + 3 * w (insert a (insert b x))) := by
    intro a b c x
    have q1 := (Nat.min_le_left (min (w x) (w (insert a (insert b x))))
      (w (insert a x) + w (insert b x))).trans (Nat.min_le_left _ _)
    have q2 := (Nat.min_le_left (min (w x) (w (insert a (insert b x))))
      (w (insert a x) + w (insert b x))).trans (Nat.min_le_right _ _)
    split_ifs <;> omega
  have r1 := pairR w i j l hij (Ne.symm hil) (Ne.symm hjl) Bij hBij
  have r2 := pairR w i l j hil (Ne.symm hij) hjl Bil hBil
  have r3 := pairR w j l i hjl hij hil Bjl hBjl
  have s1 := Finset.sum_le_sum (fun x (_ : x ∈ Bij) => term i j l x)
  have s2 := Finset.sum_le_sum (fun x (_ : x ∈ Bil) => term i l j x)
  have s3 := Finset.sum_le_sum (fun x (_ : x ∈ Bjl) => term j l i x)
  have s1' := s1
  rw [← Finset.mul_sum] at s1' s2 s3
  have tot : ∑ y, w y * cf i j l y + ∑ y, w y * cf i l j y + ∑ y, w y * cf j l i y = 3 * ∑ y, w y := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [← Nat.mul_add, ← Nat.mul_add, cf_sum, Nat.mul_comm]
  intro x hix hjx
  have hx : x ∈ Bij := (hBij x).mpr ⟨hix, hjx⟩
  have t1 := Finset.add_sum_erase Bij (fun x => 4 * min (min (w x) (w (insert i (insert j x))))
    (w (insert i x) + w (insert j x))) hx
  have t2 := Finset.add_sum_erase Bij (fun x => if l ∈ x then 3 * w x + w (insert i (insert j x))
    else w x + 3 * w (insert i (insert j x))) hx
  have t3 := Finset.sum_le_sum (fun y (_ : y ∈ Bij.erase x) => term i j l y)
  beta_reduce at t1 t2 t3
  have e1 : ∑ x ∈ Bij, 4 * min (min (w x) (w (insert i (insert j x)))) (w (insert i x) + w (insert j x)) =
      4 * ∑ x ∈ Bij, min (min (w x) (w (insert i (insert j x)))) (w (insert i x) + w (insert j x)) :=
    (Finset.mul_sum _ _ _).symm
  have q1 := (Nat.min_le_left (min (w x) (w (insert i (insert j x))))
    (w (insert i x) + w (insert j x))).trans (Nat.min_le_left _ _)
  have q2 := (Nat.min_le_left (min (w x) (w (insert i (insert j x))))
    (w (insert i x) + w (insert j x))).trans (Nat.min_le_right _ _)
  have q3 := Nat.min_le_right (min (w x) (w (insert i (insert j x)))) (w (insert i x) + w (insert j x))
  have q4 := Nat.min_le_left (w x) (w (insert i (insert j x)))
  have q5 := Nat.min_le_right (w x) (w (insert i (insert j x)))
  have q6 : min (w x) (w (insert i (insert j x))) = w x ∨
      min (w x) (w (insert i (insert j x))) = w (insert i (insert j x)) := by
    rcases Nat.le_total (w x) (w (insert i (insert j x))) with h | h
    · exact Or.inl (Nat.min_eq_left h)
    · exact Or.inr (Nat.min_eq_right h)
  split_ifs at t2 <;> omega

theorem RED {n : ℕ} [DecidableEq (Fin n)] (w : Finset (Fin n) → ℕ) (T : ℕ)
    (H : ∀ i j, i ≠ j → ∀ x, i ∉ x → j ∉ x →
      w x ≤ w (insert i (insert j x)) + T ∧ w (insert i (insert j x)) ≤ w x + T) :
    ∀ m, ∀ x z : Finset (Fin n), z ⊆ x → (x \ z).card = 2 * m →
      w x ≤ w z + m * T ∧ w z ≤ w x + m * T := by
  intro m
  induction m with
  | zero =>
    intro x z hzx hc
    have he : x \ z = ∅ := Finset.card_eq_zero.mp (by omega)
    have hxz : x ⊆ z := Finset.sdiff_eq_empty_iff_subset.mp he
    have e : x = z := Finset.Subset.antisymm hxz hzx
    rw [e]
    omega
  | succ m ih =>
    intro x z hzx hc
    obtain ⟨i, hi⟩ : ∃ i, i ∈ x \ z := Finset.card_pos.mp (by omega)
    obtain ⟨j, hj⟩ : ∃ j, j ∈ (x \ z).erase i :=
      Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hi]; omega)
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    have hjxz : j ∈ x \ z := Finset.mem_of_mem_erase hj
    obtain ⟨hix, hiz⟩ := Finset.mem_sdiff.mp hi
    obtain ⟨hjx, hjz⟩ := Finset.mem_sdiff.mp hjxz
    have hjx' : j ∈ x.erase i := Finset.mem_erase.mpr ⟨hji, hjx⟩
    have ex : insert i (insert j ((x.erase i).erase j)) = x := by
      rw [Finset.insert_erase hjx', Finset.insert_erase hix]
    have hz' : z ⊆ (x.erase i).erase j := by
      intro r hr
      exact Finset.mem_erase.mpr ⟨fun e => hjz (e ▸ hr),
        Finset.mem_erase.mpr ⟨fun e => hiz (e ▸ hr), hzx hr⟩⟩
    have hc' : (((x.erase i).erase j) \ z).card = 2 * m := by
      have e2 : ((x.erase i).erase j) \ z = ((x \ z).erase i).erase j := by
        ext r
        simp only [Finset.mem_sdiff, Finset.mem_erase]
        tauto
      rw [e2, Finset.card_erase_of_mem hj, Finset.card_erase_of_mem hi, hc]
      omega
    obtain ⟨a1, a2⟩ := ih _ z hz' hc'
    have hH := H i j (Ne.symm hji) ((x.erase i).erase j) (by simp) (by simp)
    rw [ex] at hH
    have e3 : (m + 1) * T = m * T + T := by ring
    rw [e3]
    omega

theorem SPREAD {n : ℕ} [DecidableEq (Fin n)] (hn : 3 ≤ n) (w : Finset (Fin n) → ℕ) (T : ℕ)
    (H : ∀ i j, i ≠ j → ∀ x, i ∉ x → j ∉ x →
      w x ≤ w (insert i (insert j x)) + T ∧ w (insert i (insert j x)) ≤ w x + T) :
    ∀ x y : Finset (Fin n), x.card % 2 = y.card % 2 → w x ≤ w y + n * T := by
  have red := RED w T H
  have key : ∀ (x y z : Finset (Fin n)) (a b : ℕ), z ⊆ x → z ⊆ y → (x \ z).card = 2 * a →
      (y \ z).card = 2 * b → a + b ≤ n → w x ≤ w y + n * T := by
    intro x y z a b hzx hzy ha hb hab
    obtain ⟨h1, -⟩ := red a x z hzx ha
    obtain ⟨-, h2⟩ := red b y z hzy hb
    have h3 : a * T + b * T ≤ n * T := by
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul_right T hab
    omega
  intro x y hpar
  have hcx : x.card ≤ n := le_of_le_of_eq (Finset.card_le_univ x) (Fintype.card_fin n)
  have hcy : y.card ≤ n := le_of_le_of_eq (Finset.card_le_univ y) (Fintype.card_fin n)
  by_cases hev : x.card % 2 = 0
  · exact key x y ∅ (x.card / 2) (y.card / 2) (Finset.empty_subset _) (Finset.empty_subset _)
      (by rw [Finset.sdiff_empty]; omega) (by rw [Finset.sdiff_empty]; omega) (by omega)
  · obtain ⟨a, ha⟩ : ∃ a, a ∈ x := Finset.card_pos.mp (by omega)
    obtain ⟨b, hb⟩ : ∃ b, b ∈ y := Finset.card_pos.mp (by omega)
    by_cases hint : ∃ c, c ∈ x ∧ c ∈ y
    · obtain ⟨c, hcx', hcy'⟩ := hint
      refine key x y {c} ((x.card - 1) / 2) ((y.card - 1) / 2) (Finset.singleton_subset_iff.mpr hcx')
        (Finset.singleton_subset_iff.mpr hcy') ?_ ?_ (by omega)
      · rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hcx']
        omega
      · rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hcy']
        omega
    · push Not at hint
      have hsum : x.card + y.card ≤ n := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr hint)]
        exact le_of_le_of_eq (Finset.card_le_univ _) (Fintype.card_fin n)
      have hab : a ≠ b := fun e => hint a ha (e ▸ hb)
      obtain ⟨l, hla, hlb⟩ := THIRD hn a b
      obtain ⟨p1, -⟩ := red ((x.card - 1) / 2) x {a} (Finset.singleton_subset_iff.mpr ha) (by
        rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem ha]
        omega)
      obtain ⟨-, p2⟩ := red ((y.card - 1) / 2) y {b} (Finset.singleton_subset_iff.mpr hb) (by
        rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hb]
        omega)
      have p3 := (H b l (Ne.symm hlb) {a} (by simp [Ne.symm hab]) (by simp [hla])).1
      have p4 := (H a l (Ne.symm hla) {b} (by simp [hab]) (by simp [hlb])).2
      have e3 : insert b (insert l ({a} : Finset (Fin n))) = insert a (insert l {b}) := by
        ext r
        simp only [Finset.mem_insert, Finset.mem_singleton]
        tauto
      rw [e3] at p3
      have h5 : ((x.card - 1) / 2) * T + ((y.card - 1) / 2) * T + T + T ≤ n * T := by
        have h6 : ((x.card - 1) / 2) * T + ((y.card - 1) / 2) * T + T + T =
            ((x.card - 1) / 2 + (y.card - 1) / 2 + 2) * T := by ring
        rw [h6]
        exact Nat.mul_le_mul_right T (by omega)
      omega

theorem DEL {n : ℕ} [DecidableEq (Fin n)] (e o : ℕ) (heo : e + o = 1) (x : Finset (Fin n)) (i : Fin n)
    (hi : i ∉ x) :
    (if (insert i x).card % 2 = 0 then e else o) + (if x.card % 2 = 0 then e else o) = 1 := by
  rw [pat_ins e o x i hi]
  split_ifs <;> omega

theorem Bclosed {n : ℕ} [DecidableEq (Fin n)] (B : Fin n → Fin n → Finset (Finset (Fin n)))
    (hB : ∀ i j x, x ∈ B i j ↔ i ∉ x ∧ j ∉ x) (i j l : Fin n) (hli : l ≠ i) (hlj : l ≠ j) :
    ∀ x ∈ B i j, tog l x ∈ B i j := by
  intro x hx
  rw [hB] at hx ⊢
  rw [tog_mem l x i (Ne.symm hli), tog_mem l x j (Ne.symm hlj)]
  exact hx

theorem SUBT {n : ℕ} [DecidableEq (Fin n)] (hn : 3 ≤ n) (k' : ℕ) (A : Fin n → Finset (Finset (Fin n)))
    (hA : ∀ i x, x ∈ A i ↔ i ∉ x) (B : Fin n → Fin n → Finset (Finset (Fin n)))
    (hB : ∀ i j x, x ∈ B i j ↔ i ∉ x ∧ j ∉ x) (w : Finset (Fin n) → ℕ) (hC : Crit n k' A B w)
    (e o : ℕ) (heo : e + o = 1)
    (N1 : ∀ i j, i ≠ j → ∀ x : Finset (Fin n), i ∉ x → j ∉ x → (if x.card % 2 = 0 then e else o) = 0 →
      min (w x) (w (insert i (insert j x))) + 2 ≤ w (insert i x) + w (insert j x))
    (N2 : ∀ i, k' + 3 * 2 ^ (n - 3) ≤ ∑ x ∈ A i, min (w x) (w (insert i x)))
    (N3 : ∀ x : Finset (Fin n), (if x.card % 2 = 0 then e else o) ≤ w x) :
    Crit n (k' - 2 ^ (n - 3)) A B (fun x => w x - (if x.card % 2 = 0 then e else o)) ∧
      ∑ x, (w x - (if x.card % 2 = 0 then e else o)) + 4 * 2 ^ (n - 3) = ∑ x, w x := by
  obtain ⟨p8, p4, p2⟩ := pow3 hn
  have l0 : Fin n := ⟨0, by omega⟩
  refine ⟨⟨fun i => ?_, fun i j hij => ?_⟩, ?_⟩
  · have hterm : ∀ x ∈ A i, min (w x) (w (insert i x)) ≤
        min (w x - (if x.card % 2 = 0 then e else o))
          (w (insert i x) - (if (insert i x).card % 2 = 0 then e else o)) + 1 := by
      intro x hx
      have hd := DEL e o heo x i ((hA i x).mp hx)
      omega
    have hs := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, cardA i (A i) (hA i), p4] at hs
    have h2 := N2 i
    show k' - 2 ^ (n - 3) ≤ ∑ x ∈ A i, min (w x - (if x.card % 2 = 0 then e else o))
      (w (insert i x) - (if (insert i x).card % 2 = 0 then e else o))
    omega
  · obtain ⟨l, hli, hlj⟩ := THIRD hn i j
    have hterm : ∀ x ∈ B i j,
        min (min (w x) (w (insert i (insert j x)))) (w (insert i x) + w (insert j x)) ≤
        min (min (w x - (if x.card % 2 = 0 then e else o))
          (w (insert i (insert j x)) - (if (insert i (insert j x)).card % 2 = 0 then e else o)))
          ((w (insert i x) - (if (insert i x).card % 2 = 0 then e else o)) +
            (w (insert j x) - (if (insert j x).card % 2 = 0 then e else o))) +
          (if x.card % 2 = 0 then e else o) := by
      intro x hx
      obtain ⟨hix, hjx⟩ := (hB i j x).mp hx
      have hji : i ∉ insert j x := by
        intro h
        rcases Finset.mem_insert.mp h with h' | h'
        · exact hij h'
        · exact hix h'
      have d1 := DEL e o heo x i hix
      have d2 := DEL e o heo x j hjx
      have d3 := DEL e o heo (insert j x) i hji
      have n1 := N1 i j hij x hix hjx
      have n3a := N3 x
      have n3b := N3 (insert i (insert j x))
      have n3c := N3 (insert i x)
      have n3d := N3 (insert j x)
      omega
    have hs := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib] at hs
    have hp := par_sum l (B i j) (Bclosed B hB i j l hli hlj) e o
    rw [cardB i j hij _ (hB i j), p2, heo] at hp
    have h2 := hC.2 i j hij
    show k' - 2 ^ (n - 3) ≤ ∑ x ∈ B i j, min (min (w x - (if x.card % 2 = 0 then e else o))
          (w (insert i (insert j x)) - (if (insert i (insert j x)).card % 2 = 0 then e else o)))
          ((w (insert i x) - (if (insert i x).card % 2 = 0 then e else o)) +
            (w (insert j x) - (if (insert j x).card % 2 = 0 then e else o)))
    omega
  · have hp := par_sum l0 Finset.univ (fun x _ => Finset.mem_univ _) e o
    rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin, p8, heo] at hp
    have hsum : ∑ x : Finset (Fin n), (w x - (if x.card % 2 = 0 then e else o)) +
        ∑ x : Finset (Fin n), (if x.card % 2 = 0 then e else o) = ∑ x, w x := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun x _ => Nat.sub_add_cancel (N3 x))
    omega

theorem BSTEP {n : ℕ} [DecidableEq (Fin n)] (hn : 3 ≤ n) (k' G : ℕ)
    (A : Fin n → Finset (Finset (Fin n))) (hA : ∀ i x, x ∈ A i ↔ i ∉ x)
    (B : Fin n → Fin n → Finset (Finset (Fin n))) (hB : ∀ i j x, x ∈ B i j ↔ i ∉ x ∧ j ∉ x)
    (w : Finset (Fin n) → ℕ) (hC : Crit n k' A B w) (hM : ∑ x, w x ≤ 4 * k' + G)
    (hT : 9 * 2 ^ (n - 3) + 4 * 2 ^ (n - 3) * (4 * (n * (3 * G)) + G) ≤ k') :
    ∃ w' : Finset (Fin n) → ℕ, Crit n (k' - 2 ^ (n - 3)) A B w' ∧
      ∑ x, w' x + 4 * 2 ^ (n - 3) = ∑ x, w x := by
  obtain ⟨p8, p4, p2⟩ := pow3 hn
  have hq : 0 < 2 ^ (n - 3) := Nat.two_pow_pos _
  have i0 : Fin n := ⟨0, by omega⟩
  obtain ⟨j0, hj0, -⟩ := THIRD hn i0 i0
  obtain ⟨l0, hl1, hl2⟩ := THIRD hn i0 j0
  have hall : ∀ i j, i ≠ j → ∀ x : Finset (Fin n), i ∉ x → j ∉ x →
      (w x ≤ w (insert i (insert j x)) + 3 * G ∧ w (insert i (insert j x)) ≤ w x + 3 * G) ∧
      min (w x) (w (insert i (insert j x))) ≤ w (insert i x) + w (insert j x) + G := by
    intro i j hij x hix hjx
    obtain ⟨l, hli, hlj⟩ := THIRD hn i j
    obtain ⟨c1, c2, c3⟩ := cubeS w k' i j l hij (Ne.symm hli) (Ne.symm hlj) (B i j) (B i l) (B j l)
      (hB i j) (hB i l) (hB j l) (hC.2 i j hij) (hC.2 i l (Ne.symm hli)) (hC.2 j l (Ne.symm hlj))
      x hix hjx
    omega
  have spread := SPREAD hn w (3 * G) (fun i j hij x hix hjx => (hall i j hij x hix hjx).1)
  obtain ⟨xe, hxe, hmine⟩ := Finset.exists_min_image
    (Finset.univ.filter (fun x : Finset (Fin n) => x.card % 2 = 0)) w ⟨∅, by simp⟩
  obtain ⟨xE, hxE, hmaxe⟩ := Finset.exists_max_image
    (Finset.univ.filter (fun x : Finset (Fin n) => x.card % 2 = 0)) w ⟨∅, by simp⟩
  obtain ⟨xo, hxo, hmino⟩ := Finset.exists_min_image
    (Finset.univ.filter (fun x : Finset (Fin n) => ¬ x.card % 2 = 0)) w ⟨{i0}, by simp⟩
  obtain ⟨xO, hxO, hmaxo⟩ := Finset.exists_max_image
    (Finset.univ.filter (fun x : Finset (Fin n) => ¬ x.card % 2 = 0)) w ⟨{i0}, by simp⟩
  have pe := (Finset.mem_filter.mp hxe).2
  have pE := (Finset.mem_filter.mp hxE).2
  have po := (Finset.mem_filter.mp hxo).2
  have pO := (Finset.mem_filter.mp hxO).2
  have hEv : ∀ x : Finset (Fin n), x.card % 2 = 0 → w xe ≤ w x ∧ w x ≤ w xE := fun x hx =>
    ⟨hmine x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩),
      hmaxe x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)⟩
  have hOd : ∀ x : Finset (Fin n), ¬ x.card % 2 = 0 → w xo ≤ w x ∧ w x ≤ w xO := fun x hx =>
    ⟨hmino x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩),
      hmaxo x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)⟩
  have sE : w xE ≤ w xe + n * (3 * G) := spread xE xe (by omega)
  have sO : w xO ≤ w xo + n * (3 * G) := spread xO xo (by omega)
  have hcard : ∀ (x : Finset (Fin n)) (i : Fin n), i ∉ x → (insert i x).card = x.card + 1 :=
    fun x i hi => Finset.card_insert_of_notMem hi
  have F1 : k' ≤ 2 ^ (n - 3) * (w xE + w xO) := by
    have h1 := hC.2 i0 j0 (Ne.symm hj0)
    have h2 : ∑ x ∈ B i0 j0, min (min (w x) (w (insert i0 (insert j0 x))))
        (w (insert i0 x) + w (insert j0 x)) ≤
        ∑ x ∈ B i0 j0, (if x.card % 2 = 0 then w xE else w xO) := by
      apply Finset.sum_le_sum
      intro x _
      refine ((Nat.min_le_left _ _).trans (Nat.min_le_left _ _)).trans ?_
      split_ifs with h
      · exact (hEv x h).2
      · exact (hOd x h).2
    have hp := par_sum l0 (B i0 j0) (Bclosed B hB i0 j0 l0 hl1 hl2) (w xE) (w xO)
    rw [cardB i0 j0 (Ne.symm hj0) _ (hB i0 j0), p2] at hp
    have e1 : 2 * 2 ^ (n - 3) * (w xE + w xO) = 2 * (2 ^ (n - 3) * (w xE + w xO)) := by ring
    omega
  have F2 : w xe ≤ 2 * w xO + G := by
    have h := (hall i0 j0 (Ne.symm hj0) ∅ (by simp) (by simp)).2
    have a1 := (hEv ∅ (by simp)).1
    have a2 := (hEv (insert i0 (insert j0 ∅)) (by
      rw [hcard _ _ (by simp [Ne.symm hj0]), hcard _ _ (by simp)]
      simp)).1
    have a3 := (hOd (insert i0 ∅) (by rw [hcard _ _ (by simp)]; simp)).2
    have a4 := (hOd (insert j0 ∅) (by rw [hcard _ _ (by simp)]; simp)).2
    omega
  have F3 : w xo ≤ 2 * w xE + G := by
    have h := (hall i0 j0 (Ne.symm hj0) {l0} (by simp [Ne.symm hl1]) (by simp [Ne.symm hl2])).2
    have a1 := (hOd {l0} (by simp)).1
    have a2 := (hOd (insert i0 (insert j0 {l0})) (by
      rw [hcard _ _ (by simp [Ne.symm hj0, Ne.symm hl1]), hcard _ _ (by simp [Ne.symm hl2])]
      simp)).1
    have a3 := (hEv (insert i0 {l0}) (by rw [hcard _ _ (by simp [Ne.symm hl1])]; simp)).2
    have a4 := (hEv (insert j0 {l0}) (by rw [hcard _ _ (by simp [Ne.symm hl2])]; simp)).2
    omega
  have e2 : 9 * 2 ^ (n - 3) + 4 * 2 ^ (n - 3) * (4 * (n * (3 * G)) + G) =
      9 * 2 ^ (n - 3) + 16 * (2 ^ (n - 3) * (n * (3 * G))) + 4 * (2 ^ (n - 3) * G) := by ring
  rw [e2] at hT
  have N2 : ∀ i, k' + 3 * 2 ^ (n - 3) ≤ ∑ x ∈ A i, min (w x) (w (insert i x)) := by
    intro i
    have hterm : ∀ x ∈ A i, min (w xe) (w xo) ≤ min (w x) (w (insert i x)) := by
      intro x hx
      have hc := hcard x i ((hA i x).mp hx)
      by_cases hp : x.card % 2 = 0
      · have b1 := (hEv x hp).1
        have b2 := (hOd (insert i x) (by omega)).1
        omega
      · have b1 := (hOd x hp).1
        have b2 := (hEv (insert i x) (by omega)).1
        omega
    have hs := Finset.sum_le_sum hterm
    rw [Finset.sum_const, smul_eq_mul, cardA i (A i) (hA i), p4] at hs
    have a1 : w xE + w xO ≤ 3 * min (w xe) (w xo) + 4 * (n * (3 * G)) + G := by omega
    have a2 := Nat.mul_le_mul_left (2 ^ (n - 3)) a1
    have e3 : 2 ^ (n - 3) * (3 * min (w xe) (w xo) + 4 * (n * (3 * G)) + G) =
        3 * (2 ^ (n - 3) * min (w xe) (w xo)) + 4 * (2 ^ (n - 3) * (n * (3 * G))) + 2 ^ (n - 3) * G := by
      ring
    have e4 : 4 * 2 ^ (n - 3) * min (w xe) (w xo) = 4 * (2 ^ (n - 3) * min (w xe) (w xo)) := by ring
    rw [e3] at a2
    rw [e4] at hs
    omega
  by_cases hc : w xO + 2 ≤ 2 * w xe
  · refine ⟨_, SUBT hn k' A hA B hB w hC 1 0 rfl ?_ N2 ?_⟩
    · intro i j hij x hix hjx hd
      have hp : ¬ x.card % 2 = 0 := by
        intro h
        simp [h] at hd
      have hji : i ∉ insert j x := by
        intro h
        rcases Finset.mem_insert.mp h with h' | h'
        · exact hij h'
        · exact hix h'
      have b0 := (hOd x hp).2
      have b1 := (hEv (insert i x) (by rw [hcard x i hix]; omega)).1
      have b2 := (hEv (insert j x) (by rw [hcard x j hjx]; omega)).1
      have b3 := Nat.min_le_left (w x) (w (insert i (insert j x)))
      omega
    · intro x
      split_ifs with h
      · have := (hEv x h).1
        omega
      · exact Nat.zero_le _
  · have hc2 : w xE + 2 ≤ 2 * w xo := by
      by_contra hno
      have a1 : w xE + w xO ≤ 4 * (n * (3 * G)) + 2 := by omega
      have a2 := Nat.mul_le_mul_left (2 ^ (n - 3)) a1
      have e3 : 2 ^ (n - 3) * (4 * (n * (3 * G)) + 2) = 4 * (2 ^ (n - 3) * (n * (3 * G))) + 2 * 2 ^ (n - 3) := by
        ring
      rw [e3] at a2
      omega
    refine ⟨_, SUBT hn k' A hA B hB w hC 0 1 rfl ?_ N2 ?_⟩
    · intro i j hij x hix hjx hd
      have hp : x.card % 2 = 0 := by
        by_contra h
        simp [h] at hd
      have b0 := (hEv x hp).2
      have b1 := (hOd (insert i x) (by rw [hcard x i hix]; omega)).1
      have b2 := (hOd (insert j x) (by rw [hcard x j hjx]; omega)).1
      have b3 := Nat.min_le_left (w x) (w (insert i (insert j x)))
      omega
    · intro x
      split_ifs with h
      · exact Nat.zero_le _
      · have := (hOd x h).1
        omega

theorem KB (p n C : ℕ) (hC : 2 * C = n * (n - 1)) (key : 192 * n + 16 ≤ 48 * (n * (n - 1))) :
    9 * (p + 1) + 4 * (p + 1) * (4 * (n * (3 * (4 * p))) + 4 * p) ≤
      4 * (p + 1) * (3 * (8 * (p + 1)) * C + 4) + (p + 1) := by
  have h1 : (p + 1) * p * (192 * n + 16) ≤ (p + 1) * (p + 1) * (48 * (n * (n - 1))) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_succ p)) key
  have el : 9 * (p + 1) + 4 * (p + 1) * (4 * (n * (3 * (4 * p))) + 4 * p) =
      9 * (p + 1) + (p + 1) * p * (192 * n + 16) := by ring
  have er : 4 * (p + 1) * (3 * (8 * (p + 1)) * C + 4) + (p + 1) =
      (p + 1) * (p + 1) * (48 * (2 * C)) + 17 * (p + 1) := by ring
  rw [el, er, hC]
  omega

theorem KBOUND {n : ℕ} (hn : 3 ≤ n) :
    9 * 2 ^ (n - 3) + 4 * 2 ^ (n - 3) * (4 * (n * (3 * (4 * (2 ^ (n - 3) - 1)))) + 4 * (2 ^ (n - 3) - 1)) ≤
      2 ^ (n - 1) * (3 * 2 ^ n * n.choose 2 + 4) + 2 ^ (n - 3) := by
  by_cases h6 : 6 ≤ n
  · obtain ⟨p8, p4, p2⟩ := pow3 hn
    obtain ⟨p, hp⟩ : ∃ p, 2 ^ (n - 3) = p + 1 :=
      ⟨2 ^ (n - 3) - 1, by have := Nat.two_pow_pos (n - 3); omega⟩
    have hC : 2 * n.choose 2 = n * (n - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
    have key : 192 * n + 16 ≤ 48 * (n * (n - 1)) := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
      have e : m + 6 - 1 = m + 5 := by omega
      rw [e]
      nlinarith
    rw [p4, p8, hp, Nat.add_sub_cancel]
    exact KB p n (n.choose 2) hC key
  · have h5 : n = 3 ∨ n = 4 ∨ n = 5 := by omega
    rcases h5 with rfl | rfl | rfl <;> decide

theorem PER {n : ℕ} [DecidableEq (Fin n)] (hn : 3 ≤ n) (A : Fin n → Finset (Finset (Fin n)))
    (hA : ∀ i x, x ∈ A i ↔ i ∉ x) (B : Fin n → Fin n → Finset (Finset (Fin n)))
    (hB : ∀ i j x, x ∈ B i j ↔ i ∉ x ∧ j ∉ x) :
    ∃ F : ℕ → ℕ,
      (∀ k : ℕ, 0 < k → (∃ w : Finset (Fin n) → ℕ, Crit n k A B w ∧ (∑ x, w x) = F k) ∧
        ∀ w : Finset (Fin n) → ℕ, Crit n k A B w → F k ≤ ∑ x, w x) ∧
      (∀ k : ℕ, 2 ^ (n - 1) * (3 * 2 ^ n * (n.choose 2) + 4) ≤ k →
        F (k + 2 ^ (n - 3)) = F k + 4 * 2 ^ (n - 3)) ∧
      (∀ t : ℕ, 0 < t → ((∃ N : ℕ, ∀ k : ℕ, N ≤ k → F (k + t) = F k + 4 * t) ↔ 2 ^ (n - 3) ∣ t)) := by
  classical
  have hex : ∀ k, ∃ m, 0 < k → ((∃ w : Finset (Fin n) → ℕ, Crit n k A B w ∧ (∑ x, w x) = m) ∧
      ∀ w : Finset (Fin n) → ℕ, Crit n k A B w → m ≤ ∑ x, w x) := by
    intro k
    have hne : ∃ m, ∃ w : Finset (Fin n) → ℕ, Crit n k A B w ∧ (∑ x, w x) = m :=
      ⟨_, fun _ => k, Crit_const k A hA B hB, rfl⟩
    exact ⟨Nat.find hne, fun _ => ⟨Nat.find_spec hne, fun w hw => Nat.find_min' hne ⟨w, hw, rfl⟩⟩⟩
  choose F hF using hex
  have hq : 0 < 2 ^ (n - 3) := Nat.two_pow_pos _
  have hkb := KBOUND hn
  have LB : ∀ k, 0 < k → 4 * k ≤ F k := by
    intro k hk
    obtain ⟨w, hw, hm⟩ := (hF k hk).1
    rw [← hm]
    exact ((main k hk A hA B hB).2 hn).1 w hw
  have Z : ∀ k, 0 < k → (F k = 4 * k ↔ 2 ^ (n - 3) ∣ k ∧ 2 * 2 ^ (n - 3) ≤ k) := by
    intro k hk
    have h3 := ((main k hk A hA B hB).2 hn).2.2
    constructor
    · intro h
      obtain ⟨w, hw, hm⟩ := (hF k hk).1
      exact h3.mp ⟨w, hw, hm.trans h⟩
    · intro h
      obtain ⟨w, hw, hm⟩ := h3.mpr h
      have h4 := (hF k hk).2 w hw
      have h5 := LB k hk
      omega
  have SUB2 : ∀ k, 0 < k → F (k + 2 * 2 ^ (n - 3)) ≤ F k + 8 * 2 ^ (n - 3) := by
    intro k hk
    obtain ⟨w, hw, hm⟩ := (hF k hk).1
    obtain ⟨w0, hw0, hm0⟩ := ((main (2 * 2 ^ (n - 3)) (by omega) A hA B hB).2 hn).2.2.mpr
      ⟨Dvd.intro_left 2 rfl, Nat.le_refl _⟩
    have h4 := (hF (k + 2 * 2 ^ (n - 3)) (by omega)).2 _ (Crit_add hw hw0)
    rw [Finset.sum_add_distrib, hm, hm0] at h4
    omega
  have GB : ∀ k, 2 * 2 ^ (n - 3) ≤ k → F k ≤ 4 * k + 4 * (2 ^ (n - 3) - 1) := by
    intro k hk
    have hdm := Nat.div_add_mod (k + 2 ^ (n - 3) - 1) (2 ^ (n - 3))
    have hmod := Nat.mod_lt (k + 2 ^ (n - 3) - 1) hq
    obtain ⟨m, hm⟩ : ∃ m, m = (k + 2 ^ (n - 3) - 1) / 2 ^ (n - 3) := ⟨_, rfl⟩
    rw [← hm] at hdm
    have hm2 : 2 ≤ m := by
      rw [hm]
      exact (Nat.le_div_iff_mul_le hq).mpr (by omega)
    have h2m : 2 * 2 ^ (n - 3) ≤ 2 ^ (n - 3) * m :=
      calc 2 * 2 ^ (n - 3) = 2 ^ (n - 3) * 2 := Nat.mul_comm _ _
        _ ≤ 2 ^ (n - 3) * m := Nat.mul_le_mul_left _ hm2
    obtain ⟨w0, hw0, hm0⟩ := ((main (2 ^ (n - 3) * m) (by omega) A hA B hB).2 hn).2.2.mpr
      ⟨Dvd.intro m rfl, h2m⟩
    have h4 := (hF k (by omega)).2 w0 (Crit_mono hw0 (by omega))
    omega
  have BST : ∀ k, 2 ^ (n - 1) * (3 * 2 ^ n * (n.choose 2) + 4) ≤ k →
      F k + 4 * 2 ^ (n - 3) ≤ F (k + 2 ^ (n - 3)) := by
    intro k hk
    obtain ⟨w, hw, hm⟩ := (hF (k + 2 ^ (n - 3)) (by omega)).1
    have hG := GB (k + 2 ^ (n - 3)) (by omega)
    obtain ⟨w', hw', hm'⟩ := BSTEP hn (k + 2 ^ (n - 3)) (4 * (2 ^ (n - 3) - 1)) A hA B hB w hw
      (by rw [hm]; exact hG) (hkb.trans (by omega))
    rw [Nat.add_sub_cancel] at hw'
    have h4 := (hF k (by omega)).2 w' hw'
    omega
  have PERIOD : ∀ k, 2 ^ (n - 1) * (3 * 2 ^ n * (n.choose 2) + 4) ≤ k →
      F (k + 2 ^ (n - 3)) = F k + 4 * 2 ^ (n - 3) := by
    intro k hk
    have b1 := BST k hk
    have b2 := BST (k + 2 ^ (n - 3)) (by omega)
    have s := SUB2 k (by omega)
    have e : k + 2 ^ (n - 3) + 2 ^ (n - 3) = k + 2 * 2 ^ (n - 3) := by ring
    rw [e] at b2
    omega
  refine ⟨F, hF, PERIOD, ?_⟩
  intro t ht
  constructor
  · rintro ⟨N, hN⟩
    have hk0 : 0 < 2 ^ (n - 3) * (N + 2) := Nat.mul_pos hq (by omega)
    have hkN : N ≤ 2 ^ (n - 3) * (N + 2) :=
      calc N ≤ 1 * (N + 2) := by omega
        _ ≤ 2 ^ (n - 3) * (N + 2) := Nat.mul_le_mul_right _ hq
    have h2 : 2 * 2 ^ (n - 3) ≤ 2 ^ (n - 3) * (N + 2) :=
      calc 2 * 2 ^ (n - 3) = 2 ^ (n - 3) * 2 := Nat.mul_comm _ _
        _ ≤ 2 ^ (n - 3) * (N + 2) := Nat.mul_le_mul_left _ (by omega)
    have z1 := (Z _ hk0).mpr ⟨Dvd.intro (N + 2) rfl, h2⟩
    have h := hN _ hkN
    have z2 := (Z (2 ^ (n - 3) * (N + 2) + t) (by omega)).mp (by rw [h, z1]; ring)
    exact (Nat.dvd_add_right (Dvd.intro (N + 2) rfl)).mp z2.1
  · rintro ⟨s, rfl⟩
    refine ⟨2 ^ (n - 1) * (3 * 2 ^ n * (n.choose 2) + 4), fun k hk => ?_⟩
    have hind : ∀ s : ℕ, ∀ k, 2 ^ (n - 1) * (3 * 2 ^ n * (n.choose 2) + 4) ≤ k →
        F (k + 2 ^ (n - 3) * s) = F k + 4 * (2 ^ (n - 3) * s) := by
      intro s
      induction s with
      | zero =>
        intro k _
        simp
      | succ s ih =>
        intro k hk
        have e : k + 2 ^ (n - 3) * (s + 1) = (k + 2 ^ (n - 3) * s) + 2 ^ (n - 3) := by ring
        rw [e, PERIOD _ (hk.trans (Nat.le_add_right _ _)), ih k hk]
        ring
    exact hind s k hk

end PEqualNP.Outside.L_meta_60886

theorem PEqualNP.Outside.L_meta_60886 :
letI : ∀ q : Prop, Decidable q := Classical.propDecidable
let accepts := fun (n : Nat) (live : Finset (Fin n) → Prop) (S : Finset (Fin n)) (p : Nat) =>
  let W := Finset (Fin n)
  let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
  let neg := fun (i : Fin n) (x : W) => !(bit i x)
  let raw : Finset (W → Bool) := {fun _ => false, fun _ => true} ∪ Finset.univ.image bit
  let L := (raw ∪ S.image neg).toList
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
    (∀ g ∈ C.gates, g.op = .not → g.inputs.length = 1) ∧ PEqualNP.NotBracket.notCount C ≤ 1 ∧
    C.size ≤ p ∧ C.output < L.length+C.size ∧ ∀ i : Fin n, ∃ j < L.length+C.size,
      ∀ x : W, live x → (C.wires (L.map (fun f => f x))).getD j false = neg i x
let keeps := fun (n u : Nat) (w : Finset (Fin n) → Nat) =>
  ∀ lost : Finset (Fin n) → Nat, (∀ x, lost x ≤ w x) → (∑ x, lost x) ≤ u →
    ∀ (S : Finset (Fin n)) (p : Nat),
      accepts n (fun x => lost x < w x) S p ↔ accepts n (fun _ => True) S p
∀ n : Nat, 3 ≤ n →
  let W := Finset (Fin n)
  let q := 2^(n-3)
  let K := 2^(n-1) * (3*2^n*(n.choose 2)+4)
  ∃ F : Nat → Nat,
    (∀ k : Nat, 0 < k →
      (∃ w : W → Nat, keeps n (k-1) w ∧ (∑ x, w x) = F k) ∧
      ∀ w : W → Nat, keeps n (k-1) w → F k ≤ ∑ x, w x) ∧
    (∀ k : Nat, K ≤ k → F (k+q) = F k + 4*q) ∧
    (∀ t : Nat, 0 < t → ((∃ N : Nat, ∀ k : Nat, N ≤ k →
      F (k+t) = F k + 4*t) ↔ q ∣ t)) := by
  intro accepts keeps n hn
  dsimp only
  have key : ∀ S : Finset (Fin n), ∃ L : List (Finset (Fin n) → Bool),
      PEqualNP.Outside.L_meta_60886.IsIn n S L ∧
      ∀ (live : Finset (Fin n) → Prop) (p : ℕ),
        (accepts n live S p ↔ PEqualNP.Outside.L_meta_60886.Acc n L live p) := by
    intro S
    refine ⟨(letI : ∀ q : Prop, Decidable q := Classical.propDecidable
      ((({fun _ => false, fun _ => true} : Finset (Finset (Fin n) → Bool)) ∪
        Finset.univ.image (fun (i : Fin n) (x : Finset (Fin n)) => decide (i ∈ x))) ∪
        S.image (fun (i : Fin n) (x : Finset (Fin n)) => !decide (i ∈ x))).toList),
      ?h1, fun live p => ⟨?h2, ?h3⟩⟩
    case h2 =>
      rintro ⟨C, h1, h2, h3, h4, h5, h6, h7⟩
      refine ⟨C, h1, h2, h3, h4, h5, h6, fun i => ?_⟩
      obtain ⟨j, hj, hv⟩ := h7 i
      refine ⟨j, hj, fun x hx => ?_⟩
      rw [hv x hx]
      simp
    case h3 =>
      rintro ⟨C, h1, h2, h3, h4, h5, h6, h7⟩
      refine ⟨C, h1, h2, h3, h4, h5, h6, fun i => ?_⟩
      obtain ⟨j, hj, hv⟩ := h7 i
      refine ⟨j, hj, fun x hx => ?_⟩
      have hvx := hv x hx
      rw [Bool.eq_iff_iff, hvx]
      simp
    case h1 =>
      let _ : ∀ q : Prop, Decidable q := Classical.propDecidable
      refine ⟨?_, ⟨fun _ => false, Finset.mem_toList.mpr (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_insert_self _ _))), fun _ => rfl⟩,
        ⟨fun _ => true, Finset.mem_toList.mpr (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))), fun _ => rfl⟩, ?_, ?_⟩
      · intro f hf
        simp only [Finset.mem_toList, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_image, Finset.mem_univ, true_and] at hf
        rcases hf with ((rfl | rfl) | ⟨i, rfl⟩) | ⟨i, hi, rfl⟩
        · exact Or.inl (fun _ => rfl)
        · exact Or.inr (Or.inl (fun _ => rfl))
        · exact Or.inr (Or.inr (Or.inl ⟨i, fun x => by simp⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨i, hi, fun x => by simp⟩))
      · intro i
        exact ⟨_, Finset.mem_toList.mpr (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ i)))), fun x => by simp⟩
      · intro i hi
        exact ⟨_, Finset.mem_toList.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)),
          fun x => by simp⟩
  choose Lf hLf hacc using key
  have hk2 : ∀ (w : Finset (Fin n) → ℕ) (u : ℕ), keeps n u w ↔
      ∀ lost : Finset (Fin n) → ℕ, (∀ x, lost x ≤ w x) → (∑ x, lost x) ≤ u →
        ∀ (S : Finset (Fin n)) (p : ℕ),
          (PEqualNP.Outside.L_meta_60886.Acc n (Lf S) (fun x => lost x < w x) p ↔
            PEqualNP.Outside.L_meta_60886.Acc n (Lf S) (fun _ => True) p) := by
    intro w u
    constructor
    · intro h lost h1 h2 S p
      rw [← hacc S, ← hacc S]
      exact h lost h1 h2 S p
    · intro h lost h1 h2 S p
      rw [hacc S, hacc S]
      exact h lost h1 h2 S p
  obtain ⟨A, hA⟩ : ∃ A : Fin n → Finset (Finset (Fin n)), A =
      (letI : ∀ q : Prop, Decidable q := Classical.propDecidable
       fun (i : Fin n) => Finset.univ.filter (fun x : Finset (Fin n) => i ∉ x)) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Fin n → Fin n → Finset (Finset (Fin n)), B =
      (letI : ∀ q : Prop, Decidable q := Classical.propDecidable
       fun (i j : Fin n) => Finset.univ.filter (fun x : Finset (Fin n) => i ∉ x ∧ j ∉ x)) := ⟨_, rfl⟩
  have hAm : ∀ i x, x ∈ A i ↔ i ∉ x := by
    intro i x
    rw [hA]
    simp
  have hBm : ∀ i j x, x ∈ B i j ↔ i ∉ x ∧ j ∉ x := by
    intro i j x
    rw [hB]
    simp
  have hcrit : ∀ k : ℕ, 0 < k → ∀ w : Finset (Fin n) → ℕ, keeps n (k - 1) w ↔
      @PEqualNP.Outside.L_meta_60886.Crit n (fun a b => Classical.propDecidable (a = b)) k A B w := by
    intro k hk w
    rw [hk2 w (k - 1), @PEqualNP.Outside.L_meta_60886.part2 n (fun a b => Classical.propDecidable (a = b))
      Lf hLf w (k - 1) A hAm B hBm]
    unfold PEqualNP.Outside.L_meta_60886.Crit
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun i => by have := h1 i; omega, fun i j hij => by have := h2 i j hij; omega⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun i => by have := h1 i; omega, fun i j hij => by have := h2 i j hij; omega⟩
  obtain ⟨F, h1, h2, h3⟩ := @PEqualNP.Outside.L_meta_60886.PER n
    (fun a b => Classical.propDecidable (a = b)) hn A hAm B hBm
  refine ⟨F, ?_, h2, h3⟩
  intro k hk
  simp only [hcrit k hk]
  exact h1 k hk
