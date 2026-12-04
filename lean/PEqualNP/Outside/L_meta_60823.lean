import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_60823_aux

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

theorem tog_self {n : ℕ} (i : Fin n) (x : Finset (Fin n)) : i ∈ tog i x ↔ i ∉ x := by
  by_cases h : i ∈ x <;> simp [tog, h]

def hit {n : ℕ} (V : Finset (Finset (Fin n))) (i : Fin n) :=
  V.filter (fun x => tog i x ∈ V)

theorem hit_mem {n : ℕ} (V : Finset (Finset (Fin n))) (i : Fin n) (x : Finset (Fin n)) :
    x ∈ hit V i ↔ x ∈ V ∧ tog i x ∈ V := Finset.mem_filter

theorem split_axis {n : ℕ} (V : Finset (Finset (Fin n))) (i j : Fin n) (h : i ≠ j) :
    (hit V j).card = (hit (V.filter (i ∈ ·)) j).card + (hit (V.filter (i ∉ ·)) j).card := by
  have e (b : Prop) [Decidable b] :
      hit (V.filter (fun x => (i ∈ x ↔ b))) j = (hit V j).filter (fun x => (i ∈ x ↔ b)) := by
    ext x
    simp only [hit_mem, Finset.mem_filter, tog_mem j x i h]
    tauto
  have h1 := e True
  have h2 := e False
  simp at h1 h2
  rw [h1, h2, Finset.card_filter_add_card_filter_not]

theorem hit_cut {n : ℕ} (V : Finset (Finset (Fin n))) (i : Fin n) :
    (hit V i).card ≤ 2 * min (V.filter (i ∈ ·)).card (V.filter (i ∉ ·)).card := by
  let T := hit V i
  have he : (T.filter (i ∈ ·)).card = (T.filter (i ∉ ·)).card := by
    apply Finset.card_bij' (fun x _ => tog i x) (fun x _ => tog i x)
    · intro x hx
      simp only [T, Finset.mem_filter, hit_mem, tog_self, tog_tog] at *
      tauto
    · intro x hx
      simp only [T, Finset.mem_filter, hit_mem, tog_self, tog_tog] at *
      tauto
    · exact fun _ _ => tog_tog _ _
    · exact fun _ _ => tog_tog _ _
  have hb (p : Finset (Fin n) → Prop) [DecidablePred p] : (T.filter p).card ≤ (V.filter p).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
  have h1 := hb (i ∈ ·)
  have h2 := hb (i ∉ ·)
  have ht := @Finset.card_filter_add_card_filter_not _ T (i ∈ ·) _ _
  change T.card ≤ _
  omega

theorem lg_mono {a b : ℕ} (h : a ≤ b) : a.log2 ≤ b.log2 := by
  simp only [Nat.log2_eq_log_two]
  exact Nat.log_mono_right h

theorem budget_split (a b : ℕ) :
    2 * a * a.log2 + 2 * b * b.log2 + 2 * min a b ≤ 2 * (a+b) * (a+b).log2 := by
  wlog h : a ≤ b generalizing a b
  · simpa [Nat.add_comm, Nat.min_comm, Nat.add_left_comm] using this b a (by omega)
  rw [Nat.min_eq_left h]
  by_cases ha : a = 0
  · simp [ha]
  have hl := lg_mono (show 2*a ≤ a+b by omega)
  rw [Nat.log2_two_mul ha] at hl
  have h1 := Nat.mul_le_mul_left (2*a) hl
  have h2 := Nat.mul_le_mul_left (2*b) (lg_mono (show b ≤ a+b by omega))
  nlinarith only [h1, h2]

theorem edge_total {n : ℕ} (V : Finset (Finset (Fin n))) :
    ∑ i, (hit V i).card ≤ 2 * V.card * V.card.log2 := by
  classical
  by_cases h : ∃ i, (hit V i).Nonempty
  · obtain ⟨i, x, hx⟩ := h
    let A := V.filter (i ∈ ·)
    let B := V.filter (i ∉ ·)
    have hab : A.card + B.card = V.card := Finset.card_filter_add_card_filter_not _
    have hx' := (hit_mem _ _ _).mp hx
    have hp : A.Nonempty ∧ B.Nonempty := by
      by_cases hi : i ∈ x
      · exact ⟨⟨x, Finset.mem_filter.mpr ⟨hx'.1, hi⟩⟩,
          ⟨_, Finset.mem_filter.mpr ⟨hx'.2, fun e => (tog_self i x).mp e hi⟩⟩⟩
      · exact ⟨⟨_, Finset.mem_filter.mpr ⟨hx'.2, (tog_self i x).mpr hi⟩⟩,
          ⟨x, Finset.mem_filter.mpr ⟨hx'.1, hi⟩⟩⟩
    have ha := hp.1.card_pos
    have hb := hp.2.card_pos
    have hA := edge_total A
    have hB := edge_total B
    have cmp : ∀ j, (hit V j).card ≤ (hit A j).card + (hit B j).card +
        (if i = j then 2 * min A.card B.card else 0) := by
      intro j
      by_cases he : i = j
      · subst j
        simp only [ite_true]
        exact (hit_cut _ _).trans (Nat.le_add_left _ _)
      · simp only [he, ↓reduceIte, Nat.add_zero]
        exact (split_axis V i j he).le
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => cmp j)
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hsum
    have ht := budget_split A.card B.card
    rw [hab] at ht
    omega
  · push Not at h
    simp_all
termination_by V.card
decreasing_by
  all_goals dsimp [A, B] at *; omega

def dirs {n : ℕ} (V : Finset (Finset (Fin n))) (x : Finset (Fin n)) :=
  Finset.univ.filter (fun i => tog i x ∈ V)

def nb {n : ℕ} (V : Finset (Finset (Fin n))) (x : Finset (Fin n)) :=
  (dirs V x).image (fun i => tog i x)

theorem tog_inj {n : ℕ} (x : Finset (Fin n)) : Function.Injective (fun i => tog i x) := by
  intro i j e
  by_contra h
  change tog i x = tog j x at e
  have hh := tog_self i x
  rw [e, tog_mem j x i h] at hh
  tauto

theorem nb_sub {n : ℕ} (V : Finset (Finset (Fin n))) (x : Finset (Fin n)) :
    nb V x ⊆ V := by
  intro y hy
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
  exact (Finset.mem_filter.mp hi).2

theorem common {n : ℕ} (V : Finset (Finset (Fin n))) {x y : Finset (Fin n)} (hne : x ≠ y) :
    (nb V x ∩ nb V y).card ≤ 2 := by
  obtain ⟨k, hk⟩ : ∃ k, ¬ (k ∈ x ↔ k ∈ y) := by
    by_contra! hh
    exact hne (Finset.ext hh)
  apply (Finset.card_le_card (t := {tog k x, tog k y}) _).trans Finset.card_le_two
  intro z hz
  obtain ⟨hx, hy⟩ := Finset.mem_inter.mp hz
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hy
  by_cases h : k = i
  · simp [h, hi]
  by_cases h' : k = j
  · simp [h', hj]
  exfalso
  apply hk
  rw [← tog_mem i x k h, ← tog_mem j y k h', hi, hj]

theorem incidence {n : ℕ} (V H : Finset (Finset (Fin n))) :
    ∑ x ∈ H, (dirs V x).card ≤ (H.biUnion (nb V)).card + H.card * H.card := by
  classical
  have hc (x : Finset (Fin n)) : (dirs V x).card = (nb V x).card :=
    (Finset.card_image_of_injective _ (tog_inj x)).symm
  induction H using Finset.induction_on with
  | empty => simp
  | @insert x H hx ih =>
    have hs : nb V x ∩ H.biUnion (nb V) ⊆ H.biUnion (fun y => nb V x ∩ nb V y) := by
      intro z hz
      obtain ⟨hz1, hz2⟩ := Finset.mem_inter.mp hz
      obtain ⟨y, hy, hzy⟩ := Finset.mem_biUnion.mp hz2
      exact Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_inter.mpr ⟨hz1, hzy⟩⟩
    have hi := (Finset.card_le_card hs).trans Finset.card_biUnion_le
    have ht := Finset.sum_le_card_nsmul H (fun y => (nb V x ∩ nb V y).card) 2
      (fun y hy => common _ (fun h => hx (h ▸ hy)))
    have hu := Finset.card_union_add_card_inter (nb V x) (H.biUnion (nb V))
    rw [Finset.sum_insert hx, Finset.biUnion_insert, Finset.card_insert_of_notMem hx, hc x]
    simp only [nsmul_eq_mul] at ht
    nlinarith only [ih, hi, ht, hu]

theorem inc_bound {n : ℕ} (V H : Finset (Finset (Fin n))) :
    ∑ x ∈ H, (dirs V x).card ≤ V.card + H.card * H.card :=
  (incidence _ _).trans (Nat.add_le_add_right (Finset.card_le_card
    (Finset.biUnion_subset.mpr (fun x _ => nb_sub V x))) _)

def large {n : ℕ} (V : Finset (Finset (Fin n))) (D : ℕ) :=
  V.filter (fun x => D < (dirs V x).card)

theorem large_card {n : ℕ} (V : Finset (Finset (Fin n))) (K D : ℕ) (h : V.card + K*K < K*D) :
    (large V D).card ≤ K := by
  by_contra! hn
  obtain ⟨S, hs, hk⟩ := Finset.exists_subset_card_eq hn.le
  have hb := Finset.sum_le_sum (s := S) (f := fun _ => D)
    (fun x hx => Nat.le_of_lt (Finset.mem_filter.mp (hs hx)).2)
  simp only [Finset.sum_const, nsmul_eq_mul, hk] at hb
  have hc := inc_bound V S
  rw [hk] at hc
  exact (Nat.not_lt.mpr (hb.trans hc)) h

def active {n : ℕ} (V H : Finset (Finset (Fin n))) (i : Fin n) :=
  H.filter (fun x => tog i x ∈ V)

def sep {n : ℕ} (V : Finset (Finset (Fin n))) :=
  ∀ i j : Fin n, i ≠ j → ∃ x ∈ V, tog i x ∈ V ∧ tog j x ∈ V ∧ ¬ (i ∈ x ↔ j ∈ x)

def agrees {n : ℕ} (V H U : Finset (Finset (Fin n))) (i : Fin n) :=
  ∀ x ∈ active V H i, x ∈ U ↔ i ∈ x

open Classical in
theorem count_agrees {n : ℕ} (V H : Finset (Finset (Fin n))) (i : Fin n) : 
    2^(H.card - (active V H i).card) ≤ (H.powerset.filter (fun U => agrees V H U i)).card := by
  classical
  let T := active V H i
  let P := T.filter (i ∈ ·)
  have ht : T ⊆ H := Finset.filter_subset _ _
  have hp : P ⊆ T := Finset.filter_subset _ _
  rw [← Finset.card_sdiff_of_subset ht, ← Finset.card_powerset]
  apply Finset.card_le_card_of_injOn (fun a => a ∪ P)
  · intro a ha
    have hsub := Finset.mem_powerset.mp ha
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.union_subset
      (hsub.trans Finset.sdiff_subset) (hp.trans ht)), ?_⟩
    intro x hx
    have hh : x ∉ a := fun h => (Finset.mem_sdiff.mp (hsub h)).2 hx
    simp [hh, P, show x ∈ T from hx]
  · intro a ha b hb he
    have hsa := Finset.mem_powerset.mp ha
    have hsb := Finset.mem_powerset.mp hb
    change a ∪ P = b ∪ P at he
    ext x
    by_cases hh : x ∈ T
    · exact ⟨fun h => False.elim ((Finset.mem_sdiff.mp (hsa h)).2 hh),
        fun h => False.elim ((Finset.mem_sdiff.mp (hsb h)).2 hh)⟩
    · have hp' : x ∉ P := fun h => hh (hp h)
      simpa [hp'] using (Finset.ext_iff.mp he x)

theorem survivors {n : ℕ} (V U : Finset (Finset (Fin n))) (D J : ℕ) (hs : sep V)
    (S : Finset (Fin n)) (ha : ∀ i ∈ S, agrees V (large V D) U i)
    (hj : ∀ i ∈ S, (hit V i).card ≤ J) : S.card ≤ 1 + J*D := by
  classical
  by_cases he : S.Nonempty
  · obtain ⟨i, hi⟩ := he
    let T := (hit V i).filter (fun x => x ∉ large V D)
    have hsub : S ⊆ insert i (T.biUnion (dirs V)) := by
      intro j hjs
      by_cases e : j = i
      · simp [e]
      obtain ⟨x, hx, hix, hjx, hne⟩ := hs i j (Ne.symm e)
      have hn : x ∉ large V D := by
        intro hl
        exact hne (((ha i hi x (Finset.mem_filter.mpr ⟨hl, hix⟩)).symm).trans
          (ha j hjs x (Finset.mem_filter.mpr ⟨hl, hjx⟩)))
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨x,
        Finset.mem_filter.mpr ⟨(hit_mem _ _ _).mpr ⟨hx, hix⟩, hn⟩, Finset.mem_filter.mpr ⟨by simp, hjx⟩⟩)
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    have h2 := @Finset.card_biUnion_le _ _ _ T (dirs V)
    have h3 := Finset.sum_le_card_nsmul T (fun x => (dirs V x).card) D (by
      intro x hx
      obtain ⟨ht, hn⟩ := Finset.mem_filter.mp hx
      exact Nat.le_of_not_gt fun h => hn (Finset.mem_filter.mpr ⟨((hit_mem _ _ _).mp ht).1, h⟩))
    have h4 := Nat.mul_le_mul_right D ((Finset.card_le_card (Finset.filter_subset _ _)).trans (hj i hi) :
      T.card ≤ J)
    simp only [nsmul_eq_mul] at h3
    exact h1.trans (by simpa [Nat.add_comm] using Nat.add_le_add_right (h2.trans (h3.trans h4)) 1)
  · simp [Finset.not_nonempty_iff_eq_empty.mp he]

theorem count_good {n : ℕ} (V : Finset (Finset (Fin n))) (D J h : ℕ) (hs : sep V)
    (G : Finset (Fin n)) (hc : ∀ i ∈ G, (active V (large V D) i).card ≤ h)
    (hj : ∀ i ∈ G, (hit V i).card ≤ J) : G.card ≤ (1 + J*D)*2^h := by
  classical
  let H := large V D
  have cb (i) (hi : i ∈ G) : 2^H.card ≤
      ((H.powerset.filter (fun U => agrees V H U i)).card)*2^h := by
    have hle : (active V H i).card ≤ H.card := Finset.card_le_card (Finset.filter_subset _ _)
    calc
      _ = 2^(H.card - (active V H i).card) * 2^(active V H i).card := by rw [← pow_add, Nat.sub_add_cancel hle]
      _ ≤ _ := Nat.mul_le_mul (count_agrees V H i) (Nat.pow_le_pow_right (by decide) (hc i hi))
  have hb (U : Finset (Finset (Fin n))) : (G.filter (agrees V H U)).card ≤ 1 + J*D :=
    survivors V U D J hs _ (fun _ hi => (Finset.mem_filter.mp hi).2)
      (fun i hi => hj i (Finset.mem_filter.mp hi).1)
  have ht := Finset.sum_le_sum (fun i hi => cb i hi)
  simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul] at ht
  have flip : (∑ i ∈ G, (H.powerset.filter (fun U => agrees V H U i)).card) =
      ∑ U ∈ H.powerset, (G.filter (agrees V H U)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  rw [flip] at ht
  have hb' := Finset.sum_le_card_nsmul H.powerset _ _ (fun U _ => hb U)
  simp only [Finset.card_powerset, nsmul_eq_mul] at hb'
  have hf := ht.trans (Nat.mul_le_mul_right _ hb')
  change G.card * 2^H.card ≤ 2^H.card * (1+J*D) * 2^h at hf
  rw [Nat.mul_assoc, Nat.mul_comm (2^H.card)] at hf
  exact Nat.le_of_mul_le_mul_right hf (by positivity)

theorem sum_active {n : ℕ} (V H : Finset (Finset (Fin n))) :
    ∑ i, (active V H i).card = ∑ x ∈ H, (dirs V x).card := by
  simp only [active, dirs, Finset.card_filter]
  rw [Finset.sum_comm]

theorem poly_five (C t : ℕ) (ht : 6*(C*6^5+1) ≤ t) : C * (t+1)^5 ≤ 2^t := by
  let v := t / 6
  have hv : C*6^5 ≤ 2^v := by
    have := Nat.lt_two_pow_self (n := v)
    dsimp [v] at *
    omega
  have ht' : t+1 ≤ 6*(v+1) := by dsimp [v]; omega
  have hv' : v+1 ≤ 2^v := Nat.lt_two_pow_self
  calc
    _ ≤ C * (6 * 2^v)^5 := by gcongr; exact ht'.trans (Nat.mul_le_mul_left _ hv')
    _ = (C*6^5) * (2^v)^5 := by ring
    _ ≤ (2^v) * (2^v)^5 := Nat.mul_le_mul_right _ hv
    _ = 2^(v*6) := by rw [pow_mul]; ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by dsimp [v]; omega)

theorem count_partition {n : ℕ} (V : Finset (Finset (Fin n))) (D J h : ℕ) (hs : sep V) :
    let H := large V D
    let B := Finset.univ.filter (fun i => J < (hit V i).card)
    n*h ≤ (∑ x ∈ H, (dirs V x).card) + B.card*h + ((1+J*D)*2^h)*h := by
  classical
  intro H B
  let G := Finset.univ.filter (fun i => (active V H i).card ≤ h ∧ (hit V i).card ≤ J)
  have hg := count_good V D J h hs G
    (fun _ hi => (Finset.mem_filter.mp hi).2.1) (fun _ hi => (Finset.mem_filter.mp hi).2.2)
  have ha (i : Fin n) : h ≤ (active V H i).card + (if i ∈ B then h else 0) +
      (if i ∈ G then h else 0) := by
    by_cases h1 : i ∈ B
    · simp only [h1, ↓reduceIte]; omega
    by_cases h2 : i ∈ G
    · simp [h2]
    simp only [B, G, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    simp only [B, G, Finset.mem_filter, Finset.mem_univ, true_and, h1, h2, ↓reduceIte, Nat.add_zero]
    omega
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ => ha i)
  simpa [Finset.sum_add_distrib, ← Finset.sum_filter, sum_active, mul_comm, add_assoc] using
    ht.trans (show _ ≤ (∑ i, (active V H i).card) + B.card*h + ((1+J*D)*2^h)*h by
      simp [Finset.sum_add_distrib, Nat.mul_le_mul_right _ hg])

theorem bad_bound {n : ℕ} (V : Finset (Finset (Fin n))) (d h : ℕ)
    (hd : d = n.log2) (hh : h ≤ d+1) (_hn : 0 < n) (hv : V.card ≤ n*d) :
    (Finset.univ.filter (fun i => (d+1)^3 < (hit V i).card)).card * h ≤ 6*n := by
  let B := Finset.univ.filter (fun i => (d+1)^3 < (hit V i).card)
  have hl : V.card.log2 ≤ 2*(d+1) := by
    by_cases he : V.card = 0
    · simp [he]
    apply Nat.le_of_lt
    apply (Nat.log2_lt he).2
    have hnd : n < 2^(d+1) := hd ▸ Nat.lt_log2_self
    have hdl : d < 2^(d+1) := (Nat.lt_two_pow_self (n := d+1)).le.trans_lt' (by omega)
    rw [Nat.two_mul, pow_add]
    exact hv.trans_lt (Nat.mul_lt_mul_of_lt_of_le hnd hdl.le (by positivity))
  have ht := Finset.sum_le_sum (s := B) (f := fun _ => (d+1)^3)
    (fun i hi => Nat.le_of_lt (Finset.mem_filter.mp hi).2)
  have ht2 := ht.trans ((Finset.sum_le_sum_of_subset (Finset.subset_univ B)).trans (edge_total V))
  simp only [Finset.sum_const, nsmul_eq_mul] at ht2
  change B.card * (d+1)^3 ≤ 2 * V.card * V.card.log2 at ht2
  have ht3 := ht2.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hv) hl)
  apply Nat.le_of_mul_le_mul_right (c := (d+1)^2) _ (by positivity)
  calc
    B.card * h * (d+1)^2 ≤ B.card * (d+1)^3 := by rw [pow_succ]; nlinarith only [Nat.mul_le_mul_left (B.card*(d+1)^2) hh]
    _ ≤ _ := ht3
    _ ≤ _ := by nlinarith only [Nat.zero_le (n*d^2), Nat.zero_le (n*d), Nat.zero_le n]

theorem lower_asym (r : ℕ) (hr : 0 < r) : ∃ N : ℕ, ∀ n ≥ N,
    ∀ V : Finset (Finset (Fin n)), sep V → r*n*n.log2 ≤ (2*r+1)*V.card := by
  let b := 4*(2*r+1)
  let F := 2^(2*b)
  let C := (F+3)*(2*b+2)^5
  let T := 6*(C*6^5+1) + 10*(b+1)
  refine ⟨2^(2*b*T), ?_⟩
  intro n hn V hs
  have hn' : 0 < n := lt_of_lt_of_le (by positivity) hn
  let d := n.log2
  have hb : 1 ≤ b := by dsimp [b]; omega
  have hpos : 0 < 2*b := by omega
  let t := d/(2*b)
  have hT : T ≤ t := (Nat.le_div_iff_mul_le hpos).mpr (by
    rw [Nat.mul_comm]; exact (Nat.le_log2 hn'.ne').mpr hn)
  have hdt : (2*b)*t ≤ d := by simpa [t, mul_comm] using Nat.div_mul_le_self d (2*b)
  have hdt' : d < (2*b)*(t+1) := by
    exact Nat.lt_mul_div_succ _ hpos
  let K := 2^(b*t)
  have hk : 0 < K := by positivity
  have hkn : K*K ≤ n := by
    calc
      _ = 2^((2*b)*t) := by dsimp [K]; rw [← pow_add]; congr 1; ring
      _ ≤ 2^d := Nat.pow_le_pow_right (by decide) hdt
      _ ≤ n := Nat.log2_self_le hn'.ne'
  have hnk : n ≤ F*(K*K) := by
    calc
      n ≤ 2^(d+1) := Nat.lt_log2_self.le
      _ ≤ 2^((2*b)*(t+1)) := Nat.pow_le_pow_right (by decide) hdt'
      _ = _ := by dsimp [K,F]; rw [← pow_add, ← pow_add]; congr 1; ring
  by_contra! hcontra
  have hv : V.card ≤ n*d := by
    by_contra! hv'
    have h1 := Nat.mul_le_mul_left r hv'.le
    have h2 := Nat.mul_le_mul_right V.card (show r ≤ 2*r+1 by omega)
    exact (Nat.not_lt_of_ge (by simpa [d, Nat.mul_assoc] using h1.trans h2)) hcontra
  let D := K*(F*(d+2)+2)
  let J := (d+1)^3
  let h := (b-1)*t
  have hh : h ≤ d := by
    calc
      _ ≤ (2*b)*t := Nat.mul_le_mul_right _ (by omega)
      _ ≤ d := hdt
  have hD : V.card + K*K < K*D := by
    have h1 := hv.trans (Nat.mul_le_mul_right d hnk)
    dsimp [D]
    nlinarith only [h1, Nat.mul_pos hk hk, Nat.zero_le (K*K*F)]
  have hl := large_card V K D hD
  have hinc := (inc_bound V (large V D)).trans (Nat.add_le_add_left ((Nat.mul_le_mul hl hl).trans hkn) _)
  have hbad := bad_bound V d h rfl (by omega) hn' hv
  have hp := poly_five C t ((Nat.le_add_right _ _).trans hT)
  have hdp : d+2 ≤ (2*b+2)*(t+1) := by nlinarith only [hdt', Nat.zero_le t]
  have hpoly : (F+3)*(d+2)^5 ≤ 2^t := by
    apply le_trans _ hp
    dsimp [C]
    rw [Nat.mul_assoc, ← mul_pow]
    gcongr
  have hfac : (1 + J*D)*h ≤ K*((F+3)*(d+2)^5) := by
    have hj : J ≤ (d+2)^3 := by dsimp [J]; gcongr; omega
    have hd' : D ≤ K*((F+2)*(d+2)) := by dsimp [D]; nlinarith only [Nat.zero_le (K*d), Nat.zero_le K]
    have hp' := Nat.mul_le_mul (Nat.add_le_add (show 1 ≤ K by omega) (Nat.mul_le_mul hj hd')) (hh.trans (by omega : d ≤ d+2))
    apply hp'.trans
    nlinarith only [Nat.zero_le K, Nat.zero_le (K*d), Nat.zero_le (K*d^2), Nat.zero_le (K*d^3),
      Nat.zero_le (K*d^4), Nat.zero_le (K*d^5)]
  have hgood : ((1+J*D)*2^h)*h ≤ n := by
    rw [Nat.mul_right_comm]
    apply le_trans (Nat.mul_le_mul_right _ (hfac.trans (Nat.mul_le_mul_left K hpoly)))
    rw [Nat.mul_assoc, ← pow_add]
    have he : t+h = b*t := by dsimp [h]; rw [Nat.add_comm, ← Nat.succ_mul]; congr 1
    rw [he]; exact hkn
  have hbnd := count_partition V D J h hs
  change n*h ≤ _ at hbnd
  change (Finset.univ.filter (fun i => J < (hit V i).card)).card * h ≤ 6*n at hbad
  have hsmall : n*h ≤ V.card + 8*n := by
    have hh1 := hbnd.trans (Nat.add_le_add (Nat.add_le_add hinc hbad) hgood)
    omega
  have har : r*d + (2*r+1)*8 ≤ (2*r+1)*h := by
    have he : b-1 = 8*r+3 := by dsimp [b]; omega
    have ht' : 10*(b+1) ≤ t := (Nat.le_add_left _ _).trans hT
    have h1 := Nat.mul_le_mul_left r hdt'.le
    dsimp [h]; rw [he]
    dsimp [b] at ht' h1
    have ht'' := Nat.mul_le_mul_left r ht'
    nlinarith only [ht', h1, ht'', hr]
  have h1 := Nat.mul_le_mul_left n har
  have h2 := Nat.mul_le_mul_left (2*r+1) hsmall
  change (2*r+1)*V.card < r*n*d at hcontra
  nlinarith only [h1, h2, hcontra]

def dist {m : ℕ} (x y : Finset (Fin m)) := (Finset.univ.filter (fun j => ¬ (j ∈ x ↔ j ∈ y))).card

theorem dist_comm {m : ℕ} (x y : Finset (Fin m)) : dist x y = dist y x := by
  simp [dist, iff_comm]

def flipset {m : ℕ} (x y : Finset (Fin m)) := Finset.univ.filter (fun j => ¬ (j ∈ x ↔ j ∈ y))

theorem flip_back {m : ℕ} (x y : Finset (Fin m)) : flipset x (flipset x y) = y := by
  ext j
  simp only [flipset, Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

theorem weight_sum (m : ℕ) (x : Finset (Fin m)) : ∑ y : Finset (Fin m), 2^(m-dist x y) = 3^m := by
  have he : ∑ y : Finset (Fin m), 2^(m-dist x y) = ∑ y : Finset (Fin m), 2^(m-y.card) := by
    apply Finset.sum_bij' (fun y _ => flipset x y) (fun y _ => flipset x y)
    · simp
    · simp
    · exact fun y _ => flip_back x y
    · exact fun y _ => flip_back x y
    · exact fun _ _ => rfl
  rw [he]
  have hp := Finset.prod_add (fun _ : Fin m => (1 : ℕ)) (fun _ => (2 : ℕ)) Finset.univ
  simpa [Finset.card_sdiff_of_subset (Finset.subset_univ _)] using hp.symm

theorem ball {m u : ℕ} (hu : u ≤ m) (x : Finset (Fin m)) :
    (Finset.univ.filter (fun y => dist x y ≤ u)).card * 2^m ≤ 3^m * 2^u := by
  let B := Finset.univ.filter (fun y => dist x y ≤ u)
  have hsum := Finset.sum_le_sum (s := B) (f := fun _ => 2^(m-u))
    (g := fun y => 2^(m-dist x y)) (fun y hy => Nat.pow_le_pow_right (by decide)
      (Nat.sub_le_sub_left (Finset.mem_filter.mp hy).2 _))
  have hb := hsum.trans (Finset.sum_le_sum_of_subset (Finset.subset_univ B))
  rw [weight_sum] at hb
  simp only [Finset.sum_const, nsmul_eq_mul] at hb
  change B.card * 2^(m-u) ≤ 3^m at hb
  have := Nat.mul_le_mul_right (2^u) hb
  rwa [Nat.mul_assoc, ← pow_add, Nat.sub_add_cancel hu] at this

theorem packing (n a u : ℕ) (ha : n ≤ 2^a) (hp : 0 < u+a) :
    let m := 8*(u+a)
    ∃ f : Fin n → Finset (Fin m), ∀ i j, i ≠ j → u < dist (f i) (f j) := by
  intro m
  let balls := fun (x : Finset (Fin m)) => Finset.univ.filter (fun y => dist x y ≤ u)
  have hb := fun x : Finset (Fin m) => ball (show u ≤ m by dsimp [m]; omega) x
  have num : n * (3^m * 2^u) < 2^m * 2^m := by
    calc
      _ ≤ 2^a * (3^m * 2^u) := Nat.mul_le_mul_right _ ha
      _ = (2*3^8)^(u+a) := by change 2^a * (3^(8*(u+a))*2^u) = (2*3^8)^(u+a); rw [mul_pow, pow_mul, pow_add 2]; ring
      _ < (4^8)^(u+a) := Nat.pow_lt_pow_left (by decide) hp.ne'
      _ = _ := by change (4^8)^(u+a) = 2^(8*(u+a))*2^(8*(u+a)); rw [← pow_mul, ← mul_pow]; rfl
  have build : ∀ k ≤ n, ∃ S : Finset (Finset (Fin m)), S.card = k ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → u < dist x y := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨∅, by simp, by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨S, hS, hdist⟩ := ih (by omega)
      have h1 := Nat.mul_le_mul_right (2^m) (Finset.card_biUnion_le (s := S) (t := balls))
      rw [Finset.sum_mul] at h1
      have h2 := Finset.sum_le_card_nsmul S (fun x => (balls x).card * 2^m) (3^m*2^u) (fun x _ => hb x)
      simp only [nsmul_eq_mul, hS] at h2
      have h3 := (h1.trans (h2.trans (Nat.mul_le_mul_right _ (by omega : k ≤ n)))).trans_lt num
      have hc : (S.biUnion balls).card < (Finset.univ : Finset (Finset (Fin m))).card := by
        simpa using Nat.lt_of_mul_lt_mul_right h3
      obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
      have hz' (x) (hx : x ∈ S) : u < dist x z := Nat.lt_of_not_ge fun h =>
        hz (Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_filter.mpr ⟨by simp, h⟩⟩)
      have hzS : z ∉ S := fun h => by simpa [dist] using hz' z h
      refine ⟨insert z S, by simp [hzS, hS], ?_⟩
      intro x hx y hy hne
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · rcases Finset.mem_insert.mp hy with rfl | hys
        · exact (hne rfl).elim
        · rw [dist_comm]; exact hz' y hys
      · rcases Finset.mem_insert.mp hy with rfl | hys
        · exact hz' x hxs
        · exact hdist x hxs y hys hne
  obtain ⟨S, hS, hd⟩ := build n le_rfl
  let e : Fin n ≃ S := Fintype.equivOfCardEq (by simpa using hS.symm)
  exact ⟨fun i => (e i).val, fun i j hij => hd _ (e i).property _ (e j).property
    (fun h => hij (e.injective (Subtype.ext h)))⟩

def star {n : ℕ} (c : Finset (Fin n)) := insert c (Finset.univ.image (fun i => tog i c))

def wt {n : ℕ} (c y : Finset (Fin n)) : ℕ := if y ∈ star c then 1 else 0

theorem wt_mid {n : ℕ} (c : Finset (Fin n)) : wt c c = 1 := by simp [wt, star]

theorem wt_nb {n : ℕ} (c : Finset (Fin n)) (i : Fin n) : wt c (tog i c) = 1 := by
  simp [wt, star]

def edgeVal {n : ℕ} (w : Finset (Fin n) → ℕ) (i : Fin n) (x : Finset (Fin n)) :=
  min (w x) (w (insert i x))

def squareVal {n : ℕ} (w : Finset (Fin n) → ℕ) (i j : Fin n) (x : Finset (Fin n)) :=
  min (min (w x) (w (insert i (insert j x)))) (w (insert i x) + w (insert j x))

theorem square_comm {n : ℕ} (w : Finset (Fin n) → ℕ) (i j : Fin n) (x : Finset (Fin n)) :
    squareVal w i j x = squareVal w j i x := by
  simp only [squareVal, Finset.insert_comm i j, Nat.add_comm]

theorem wt_edge {n : ℕ} (c : Finset (Fin n)) (i : Fin n) :
    ∃ x, i ∉ x ∧ 1 ≤ edgeVal (wt c) i x := by
  by_cases hi : i ∈ c
  · refine ⟨c.erase i, by simp, ?_⟩
    have hw := wt_nb c i
    simp only [tog, hi, ↓reduceIte] at hw
    simp [edgeVal, Finset.insert_erase hi, hw, wt_mid]
  · refine ⟨c, hi, ?_⟩
    have hw := wt_nb c i
    simp only [tog, hi, ↓reduceIte] at hw
    simp [edgeVal, hw, wt_mid]

theorem wt_oriented {n : ℕ} (c : Finset (Fin n)) (i j : Fin n) (hi : i ∈ c) (hj : j ∉ c) :
    ∃ x, i ∉ x ∧ j ∉ x ∧ 1 ≤ squareVal (wt c) i j x := by
  refine ⟨c.erase i, by simp, fun h => hj (Finset.mem_of_mem_erase h), ?_⟩
  have h1 := wt_nb c i
  have h2 := wt_nb c j
  simp only [tog, hi, hj, ↓reduceIte] at h1 h2
  rw [squareVal, Finset.insert_comm i j, Finset.insert_erase hi, h1, h2, wt_mid]
  omega

theorem wt_square {n : ℕ} (c : Finset (Fin n)) (i j : Fin n) (h : ¬ (i ∈ c ↔ j ∈ c)) :
    ∃ x, i ∉ x ∧ j ∉ x ∧ 1 ≤ squareVal (wt c) i j x := by
  by_cases hi : i ∈ c
  · exact wt_oriented _ _ _ hi (by tauto)
  · obtain ⟨x, hx, hx', hw⟩ := wt_oriented c j i (by tauto) hi
    exact ⟨x, hx', hx, (square_comm _ i j x) ▸ hw⟩

theorem of_code {n m k : ℕ} (f : Fin n → Finset (Fin m)) (hm : k ≤ m)
    (hf : ∀ i j, i ≠ j → k ≤ dist (f i) (f j))
    (A : Fin n → Finset (Finset (Fin n))) (hA : ∀ i x, x ∈ A i ↔ i ∉ x)
    (B : Fin n → Fin n → Finset (Finset (Fin n))) (hB : ∀ i j x, x ∈ B i j ↔ i ∉ x ∧ j ∉ x) :
    ∃ w, Crit n k A B w ∧ ∑ x, w x ≤ (n+1)*m := by
  let c := fun t : Fin m => Finset.univ.filter (fun i => t ∈ f i)
  let w := fun x => ∑ t, wt (c t) x
  have hc (i) (t) : i ∈ c t ↔ t ∈ f i := by simp [c]
  refine ⟨w, ⟨?_, ?_⟩, ?_⟩
  · intro i
    have he (t : Fin m) : 1 ≤ ∑ x ∈ A i, edgeVal (wt (c t)) i x := by
      obtain ⟨x, hx, h⟩ := wt_edge (c t) i
      exact h.trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ((hA _ _).mpr hx))
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun t _ => he t)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum
    rw [Finset.sum_comm] at hsum
    refine hm.trans (hsum.trans (Finset.sum_le_sum (fun x _ => Nat.le_min.mpr ⟨?_, ?_⟩)))
    · exact Finset.sum_le_sum (fun t _ => Nat.min_le_left _ _)
    · exact Finset.sum_le_sum (fun t _ => Nat.min_le_right _ _)
  · intro i j hij
    have he (t : Fin m) : (if ¬ (t ∈ f i ↔ t ∈ f j) then 1 else 0) ≤
        ∑ x ∈ B i j, squareVal (wt (c t)) i j x := by
      split
      · rename_i hh
        obtain ⟨x, hx, hx', h⟩ := wt_square (c t) i j (by simpa only [hc] using hh)
        exact h.trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ((hB _ _ _).mpr ⟨hx, hx'⟩))
      · exact Nat.zero_le _
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun t _ => he t)
    rw [Finset.sum_boole, Finset.sum_comm] at hsum
    refine (hf i j hij).trans (hsum.trans (Finset.sum_le_sum (fun x _ => Nat.le_min.mpr ⟨Nat.le_min.mpr ⟨?_, ?_⟩, ?_⟩)))
    · exact Finset.sum_le_sum (fun t _ => (Nat.min_le_left _ _).trans (Nat.min_le_left _ _))
    · exact Finset.sum_le_sum (fun t _ => (Nat.min_le_left _ _).trans (Nat.min_le_right _ _))
    · dsimp only [w]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun t _ => Nat.min_le_right _ _)
  · dsimp only [w]
    rw [Finset.sum_comm, Nat.mul_comm]
    apply (Finset.sum_le_card_nsmul _ _ (n+1) _).trans_eq
    · simp
    · intro t _
      simp only [wt, Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
        (Finset.card_image_le.trans_eq (by simp)) 1)

theorem sep_crit {n : ℕ} (w : Finset (Fin n) → ℕ)
    (A : Fin n → Finset (Finset (Fin n))) (B : Fin n → Fin n → Finset (Finset (Fin n)))
    (hB : ∀ i j x, x ∈ B i j ↔ i ∉ x ∧ j ∉ x) (h : Crit n 1 A B w) :
    sep (Finset.univ.filter (fun x => 0 < w x)) := by
  intro i j hij
  have hp := h.2 i j hij
  obtain ⟨x,hx,hv⟩ : ∃ x ∈ B i j, 0 < squareVal w i j x := by
    by_contra! hh
    have he := Finset.sum_eq_zero (s := B i j) (f := squareVal w i j) (fun x hx => Nat.le_zero.mp (hh x hx))
    change 1 ≤ ∑ x ∈ B i j, squareVal w i j x at hp
    omega
  obtain ⟨hi,hj⟩ := (hB _ _ _).mp hx
  simp only [squareVal, lt_min_iff] at hv
  have key (i j : Fin n) (hne : i ≠ j) (hi : i ∉ x) (hj : j ∉ x) (hm : 0 < w (insert i x))
      (hbot : 0 < w x) (ht : 0 < w (insert i (insert j x))) :
      ∃ c ∈ Finset.univ.filter (fun x => 0 < w x), tog i c ∈ Finset.univ.filter (fun x => 0 < w x) ∧
        tog j c ∈ Finset.univ.filter (fun x => 0 < w x) ∧ ¬ (i ∈ c ↔ j ∈ c) := by
    refine ⟨insert i x, by simpa using hm, ?_, ?_, ?_⟩
    · simpa [tog, Finset.erase_insert hi] using hbot
    · simpa [tog, hne.symm, hj, Finset.insert_comm j i] using ht
    · simp [hne.symm, hj]
  by_cases hm : 0 < w (insert i x)
  · exact key _ _ hij hi hj hm hv.1.1 hv.1.2
  · obtain ⟨c, hc, h1, h2, h3⟩ := key j i hij.symm hj hi (by omega) hv.1.1
      (by simpa only [Finset.insert_comm j i] using hv.1.2)
    exact ⟨c, hc, h2, h1, fun e => h3 e.symm⟩

end PEqualNP.Outside.L_meta_60823_aux

theorem PEqualNP.Outside.L_meta_60823 :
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
(∀ n : Nat, 2 ≤ n →
  let a := Nat.log2 (n-1)+1
  (∃ w : Finset (Fin n) → Nat, keeps n 0 w ∧ (∑ x, w x) ≤ (n+1)*a) ∧
  (∀ u : Nat, ∃ w : Finset (Fin n) → Nat,
    keeps n u w ∧ (∑ x, w x) ≤ 8*(n+1)*(u+a))) ∧
(∀ r : Nat, 0 < r → ∃ N : Nat, ∀ n : Nat, N ≤ n →
  ∀ w : Finset (Fin n) → Nat, keeps n 0 w →
    r*n*Nat.log2 n ≤ (2*r+1)*(Finset.univ.filter (fun x => 0 < w x)).card) := by
  intro accepts keeps
  have reduce (n : ℕ) : ∃ (A : Fin n → Finset (Finset (Fin n)))
      (B : Fin n → Fin n → Finset (Finset (Fin n))),
      (∀ i x, x ∈ A i ↔ i ∉ x) ∧ (∀ i j x, x ∈ B i j ↔ i ∉ x ∧ j ∉ x) ∧
      ∀ k : ℕ, 0 < k → ∀ w : Finset (Fin n) → ℕ, keeps n (k-1) w ↔ PEqualNP.Outside.L_meta_60823_aux.Crit n k A B w := by
    have key : ∀ S : Finset (Fin n), ∃ L : List (Finset (Fin n) → Bool),
        PEqualNP.Outside.L_meta_60823_aux.IsIn n S L ∧
        ∀ (live : Finset (Fin n) → Prop) (p : ℕ),
          (accepts n live S p ↔ PEqualNP.Outside.L_meta_60823_aux.Acc n L live p) := by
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
            (PEqualNP.Outside.L_meta_60823_aux.Acc n (Lf S) (fun x => lost x < w x) p ↔
              PEqualNP.Outside.L_meta_60823_aux.Acc n (Lf S) (fun _ => True) p) := by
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
        @PEqualNP.Outside.L_meta_60823_aux.Crit n (fun a b => Classical.propDecidable (a = b)) k A B w := by
      intro k hk w
      rw [hk2 w (k - 1), @PEqualNP.Outside.L_meta_60823_aux.part2 n (fun a b => Classical.propDecidable (a = b))
        Lf hLf w (k - 1) A hAm B hBm]
      unfold PEqualNP.Outside.L_meta_60823_aux.Crit
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun i => by have := h1 i; omega, fun i j hij => by have := h2 i j hij; omega⟩
      · rintro ⟨h1, h2⟩
        exact ⟨fun i => by have := h1 i; omega, fun i j hij => by have := h2 i j hij; omega⟩
    refine ⟨A, B, hAm, hBm, ?_⟩
    intro k hk w
    rw [hcrit k hk w]
    exact (congrArg (fun I : DecidableEq (Fin n) => @PEqualNP.Outside.L_meta_60823_aux.Crit n I k A B w) (Subsingleton.elim _ _)).to_iff
  constructor
  · intro n hn
    dsimp only
    obtain ⟨A,B,hA,hB,hc⟩ := reduce n
    let a := (n-1).log2+1
    have ha : n ≤ 2^a := by have := Nat.lt_log2_self (n := n-1); dsimp [a]; omega
    constructor
    · obtain ⟨f⟩ : Nonempty (Fin n ↪ Finset (Fin a)) := by
        apply Function.Embedding.nonempty_of_card_le
        simpa using ha
      have hd (i j : Fin n) (he : i ≠ j) : 1 ≤ PEqualNP.Outside.L_meta_60823_aux.dist (f i) (f j) := by
        apply Finset.card_pos.mpr
        have hn' : f i ≠ f j := fun e => he (f.injective e)
        obtain ⟨t, ht⟩ : ∃ t, ¬ (t ∈ f i ↔ t ∈ f j) := by
          by_contra! h
          exact hn' (Finset.ext h)
        exact ⟨t, Finset.mem_filter.mpr ⟨by simp, ht⟩⟩
      obtain ⟨w, hw, hs⟩ := PEqualNP.Outside.L_meta_60823_aux.of_code f (show 1 ≤ a by dsimp [a]; omega) hd A hA B hB
      exact ⟨w, (hc 1 (by decide) w).mpr hw, hs⟩
    · intro u
      obtain ⟨f, hf⟩ := PEqualNP.Outside.L_meta_60823_aux.packing n a u ha (by dsimp [a]; omega)
      obtain ⟨w, hw, hs⟩ := PEqualNP.Outside.L_meta_60823_aux.of_code f (show u+1 ≤ 8*(u+a) by dsimp [a]; omega) hf A hA B hB
      exact ⟨w, (hc (u+1) (by omega) w).mpr hw, by dsimp [a] at hs; nlinarith only [hs]⟩
  · intro r hr
    obtain ⟨N,hN⟩ := PEqualNP.Outside.L_meta_60823_aux.lower_asym r hr
    refine ⟨N, fun n hn w hw => ?_⟩
    obtain ⟨A,B,_,hB,hc⟩ := reduce n
    apply hN n hn
    convert PEqualNP.Outside.L_meta_60823_aux.sep_crit w A B hB ((hc 1 (by decide) w).mp hw) using 1
    congr 1
