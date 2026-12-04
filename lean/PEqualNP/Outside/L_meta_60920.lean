import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_60920_aux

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

variable {ι : Type}

noncomputable def avg (s : Finset ι) (f : Finset ι → ℝ) : ℝ := (∑ x ∈ s.powerset, f x) / 2^s.card

theorem avg_congr (s : Finset ι) {f g : Finset ι → ℝ} (h : ∀ x ⊆ s, f x = g x) :
    avg s f = avg s g := by
  unfold avg
  rw [Finset.sum_congr rfl (fun x hx => h x (Finset.mem_powerset.mp hx))]

theorem avg_mono (s : Finset ι) {f g : Finset ι → ℝ} (h : ∀ x ⊆ s, f x ≤ g x) :
    avg s f ≤ avg s g := by
  apply div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x hx => h x (Finset.mem_powerset.mp hx))) (by positivity)

theorem avg_pos (s : Finset ι) (f : Finset ι → ℝ) (h : ∀ x, 0 ≤ f x) : 0 ≤ avg s f :=
  div_nonneg (Finset.sum_nonneg (fun x _ => h x)) (by positivity)

theorem avg_add (s : Finset ι) (f g : Finset ι → ℝ) :
    avg s (fun x => f x + g x) = avg s f + avg s g := by simp [avg, Finset.sum_add_distrib, add_div]

theorem avg_mul (s : Finset ι) (c : ℝ) (f : Finset ι → ℝ) :
    avg s (fun x => c*f x) = c*avg s f := by simp [avg, ← Finset.mul_sum, mul_div_assoc]

theorem avg_const (s : Finset ι) (c : ℝ) : avg s (fun _ => c) = c := by
  simp [avg, nsmul_eq_mul]

variable [DecidableEq ι]

theorem avg_split (s : Finset ι) (i : ι) (hi : i ∉ s) (f : Finset ι → ℝ) :
    avg (insert i s) f = (avg s f + avg s (fun x => f (insert i x)))/2 := by
  simp [avg, Finset.sum_powerset_insert hi, Finset.card_insert_of_notMem hi, pow_succ]
  ring

omit [DecidableEq ι] in
theorem avg_cs (s : Finset ι) (f g : Finset ι → ℝ) :
    (avg s (fun x => f x * g x))^2 ≤ avg s (fun x => (f x)^2) * avg s (fun x => (g x)^2) := by
  simp only [avg, div_pow, div_mul_div_comm, ← sq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Finset.sum_mul_sq_le_sq_mul_sq ..

def sign (T x : Finset ι) : ℝ := ∏ j ∈ T, if j ∈ x then (-1:ℝ) else 1

def poly (s : Finset ι) (a : Finset ι → ℝ) (x : Finset ι) := ∑ T ∈ s.powerset, a T * sign T x

theorem sections (s : Finset ι) (i : ι) (hi : i ∉ s) (a : Finset ι → ℝ) (x : Finset ι) (hx : x ⊆ s) :
    let P := poly s a x
    let Q := poly s (fun T => a (insert i T)) x
    poly (insert i s) a x = P+Q ∧ poly (insert i s) a (insert i x) = P-Q := by
  have hix : i ∉ x := fun h => hi (hx h)
  have hs (T : Finset ι) (hT : T ⊆ s) : sign T (insert i x) = sign T x := by
    apply Finset.prod_congr rfl
    intro j hj
    have hji : j ≠ i := fun e => hi (e ▸ hT hj)
    simp [hji]
  have h1 (T : Finset ι) (hT : T ∈ s.powerset) : sign (insert i T) x = sign T x := by
    simp [sign, Finset.prod_insert (show i ∉ T from fun h => hi (Finset.mem_powerset.mp hT h)), hix]
  have h2 (T : Finset ι) (hT : T ∈ s.powerset) : sign (insert i T) (insert i x) = -sign T x := by
    rw [sign, Finset.prod_insert (show i ∉ T from fun h => hi (Finset.mem_powerset.mp hT h))]
    change (if i ∈ insert i x then (-1:ℝ) else 1) * sign T (insert i x) = _
    simp [hs _ (Finset.mem_powerset.mp hT)]
  dsimp only
  simp only [poly, Finset.sum_powerset_insert hi]
  constructor
  · congr 1
    exact Finset.sum_congr rfl (fun T hT => by rw [h1 T hT])
  · rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    apply congrArg₂ (·+·) (Finset.sum_congr rfl (fun T hT => by rw [hs T (Finset.mem_powerset.mp hT)]))
    exact Finset.sum_congr rfl (fun T hT => by rw [h2 T hT, mul_neg])

theorem represent (s : Finset ι) (f : Finset ι → ℝ) : ∃ a, ∀ x ⊆ s, poly s a x = f x := by
  induction s using Finset.induction_on generalizing f with
  | empty => exact ⟨fun _ => f ∅, by simp [poly, sign]⟩
  | @insert i s hi ih =>
    obtain ⟨a, ha⟩ := ih (fun x => (f x + f (insert i x))/2)
    obtain ⟨b, hb⟩ := ih (fun x => (f x - f (insert i x))/2)
    let c := fun T : Finset ι => if i ∈ T then b (T.erase i) else a T
    have h1 (x) : poly s c x = poly s a x := Finset.sum_congr rfl (fun T hT => by
      simp [c, show i ∉ T from fun h => hi (Finset.mem_powerset.mp hT h)])
    have h2 (x) : poly s (fun T => c (insert i T)) x = poly s b x := Finset.sum_congr rfl (fun T hT => by
      simp [c, Finset.erase_insert (show i ∉ T from fun h => hi (Finset.mem_powerset.mp hT h))])
    refine ⟨c, fun x hx => ?_⟩
    by_cases hix : i ∈ x
    · have hx' : x.erase i ⊆ s := by
        intro j hj
        exact (Finset.mem_insert.mp (hx (Finset.mem_of_mem_erase hj))).resolve_left (Finset.ne_of_mem_erase hj)
      have he := (sections s i hi c _ hx').2
      rw [h1, h2, ha _ hx', hb _ hx', Finset.insert_erase hix] at he
      linarith
    · have hx' : x ⊆ s := fun j hj => (Finset.mem_insert.mp (hx hj)).resolve_left (fun e => hix (e ▸ hj))
      rw [(sections s i hi c _ hx').1, h1, h2, ha _ hx', hb _ hx']
      ring

theorem parseval (s : Finset ι) (a b : Finset ι → ℝ) :
    avg s (fun x => poly s a x * poly s b x) = ∑ T ∈ s.powerset, a T * b T := by
  induction s using Finset.induction_on generalizing a b with
  | empty => simp [avg, poly, sign]
  | @insert i s hi ih =>
    rw [avg_split _ _ hi, ← avg_add, Finset.sum_powerset_insert hi]
    let a' := fun T => a (insert i T)
    let b' := fun T => b (insert i T)
    have he : avg s (fun x => poly (insert i s) a x * poly (insert i s) b x +
        poly (insert i s) a (insert i x) * poly (insert i s) b (insert i x)) =
        2*(avg s (fun x => poly s a x * poly s b x) + avg s (fun x => poly s a' x * poly s b' x)) := by
      rw [← avg_add, ← avg_mul]
      apply avg_congr
      intro x hx
      rw [(sections _ _ hi a _ hx).1, (sections _ _ hi a _ hx).2,
        (sections _ _ hi b _ hx).1, (sections _ _ hi b _ hx).2]
      dsimp [a', b']; ring
    rw [he, ih, ih]; ring

def energy (s : Finset ι) (a : Finset ι → ℝ) := ∑ T ∈ s.powerset, (3:ℝ)^T.card * (a T)^2

theorem fourth (s : Finset ι) (a : Finset ι → ℝ) :
    avg s (fun x => (poly s a x)^4) ≤ (energy s a)^2 := by
  induction s using Finset.induction_on generalizing a with
  | empty => simp [avg, poly, sign, energy]; ring_nf; rfl
  | @insert i s hi ih =>
    let b := fun T => a (insert i T)
    have he : energy (insert i s) a = energy s a + 3*energy s b := by
      unfold energy
      rw [Finset.sum_powerset_insert hi, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro T hT
      rw [Finset.card_insert_of_notMem (show i ∉ T from fun h => hi (Finset.mem_powerset.mp hT h)), pow_succ]
      dsimp [b]; ring
    let P := poly s a
    let Q := poly s b
    have hp := ih a
    have hq := ih b
    have hcs := avg_cs s (fun x => (P x)^2) (fun x => (Q x)^2)
    simp only [← pow_mul] at hcs
    have hposq : 0 ≤ avg s (fun x => Q x ^ 4) := avg_pos _ _ (fun _ => by positivity)
    have hcs' := hcs.trans (mul_le_mul hp hq hposq (sq_nonneg _))
    have hepos (a : Finset ι → ℝ) : 0 ≤ energy s a := Finset.sum_nonneg (fun T _ => by positivity)
    have hcross : avg s (fun x => P x ^ 2 * Q x ^ 2) ≤ energy s a * energy s b := by
      nlinarith only [sq_nonneg (avg s (fun x => P x ^ 2 * Q x ^ 2) - energy s a * energy s b),
        hcs', mul_nonneg (hepos a) (hepos b)]
    have heq : avg (insert i s) (fun x => (poly (insert i s) a x)^4) =
        avg s (fun x => (P x)^4) + 6*avg s (fun x => (P x)^2*(Q x)^2) + avg s (fun x => (Q x)^4) := by
      rw [avg_split _ _ hi, ← avg_add]
      rw [← avg_mul, ← avg_add, ← avg_add]
      apply (div_eq_iff (by norm_num : (2:ℝ) ≠ 0)).mpr
      rw [mul_comm, ← avg_mul]
      apply avg_congr
      intro x hx
      rw [(sections _ _ hi a _ hx).1, (sections _ _ hi a _ hx).2]
      dsimp [P,Q,b]; ring
    rw [heq, he]
    change avg s (fun x => (P x)^4) ≤ _ at hp
    change avg s (fun x => (Q x)^4) ≤ _ at hq
    nlinarith only [hp, hq, hcross, sq_nonneg (energy s b)]

def switch (i : ι) (x : Finset ι) := if i ∈ x then x.erase i else insert i x

theorem switch_char (i : ι) (T x : Finset ι) :
    sign T (switch i x) = if i ∈ T then -sign T x else sign T x := by
  have H {R : Finset ι} (hi : i ∉ R) : sign R (switch i x) = sign R x := by
    apply Finset.prod_congr rfl
    intro j hj
    have hji : j ≠ i := fun e => hi (e ▸ hj)
    by_cases h : i ∈ x <;> simp [switch, h, hji]
  by_cases hi : i ∈ T
  · simp only [hi, ↓reduceIte]
    conv_lhs => rw [← Finset.insert_erase hi]
    conv_rhs => rw [← Finset.insert_erase hi]
    have hs (z : Finset ι) : sign (insert i (T.erase i)) z =
        (if i ∈ z then (-1:ℝ) else 1)*sign (T.erase i) z :=
      Finset.prod_insert (Finset.notMem_erase _ _)
    rw [hs, hs, H (Finset.notMem_erase _ _)]
    by_cases h : i ∈ x <;> simp [switch, h]
  · simpa only [hi, ↓reduceIte] using H hi

theorem deriv_poly (s : Finset ι) (a : Finset ι → ℝ) (i : ι) (x : Finset ι) :
    poly s (fun T => if i ∈ T then a T else 0) x = (poly s a x - poly s a (switch i x))/2 := by
  apply (eq_div_iff (by norm_num : (2:ℝ) ≠ 0)).mpr
  simp only [poly, Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro T _
  rw [switch_char]
  split_ifs <;> ring

theorem proj_small (s : Finset ι) (b : Finset ι → ℝ) (d : ℕ) (z : Finset ι → ℝ)
    (hz : ∀ x ⊆ s, z x = 0 ∨ z x = 1)
    (hzero : ∀ x ⊆ s, z x = 0 → poly s b x = 0)
    (hsmall : (d:ℝ)^2 * ((3:ℝ)^d)^2 * avg s z ≤ 1) :
    (d:ℝ)*(∑ T ∈ s.powerset, if T.card ≤ d then (b T)^2 else 0) ≤
      avg s (fun x => (poly s b x)^2) := by
  let c := fun T : Finset ι => if T.card ≤ d then b T else 0
  let P := poly s c
  let Q := poly s b
  let A := ∑ T ∈ s.powerset, if T.card ≤ d then (b T)^2 else 0
  let e := avg s (fun x => (Q x)^2)
  let v := avg s (fun x => z x * (P x)^2)
  have hA : 0 ≤ A := Finset.sum_nonneg (fun _ _ => by split <;> positivity)
  have he : 0 ≤ e := avg_pos _ _ (fun x => sq_nonneg _)
  have hzpos : 0 ≤ avg s z := by
    rw [← avg_const s 0]
    exact avg_mono s (fun x hx => by rcases hz x hx with h | h <;> simp [h])
  have hp : avg s (fun x => Q x * P x) = A := by
    rw [show avg s (fun x => Q x * P x) = _ from parseval s b c]
    apply Finset.sum_congr rfl
    intro T _
    dsimp [c]; split_ifs <;> ring
  have hc : energy s c ≤ (3:ℝ)^d*A := by
    dsimp [energy, A]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro T _
    dsimp [c]
    split_ifs with h
    · gcongr; norm_num
    · simp
  have hcp : 0 ≤ energy s c := Finset.sum_nonneg (fun _ _ => by positivity)
  have hf := (fourth s c).trans (sq_le_sq₀ hcp (by positivity) |>.mpr hc)
  have h1 : A^2 ≤ e*v := by
    have ht := avg_cs s Q (fun x => z x * P x)
    have hL : avg s (fun x => Q x * (z x * P x)) = A := by
      rw [← hp]; apply avg_congr
      intro x hx
      rcases hz x hx with hh | hh
      · simp [hh, Q, hzero x hx hh]
      · simp [hh]
    have hR : avg s (fun x => (z x * P x)^2) = v := by
      apply avg_congr
      intro x hx
      rcases hz x hx with hh | hh <;> simp [hh]
    rwa [hL, hR] at ht
  have h2 : v^2 ≤ (avg s z) * (((3:ℝ)^d * A)^2) := by
    have h2 := avg_cs s z (fun x => (P x)^2)
    have hh : avg s (fun x => (z x)^2) = avg s z := avg_congr _ (fun x hx => by
      rcases hz x hx with e | e <;> simp [e])
    rw [hh] at h2
    simp only [← pow_mul] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left hf hzpos)
  have h3 : ((d:ℝ)*v)^2 ≤ A^2 := by
    calc
      _ = (d:ℝ)^2*v^2 := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = ((d:ℝ)^2 * ((3:ℝ)^d)^2 * avg s z)*A^2 := by ring
      _ ≤ A^2 := by simpa using mul_le_mul_of_nonneg_right hsmall (sq_nonneg A)
  have h4 : (d:ℝ)*v ≤ A := le_trans (le_abs_self _) ((sq_le_sq.mp h3).trans_eq (abs_of_nonneg hA))
  change (d:ℝ)*A ≤ e
  rcases hA.eq_or_lt with h | h
  · simp [← h, he]
  apply le_of_mul_le_mul_right (a := A) _ h
  calc
    _ = (d:ℝ)*A^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg d)
    _ = e*((d:ℝ)*v) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 he

noncomputable def diff (f : Finset ι → ℝ) (i : ι) (x : Finset ι) : ℝ :=
  if f x = f (switch i x) then 0 else 1

theorem binary_var (s : Finset ι) (f : Finset ι → ℝ) (d : ℕ)
    (hf : ∀ x ⊆ s, f x = 0 ∨ f x = 1)
    (hsmall : ∀ i ∈ s, (d:ℝ)^2 * ((3:ℝ)^d)^2 * avg s (diff f i) ≤ 1) :
    (d:ℝ)*(avg s f - (avg s f)^2) ≤ 2 * ∑ i ∈ s, avg s (diff f i) := by
  obtain ⟨a, ha⟩ := represent s f
  let b := fun (i : ι) (T : Finset ι) => if i ∈ T then a T else 0
  have hbp (i) (hi : i ∈ s) (x) (hx : x ⊆ s) :
      poly s (b i) x = (f x - f (switch i x))/2 := by
    rw [show poly s (b i) x = _ from deriv_poly s a i x, ha x hx, ha (switch i x) (by
      unfold switch; split
      · exact Finset.erase_subset _ _ |>.trans hx
      · exact Finset.insert_subset hi hx)]
  have hE (i) (hi : i ∈ s) :
      avg s (fun x => (poly s (b i) x)^2) ≤ avg s (diff f i) := by
    apply avg_mono
    intro x hx
    have hx' : switch i x ⊆ s := by
      unfold switch; split
      · exact (Finset.erase_subset _ _).trans hx
      · exact Finset.insert_subset hi hx
    rw [hbp i hi x hx]
    rcases hf x hx with h | h <;> rcases hf _ hx' with h' | h' <;> norm_num [diff, h, h']
  have hlow (i) (hi : i ∈ s) :
      (d:ℝ)*(∑ T ∈ s.powerset, if T.card ≤ d then (b i T)^2 else 0) ≤ avg s (diff f i) := by
    apply (proj_small s (b i) d (diff f i) (fun x _ => by unfold diff; split <;> simp)
      (fun x hx h => by
        rw [hbp _ hi x hx]; unfold diff at h; split at h <;> simp_all) (hsmall i hi)).trans (hE i hi)
  have hfull (i) (hi : i ∈ s) : (∑ T ∈ s.powerset, (b i T)^2) ≤ avg s (diff f i) := by
    simpa only [sq] using (parseval s (b i) (b i)).ge.trans (by simpa only [sq] using hE i hi)
  have hsum := Finset.sum_le_sum (fun i hi => add_le_add (hlow i hi) (hfull i hi))
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← two_mul] at hsum
  rw [Finset.sum_comm] at hsum
  have hone (x) : poly s (fun T => if T = ∅ then (1:ℝ) else 0) x = 1 := by
    simp [poly, ite_mul, sign]
  have hmean : avg s f = a ∅ := by
    have hp := parseval s a (fun T => if T = ∅ then (1:ℝ) else 0)
    simp only [hone, mul_one, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.empty_mem_powerset,
      ↓reduceIte] at hp
    exact (avg_congr s ha).symm.trans hp
  have hf2 : avg s f = ∑ T ∈ s.powerset, (a T)^2 := by
    rw [← avg_congr s ha]
    apply Eq.trans _ (by simpa only [sq] using parseval s a a)
    apply avg_congr
    intro x hx
    rw [ha x hx]
    rcases hf x hx with hh | hh <;> simp [hh]
  have hvar : avg s f - (avg s f)^2 = ∑ T ∈ s.powerset, if T = ∅ then 0 else (a T)^2 := by
    conv_lhs => lhs; rw [hf2]
    rw [hmean, sub_eq_iff_eq_add]
    have he := Finset.sum_add_distrib (s := s.powerset) (f := fun T => if T = ∅ then 0 else (a T)^2) (g := fun T => if T = ∅ then (a T)^2 else 0)
    simp only [Finset.sum_ite_eq', Finset.empty_mem_powerset, ↓reduceIte] at he
    rw [← he]; apply Finset.sum_congr rfl; intro T hT; split_ifs <;> ring
  rw [hvar, Finset.mul_sum]
  apply le_trans (Finset.sum_le_sum (s := s.powerset) (g := fun T => ∑ i ∈ s,
    ((d:ℝ)*(if T.card ≤ d then (b i T)^2 else 0) + (b i T)^2)) _) (hsum.trans_eq (Finset.mul_sum ..).symm)
  intro T hT
  have hsub := Finset.mem_powerset.mp hT
  have H : (∑ i ∈ s, (b i T)^2) = T.card * (a T)^2 := by
    simp [b, ite_pow, Finset.inter_eq_right.mpr hsub]
  by_cases h0 : T = ∅
  · simp [h0, b]
  simp only [Finset.sum_add_distrib, H, h0, ↓reduceIte]
  by_cases hd : T.card ≤ d
  · simp only [hd, ↓reduceIte, ← Finset.mul_sum, H]
    have hp : (1:ℝ) ≤ T.card := by exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
    nlinarith only [mul_nonneg (Nat.cast_nonneg d) (mul_nonneg (sub_nonneg.mpr hp) (sq_nonneg (a T))),
      mul_nonneg (Nat.cast_nonneg T.card : (0:ℝ) ≤ _) (sq_nonneg (a T))]
  · simp only [hd, ↓reduceIte, mul_zero, Finset.sum_const_zero, zero_add]
    gcongr
    exact_mod_cast (Nat.le_of_not_ge hd)

def gap (a b : ℕ) := (a-b)+(b-a)

theorem gap_comm (a b : ℕ) : gap a b = gap b a := by simp [gap, Nat.add_comm]

theorem gap_triangle (a b c : ℕ) : gap a c ≤ gap a b + gap b c := by unfold gap; omega

theorem gap_sum (a b c d : ℕ) : gap (a+b) (c+d) ≤ gap a c + gap b d := by unfold gap; omega

theorem gap_real (a b : ℕ) : (gap a b : ℝ) = |(a:ℝ) - b| := by
  rcases le_total a b with h | h
  · simp [gap, Nat.sub_eq_zero_of_le h, Nat.cast_sub h, abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h))]
  · simp [gap, Nat.sub_eq_zero_of_le h, Nat.cast_sub h, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]

omit [DecidableEq ι] in
theorem avg_sum {κ : Type} (s : Finset ι) (R : Finset κ) (f : κ → Finset ι → ℝ) :
    avg s (fun x => ∑ t ∈ R, f t x) = ∑ t ∈ R, avg s (f t) := by
  simp only [avg, div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_comm]

noncomputable def level (g : Finset ι → ℕ) (t : ℕ) (x : Finset ι) : ℝ := if t < g x then 1 else 0

theorem level_sum (M a : ℕ) (h : a ≤ M) : (∑ t ∈ Finset.range M, if t < a then (1:ℝ) else 0) = a := by
  have e : (Finset.range M).filter (fun t => t < a) = Finset.range a := by
    ext t; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [Finset.sum_boole, e, Finset.card_range]

theorem diff_sum (g : Finset ι → ℕ) (M : ℕ) (hg : ∀ x, g x ≤ M) (i : ι) (x : Finset ι) :
    (∑ t ∈ Finset.range M, diff (level g t) i x) = (gap (g x) (g (switch i x)) : ℝ) := by
  let a := g x
  let b := g (switch i x)
  have H (a b : ℕ) (hab : a ≤ b) (hb : b ≤ M) :
      (∑ t ∈ Finset.range M, if ((if t < a then (1:ℝ) else 0) = (if t < b then 1 else 0)) then (0:ℝ) else 1) = (gap a b : ℝ) := by
    have he (t : ℕ) : (if ((if t < a then (1:ℝ) else 0) = (if t < b then 1 else 0)) then (0:ℝ) else 1) =
        (if t < b then (1:ℝ) else 0) - (if t < a then 1 else 0) := by
      by_cases h1 : t < a <;> by_cases h2 : t < b <;> norm_num [h1,h2]; omega
    simp only [he, Finset.sum_sub_distrib, level_sum _ _ hb, level_sum _ _ (hab.trans hb),
      gap, Nat.sub_eq_zero_of_le hab, zero_add, Nat.cast_sub hab]
  change (∑ t ∈ Finset.range M, if ((if t < a then (1:ℝ) else 0) = (if t < b then 1 else 0)) then 0 else 1) = _
  rcases le_total a b with h | h
  · exact H a b h (hg _)
  · simpa only [eq_comm, gap_comm b a] using H b a h (hg _)

theorem integer_var {n : ℕ} (g : Finset (Fin n) → ℕ) (d : ℕ) (v : ℝ)
    (hv : ∀ i, avg Finset.univ (fun x => (gap (g x) (g (switch i x)) : ℝ)) ≤ v)
    (hsmall : (d:ℝ)^2 * ((3:ℝ)^d)^2 * v ≤ 1) :
    ∃ z : ℕ, d * |avg Finset.univ (fun x => (g x : ℝ)) - z| ≤ 4*n*v := by
  let s : Finset (Fin n) := Finset.univ
  let M := ∑ x, g x
  let R := Finset.range M
  have hg (x) : g x ≤ M := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
  let p := fun t => avg s (level g t)
  let rnd := fun t => if (1:ℝ)/2 < p t then (1:ℕ) else 0
  have h01 (t : ℕ) (x) : level g t x = 0 ∨ level g t x = 1 := by unfold level; split <;> simp
  have hp (t) : 0 ≤ p t ∧ p t ≤ 1 := by
    constructor
    · exact avg_pos _ _ (fun x => by rcases h01 t x with e | e <;> simp [e])
    · rw [← avg_const s 1]; exact avg_mono _ (fun x _ => by rcases h01 t x with e | e <;> simp [e])
  have hp' (t) : |p t - rnd t| ≤ 2*(p t-(p t)^2) := by
    obtain ⟨h1,h2⟩ := hp t
    unfold rnd; split_ifs with h
    · rw [Nat.cast_one, abs_of_nonpos (by linarith)]
      nlinarith [mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h.le)]
    · rw [Nat.cast_zero, sub_zero, abs_of_nonneg h1]
      nlinarith [mul_nonneg h1 (sub_nonneg.mpr (le_of_not_gt h))]
  have D (i : Fin n) : ∑ t ∈ R, avg s (diff (level g t) i) ≤ v := by
    rw [← avg_sum]
    simpa only [R, diff_sum g M hg] using hv i
  have B (t) (ht : t ∈ R) := binary_var s (level g t) d (fun x _ => h01 t x) (fun i _ =>
    (mul_le_mul_of_nonneg_left ((Finset.single_le_sum (f := fun t => avg s (diff (level g t) i))
      (fun t _ => avg_pos _ _ (fun x => by unfold diff; split <;> norm_num)) ht).trans (D i)) (by positivity)).trans hsmall)
  refine ⟨∑ t ∈ R, rnd t, ?_⟩
  have he : avg s (fun x => (g x : ℝ)) = ∑ t ∈ R, p t := by
    rw [← avg_sum]
    exact avg_congr s (fun x _ => (level_sum M _ (hg x)).symm)
  change (d:ℝ) * |avg s _ - _| ≤ _
  rw [he, Nat.cast_sum, ← Finset.sum_sub_distrib]
  apply le_trans (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs ..) (Nat.cast_nonneg d))
  rw [Finset.mul_sum]
  have hh (t) (ht : t ∈ R) : (d:ℝ)*|p t - rnd t| ≤ 4*∑ i ∈ s, avg s (diff (level g t) i) := by
    have h := mul_le_mul_of_nonneg_left (hp' t) (Nat.cast_nonneg d)
    have h' := B t ht
    change (d:ℝ)*(p t - (p t)^2) ≤ _ at h'
    linarith
  apply (Finset.sum_le_sum hh).trans
  rw [← Finset.mul_sum, Finset.sum_comm]
  have h := Finset.sum_le_sum (s := s) (fun i _ => D i)
  simp only [Finset.sum_const, nsmul_eq_mul, s, Finset.card_univ, Fintype.card_fin] at h
  dsimp [s] at *
  linarith

theorem THIRD {n : ℕ} (hn : 3 ≤ n) (a b : Fin n) : ∃ l, l ≠ a ∧ l ≠ b := by
  have h : ({a, b} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Finset.card_le_two (by omega)
  obtain ⟨l, -, hl⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
  exact ⟨l, hl.1, hl.2⟩

def pay (a b c d : ℕ) := min (min a d) (b+c)

theorem pay_lr (a b c d : ℕ) : gap a d + 4*pay a b c d ≤ a+3*d ∧
    gap a d + 4*pay a b c d ≤ 3*a+d := by unfold gap pay; omega

theorem local_gap (a b c d e f g h : ℕ) :
    4*(gap (a+c) (b+d) + gap (e+g) (f+h)) +
      16*(pay a b c d + pay e f g h + pay a b e f + pay c d g h + pay a c e g + pay b d f h) ≤
      12*(a+b+c+d+e+f+g+h) := by
  have h1 := gap_sum a c d b
  have h2 := gap_sum e g h f
  rw [Nat.add_comm d b] at h1
  rw [Nat.add_comm h f] at h2
  have h3 := gap_triangle c h b
  have h4 := gap_triangle g a f
  rw [gap_comm h b] at h3
  rw [gap_comm g a] at h4
  linarith only [h1,h2,h3,h4,(pay_lr a b c d).1,(pay_lr e f g h).2,(pay_lr a b e f).1,
    (pay_lr c d g h).2,(pay_lr a c e g).1,(pay_lr b d f h).2]

def sum8 {n : ℕ} (f : Finset (Fin n) → ℕ) (i j l : Fin n) (x : Finset (Fin n)) :=
  f x + f (insert i x) + f (insert j x) + f (insert i (insert j x)) +
  f (insert l x) + f (insert i (insert l x)) + f (insert j (insert l x)) + f (insert i (insert j (insert l x)))

theorem expand8 {n : ℕ} (s : Finset (Fin n)) (i j l : Fin n) (hi : i ∉ s) (hj : j ∉ s) (hl : l ∉ s)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (f : Finset (Fin n) → ℕ) :
    ∑ x ∈ (insert i (insert j (insert l s))).powerset, f x = ∑ x ∈ s.powerset, sum8 f i j l x := by
  simp [Finset.sum_powerset_insert, hi, hj, hl, hij, hil, hjl, sum8, Finset.sum_add_distrib]
  ac_rfl

def mass2 {n : ℕ} (w : Finset (Fin n) → ℕ) (j : Fin n) (x : Finset (Fin n)) := w x + w (switch j x)

def face {n : ℕ} (w : Finset (Fin n) → ℕ) (i j : Fin n) (x : Finset (Fin n)) :=
  pay (w x) (w (insert i x)) (w (insert j x)) (w (insert i (insert j x)))

set_option maxHeartbeats 2000000 in
theorem cube_var {n : ℕ} (s : Finset (Fin n)) (i j l : Fin n) (hi : i ∉ s) (hj : j ∉ s) (hl : l ∉ s)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (w : Finset (Fin n) → ℕ) :
    ∑ x ∈ s.powerset, sum8 (fun x => gap (mass2 w j x) (mass2 w j (switch i x))) i j l x +
      16*((∑ x ∈ (insert l s).powerset, face w i j x) + (∑ x ∈ (insert j s).powerset, face w i l x) +
        ∑ x ∈ (insert i s).powerset, face w j l x) ≤ 12*∑ x ∈ s.powerset, sum8 w i j l x := by
  simp only [Finset.sum_powerset_insert hi, Finset.sum_powerset_insert hj, Finset.sum_powerset_insert hl,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x hx
  have hix : i ∉ x := fun h => hi (Finset.mem_powerset.mp hx h)
  have hjx : j ∉ x := fun h => hj (Finset.mem_powerset.mp hx h)
  have h := local_gap (w x) (w (insert i x)) (w (insert j x)) (w (insert i (insert j x))) (w (insert l x))
    (w (insert i (insert l x))) (w (insert j (insert l x))) (w (insert i (insert j (insert l x))))
  have i0 : switch i (x) = insert i (x) := by
    have hn : i ∉ (x) := hix
    have he : switch i (x) = insert i (x) := by simp [switch, hn]
    exact he
  have i1 : switch i (insert i (x)) = x := by
    have hn : i ∉ (x) := hix
    have he : switch i (insert i (x)) = x := by simp [switch, Finset.erase_insert hn]
    exact he
  have i2 : switch i (insert j (x)) = insert i (insert j (x)) := by
    have hn : i ∉ (insert j (x)) := by simp [hij, hix]
    have he : switch i (insert j (x)) = insert i (insert j (x)) := by simp [switch, hn]
    exact he
  have i3 : switch i (insert i (insert j (x))) = insert j (x) := by
    have hn : i ∉ (insert j (x)) := by simp [hij, hix]
    have he : switch i (insert i (insert j (x))) = insert j (x) := by simp [switch, Finset.erase_insert hn]
    exact he
  have i4 : switch i (insert l (x)) = insert i (insert l (x)) := by
    have hn : i ∉ (insert l (x)) := by simp [hil, hix]
    have he : switch i (insert l (x)) = insert i (insert l (x)) := by simp [switch, hn]
    exact he
  have i5 : switch i (insert i (insert l (x))) = insert l (x) := by
    have hn : i ∉ (insert l (x)) := by simp [hil, hix]
    have he : switch i (insert i (insert l (x))) = insert l (x) := by simp [switch, Finset.erase_insert hn]
    exact he
  have i6 : switch i (insert j (insert l (x))) = insert i (insert j (insert l (x))) := by
    have hn : i ∉ (insert j (insert l (x))) := by simp [hij, hil, hix]
    have he : switch i (insert j (insert l (x))) = insert i (insert j (insert l (x))) := by simp [switch, hn]
    exact he
  have i7 : switch i (insert i (insert j (insert l (x)))) = insert j (insert l (x)) := by
    have hn : i ∉ (insert j (insert l (x))) := by simp [hij, hil, hix]
    have he : switch i (insert i (insert j (insert l (x)))) = insert j (insert l (x)) := by simp [switch, Finset.erase_insert hn]
    exact he
  have j0 : switch j (x) = insert j (x) := by
    have hn : j ∉ (x) := hjx
    have he : switch j (x) = insert j (x) := by simp [switch, hn]
    exact he
  have j1 : switch j (insert i (x)) = insert i (insert j (x)) := by
    have hn : j ∉ (insert i (x)) := by simp [hij.symm, hjx]
    have he : switch j (insert i (x)) = insert j (insert i (x)) := by simp [switch, hn]
    simpa only [Finset.insert_comm] using he
  have j2 : switch j (insert j (x)) = x := by
    have hn : j ∉ (x) := hjx
    have he : switch j (insert j (x)) = x := by simp [switch, Finset.erase_insert hn]
    exact he
  have j3 : switch j (insert i (insert j (x))) = insert i (x) := by
    have hn : j ∉ (insert i (x)) := by simp [hij.symm, hjx]
    have he : switch j (insert j (insert i (x))) = insert i (x) := by simp [switch, Finset.erase_insert hn]
    simpa only [Finset.insert_comm] using he
  have j4 : switch j (insert l (x)) = insert j (insert l (x)) := by
    have hn : j ∉ (insert l (x)) := by simp [hjl, hjx]
    have he : switch j (insert l (x)) = insert j (insert l (x)) := by simp [switch, hn]
    exact he
  have j5 : switch j (insert i (insert l (x))) = insert i (insert j (insert l (x))) := by
    have hn : j ∉ (insert i (insert l (x))) := by simp [hij.symm, hjl, hjx]
    have he : switch j (insert i (insert l (x))) = insert j (insert i (insert l (x))) := by simp [switch, hn]
    simpa only [Finset.insert_comm] using he
  have j6 : switch j (insert j (insert l (x))) = insert l (x) := by
    have hn : j ∉ (insert l (x)) := by simp [hjl, hjx]
    have he : switch j (insert j (insert l (x))) = insert l (x) := by simp [switch, Finset.erase_insert hn]
    exact he
  have j7 : switch j (insert i (insert j (insert l (x)))) = insert i (insert l (x)) := by
    have hn : j ∉ (insert i (insert l (x))) := by simp [hij.symm, hjl, hjx]
    have he : switch j (insert j (insert i (insert l (x)))) = insert i (insert l (x)) := by simp [switch, Finset.erase_insert hn]
    simpa only [Finset.insert_comm] using he
  simp only [sum8, mass2, i0, i1, i2, i3, i4, i5, i6, i7, j0, j1, j2, j3, j4, j5, j6, j7]
  simp only [face, Finset.insert_comm, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc, gap_comm] at h ⊢
  omega

theorem global_gap {n : ℕ} (hn : 3 ≤ n) (w : Finset (Fin n) → ℕ) (k : ℕ)
    (A : Fin n → Finset (Finset (Fin n))) (B : Fin n → Fin n → Finset (Finset (Fin n)))
    (hB : ∀ i j x, x ∈ B i j ↔ i ∉ x ∧ j ∉ x) (hw : Crit n k A B w)
    (i j : Fin n) : (∑ x, gap (mass2 w j x) (mass2 w j (switch i x))) + 48*k ≤ 12*∑ x, w x := by
  by_cases hij : i = j
  · subst j
    obtain ⟨j, hji, -⟩ := THIRD hn i i
    have h := global_gap hn w k A B hB hw j i
    have hs (x : Finset (Fin n)) : switch i (switch i x) = x := by
      by_cases hi : i ∈ x <;> simp [switch, hi]
    simp [mass2, hs, gap, Nat.add_comm] 
    omega
  · obtain ⟨l,hli,hlj⟩ := THIRD hn i j
    let s := ((Finset.univ.erase i).erase j).erase l
    have mem (z : Fin n) : z ∈ s ↔ z ≠ i ∧ z ≠ j ∧ z ≠ l := by simp [s]; tauto
    have hi : i ∉ s := fun h => (mem _ |>.mp h).1 rfl
    have hj : j ∉ s := fun h => (mem _ |>.mp h).2.1 rfl
    have hl : l ∉ s := fun h => (mem _ |>.mp h).2.2 rfl
    have hu : Finset.univ = insert i (insert j (insert l s)) := by
      ext z; simp only [mem, Finset.mem_univ, Finset.mem_insert, true_iff]; tauto
    have hb (a b c : Fin n) (hab : a ≠ c) (hbc : b ≠ c)
        (H : ∀ z, z ∈ s ↔ z ≠ a ∧ z ≠ b ∧ z ≠ c) : B a b = (insert c s).powerset := by
      ext x; rw [hB, Finset.mem_powerset]
      constructor
      · rintro ⟨ha,hb⟩ z hz
        by_cases e : z = c
        · simp [e]
        · exact Finset.mem_insert_of_mem ((H z).mpr ⟨fun e => ha (e ▸ hz), fun e => hb (e ▸ hz), e⟩)
      · intro h
        refine ⟨fun ha => ?_, fun hb => ?_⟩
        · have := h ha; simp [H, hab] at this
        · have := h hb; simp [H, hbc] at this
    have H1 : k ≤ ∑ x ∈ (insert l s).powerset, face w i j x := by
      rw [← hb _ _ _ hli.symm hlj.symm mem]; exact hw.2 i j hij
    have H2 : k ≤ ∑ x ∈ (insert j s).powerset, face w i l x := by
      rw [← hb _ _ _ hij hlj (fun z => by rw [mem]; tauto)]; exact hw.2 i l hli.symm
    have H3 : k ≤ ∑ x ∈ (insert i s).powerset, face w j l x := by
      rw [← hb j l i (Ne.symm hij) hli (fun z => by rw [mem]; tauto)]; exact hw.2 j l hlj.symm
    have he (f : Finset (Fin n) → ℕ) : ∑ x, f x = ∑ x ∈ s.powerset, sum8 f i j l x := by
      rw [← expand8 s i j l hi hj hl hij hli.symm hlj.symm, ← hu, Finset.powerset_univ]
    rw [he, he w]
    have hv := cube_var s i j l hi hj hl hij hli.symm hlj.symm w
    omega
termination_by if i = j then 1 else 0
decreasing_by simp_all

theorem pow3 {n : ℕ} (hn : 3 ≤ n) :
    2 ^ n = 8 * 2 ^ (n - 3) ∧ 2 ^ (n - 1) = 4 * 2 ^ (n - 3) ∧ 2 ^ (n - 2) = 2 * 2 ^ (n - 3) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have e1 : m + 3 - 3 = m := by omega
  have e2 : m + 3 - 1 = m + 2 := by omega
  have e3 : m + 3 - 2 = m + 1 := by omega
  rw [e1, e2, e3]
  refine ⟨by ring, by ring, by ring⟩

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

theorem mass_total {n : ℕ} (w : Finset (Fin n) → ℕ) (j : Fin n) :
    (∑ x, mass2 w j x) = 2 * ∑ x, w x := by
  have he : (∑ x, w (switch j x)) = ∑ x, w x := by
    apply Finset.sum_bij' (fun x _ => switch j x) (fun x _ => switch j x)
    · simp
    · simp
    · intro x _; by_cases h : j ∈ x <;> simp [switch, h]
    · intro x _; by_cases h : j ∈ x <;> simp [switch, h]
    · simp
  simp only [mass2, Finset.sum_add_distrib, he, two_mul]

theorem residue_le (q k z : ℕ) (hq : 0 < q) : min (k % q) (q-k % q) ≤ gap k (q*z) := by
  have h := Nat.mod_add_div k q
  have hm := Nat.mod_lt k hq
  by_cases hz : z ≤ k/q
  · have h' := Nat.mul_le_mul_left q hz
    unfold gap; omega
  · have h' := Nat.mul_le_mul_left q (show k/q+1 ≤ z by omega)
    rw [Nat.mul_add, Nat.mul_one] at h'
    unfold gap; omega

theorem price_lower : ∃ N : ℕ, 4 ≤ N ∧ ∀ n ≥ N, ∀ (k : ℕ)
    (A : Fin n → Finset (Finset (Fin n))) (B : Fin n → Fin n → Finset (Finset (Fin n)))
    (_hB : ∀ i j x, x ∈ B i j ↔ i ∉ x ∧ j ∉ x) (w : Finset (Fin n) → ℕ),
    Crit n k A B w → let q := 2^(n-3)
    let M := ∑ x, w x
    4*k ≤ M ∧ min (k % q) (q-k % q)*n.log2 ≤ 256*n*(M-4*k) := by
  obtain ⟨T,hT, hp⟩ : ∃ T : ℕ, 1 ≤ T ∧ ∀ d ≥ T, 192*(d+1)^5 ≤ 2^d :=
    ⟨6*(192*6^5+1), by decide, fun _ h => poly_five _ _ h⟩
  refine ⟨2^(16*T), (by calc 4 = 2^2 := by decide
                            _ ≤ (2:ℕ)^(16*T) := Nat.pow_le_pow_right (by decide) (by omega)), ?_⟩
  intro n hn k A B hB w hw
  let q := 2^(n-3)
  let M := ∑ x, w x
  let E := M-4*k
  let d := n.log2 / 16
  have hn4 : 4 ≤ n := le_trans (show 2^2 ≤ (2:ℕ)^(16*T) from Nat.pow_le_pow_right (by decide) (by omega)) hn
  have hn0 : n ≠ 0 := by omega
  have hdT : T ≤ d := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 16)).mpr
    rw [Nat.mul_comm]; exact (Nat.le_log2 hn0).mpr hn
  have hd : 0 < d := by omega
  have hl : n.log2 < 16*(d+1) := by dsimp [d]; omega
  have hl2 : n.log2 ≤ 32*d := by omega
  have hdn : d ≤ n := by
    have he := Nat.lt_two_pow_self (n := n.log2)
    have he' := Nat.log2_self_le hn0
    dsimp [d]; omega
  have hp2 := (pow3 (by omega : 3 ≤ n)).1
  change 2^n = 8*q at hp2
  have hq : 0 < q := by positivity
  let j : Fin n := ⟨0, by omega⟩
  have hgap := fun i => global_gap (by omega : 3 ≤ n) w k A B hB hw i j
  have hmin : 4*k ≤ M := by have := hgap j; change _ + 48*k ≤ 12*M at this; omega
  have hM : M = 4*k+E := by dsimp [E]; omega
  refine ⟨hmin, ?_⟩
  change min (k % q) (q-k % q)*n.log2 ≤ 256*n*E
  by_cases heasy : q*n.log2 ≤ n*E
  · have hr := Nat.mul_le_mul_right n.log2 ((Nat.min_le_left _ (q-k % q)).trans (Nat.mod_lt k hq).le)
    nlinarith only [hr, heasy, Nat.zero_le (n*E)]
  have hp' : 12*d^2*((3^d)^2)*n.log2 ≤ n := by
    have h1 : 12*d^2*n.log2 ≤ 192*(d+1)^5 := by
      calc
        _ ≤ 12*(d+1)^2*(16*(d+1)) := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) hl.le
        _ ≤ _ := by nlinarith only [Nat.zero_le d, Nat.zero_le (d^2), Nat.zero_le (d^3), Nat.zero_le (d^4), Nat.zero_le (d^5)]
    have h2 : (3^d)^2 ≤ (2:ℕ)^(4*d) := by
      rw [← pow_mul, Nat.mul_comm d, pow_mul, pow_mul]
      exact Nat.pow_le_pow_left (by decide) _
    calc
      _ = (12*d^2*n.log2)*(3^d)^2 := by ring
      _ ≤ 2^d * 2^(4*d) := Nat.mul_le_mul (h1.trans (hp d hdT)) h2
      _ = 2^(5*d) := by rw [← pow_add]; congr 1; omega
      _ ≤ 2^n.log2 := Nat.pow_le_pow_right (by decide) (by dsimp [d]; omega)
      _ ≤ n := Nat.log2_self_le hn0
  have hprod : d^2*(3^d)^2*(12*E) ≤ 8*q := by
    have ht := Nat.mul_le_mul_left (12*d^2*(3^d)^2) (Nat.le_of_not_ge heasy)
    have ht2 := Nat.mul_le_mul_left q hp'
    have hnt : n*(d^2*(3^d)^2*(12*E)) ≤ n*q := by nlinarith only [ht,ht2]
    have := Nat.le_of_mul_le_mul_left hnt (by omega : 0 < n)
    omega
  let g := mass2 w j
  let v : ℝ := (12*(E:ℝ))/(8*q)
  have hv (i) : avg Finset.univ (fun x => (gap (g x) (g (switch i x)) : ℝ)) ≤ v := by
    have ht := hgap i
    change (∑ x, gap (g x) (g (switch i x))) + 48*k ≤ 12*M at ht
    have ht' : (∑ x, gap (g x) (g (switch i x))) ≤ 12*E := by omega
    unfold avg v
    simp only [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin, ← Nat.cast_sum]
    rw [show (2:ℝ)^n = 8*q by exact_mod_cast hp2]
    exact div_le_div_of_nonneg_right (by exact_mod_cast ht') (by positivity)
  have hv' : (d:ℝ)^2*((3:ℝ)^d)^2*v ≤ 1 := by
    dsimp [v]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    exact_mod_cast (by simpa using hprod : d^2*(3^d)^2*(12*E) ≤ 1*(8*q))
  obtain ⟨z,hz⟩ := integer_var g d v hv hv'
  have hg : avg Finset.univ (fun x => (g x : ℝ)) = (2*M)/(8*q:ℝ) := by
    simp only [avg, Finset.powerset_univ, Finset.card_univ, Fintype.card_fin, ← Nat.cast_sum, g, mass_total]
    rw [show (2:ℝ)^n = 8*q by exact_mod_cast hp2]
    simp [M]
  rw [hg] at hz
  have hdif : (d:ℝ)*|(M:ℝ)-4*q*z| ≤ 24*n*E := by
    have hq' : (0:ℝ) < 8*q := by positivity
    rw [div_sub' (ne_of_gt hq'), abs_div, abs_of_pos hq'] at hz
    dsimp only [v] at hz
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff_of_pos_right hq'] at hz
    have he : (2:ℝ)*M - 8*q*z = 2*(M-4*q*z) := by ring
    rw [he, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)] at hz
    linarith
  have hres := residue_le q k z hq
  have hdist : 4*gap k (q*z) ≤ gap M (4*q*z) + E := by
    have he := gap_triangle (4*k) M (4*q*z)
    have he' : gap (4*k) (4*q*z) = 4*gap k (q*z) := by
      simp only [gap, Nat.mul_assoc, ← Nat.mul_sub, Nat.mul_add]
    rw [he'] at he
    simp only [gap, hM] at he ⊢
    omega
  have hg' : d*gap M (4*q*z) ≤ 24*n*E := by
    exact_mod_cast (by simpa only [gap_real, Nat.cast_mul, Nat.cast_ofNat] using hdif :
      (d:ℝ)*(gap M (4*q*z) : ℝ) ≤ 24*n*E)
  have he1 := Nat.mul_le_mul_left d (le_trans (Nat.mul_le_mul_left 4 hres) hdist)
  have he2 := Nat.mul_le_mul_right E hdn
  have he3 := Nat.mul_le_mul_left (min (k % q) (q-k % q)) hl2
  nlinarith only [hg', he1, he2, he3, Nat.zero_le (n*E)]

theorem switch_twice {ι : Type} [DecidableEq ι] (i : ι) (x : Finset ι) : switch i (switch i x) = x := by
  by_cases h : i ∈ x <;> simp [switch,h]

theorem switch_other {ι : Type} [DecidableEq ι] (i j : ι) (x : Finset ι) (hne : j ≠ i) :
    j ∈ switch i x ↔ j ∈ x := by by_cases h : i ∈ x <;> simp [switch, h, hne]

open Classical in
noncomputable def blockEquiv {n m b l L : ℕ} (e : ((Fin m × Fin b) ⊕ Fin l) ≃ Fin n)
    (p : Finset (Fin b) ≃ Fin L) : Finset (Fin n) ≃ (Fin m → Fin L) × Finset (Fin l) where
  toFun x := (fun j => p (Finset.univ.filter (fun u => e (.inl (j,u)) ∈ x)),
    Finset.univ.filter (fun v => e (.inr v) ∈ x))
  invFun yr := Finset.univ.filter (fun i => match e.symm i with
    | .inl (j,u) => u ∈ p.symm (yr.1 j)
    | .inr v => v ∈ yr.2)
  left_inv x := by
    ext i
    obtain ⟨z,rfl⟩ := e.surjective i
    rcases z with ⟨j,u⟩ | v <;> simp
  right_inv yr := by
    obtain ⟨y,r⟩ := yr
    apply Prod.ext
    · funext j
      apply p.symm.injective
      ext u; simp
    · ext v; simp

theorem block_only {n m b l L : ℕ} (hm : 0 < m) (e : ((Fin m × Fin b) ⊕ Fin l) ≃ Fin n)
    (p : Finset (Fin b) ≃ Fin L) (i : Fin n) :
    ∃ j : Fin m, ∀ x, ∀ k ≠ j, ((blockEquiv e p) (switch i x)).1 k = ((blockEquiv e p) x).1 k := by
  obtain ⟨z,rfl⟩ := e.surjective i
  rcases z with ⟨j,u⟩ | v
  · refine ⟨j, fun x k h => ?_⟩
    apply congrArg p
    ext t
    simp [switch_other, h]
  · refine ⟨⟨0,hm⟩, fun x k _ => ?_⟩
    apply congrArg p
    ext t
    simp [switch_other]

variable {X Y : Type} [Fintype X] {m L : ℕ}

def covered (R : X ≃ (Fin m → Fin L) × Y) (t : ℕ) (x : X) := ∃ j, ((R x).1 j).val < t

def onlyAt (R : X ≃ (Fin m → Fin L) × Y) (t : ℕ) (j : Fin m) (x : X) :=
  ((R x).1 j).val < t ∧ ∀ k, ((R x).1 k).val < t → k = j

open Classical in
theorem sole_count (R : X ≃ (Fin m → Fin L) × Y) (t : ℕ) (j : Fin m) :
    m*(Finset.univ.filter (onlyAt R t j)).card ≤ Fintype.card X := by
  classical
  let S := Finset.univ.filter (onlyAt R t j)
  let F := fun (z : Fin m × ↥S) => R.symm
    (fun k => (R z.2.val).1 (Equiv.swap j z.1 k), (R z.2.val).2)
  have htag (z : Fin m × ↥S) : onlyAt R t z.1 (F z) := by
    have hz := (Finset.mem_filter.mp z.2.property).2
    dsimp only [F]
    rw [onlyAt, Equiv.apply_symm_apply]
    refine ⟨by simpa using hz.1, fun k hk => ?_⟩
    have h := hz.2 _ hk
    simpa using congrArg (Equiv.swap j z.1) h
  have hinj : Function.Injective F := by
    rintro ⟨i,x⟩ ⟨k,y⟩ he
    have hi := htag (i,x)
    have hk := htag (k,y)
    rw [he] at hi
    have hki := hi.2 k hk.1
    change k = i at hki
    subst k
    have h := R.symm.injective he
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    congr 1
    apply Subtype.ext
    apply R.injective
    refine Prod.ext ?_ ?_
    swap
    · exact h2
    funext v
    simpa using congrFun h1 (Equiv.swap j i v)
  simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] using Fintype.card_le_of_injective F hinj

open Classical in
theorem fixed_count (R : X ≃ (Fin m → Fin L) × Y) (t : Fin L) (j : Fin m) :
    L*(Finset.univ.filter (fun x => (R x).1 j = t)).card ≤ Fintype.card X := by
  classical
  let S := Finset.univ.filter (fun x => (R x).1 j = t)
  let F := fun (z : Fin L × ↥S) => R.symm (Function.update (R z.2.val).1 j z.1, (R z.2.val).2)
  have hinj : Function.Injective F := by
    rintro ⟨i,x⟩ ⟨k,y⟩ he
    have h := R.symm.injective he
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    have hik : i = k := by simpa using congrFun h1 j
    subst k
    congr 1
    apply Subtype.ext
    apply R.injective
    refine Prod.ext ?_ ?_
    swap
    · exact h2
    funext v
    by_cases hv : v = j
    · subst v
      exact (Finset.mem_filter.mp x.property).2.trans (Finset.mem_filter.mp y.property).2.symm
    · simpa [hv] using congrFun h1 v
  simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] using Fintype.card_le_of_injective F hinj

open Classical in
noncomputable def coverSet (R : X ≃ (Fin m → Fin L) × Y) (t : ℕ) := Finset.univ.filter (covered R t)

theorem cover_step (R : X ≃ (Fin m → Fin L) × Y) (t : ℕ) (ht : t < L) (hm : 0 < m) (hL : m*m ≤ L) :
    m*((coverSet R (t+1)).card - (coverSet R t).card) ≤ Fintype.card X := by
  classical
  let D := coverSet R (t+1) \ coverSet R t
  have hsub : coverSet R t ⊆ coverSet R (t+1) := by
    intro x hx
    obtain ⟨j,hj⟩ := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨by simp, j, by omega⟩
  have he : D.card = (coverSet R (t+1)).card - (coverSet R t).card := Finset.card_sdiff_of_subset hsub
  have hcov : D ⊆ Finset.univ.biUnion (fun j => Finset.univ.filter (fun x => (R x).1 j = (⟨t,ht⟩ : Fin L))) := by
    intro x hx
    obtain ⟨hy,hn⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨j,hj⟩ := (Finset.mem_filter.mp hy).2
    have hj' : ¬ ((R x).1 j).val < t := fun h => hn (Finset.mem_filter.mpr ⟨by simp, j,h⟩)
    exact Finset.mem_biUnion.mpr ⟨j, by simp, Finset.mem_filter.mpr ⟨by simp, Fin.ext (by change ((R x).1 j).val = t; omega)⟩⟩
  let a := fun j : Fin m => (Finset.univ.filter (fun x => (R x).1 j = (⟨t,ht⟩ : Fin L))).card
  have h1 : D.card ≤ ∑ j, a j := (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  have h2 := Finset.sum_le_sum (s := Finset.univ) (fun j _ => fixed_count R ⟨t,ht⟩ j)
  change ∑ j, L*a j ≤ _ at h2
  rw [← Finset.mul_sum] at h2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] at h2
  rw [← he]
  apply Nat.le_of_mul_le_mul_left (c := m) _ hm
  calc
    _ = (m*m)*D.card := by ring
    _ ≤ L*(∑ j, a j) := Nat.mul_le_mul hL h1
    _ ≤ _ := h2

def boundary {n : ℕ} (S : Finset (Finset (Fin n))) (i : Fin n) :=
  Finset.univ.filter (fun x => ¬ (x ∈ S ↔ switch i x ∈ S))

theorem cover_boundary {n : ℕ} (R : Finset (Fin n) ≃ (Fin m → Fin L) × Y) (t : ℕ) (i : Fin n)
    (j : Fin m) (hj : ∀ x, ∀ k ≠ j, (R (switch i x)).1 k = (R x).1 k) :
    m*(boundary (coverSet R t) i).card ≤ 2*2^n := by
  classical
  let S := coverSet R t
  let U := Finset.univ.filter (onlyAt R t j)
  have he (x) (hx : x ∈ S) (hn : switch i x ∉ S) : x ∈ U := by
    have h (k) (hk : ((R x).1 k).val < t) : k = j := by
      by_contra hne
      apply hn
      exact Finset.mem_filter.mpr ⟨by simp, k, by rwa [hj _ _ hne]⟩
    obtain ⟨k,hk⟩ := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨by simp, h k hk ▸ hk, h⟩
  have hb : boundary S i ⊆ U ∪ U.image (switch i) := by
    intro x hx
    have hx' := (Finset.mem_filter.mp hx).2
    by_cases h : x ∈ S
    · exact Finset.mem_union_left _ (he x h (by tauto))
    · have hh := he (switch i x) (by tauto) (by rwa [switch_twice])
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hh, switch_twice _ _⟩)
  have h1 := (Finset.card_le_card hb).trans (Finset.card_union_le _ _)
  have h2 := Finset.card_image_le (s := U) (f := switch i)
  have h3 : m*U.card ≤ 2^n := by simpa [U] using sole_count R t j
  have h4 := Nat.mul_le_mul_left m (h1.trans (Nat.add_le_add_left h2 U.card))
  change m*(boundary S i).card ≤ _
  rw [Nat.mul_add] at h4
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

def ink {α : Type} [DecidableEq α] (S : Finset α) (x : α) : ℕ := if x ∈ S then 1 else 0

def quad {n : ℕ} (f : Finset (Fin n) → ℕ) (i j : Fin n) (x : Finset (Fin n)) :=
  f x + f (insert j x) + (f (insert i x) + f (insert i (insert j x)))

theorem cover_face {n : ℕ} (S : Finset (Finset (Fin n))) (i j : Fin n) (hij : i ≠ j)
    (B : Finset (Finset (Fin n))) (hB : ∀ x, x ∈ B ↔ i ∉ x ∧ j ∉ x) :
    S.card ≤ 4*(∑ x ∈ B, min (ink S x) (ink S (insert i (insert j x)))) +
      4*((boundary S i).card + (boundary S j).card) := by
  classical
  let s := (Finset.univ.erase i).erase j
  have hm (z : Fin n) : z ∈ s ↔ z ≠ j ∧ z ≠ i := by simp [s]
  have hi : i ∉ s := by simp [hm]
  have hj : j ∉ s := by simp [hm]
  have hU : Finset.univ = insert i (insert j s) := by ext z; simp [hm]; tauto
  have hB' : B = s.powerset := by
    ext x; rw [hB, Finset.mem_powerset]
    constructor
    · rintro ⟨h1,h2⟩ z hz; exact (hm z).mpr ⟨fun e => h2 (e ▸ hz), fun e => h1 (e ▸ hz)⟩
    · intro h; exact ⟨fun e => hi (h e), fun e => hj (h e)⟩
  have he (F : Finset (Finset (Fin n))) : F.card = ∑ x ∈ B, quad (ink F) i j x := by
    have hsum : F.card = ∑ x, ink F x := by simp [ink]
    rw [hsum, ← Finset.powerset_univ, hU, hB', Finset.sum_powerset_insert (by simp [hij,hi])]
    simp only [Finset.sum_powerset_insert hj, quad, Finset.sum_add_distrib]
  rw [he S, he (boundary S i), he (boundary S j), ← Finset.sum_add_distrib]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x hx
  obtain ⟨hix,hjx⟩ := (hB x).mp hx
  have hix' : i ∉ insert j x := by simp [hij,hix]
  have e1 : switch i x = insert i x := by simp [switch,hix]
  have e2 : switch j x = insert j x := by simp [switch,hjx]
  have e3 : switch i (insert j x) = insert i (insert j x) := by simp [switch,hix']
  have hbad (F : Finset (Finset (Fin n))) (y : Finset (Fin n)) (hy : y ∈ F)
      (he : y = x ∨ y = insert j x) : 1 ≤ quad (ink F) i j x := by
    rcases he with rfl | rfl <;> simp only [quad, ink, hy, ↓reduceIte] <;> omega
  have ht : quad (ink S) i j x ≤ 4 := by
    unfold quad ink; split_ifs <;> omega
  by_cases h1 : x ∈ boundary S i
  · have := hbad _ _ h1 (Or.inl rfl); omega
  by_cases h2 : x ∈ boundary S j
  · have := hbad _ _ h2 (Or.inl rfl); omega
  by_cases h3 : insert j x ∈ boundary S i
  · have := hbad _ _ h3 (Or.inr rfl); omega
  simp only [boundary, Finset.mem_filter, Finset.mem_univ, true_and, not_not, e1,e2,e3] at h1 h2 h3
  by_cases hx' : x ∈ S
  · have ht' := h3.mp (h2.mp hx')
    simp only [ink, hx', ht', ↓reduceIte, Nat.min_self]
    omega
  · have a := mt h1.mpr hx'
    have b := mt h2.mpr hx'
    have c := mt h3.mpr b
    simp [quad, ink, hx', a, b, c]

theorem choose_size {n m L : ℕ} (hm : 0 < m) (hL : m*m ≤ L) (R : Finset (Fin n) ≃ (Fin m → Fin L) × Y)
    (hs : ∀ i, ∃ j, ∀ x, ∀ k ≠ j, (R (switch i x)).1 k = (R x).1 k)
    (v H : ℕ) (_hv : v ≤ 2^n) (hH : 2^n ≤ m*H) :
    ∃ S : Finset (Finset (Fin n)), S.card ≤ v+17*H ∧
      (S = Finset.univ ∨ v+16*H ≤ S.card) ∧ ∀ i, (boundary S i).card ≤ 2*H := by
  classical
  by_cases hg : 2^n ≤ v+16*H
  · refine ⟨Finset.univ, by simpa using hg.trans (by omega), Or.inl rfl, fun i => ?_⟩
    simp [boundary]
  · have hall : coverSet R L = Finset.univ := by
      ext x; simp only [coverSet, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact ⟨⟨0,hm⟩, Fin.is_lt _⟩
    have hex : ∃ t, v+16*H ≤ (coverSet R t).card := ⟨L, by rw [hall]; simpa using (le_of_not_ge hg)⟩
    let t := Nat.find hex
    have ht : v+16*H ≤ (coverSet R t).card := Nat.find_spec hex
    have htL : t ≤ L := Nat.find_min' hex (by rw [hall]; simpa using (le_of_not_ge hg))
    refine ⟨coverSet R t, ?_, Or.inr ht, fun i => ?_⟩
    · cases ht' : t with
      | zero =>
        have he : coverSet R 0 = ∅ := by ext x; simp [coverSet, covered]
        rw [he]; simp
      | succ u =>
        have hu : ¬ v+16*H ≤ (coverSet R u).card := Nat.find_min hex (by change u < t; omega)
        have hstep := cover_step R u (by omega) hm hL
        rw [ht'] at ht
        have h' : (coverSet R (u+1)).card - (coverSet R u).card ≤ H :=
          Nat.le_of_mul_le_mul_left (hstep.trans (by simpa using hH)) hm
        omega
    · obtain ⟨j,hj⟩ := hs i
      have h := cover_boundary R t i j hj
      apply Nat.le_of_mul_le_mul_left (c := m) _ hm
      nlinarith only [h, Nat.mul_le_mul_left 2 hH]

theorem price_upper {n : ℕ} (hn : 64 ≤ n) (k : ℕ) (hk : 2*2^(n-3) ≤ k)
    (A : Fin n → Finset (Finset (Fin n))) (hA : ∀ i x, x ∈ A i ↔ i ∉ x)
    (B : Fin n → Fin n → Finset (Finset (Fin n))) (hB : ∀ i j x, x ∈ B i j ↔ i ∉ x ∧ j ∉ x) :
    ∃ w : Finset (Fin n) → ℕ, Crit n k A B w ∧ n*((∑ x, w x)-4*k) ≤ 4096*2^(n-3)*n.log2 := by
  let d := n.log2
  let b := 2*(d+1)
  let m := n/b
  let L := 2^b
  let q := 2^(n-3)
  have hq : 0 < q := by positivity
  have hb : 0 < b := by dsimp [b]; omega
  have hd : 6 ≤ d := (Nat.le_log2 (by omega : n ≠ 0)).mpr hn
  have hbnd (t : ℕ) (ht : 4 ≤ t) : 2*(t+1) ≤ 2^t := by
    induction t, ht using Nat.le_induction with
    | base => decide
    | succ t ht ih => rw [pow_succ]; omega
  have hbn : b ≤ n := (hbnd d (by omega)).trans (Nat.log2_self_le (by omega))
  have hm : 0 < m := Nat.div_pos hbn hb
  have hmn : m*b ≤ n := Nat.div_mul_le_self _ _
  have hnm : n ≤ 8*m*d := by
    have h := Nat.lt_mul_div_succ n hb
    change n < b*(m+1) at h
    dsimp [b] at h
    nlinarith only [h, hm, hd, Nat.mul_le_mul_left d (show 1 ≤ m by omega), Nat.mul_le_mul_left m (by omega : 1 ≤ d)]
  have hL : m*m ≤ L := by
    have h1 : m ≤ 2^(d+1) := (Nat.div_le_self n b).trans Nat.lt_log2_self.le
    dsimp [L,b]; rw [Nat.two_mul, pow_add]
    exact Nat.mul_le_mul h1 h1
  let l := n-m*b
  let e : ((Fin m × Fin b) ⊕ Fin l) ≃ Fin n := Fintype.equivOfCardEq (by
    simp [l]; omega)
  let p : Finset (Fin b) ≃ Fin L := Fintype.equivOfCardEq (by simp [L])
  let R := blockEquiv e p
  let H := 2^n / m + 1
  have hH : 2^n ≤ m*H := (Nat.lt_mul_div_succ _ hm).le
  have hH' : m*H ≤ 2*2^n := by
    have h1 := Nat.div_mul_le_self (2^n) m
    have h2 := (Nat.div_le_self n b).trans (Nat.lt_two_pow_self (n := n)).le
    change m ≤ 2^n at h2
    dsimp only [H]
    nlinarith only [h1,h2]
  obtain ⟨hpow,hpow1,hpow2⟩ := pow3 (by omega : 3 ≤ n)
  change 2^n = 8*q at hpow
  change 2^(n-1) = 4*q at hpow1
  change 2^(n-2) = 2*q at hpow2
  let a := k/(2*q)
  let r := k % (2*q)
  have ha : 1 ≤ a := Nat.div_pos hk (by positivity)
  have hr : r < 2*q := Nat.mod_lt _ (by positivity)
  have hkr : r+2*q*a = k := Nat.mod_add_div _ _
  obtain ⟨S, hS, hs, hbd⟩ := choose_size hm hL R (block_only hm e p) (4*r) H (by omega) hH
  let w := fun x => a+ink S x
  have hu (x) : ink S x ≤ 1 := by unfold ink; split <;> omega
  refine ⟨w, ⟨fun i => ?_, fun i j hij => ?_⟩, ?_⟩
  · have hcard := cardA i (A i) (hA i)
    rw [hpow1] at hcard
    have h1 := Finset.sum_le_sum (s := A i) (f := fun _ => a) (g := fun x => min (w x) (w (insert i x)))
      (fun x _ => by dsimp [w]; omega)
    simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, hcard] at h1
    have h2 := Nat.mul_le_mul_left (2*q) ha
    nlinarith only [h1,hr,hkr,h2]
  · have hcard := cardB i j hij (B i j) (hB i j)
    rw [hpow2] at hcard
    let G := fun x => min (ink S x) (ink S (insert i (insert j x)))
    have hface : r ≤ ∑ x ∈ B i j, G x := by
      rcases hs with h | h
      · subst S
        simpa [G, ink, hcard] using hr.le
      · have h1 := cover_face S i j hij (B i j) (hB i j)
        change S.card ≤ 4*(∑ x ∈ B i j, G x)+_ at h1
        have h2 := hbd i
        have h3 := hbd j
        omega
    have h1 := Finset.sum_le_sum (s := B i j) (f := fun x => a + G x)
      (g := fun x => min (min (w x) (w (insert i (insert j x)))) (w (insert i x) + w (insert j x)))
      (fun x _ => by dsimp [w,G]; have := hu x; omega)
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, hcard] at h1
    omega
  · have hmass : ∑ x, w x = 8*q*a + S.card := by simp [w, ink, Finset.sum_add_distrib, hpow]
    have h1 : (∑ x, w x) - 4*k ≤ 17*H := by
      rw [hmass]; apply Nat.sub_le_of_le_add; nlinarith only [hkr, hS]
    have h2 := Nat.mul_le_mul hnm h1
    have h3 := Nat.mul_le_mul_left (136*d) hH'
    rw [hpow] at h3
    change _ ≤ 4096*q*d
    nlinarith only [h2,h3,Nat.zero_le (q*d)]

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

theorem minimal_price {n : ℕ} (k : ℕ)
    (A : Fin n → Finset (Finset (Fin n))) (hA : ∀ i x, x ∈ A i ↔ i ∉ x)
    (B : Fin n → Fin n → Finset (Finset (Fin n))) (hB : ∀ i j x, x ∈ B i j ↔ i ∉ x ∧ j ∉ x) :
    ∃ w, Crit n k A B w ∧ ∀ v, Crit n k A B v → (∑ x, w x) ≤ ∑ x, v x := by
  classical
  have hex : ∃ M, ∃ w, Crit n k A B w ∧ (∑ x, w x) = M :=
    ⟨_, fun _ => k, Crit_const k A hA B hB, rfl⟩
  obtain ⟨w,hw,hm⟩ := Nat.find_spec hex
  exact ⟨w,hw,fun v hv => hm ▸ Nat.find_min' hex ⟨v,hv,rfl⟩⟩

end PEqualNP.Outside.L_meta_60920_aux

theorem PEqualNP.Outside.L_meta_60920 :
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
∃ C N : Nat, 0 < C ∧ 4 ≤ N ∧ ∀ n : Nat, N ≤ n →
  let W := Finset (Fin n)
  let q := 2^(n-3)
  ∀ k : Nat, 0 < k →
    let r := k % q
    let ρ := min r (q-r)
    ∃ w : W → Nat, keeps n (k-1) w ∧
      (∀ v : W → Nat, keeps n (k-1) v → (∑ x, w x) ≤ ∑ x, v x) ∧
      (let M := ∑ x, w x
       let E := M-4*k
       4*k ≤ M ∧ ρ * Nat.log2 n ≤ C*n*E ∧ (2*q ≤ k → n*E ≤ C*q*Nat.log2 n)) := by
  intro accepts keeps
  have reduce (n : ℕ) : ∃ (A : Fin n → Finset (Finset (Fin n)))
      (B : Fin n → Fin n → Finset (Finset (Fin n))),
      (∀ i x, x ∈ A i ↔ i ∉ x) ∧ (∀ i j x, x ∈ B i j ↔ i ∉ x ∧ j ∉ x) ∧
      ∀ k : ℕ, 0 < k → ∀ w : Finset (Fin n) → ℕ, keeps n (k-1) w ↔ PEqualNP.Outside.L_meta_60920_aux.Crit n k A B w := by
    have key : ∀ S : Finset (Fin n), ∃ L : List (Finset (Fin n) → Bool),
        PEqualNP.Outside.L_meta_60920_aux.IsIn n S L ∧
        ∀ (live : Finset (Fin n) → Prop) (p : ℕ),
          (accepts n live S p ↔ PEqualNP.Outside.L_meta_60920_aux.Acc n L live p) := by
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
            (PEqualNP.Outside.L_meta_60920_aux.Acc n (Lf S) (fun x => lost x < w x) p ↔
              PEqualNP.Outside.L_meta_60920_aux.Acc n (Lf S) (fun _ => True) p) := by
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
        @PEqualNP.Outside.L_meta_60920_aux.Crit n (fun a b => Classical.propDecidable (a = b)) k A B w := by
      intro k hk w
      rw [hk2 w (k - 1), @PEqualNP.Outside.L_meta_60920_aux.part2 n (fun a b => Classical.propDecidable (a = b))
        Lf hLf w (k - 1) A hAm B hBm]
      unfold PEqualNP.Outside.L_meta_60920_aux.Crit
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun i => by have := h1 i; omega, fun i j hij => by have := h2 i j hij; omega⟩
      · rintro ⟨h1, h2⟩
        exact ⟨fun i => by have := h1 i; omega, fun i j hij => by have := h2 i j hij; omega⟩
    refine ⟨A, B, hAm, hBm, ?_⟩
    intro k hk w
    rw [hcrit k hk w]
    exact (congrArg (fun I : DecidableEq (Fin n) => @PEqualNP.Outside.L_meta_60920_aux.Crit n I k A B w) (Subsingleton.elim _ _)).to_iff
  obtain ⟨N,hN,lower⟩ := PEqualNP.Outside.L_meta_60920_aux.price_lower
  refine ⟨4096, max N 64, by decide, by omega, ?_⟩
  intro n hn
  dsimp only
  intro k hk
  obtain ⟨A,B,hA,hB,hc⟩ := reduce n
  obtain ⟨w,hw,hmin⟩ := PEqualNP.Outside.L_meta_60920_aux.minimal_price k A hA B hB
  obtain ⟨hfloor,hres⟩ := lower n (by omega) k A B hB w hw
  refine ⟨w,(hc k hk w).mpr hw,fun v hv => hmin v ((hc k hk v).mp hv),hfloor,?_,?_⟩
  · exact hres.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 256 ≤ 4096)))
  · intro hk'
    obtain ⟨v,hv,hb⟩ := PEqualNP.Outside.L_meta_60920_aux.price_upper (by omega : 64 ≤ n) k hk' A hA B hB
    exact (Nat.mul_le_mul_left n (Nat.sub_le_sub_right (hmin v hv) _)).trans hb
