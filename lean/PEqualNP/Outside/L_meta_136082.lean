import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_136082_aux.base

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open scoped BigOperators

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w =
      wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

theorem split_at {α : Type} : ∀ (l : List α) (p : ℕ) (g : α), l[p]? = some g →
    ∃ pre post, l = pre ++ g :: post ∧ pre.length = p := by
  intro l
  induction l with
  | nil => intro p g h; simp at h
  | cons x l ih =>
    intro p g h
    cases p with
    | zero =>
      simp at h
      subst h
      exact ⟨[], l, rfl, rfl⟩
    | succ p =>
      simp at h
      obtain ⟨pre, post, rfl, rfl⟩ := ih p g h
      exact ⟨x :: pre, post, rfl, rfl⟩


theorem getD_ofFn {α : Type} (m : ℕ) (F : Fin m → α) (d : α) (j : Fin m) :
    (List.ofFn F).getD j d = F j := by
  simp

theorem gate_value {d : ℕ} (C : Circuit) (x : Fin d → Bool) (p : Nat) (g : Gate)
    (hp : C.gates[p]? = some g) :
    (C.wires (List.ofFn x)).getD (d + p) false =
      g.op.eval (g.inputs.map fun a =>
        if a < d + p then (C.wires (List.ofFn x)).getD a false else false) := by
  obtain ⟨pre, post, hgs, plen⟩ := split_at C.gates p g hp
  let w := wiresFrom pre (List.ofFn x)
  have wl : w.length = d + p := by simp [w, length_wiresFrom, plen]
  simp only [Circuit.wires, hgs, List.foldl_append, List.foldl_cons]
  change (wiresFrom post (w ++ [g.op.eval (g.inputs.map (fun i => w.getD i false))])).getD
        (d + p) false = _
  rw [getD_wiresFrom _ _ _ (by simp [wl])]
  have headValue : (w ++ [g.op.eval (g.inputs.map (fun i => w.getD i false))]).getD (d + p) false =
      g.op.eval (g.inputs.map (fun i => w.getD i false)) := by rw [← wl]; simp
  rw [headValue]
  congr 1
  apply List.map_congr_left
  intro a ha
  by_cases h : a < d + p
  · rw [ite_eq_left (by simpa [wl] using h)]
    change w.getD a false = (wiresFrom post
           (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])).getD a false
    rw [getD_wiresFrom post (w ++ [_]) a (by simp [wl]; omega)]
    rw [List.getD_append _ _ _ _ (by simpa [wl] using h)]
  · rw [ite_eq_right (by simpa [wl] using h), List.getD_eq_default _ _ (by omega)]


def isNot (g : Gate) : Bool :=
  match g.op with
  | GateOp.not => true
  | _ => false

theorem isNot_iff (g : Gate) : isNot g = true ↔ g.op = GateOp.not := by
  unfold isNot
  cases g.op <;> simp

theorem ao_len (l : List Gate) (p : Gate → Bool) :
    (l.zipIdx.filter (fun x => !p x.1)).length + (l.filter p).length = l.length := by
  have h1 : (l.zipIdx.filter (fun x => !p x.1)).length = l.countP (fun g => !p g) := by
    rw [← List.countP_eq_length_filter]
    have : l.zipIdx.countP (fun x => !p x.1) = (l.zipIdx.map Prod.fst).countP (fun g => !p g) := by
      rw [List.countP_map]; rfl
    rw [this, List.zipIdx_map_fst]
  have h3 := List.length_eq_countP_add_countP p (l := l)
  have h4 : l.countP (fun a => decide ¬ p a = true) = l.countP (fun g => !p g) := by
    apply List.countP_congr
    intro g _
    simp
  have h5 : (l.filter p).length = l.countP p := List.countP_eq_length_filter.symm
  omega

theorem not_len (C : Circuit) :
    (C.gates.zipIdx.filter (fun x => !isNot x.1)).length + PEqualNP.NotBracket.notCount C = C.gates.length := by
  have h1 := ao_len C.gates isNot
  have h2 : PEqualNP.NotBracket.notCount C = (C.gates.filter isNot).length := by
    unfold PEqualNP.NotBracket.notCount
    congr 1
    apply List.filter_congr
    intro g _
    unfold isNot
    cases g.op <;> simp
  omega

def gin (g : Gate) : List ℕ := if isNot g = true then g.inputs.take 1 else g.inputs

theorem eval_gin (g : Gate) (F G : ℕ → Bool) (h : ∀ a ∈ gin g, F a = G a) :
    g.op.eval (g.inputs.map F) = g.op.eval (g.inputs.map G) := by
  unfold gin at h
  by_cases hn : isNot g = true
  · rw [ite_eq_left hn] at h
    rw [(isNot_iff g).mp hn]
    cases hi : g.inputs with
    | nil => rfl
    | cons a t =>
      rw [hi] at h
      have := h a (by simp)
      simp [GateOp.eval, this]
  · rw [ite_eq_right hn] at h
    exact congrArg g.op.eval (List.map_congr_left h)

theorem gin_len (g : Gate) (h : g.inputs.length ≤ 2) :
    (gin g).length ≤ (if isNot g = true then 1 else 2) := by
  unfold gin
  split_ifs
  · simp
  · exact h

abbrev Slot (d q : ℕ) (C : Circuit) := Fin (d + C.gates.length + q)

def inp (d q : ℕ) (C : Circuit) (i : Fin d) : Slot d q C :=
  ⟨i.val, by have := i.isLt; omega⟩

def out (d q : ℕ) (C : Circuit) (i : Fin q) : Slot d q C :=
  ⟨d + C.gates.length + i.val, by have := i.isLt; omega⟩

theorem inp_inj (d q : ℕ) (C : Circuit) : Function.Injective (inp d q C) :=
  fun _ _ h => Fin.ext (congrArg (fun v : Slot d q C => v.val) h)

theorem out_inj (d q : ℕ) (C : Circuit) : Function.Injective (out d q C) := by
  intro i j h
  have h' := congrArg Fin.val h
  apply Fin.ext
  change d + C.gates.length + i.val = d + C.gates.length + j.val at h'
  omega

def reads {d q : ℕ} (C : Circuit) (o : Fin q → ℕ) (b : Slot d q C) : List ℕ :=
  if h₀ : b.val < d then [] else
  if h : b.val < d + C.gates.length then
    gin (C.gates[b.val - d]'(by omega))
  else [o ⟨b.val - (d + C.gates.length), by have := b.isLt; omega⟩]

def raw {d q : ℕ} (C : Circuit) (o : Fin q → ℕ) (a b : Slot d q C) : Prop :=
  a.val < b.val ∧ a.val < d + C.gates.length ∧ a.val ∈ reads C o b

def alive {d q : ℕ} (C : Circuit) (o : Fin q → ℕ) (a : Slot d q C) : Prop :=
  ∃ j : Fin q, Relation.ReflTransGen (raw C o) a (out d q C j)

def liveRead {d q : ℕ} (C : Circuit) (o : Fin q → ℕ) (a b : Slot d q C) : Prop :=
  raw C o a b ∧ alive C o b

theorem live_read_source {d q : ℕ} {C : Circuit} {o : Fin q → ℕ} {a b : Slot d q C}
    (h : liveRead C o a b) : alive C o a := by
  obtain ⟨j, path⟩ := h.2
  exact ⟨j, path.head h.1⟩

theorem out_always_alive {d q : ℕ} (C : Circuit) (o : Fin q → ℕ) (j : Fin q) :
    alive C o (out d q C j) := ⟨j, .refl⟩

theorem live_read_step {d q : ℕ} {C : Circuit} {o : Fin q → ℕ} {a : Slot d q C}
    (ha : alive C o a) (hn : a.val < d + C.gates.length) :
    ∃ b, liveRead C o a b := by
  obtain ⟨j, path⟩ := ha
  have ne : a ≠ out d q C j := by
    intro h; subst a
    change d + C.gates.length + j.val < d + C.gates.length at hn
    omega
  rcases Relation.ReflTransGen.cases_head path with h | ⟨b, edge, rest⟩
  · exact (ne h).elim
  · exact ⟨b, edge, j, rest⟩

theorem from_out_impossible {d q : ℕ} {C : Circuit} {o : Fin q → ℕ}
    (j : Fin q) (b : Slot d q C) : ¬ liveRead C o (out d q C j) b := by
  intro h
  have bad := h.1.2.1
  change d + C.gates.length + j.val < d + C.gates.length at bad
  omega

def oN {q : ℕ} (o : Fin q → ℕ) (k : ℕ) : ℕ := if h : k < q then o ⟨k, h⟩ else 0

def value {d q : ℕ} (C : Circuit) (o : Fin q → ℕ) (x : Fin d → Bool) (a : Slot d q C) : Bool :=
  if a.val < d + C.gates.length then (C.wires (List.ofFn x)).getD a.val false
  else (C.wires (List.ofFn x)).getD (oN o (a.val - (d + C.gates.length))) false

theorem inp_value {d q : ℕ} (C : Circuit) (o : Fin q → ℕ) (x : Fin d → Bool) (i : Fin d) :
    value C o x (inp d q C i) = x i := by
  have hi : i.val < d + C.gates.length := by have := i.isLt; omega
  unfold value
  split
  · change (wiresFrom C.gates (List.ofFn x)).getD i.val false = x i
    rw [getD_wiresFrom _ _ _ (by simp)]
    exact getD_ofFn d x false i
  · rename_i bad
    exact (bad hi).elim

theorem out_value {d q : ℕ} (C : Circuit) (o : Fin q → ℕ) (x : Fin d → Bool) (j : Fin q) :
    value C o x (out d q C j) = (C.wires (List.ofFn x)).getD (o j) false := by
  have hn : ¬ d + C.gates.length + j.val < d + C.gates.length := by omega
  unfold value
  split
  · rename_i bad
    exact (hn bad).elim
  · simp [out, oN]

theorem raw_difference {d q : ℕ} {C : Circuit} {o : Fin q → ℕ} (x y : Fin d → Bool) (b : Slot d q C)
    (nonInput : ∀ i, b ≠ inp d q C i) (diff : value C o x b ≠ value C o y b) :
    ∃ a, raw C o a b ∧ value C o x a ≠ value C o y a := by
  classical
  have hb : ¬ b.val < d := by
    intro lt
    exact nonInput ⟨b.val, lt⟩ (Fin.ext rfl)
  by_cases hgate : b.val < d + C.gates.length
  · let p := b.val - d
    have hpos : b.val = d + p := by dsimp [p]; omega
    have hp : p < C.gates.length := by omega
    let g := C.gates[p]
    have hget : C.gates[p]? = some g := List.getElem?_eq_getElem hp
    have ds : ∃ a ∈ gin g, a < b.val ∧
        (C.wires (List.ofFn x)).getD a false ≠ (C.wires (List.ofFn y)).getD a false := by
      by_contra none
      apply diff
      have bnd : d + p < d + C.gates.length := by omega
      simp only [value, hpos, ite_eq_left bnd, gate_value C x p g hget, gate_value C y p g hget]
      apply eval_gin
      intro a am
      by_cases hl : a < b.val
      · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
        by_contra hne
        exact none ⟨a, am, hl, hne⟩
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    obtain ⟨a, am, al, delta⟩ := ds
    let w : Slot d q C := ⟨a, by omega⟩
    have wlt : w.val < d + C.gates.length := by change a < _; omega
    refine ⟨w, ⟨al, wlt, ?_⟩, ?_⟩
    · simpa only [reads, dite_eq_right hb, dite_eq_left hgate] using am
    · simpa only [value, ite_eq_left wlt] using delta
  · let j : Fin q := ⟨b.val - (d + C.gates.length), by have := b.isLt; omega⟩
    have hoN : oN o (b.val - (d + C.gates.length)) = o j := by
      have hlt : b.val - (d + C.gates.length) < q := j.isLt
      simp only [oN, hlt, ↓reduceDIte, j]
    have oj : o j < d + C.gates.length := by
      by_contra! beyond
      apply diff
      simp only [value, ite_eq_right hgate, hoN]
      change (wiresFrom C.gates (List.ofFn x)).getD (o j) false =
         (wiresFrom C.gates (List.ofFn y)).getD (o j) false
      rw [List.getD_eq_default _ _ (by simp [length_wiresFrom]; omega),
          List.getD_eq_default _ _ (by simp [length_wiresFrom]; omega)]
    let w : Slot d q C := ⟨o j, by omega⟩
    refine ⟨w, ⟨by dsimp [w]; omega, oj, ?_⟩, ?_⟩
    · simp [reads, hb, hgate, w, j]
    · have wlt : w.val < d + C.gates.length := oj
      simpa only [value, ite_eq_left wlt, ite_eq_right hgate, hoN] using diff

theorem live_before {d q : ℕ} {C : Circuit} {o : Fin q → ℕ} {a b : Slot d q C}
    (h : liveRead C o a b) : a < b := h.1.1

theorem raw_to_live_path {d q : ℕ} {C : Circuit} {o : Fin q → ℕ} {a b : Slot d q C}
    (path : Relation.ReflTransGen (raw C o) a b) (hj : alive C o b) :
    Relation.ReflTransGen (liveRead C o) a b := by
  induction path with
  | refl => exact .refl
  | @tail b c p e ih =>
    have aliveB := live_read_source (show liveRead C o b c from ⟨e, hj⟩)
    exact (ih aliveB).tail ⟨e, hj⟩

def notAt {d q : ℕ} (C : Circuit) (u : Slot d q C) : Prop :=
  ∃ g, C.gates[u.val - d]? = some g ∧ isNot g = true

def liveG {d q : ℕ} (C : Circuit) (o : Fin q → ℕ) (u : Slot d q C) : Prop :=
  d ≤ u.val ∧ u.val < d + C.gates.length ∧ alive C o u

open Classical in
theorem read_card {d q : ℕ} (C : Circuit) (o : Fin q → ℕ) (v : Slot d q C) :
    (Finset.univ.filter (fun u => liveRead C o u v)).card ≤ (reads C o v).length := by
  have sub : (Finset.univ.filter (fun u => liveRead C o u v)).image Fin.val ⊆ (reads C o v).toFinset := by
    intro a ha
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
    have edge := (Finset.mem_filter.mp hu).2
    exact List.mem_toFinset.mpr edge.1.2.2
  have le := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ Fin.val_injective] at le
  exact le.trans (List.toFinset_card_le _)

theorem indicator_sum {α : Type} [Fintype α] [DecidableEq α] (s : Finset α) (n : ℕ) :
    (∑ a, (if a ∈ s then n else 0)) = n * s.card := by
  rw [← Finset.sum_filter]
  simp [Nat.mul_comm]

open Classical in
theorem atMostIn {d q : ℕ} (C : Circuit) (o : Fin q → ℕ) (fit : FanInTwo C) (v : Slot d q C) :
    (Finset.univ.filter (fun u => liveRead C o u v)).card ≤
      (if v ∈ Finset.univ.filter (fun u => liveG C o u ∧ ¬ notAt C u) then 2 else 0) +
      (if v ∈ Finset.univ.filter (fun u => liveG C o u ∧ notAt C u) then 1 else 0) +
      (if v ∈ Finset.univ.map ⟨out d q C, out_inj d q C⟩ then 1 else 0) := by
  by_cases aliveV : alive C o v
  · by_cases hv0 : v.val < d
    · have zero : (Finset.univ.filter (fun u => liveRead C o u v)).card ≤ 0 := by
        simpa [reads, hv0] using read_card C o v
      exact zero.trans (Nat.zero_le _)
    · by_cases hv1 : v.val < d + C.gates.length
      · have lg : liveG C o v := ⟨by omega, hv1, aliveV⟩
        have idx : v.val - d < C.gates.length := by omega
        have ih : (Finset.univ.filter (fun u => liveRead C o u v)).card ≤ (gin (C.gates[v.val - d]'idx)).length := by
          simpa [reads, hv0, hv1] using read_card C o v
        have legal := (fit _ (List.getElem_mem idx)).2
        have gl := gin_len _ legal
        by_cases hnot : isNot (C.gates[v.val - d]'idx) = true
        · have na : notAt C v := ⟨_, List.getElem?_eq_getElem idx, hnot⟩
          rw [ite_eq_left hnot] at gl
          have m : v ∈ Finset.univ.filter (fun u => liveG C o u ∧ notAt C u) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, lg, na⟩
          rw [ite_eq_left m]
          omega
        · have na : ¬ notAt C v := by
            rintro ⟨g, hg, hn⟩
            rw [List.getElem?_eq_getElem idx] at hg
            exact hnot ((Option.some.inj hg) ▸ hn)
          rw [ite_eq_right hnot] at gl
          have m : v ∈ Finset.univ.filter (fun u => liveG C o u ∧ ¬ notAt C u) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, lg, na⟩
          rw [ite_eq_left m]
          omega
      · let j : Fin q := ⟨v.val - (d + C.gates.length), by have := v.isLt; omega⟩
        have hs : out d q C j = v := by
          apply Fin.ext
          change d + C.gates.length + (v.val - (d + C.gates.length)) = v.val
          omega
        have sv : v ∈ Finset.univ.map ⟨out d q C, out_inj d q C⟩ :=
          Finset.mem_map.mpr ⟨j, Finset.mem_univ _, hs⟩
        have ih : (Finset.univ.filter (fun u => liveRead C o u v)).card ≤ 1 := by
          simpa [reads, hv0, hv1] using read_card C o v
        rw [ite_eq_left sv]
        omega
  · have empty : Finset.univ.filter (fun u => liveRead C o u v) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro u hu
      exact aliveV (Finset.mem_filter.mp hu).2.2
    simp [empty]

open Classical in
theorem ao_card {d q : ℕ} (C : Circuit) (o : Fin q → ℕ) :
    (Finset.univ.filter (fun u : Slot d q C => liveG C o u ∧ ¬ notAt C u)).card +
      PEqualNP.NotBracket.notCount C ≤ C.gates.length := by
  let den : Slot d q C → ℕ := fun u => u.val - d
  have inj : Set.InjOn den (Finset.univ.filter (fun u : Slot d q C => liveG C o u ∧ ¬ notAt C u)) := by
    intro a ha b hb eq
    have h1 := (Finset.mem_filter.mp ha).2.1.1
    have h2 := (Finset.mem_filter.mp hb).2.1.1
    apply Fin.ext
    dsimp [den] at eq
    omega
  have incl : (Finset.univ.filter (fun u : Slot d q C => liveG C o u ∧ ¬ notAt C u)).image den ⊆
      ((C.gates.zipIdx.filter (fun x => !isNot x.1)).map Prod.snd).toFinset := by
    intro j hj
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨_, ⟨lo, bound, _⟩, na⟩ := Finset.mem_filter.mp hu
    have idx : u.val - d < C.gates.length := by omega
    have hget : C.gates[u.val - d]? = some (C.gates[u.val - d]'idx) := List.getElem?_eq_getElem idx
    have hn : isNot (C.gates[u.val - d]'idx) = false := by
      cases h : isNot (C.gates[u.val - d]'idx)
      · rfl
      · exact absurd ⟨_, hget, h⟩ na
    refine List.mem_toFinset.mpr (List.mem_map.mpr ⟨(C.gates[u.val - d]'idx, u.val - d), ?_, rfl⟩)
    refine List.mem_filter.mpr ⟨List.mem_zipIdx_iff_getElem?.mpr hget, ?_⟩
    simp [hn]
  have bc := Finset.card_le_card incl
  rw [Finset.card_image_of_injOn inj] at bc
  have b2 := List.toFinset_card_le ((C.gates.zipIdx.filter (fun x => !isNot x.1)).map Prod.snd)
  rw [List.length_map] at b2
  have b3 := not_len C
  omega

open Classical in
theorem enoughSlots {d q : ℕ} (C : Circuit) (o : Fin q → ℕ) (fit : FanInTwo C)
    (A T : Finset (Fin d))
    (ha : ∀ i ∈ A, alive C o (inp d q C i))
    (label : Fin d → Slot d q C) (inj : Set.InjOn label T)
    (fork : ∀ i ∈ T, ∃ a b, a ≠ b ∧ liveRead C o (label i) a ∧ liveRead C o (label i) b) :
    A.card + T.card + PEqualNP.NotBracket.notCount C ≤ C.gates.length + q := by
  let forks : Finset (Slot d q C) := T.image label
  let ins : Finset (Slot d q C) := A.map ⟨inp d q C, inp_inj d q C⟩
  let LG : Finset (Slot d q C) := Finset.univ.filter (fun u => liveG C o u)
  let LA : Finset (Slot d q C) := Finset.univ.filter (fun u => liveG C o u ∧ ¬ notAt C u)
  let LN : Finset (Slot d q C) := Finset.univ.filter (fun u => liveG C o u ∧ notAt C u)
  let sinks : Finset (Slot d q C) := Finset.univ.map ⟨out d q C, out_inj d q C⟩
  have pointwise (v : Slot d q C) : (if v ∈ ins then 1 else 0) +
      (if v ∈ LG then 1 else 0) + (if v ∈ forks then 1 else 0)
        ≤ (Finset.univ.filter (fun w => liveRead C o v w)).card := by
    have lowerFork : v ∈ forks → 2 ≤ (Finset.univ.filter (fun w => liveRead C o v w)).card := by
      intro hv
      obtain ⟨i, hi, h⟩ := Finset.mem_image.mp hv
      obtain ⟨a, b, ne, ra, rb⟩ := fork i hi
      have inc : ({a,b} : Finset (Slot d q C)) ⊆ Finset.univ.filter (fun w => liveRead C o v w) := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ ra⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ rb⟩
      simpa [ne] using Finset.card_le_card inc
    have lowerLive (h : alive C o v) (hn : v.val < d + C.gates.length) :
        1 ≤ (Finset.univ.filter (fun w => liveRead C o v w)).card := by
      obtain ⟨b, e⟩ := live_read_step h hn
      exact Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e⟩⟩
    by_cases vi : v ∈ ins
    · obtain ⟨i, hiA, hi⟩ := Finset.mem_map.mp vi
      change inp d q C i = v at hi
      have lt : v.val < d := by rw [← hi]; exact i.isLt
      have ng : v ∉ LG := fun h => Nat.not_le_of_lt lt (Finset.mem_filter.mp h).2.1
      rw [ite_eq_left vi, ite_eq_right ng]
      split_ifs with vf
      · exact lowerFork vf
      · exact lowerLive (hi ▸ ha i hiA) (by omega)
    · rw [ite_eq_right vi]
      by_cases vg : v ∈ LG
      · obtain ⟨_, lt, hh⟩ := (Finset.mem_filter.mp vg).2
        rw [ite_eq_left vg]
        split_ifs with vf
        · exact lowerFork vf
        · exact lowerLive hh lt
      · rw [ite_eq_right vg]
        split_ifs with vf
        · exact (by decide : 1 ≤ 2).trans (lowerFork vf)
        · exact Nat.zero_le _
  have lower := Finset.sum_le_sum (s := Finset.univ) (fun v _ => pointwise v)
  have upper := Finset.sum_le_sum (s := Finset.univ) (fun v _ => atMostIn (d := d) C o fit v)
  have balance : (∑ u : Slot d q C, (Finset.univ.filter (fun w => liveRead C o u w)).card) =
      ∑ v : Slot d q C, (Finset.univ.filter (fun u => liveRead C o u v)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have ci : ins.card = A.card := by simp [ins]
  have cf : forks.card = T.card := Finset.card_image_of_injOn inj
  have co : sinks.card = q := by simp [sinks]
  have split : LA.card + LN.card = LG.card := by
    have h1 : LA = LG.filter (fun u => ¬ notAt C u) := by
      ext u; simp [LA, LG]
    have h2 : LN = LG.filter (fun u => notAt C u) := by
      ext u; simp [LN, LG]
    rw [h1, h2, Nat.add_comm]
    exact Finset.card_filter_add_card_filter_not _
  have aoc : LA.card + PEqualNP.NotBracket.notCount C ≤ C.gates.length := ao_card C o
  simp only [Finset.sum_add_distrib, indicator_sum] at lower upper
  rw [balance] at lower
  change 1 * ins.card + 1 * LG.card + 1 * forks.card ≤ _ at lower
  change _ ≤ 2 * LA.card + 1 * LN.card + 1 * sinks.card at upper
  omega

def Branches {m : ℕ} (reads : Fin m → Fin m → Prop) (v : Fin m) : Prop :=
  ∃ a b, reads v a ∧ reads v b ∧ a ≠ b

def Follow {m : ℕ} (reads : Fin m → Fin m → Prop) (v w : Fin m) : Prop :=
  reads v w ∧ ¬ Branches reads v

def Avoid {m : ℕ} (reads : Fin m → Fin m → Prop) (cut v w : Fin m) : Prop :=
  reads v w ∧ v ≠ cut ∧ w ≠ cut

open Relation

theorem follow_unique {m : Nat} {reads : Fin m → Fin m → Prop} {v a b : Fin m}
    (step : Follow reads v a) (other : reads v b) : a = b := by
  by_contra different
  exact step.2 ⟨a, b, step.1, other, different⟩

theorem exists_boundary {m : Nat} (reads : Fin m → Fin m → Prop)
    (forward : ∀ {a b}, reads a b → a < b) (v : Fin m) :
    ∃ cut : Fin m, (Branches reads cut ∨ ∀ w, ¬ reads cut w) ∧ ReflTransGen (Follow reads) v cut := by
  classical
  let distance (w : Fin m) := m - w.val
  induction v using (measure distance).wf.induction with
  | h v ih =>
    by_cases branches : Branches reads v
    · exact ⟨v, Or.inl branches, ReflTransGen.refl⟩
    by_cases goes : ∃ next, reads v next
    · obtain ⟨next, edge⟩ := goes
      have increase := forward edge
      have nextLt : distance next < distance v := by
        dsimp [distance]
        have bound := next.isLt
        change v.val < next.val at increase
        omega
      obtain ⟨cut, stop, route⟩ := ih next nextLt
      exact ⟨cut, stop, route.head ⟨edge, branches⟩⟩
    · exact ⟨v, Or.inr (fun w h => goes ⟨w, h⟩), ReflTransGen.refl⟩

theorem through {m : Nat} {reads : Fin m → Fin m → Prop} {source cut out : Fin m}
    (route : ReflTransGen (Follow reads) source cut) (dead : ∀ w, ¬ reads out w)
    (path : ReflTransGen reads source out) : ReflTransGen reads cut out := by
  refine ReflTransGen.head_induction_on (motive := fun a _ =>
    ReflTransGen reads a out → ReflTransGen reads cut out) route (fun h => h) ?_ path
  intro a c step tail ih h
  rcases h.cases_head with he | ⟨d, edge, next⟩
  · exact (dead c (he ▸ step.1)).elim
  · have hd := follow_unique step edge
    subst d
    exact ih next

theorem dead_only_self {m : Nat} {reads : Fin m → Fin m → Prop} {a b : Fin m}
    (dead : ∀ w, ¬ reads a w) (route : ReflTransGen reads a b) : a = b := by
  rcases route.cases_head with equal | ⟨next, edge, _⟩
  · exact equal
  · exact (dead next edge).elim

theorem cannot_avoid {m : Nat} {reads : Fin m → Fin m → Prop} {source cut out : Fin m}
    (route : ReflTransGen (Follow reads) source cut) (dead : ∀ w, ¬ reads out w)
    (path : ReflTransGen (Avoid reads cut) source out) : source = cut := by
  refine ReflTransGen.head_induction_on (motive := fun a _ =>
    ReflTransGen (Avoid reads cut) a out → a = cut) route (fun _ => rfl) ?_ path
  intro a c step tail ih h
  rcases h.cases_head with he | ⟨d, edge, next⟩
  · exact (dead c (he ▸ step.1)).elim
  · have hd := follow_unique step edge.1
    subst d
    exact (edge.2.2 (ih next)).elim

theorem trace {m n : Nat} {reads : Fin m → Fin m → Prop} {inputWire : Fin n → Fin m}
    (forward : ∀ {a b}, reads a b → a < b) {x y : Fin m → Bool}
    (localStep : ∀ b, (∀ i, inputWire i ≠ b) → x b ≠ y b → ∃ a, reads a b ∧ x a ≠ y a)
    {out : Fin m} (different : x out ≠ y out) :
    ∃ i, x (inputWire i) ≠ y (inputWire i) ∧ ReflTransGen reads (inputWire i) out := by
  classical
  have track : ∀ k (b : Fin m), b.val = k → x b ≠ y b →
      ∃ i, x (inputWire i) ≠ y (inputWire i) ∧ ReflTransGen reads (inputWire i) b := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro b hb diff
      by_cases atInput : ∃ i, inputWire i = b
      · obtain ⟨i, rfl⟩ := atInput
        exact ⟨i, diff, ReflTransGen.refl⟩
      · obtain ⟨a, edge, ha⟩ := localStep b (fun i he => atInput ⟨i, he⟩) diff
        have order : a.val < b.val := forward edge
        obtain ⟨i, hi, path⟩ := ih a.val (order.trans_eq hb) a rfl ha
        exact ⟨i, hi, path.tail edge⟩
  exact track out.val out rfl different

theorem trace_avoiding {m n : Nat} {reads : Fin m → Fin m → Prop}
    {inputWire : Fin n → Fin m} (forward : ∀ {a b}, reads a b → a < b)
    {x y : Fin m → Bool}
    (localStep : ∀ b, (∀ i, inputWire i ≠ b) → x b ≠ y b → ∃ a, reads a b ∧ x a ≠ y a)
    {out cut : Fin m} (sameCut : x cut = y cut) (different : x out ≠ y out) :
    ∃ i, x (inputWire i) ≠ y (inputWire i) ∧ ReflTransGen (Avoid reads cut) (inputWire i) out := by
  classical
  have track : ∀ k (b : Fin m), b.val = k → x b ≠ y b →
      ∃ i, x (inputWire i) ≠ y (inputWire i) ∧ ReflTransGen (Avoid reads cut) (inputWire i) b := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro b hb diff
      by_cases atInput : ∃ i, inputWire i = b
      · obtain ⟨i, rfl⟩ := atInput
        exact ⟨i, diff, ReflTransGen.refl⟩
      · obtain ⟨a, edge, ha⟩ := localStep b (fun i he => atInput ⟨i, he⟩) diff
        have order : a.val < b.val := forward edge
        obtain ⟨i, hi, path⟩ := ih a.val (order.trans_eq hb) a rfl ha
        have aOff : a ≠ cut := by rintro rfl; exact ha sameCut
        have bOff : b ≠ cut := by rintro rfl; exact diff sameCut
        exact ⟨i, hi, path.tail ⟨edge, aOff, bOff⟩⟩
  exact track out.val out rfl different

theorem branch_labels {m n q : ℕ} (reads : Fin m → Fin m → Prop)
    (forward : ∀ {a b}, reads a b → a < b)
    (inputWire : Fin n → Fin m) (outputWire : Fin q → Fin m)
    (outInjective : Function.Injective outputWire)
    (sinks : ∀ j w, ¬ reads (outputWire j) w)
    (T : Finset (Fin n))
    (reachable : ∀ i ∈ T, ∃ j k : Fin q, j ≠ k ∧ ReflTransGen reads (inputWire i) (outputWire j) ∧
      ReflTransGen reads (inputWire i) (outputWire k))
    (val : (Fin n → Bool) → Fin m → Bool)
    (onInput : ∀ x i, val x (inputWire i) = x i)
    (localStep : ∀ x y b, (∀ i, inputWire i ≠ b) → val x b ≠ val y b →
      ∃ a, reads a b ∧ val x a ≠ val y a)
    (separation : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ∃ rows : Fin 4 → Fin n → Bool,
      (∀ a b k, k ≠ i → k ≠ j → rows a k = rows b k) ∧
      Function.Injective (fun a => fun d : Fin q => val (rows a) (outputWire d))) :
    ∃ label : Fin n → Fin m, Set.InjOn label T ∧ ∀ i ∈ T, Branches reads (label i) := by
  classical
  let label (i : Fin n) := Classical.choose (exists_boundary reads forward (inputWire i))
  have boundary (i : Fin n) := Classical.choose_spec (exists_boundary reads forward (inputWire i))
  have route (i : Fin n) : ReflTransGen (Follow reads) (inputWire i) (label i) := (boundary i).2
  have branches (i : Fin n) (hi : i ∈ T) : Branches reads (label i) := by
    rcases (boundary i).1 with fork | dead
    · exact fork
    · obtain ⟨j, k, hjk, pathJ, pathK⟩ := reachable i hi
      have atJ := dead_only_self dead (through (route i) (sinks j) pathJ)
      have atK := dead_only_self dead (through (route i) (sinks k) pathK)
      exact (hjk (outInjective (atJ.symm.trans atK))).elim
  refine ⟨label, ?_, branches⟩
  intro i hi j hj equal
  by_contra hij
  obtain ⟨rows, unchanged, distinct⟩ := separation i hi j hj hij
  have cutInj : Function.Injective (fun a : Fin 4 => val (rows a) (label i)) := by
    intro a b sameCut
    apply distinct
    funext d
    by_contra hd
    obtain ⟨p, different, path⟩ := trace_avoiding forward (localStep (rows a) (rows b)) sameCut hd
    have pIn : p = i ∨ p = j := by
      by_contra! h
      apply different
      rw [onInput, onInput]
      exact unchanged a b p h.1 h.2
    rcases pIn with hpi | hpj
    · have pathI : ReflTransGen (Avoid reads (label i)) (inputWire i) (outputWire d) := by
        simpa only [hpi] using path
      have atCut := cannot_avoid (route i) (sinks d) pathI
      apply different
      rw [hpi, atCut]
      exact sameCut
    · have pathJ : ReflTransGen (Avoid reads (label j)) (inputWire j) (outputWire d) := by
        simpa only [hpj, equal] using path
      have atCut := cannot_avoid (route j) (sinks d) pathJ
      apply different
      rw [hpj, atCut, ← equal]
      exact sameCut
  have count : 4 ≤ 2 := by
    simpa using Fintype.card_le_of_injective (fun a : Fin 4 => val (rows a) (label i)) cutInj
  omega

def pairInput {arity : ℕ} (i j : Fin arity) (row : Fin arity → Bool) (bits : Fin 4) : Fin arity → Bool :=
  Function.update (Function.update row i (bits.val.testBit 0)) j (bits.val.testBit 1)

theorem pairInput_other {arity : ℕ} (i j k : Fin arity) (row : Fin arity → Bool) (bits : Fin 4)
    (hi : k ≠ i) (hj : k ≠ j) :
    pairInput i j row bits k = row k := by
  rw [pairInput, Function.update_of_ne hj, Function.update_of_ne hi]

theorem floor (d q : ℕ) (f : (Fin d → Bool) → Fin q → Bool) (C : Circuit) (o : Fin q → ℕ)
    (legal : FanInTwo C)
    (out : ∀ x j, (C.wires (List.ofFn x)).getD (o j) false = f x j)
    (A T : Finset (Fin d))
    (affectsOne : ∀ i ∈ A, ∃ j x, f (Function.update x i false) j ≠ f (Function.update x i true) j)
    (affectsTwo : ∀ i ∈ T, ∃ j k : Fin q, j ≠ k ∧
      (∃ x, f (Function.update x i false) j ≠ f (Function.update x i true) j) ∧
      (∃ x, f (Function.update x i false) k ≠ f (Function.update x i true) k))
    (pairSeparates : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ∃ row, Function.Injective
      (fun bits : Fin 4 => f (pairInput i j row bits))) :
    A.card + T.card + PEqualNP.NotBracket.notCount C ≤ C.size + q := by
  classical
  have correct (x : Fin d → Bool) (j : Fin q) :
      value C o x (PEqualNP.Outside.L_meta_136082_aux.base.out d q C j) = f x j := by
    rw [out_value]
    exact out x j
  have reachesRaw (i : Fin d) (j : Fin q) (row : Fin d → Bool)
      (different : f (Function.update row i false) j ≠ f (Function.update row i true) j) :
      ReflTransGen (raw C o) (inp d q C i) (PEqualNP.Outside.L_meta_136082_aux.base.out d q C j) := by
    let x := Function.update row i false
    let y := Function.update row i true
    have diff : value C o x (PEqualNP.Outside.L_meta_136082_aux.base.out d q C j) ≠
        value C o y (PEqualNP.Outside.L_meta_136082_aux.base.out d q C j) := by
      simpa only [correct] using different
    obtain ⟨k, changed, path⟩ := trace (reads := raw C o) (inputWire := inp d q C)
      (fun h => h.1)
      (fun b h => raw_difference x y b (fun l e => h l e.symm)) diff
    have hk : k = i := by
      by_contra hn
      apply changed
      simp only [inp_value, x, y, Function.update_of_ne hn]
    simpa only [hk] using path
  have inputAlive (i : Fin d) (hi : i ∈ A) : alive C o (inp d q C i) := by
    obtain ⟨j, row, diff⟩ := affectsOne i hi
    exact ⟨j, reachesRaw i j row diff⟩
  have reach (i : Fin d) (hi : i ∈ T) : ∃ j k : Fin q, j ≠ k ∧
      ReflTransGen (liveRead C o) (inp d q C i) (PEqualNP.Outside.L_meta_136082_aux.base.out d q C j) ∧
      ReflTransGen (liveRead C o) (inp d q C i) (PEqualNP.Outside.L_meta_136082_aux.base.out d q C k) := by
    obtain ⟨j, k, hjk, ⟨x, hx⟩, ⟨y, hy⟩⟩ := affectsTwo i hi
    exact ⟨j, k, hjk,
      raw_to_live_path (reachesRaw i j x hx) (out_always_alive C o j),
      raw_to_live_path (reachesRaw i k y hy) (out_always_alive C o k)⟩
  let val (x : Fin d → Bool) (a : Slot d q C) : Bool :=
    if a.val < d ∨ alive C o a then value C o x a else false
  have input (x : Fin d → Bool) (i : Fin d) : val x (inp d q C i) = x i := by
    have hlt : (inp d q C i).val < d ∨ alive C o (inp d q C i) := Or.inl i.isLt
    simpa only [val, ite_eq_left hlt] using inp_value C o x i
  have output (x : Fin d → Bool) (j : Fin q) :
      val x (PEqualNP.Outside.L_meta_136082_aux.base.out d q C j) = f x j := by
    have hal : (PEqualNP.Outside.L_meta_136082_aux.base.out d q C j).val < d ∨
        alive C o (PEqualNP.Outside.L_meta_136082_aux.base.out d q C j) := Or.inr (out_always_alive C o j)
    simpa only [val, ite_eq_left hal] using correct x j
  have localStep (x y : Fin d → Bool) (b : Slot d q C)
      (nonInput : ∀ i, inp d q C i ≠ b) (different : val x b ≠ val y b) :
      ∃ a, liveRead C o a b ∧ val x a ≠ val y a := by
    have hb : ¬ b.val < d := by
      intro lt
      exact nonInput ⟨b.val, lt⟩ (Fin.ext rfl)
    by_cases aliveB : alive C o b
    · have hc : b.val < d ∨ alive C o b := Or.inr aliveB
      have hd : value C o x b ≠ value C o y b := by
        simpa only [val, ite_eq_left hc] using different
      obtain ⟨a, step, changes⟩ := raw_difference x y b (fun i e => nonInput i e.symm) hd
      have liveStep : liveRead C o a b := ⟨step, aliveB⟩
      have aliveA : a.val < d ∨ alive C o a := Or.inr (live_read_source liveStep)
      exact ⟨a, liveStep, by simpa only [val, ite_eq_left aliveA] using changes⟩
    · have hc : ¬ (b.val < d ∨ alive C o b) := by
        rintro (h | h)
        · exact hb h
        · exact aliveB h
      exact absurd (by simp only [val, ite_eq_right hc]) different
  have separated (i : Fin d) (hi : i ∈ T) (j : Fin d) (hj : j ∈ T) (hne : i ≠ j) :
      ∃ rows : Fin 4 → Fin d → Bool,
      (∀ a b k, k ≠ i → k ≠ j → rows a k = rows b k) ∧
      Function.Injective (fun a => fun e : Fin q => val (rows a) (PEqualNP.Outside.L_meta_136082_aux.base.out d q C e)) := by
    obtain ⟨row, injective⟩ := pairSeparates i hi j hj hne
    refine ⟨pairInput i j row, ?_, ?_⟩
    · intro a b k hi hj
      rw [pairInput_other i j k row a hi hj, pairInput_other i j k row b hi hj]
    · intro a b same
      apply injective
      funext e
      simpa only [output] using congrFun same e
  obtain ⟨label, injective, branches⟩ :=
    branch_labels (liveRead C o) (fun h => live_before h) (inp d q C)
      (PEqualNP.Outside.L_meta_136082_aux.base.out d q C)
      (out_inj d q C) (fun j b => from_out_impossible j b) T reach val input localStep separated
  have h := enoughSlots C o legal A T inputAlive label injective (by
    intro i hi
    obtain ⟨a, b, ra, rb, ne⟩ := branches i hi
    exact ⟨a, b, ne, ra, rb⟩)
  exact h

def W (C : Circuit) (d : ℕ) (p : ℕ) : (ℕ → Bool) → Bool :=
  fun y => (C.wires (List.ofFn (fun i : Fin d => y i))).getD p false

theorem W_input (C : Circuit) (d p : ℕ) (hp : p < d) : W C d p = fun y => y p := by
  funext y
  show (wiresFrom C.gates (List.ofFn (fun i : Fin d => y i))).getD p false = y p
  rw [getD_wiresFrom _ _ _ (by simpa using hp)]
  simp [hp]

theorem W_big (C : Circuit) (d p : ℕ) (hp : d + C.gates.length ≤ p) : W C d p = fun _ => false := by
  funext y
  show (wiresFrom C.gates (List.ofFn (fun i : Fin d => y i))).getD p false = false
  rw [List.getD_eq_default]
  rw [length_wiresFrom]; simpa using hp


def plainGate (D n : ℕ) (a b : ℕ → ℕ → ℕ) (j r : ℕ) : Gate :=
  if r < n then ⟨GateOp.and, [a j r, b j r]⟩
  else ⟨GateOp.or, [D + ((2 * n - 1) * j + (if r = n then 0 else r - 1)),
                    D + ((2 * n - 1) * j + (r - n + 1))]⟩

def plain (D n q : ℕ) (a b : ℕ → ℕ → ℕ) : Circuit :=
  ⟨List.ofFn (fun p : Fin (q * (2 * n - 1)) => plainGate D n a b (p.val / (2 * n - 1)) (p.val % (2 * n - 1))), 0⟩

theorem plain_fan (D n q : ℕ) (a b : ℕ → ℕ → ℕ) : FanInTwo (plain D n q a b) := by
  intro g hg
  obtain ⟨p, rfl⟩ := List.mem_ofFn.mp hg
  unfold plainGate
  split_ifs <;> simp

theorem plain_val (D n q : ℕ) (a b : ℕ → ℕ → ℕ) (y : ℕ → Bool) (j : ℕ) (hj : j < q)
    (hab : ∀ k, k < n → a j k < D ∧ b j k < D) : ∀ r, r < 2 * n - 1 →
    W (plain D n q a b) D (D + ((2 * n - 1) * j + r)) y =
      if r < n then (y (a j r) && y (b j r))
      else (List.range (r - n + 2)).any (fun k => y (a j k) && y (b j k)) := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro hr
    have hp : (2 * n - 1) * j + r < q * (2 * n - 1) := by
      have h1 : (2 * n - 1) * (j + 1) ≤ (2 * n - 1) * q := Nat.mul_le_mul_left _ (by omega)
      have h2 : (2 * n - 1) * (j + 1) = (2 * n - 1) * j + (2 * n - 1) := Nat.mul_succ _ _
      have h3 : (2 * n - 1) * q = q * (2 * n - 1) := Nat.mul_comm _ _
      omega
    have hdiv : ((2 * n - 1) * j + r) / (2 * n - 1) = j := by
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr]; rfl
    have hmod : ((2 * n - 1) * j + r) % (2 * n - 1) = r := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    have hg : (plain D n q a b).gates[(2 * n - 1) * j + r]? = some (plainGate D n a b j r) := by
      simp [plain, hp, hdiv, hmod]
    have gv := gate_value (plain D n q a b) (fun i : Fin D => y i) ((2 * n - 1) * j + r) _ hg
    show (Circuit.wires (plain D n q a b) (List.ofFn (fun i : Fin D => y i))).getD
      (D + ((2 * n - 1) * j + r)) false = _
    rw [gv]
    by_cases hrn : r < n
    · have e1 : (Circuit.wires (plain D n q a b) (List.ofFn (fun i : Fin D => y i))).getD (a j r) false = y (a j r) :=
        congrFun (W_input (plain D n q a b) D (a j r) (hab r hrn).1) y
      have hk2 := (hab r hrn).2
      have hk1 := (hab r hrn).1
      have e2 : (Circuit.wires (plain D n q a b) (List.ofFn (fun i : Fin D => y i))).getD
          (b j r) false = y (b j r) :=
        congrFun (W_input (plain D n q a b) D _ hk2) y
      have a1 : a j r < D + ((2 * n - 1) * j + r) := by omega
      have a2 : b j r < D + ((2 * n - 1) * j + r) := by omega
      simp only [plainGate, hrn, ↓reduceIte, GateOp.eval, List.map_cons, List.map_nil, a1, a2, e1, e2]
      simp
    · have hn2 : 2 ≤ n := by omega
      have b2 := ih (r - n + 1) (by omega) (by omega)
      have c2 : (Circuit.wires (plain D n q a b) (List.ofFn (fun i : Fin D => y i))).getD
          (D + ((2 * n - 1) * j + (r - n + 1))) false =
          (y (a j (r - n + 1)) && y (b j (r - n + 1))) := by
        have := b2
        simp only [show r - n + 1 < n by omega, ↓reduceIte] at this
        exact this
      have a2 : D + ((2 * n - 1) * j + (r - n + 1)) < D + ((2 * n - 1) * j + r) := by omega
      simp only [plainGate, hrn, ↓reduceIte, GateOp.eval, List.map_cons, List.map_nil]
      by_cases hre : r = n
      · have hre' : (if r = n then 0 else r - 1) = 0 := by simp [hre]
        have b1 := ih 0 (by omega) (by omega)
        have c1 : (Circuit.wires (plain D n q a b) (List.ofFn (fun i : Fin D => y i))).getD
            (D + ((2 * n - 1) * j + 0)) false = (y (a j 0) && y (b j 0)) := by
          have := b1
          simp only [show 0 < n by omega, ↓reduceIte] at this
          exact this
        have a1 : D + ((2 * n - 1) * j + 0) < D + ((2 * n - 1) * j + r) := by omega
        rw [hre']
        simp only [a1, a2, c1, c2, ↓reduceIte]
        subst hre
        simp [List.range_succ]
      · have hre' : (if r = n then 0 else r - 1) = r - 1 := by simp [hre]
        have b1 := ih (r - 1) (by omega) (by omega)
        have c1 : (Circuit.wires (plain D n q a b) (List.ofFn (fun i : Fin D => y i))).getD
            (D + ((2 * n - 1) * j + (r - 1))) false =
            (List.range (r - n + 1)).any (fun k => y (a j k) && y (b j k)) := by
          have := b1
          simp only [show ¬ (r - 1 < n) by omega, ↓reduceIte] at this
          rw [show r - 1 - n + 2 = r - n + 1 by omega] at this
          exact this
        have a1 : D + ((2 * n - 1) * j + (r - 1)) < D + ((2 * n - 1) * j + r) := by omega
        rw [hre']
        simp only [a1, a2, c1, c2, ↓reduceIte]
        rw [show r - n + 2 = (r - n + 1) + 1 by omega, List.range_succ (n := r - n + 1), List.any_append]
        simp

theorem plain_out (D n q : ℕ) (a b : ℕ → ℕ → ℕ) (hn : 0 < n) (y : ℕ → Bool) (j : ℕ) (hj : j < q)
    (hab : ∀ k, k < n → a j k < D ∧ b j k < D) :
    W (plain D n q a b) D (D + ((2 * n - 1) * j + (2 * n - 2))) y =
      (List.range n).any (fun k => y (a j k) && y (b j k)) := by
  rw [plain_val D n q a b y j hj hab (2 * n - 2) (by omega)]
  by_cases h1 : n = 1
  · subst h1; simp
  · have : ¬ (2 * n - 2 < n) := by omega
    simp only [this, ↓reduceIte]
    have : 2 * n - 2 - n + 2 = n := by omega
    rw [this]

theorem plain_not (D n q : ℕ) (a b : ℕ → ℕ → ℕ) : PEqualNP.NotBracket.notCount (plain D n q a b) = 0 := by
  unfold PEqualNP.NotBracket.notCount
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro g hg
  obtain ⟨p, rfl⟩ := List.mem_ofFn.mp hg
  unfold plainGate
  split_ifs <;> simp


def ip {p n d : ℕ} (pos : Fin p → Fin n → Fin d) (a b : Fin p) (x : Fin d → Bool) : Bool :=
  (List.finRange n).any (fun i => x (pos a i) && x (pos b i))

theorem ip_true {p n d : ℕ} (pos : Fin p → Fin n → Fin d) (a b : Fin p) (x : Fin d → Bool) :
    ip pos a b x = true ↔ ∃ i : Fin n, x (pos a i) = true ∧ x (pos b i) = true := by
  unfold ip
  rw [List.any_eq_true]
  constructor
  · rintro ⟨i, _, h⟩
    exact ⟨i, by simpa using h⟩
  · rintro ⟨i, h⟩
    exact ⟨i, List.mem_finRange i, by simpa using h⟩

theorem ip_comm {p n d : ℕ} (pos : Fin p → Fin n → Fin d) (a b : Fin p) (x : Fin d → Bool) :
    ip pos a b x = ip pos b a x := by
  apply Bool.eq_iff_iff.mpr
  rw [ip_true, ip_true]
  constructor
  · rintro ⟨i, h1, h2⟩; exact ⟨i, h2, h1⟩
  · rintro ⟨i, h1, h2⟩; exact ⟨i, h2, h1⟩

def E {p q : ℕ} (u v : Fin q → Fin p) (w a : Fin p) (j : Fin q) : Prop :=
  (u j = w ∧ v j = a) ∨ (v j = w ∧ u j = a)

theorem ip_E {p n d q : ℕ} (pos : Fin p → Fin n → Fin d) (u v : Fin q → Fin p) {w a : Fin p} {j : Fin q}
    (h : E u v w a j) (x : Fin d → Bool) : ip pos (u j) (v j) x = ip pos w a x := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, ip_comm]

theorem sep {p n d : ℕ} (pos : Fin p → Fin n → Fin d)
    (hpos : ∀ w w' i i', pos w i = pos w' i' → w = w' ∧ i = i')
    (w1 a1 w2 a2 : Fin p) (i1 i2 : Fin n) (h1 : a1 ≠ w1) (h2 : a1 ≠ w2) (h3 : a2 ≠ w1)
    (h4 : w1 = w2 → a1 ≠ a2) (x : Fin d → Bool)
    (hx : ∀ t, t ≠ pos w1 i1 → t ≠ pos w2 i2 → (x t = true ↔ (t = pos a1 i1 ∨ t = pos a2 i2))) :
    ip pos w1 a1 x = x (pos w1 i1) := by
  apply Bool.eq_iff_iff.mpr
  rw [ip_true]
  constructor
  · rintro ⟨i, hw, ha⟩
    have e1 : pos a1 i ≠ pos w1 i1 := fun e => h1 (hpos _ _ _ _ e).1
    have e2 : pos a1 i ≠ pos w2 i2 := fun e => h2 (hpos _ _ _ _ e).1
    rcases (hx _ e1 e2).mp ha with e | e
    · have hi := (hpos _ _ _ _ e).2
      rw [hi] at hw
      exact hw
    · obtain ⟨ea, ei⟩ := hpos _ _ _ _ e
      by_cases hw12 : w1 = w2
      · exact absurd ea (h4 hw12)
      · by_cases hi : i = i1
        · rw [hi] at hw
          exact hw
        · have f1 : pos w1 i ≠ pos w1 i1 := fun e => hi (hpos _ _ _ _ e).2
          have f2 : pos w1 i ≠ pos w2 i2 := fun e => hw12 (hpos _ _ _ _ e).1
          rcases (hx _ f1 f2).mp hw with e' | e'
          · exact absurd (hpos _ _ _ _ e').1.symm h1
          · exact absurd (hpos _ _ _ _ e').1.symm h3
  · intro hw
    refine ⟨i1, hw, ?_⟩
    have e1 : pos a1 i1 ≠ pos w1 i1 := fun e => h1 (hpos _ _ _ _ e).1
    have e2 : pos a1 i1 ≠ pos w2 i2 := fun e => h2 (hpos _ _ _ _ e).1
    exact (hx _ e1 e2).mpr (Or.inl rfl)

theorem single {p n d : ℕ} (pos : Fin p → Fin n → Fin d)
    (hpos : ∀ w w' i i', pos w i = pos w' i' → w = w' ∧ i = i')
    (w a : Fin p) (i : Fin n) (h1 : a ≠ w) (b : Bool) :
    ip pos w a (Function.update (fun t => decide (t = pos a i)) (pos w i) b) = b := by
  apply Bool.eq_iff_iff.mpr
  rw [ip_true]
  have e1 (k : Fin n) : pos a k ≠ pos w i := fun e => h1 (hpos _ _ _ _ e).1
  constructor
  · rintro ⟨k, hw, ha⟩
    rw [Function.update_of_ne (e1 k)] at ha
    have hk := (hpos _ _ _ _ (of_decide_eq_true ha)).2
    rw [hk, Function.update_self] at hw
    exact hw
  · intro hb
    refine ⟨i, ?_, ?_⟩
    · rw [Function.update_self]; exact hb
    · rw [Function.update_of_ne (e1 i)]; exact decide_eq_true rfl

def deg {p q : ℕ} (u v : Fin q → Fin p) (w : Fin p) : ℕ :=
  (Finset.univ.filter (fun j : Fin q => u j = w ∨ v j = w)).card

theorem E_of_inc {p q : ℕ} (u v : Fin q → Fin p) (loop : ∀ j, u j ≠ v j) {w : Fin p} {j : Fin q}
    (h : u j = w ∨ v j = w) : ∃ a, E u v w a j ∧ a ≠ w := by
  rcases h with h | h
  · exact ⟨v j, Or.inl ⟨h, rfl⟩, fun e => loop j (h.trans e.symm)⟩
  · exact ⟨u j, Or.inr ⟨h, rfl⟩, fun e => loop j (e.trans h.symm)⟩

theorem two_nbrs {p q : ℕ} (u v : Fin q → Fin p) (loop : ∀ j, u j ≠ v j)
    (par : ∀ j k, j ≠ k → ¬ (u j = u k ∧ v j = v k) ∧ ¬ (u j = v k ∧ v j = u k))
    {w : Fin p} (h : 2 ≤ deg u v w) :
    ∃ j a j' a', E u v w a j ∧ E u v w a' j' ∧ a ≠ a' ∧ a ≠ w ∧ a' ≠ w ∧ j ≠ j' := by
  obtain ⟨j, hj, j', hj', hne⟩ := Finset.one_lt_card.mp (show 1 < _ from h)
  obtain ⟨a, ha, haw⟩ := E_of_inc u v loop (Finset.mem_filter.mp hj).2
  obtain ⟨a', ha', haw'⟩ := E_of_inc u v loop (Finset.mem_filter.mp hj').2
  refine ⟨j, a, j', a', ha, ha', ?_, haw, haw', hne⟩
  intro e
  subst e
  have hp := par j j' hne
  rcases ha with ⟨x1, x2⟩ | ⟨x1, x2⟩ <;> rcases ha' with ⟨y1, y2⟩ | ⟨y1, y2⟩
  · exact hp.1 ⟨x1.trans y1.symm, x2.trans y2.symm⟩
  · exact hp.2 ⟨x1.trans y1.symm, x2.trans y2.symm⟩
  · exact hp.2 ⟨x2.trans y2.symm, x1.trans y1.symm⟩
  · exact hp.1 ⟨x2.trans y2.symm, x1.trans y1.symm⟩

theorem pick {p q : ℕ} (u v : Fin q → Fin p) (loop : ∀ j, u j ≠ v j)
    (par : ∀ j k, j ≠ k → ¬ (u j = u k ∧ v j = v k) ∧ ¬ (u j = v k ∧ v j = u k))
    {w1 w2 : Fin p} (h1 : 2 ≤ deg u v w1) (h2 : 2 ≤ deg u v w2) :
    ∃ j1 a1 j2 a2, E u v w1 a1 j1 ∧ E u v w2 a2 j2 ∧ a1 ≠ w1 ∧ a2 ≠ w2 ∧ a1 ≠ w2 ∧ a2 ≠ w1 ∧
      (w1 = w2 → a1 ≠ a2) := by
  obtain ⟨j, a, j', a', ha, ha', hne, haw, haw', _⟩ := two_nbrs u v loop par h1
  obtain ⟨k, b, k', b', hb, hb', hnb, hbw, hbw', _⟩ := two_nbrs u v loop par h2
  by_cases hw : w1 = w2
  · subst hw
    exact ⟨j, a, j', a', ha, ha', haw, haw', haw, haw', fun _ => hne⟩
  · by_cases x1 : a = w2
    · have x1' : a' ≠ w2 := fun e => hne (x1.trans e.symm)
      by_cases x2 : b = w1
      · have x2' : b' ≠ w1 := fun e => hnb (x2.trans e.symm)
        exact ⟨j', a', k', b', ha', hb', haw', hbw', x1', x2', fun e => absurd e hw⟩
      · exact ⟨j', a', k, b, ha', hb, haw', hbw, x1', x2, fun e => absurd e hw⟩
    · by_cases x2 : b = w1
      · have x2' : b' ≠ w1 := fun e => hnb (x2.trans e.symm)
        exact ⟨j, a, k', b', ha, hb', haw, hbw', x1, x2', fun e => absurd e hw⟩
      · exact ⟨j, a, k, b, ha, hb, haw, hbw, x1, x2, fun e => absurd e hw⟩

theorem bits_ext : ∀ a b : Fin 4, a.val.testBit 0 = b.val.testBit 0 → a.val.testBit 1 = b.val.testBit 1 → a = b := by
  decide

theorem card_pos_image {p n d : ℕ} (pos : Fin p → Fin n → Fin d)
    (hpos : ∀ w w' i i', pos w i = pos w' i' → w = w' ∧ i = i') (P : Fin p → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun t : Fin d => ∃ w i, pos w i = t ∧ P w)).card =
      n * (Finset.univ.filter P).card := by
  have inj : Function.Injective (fun wi : Fin p × Fin n => pos wi.1 wi.2) := by
    rintro ⟨w, i⟩ ⟨w', i'⟩ e
    obtain ⟨e1, e2⟩ := hpos _ _ _ _ e
    exact Prod.ext e1 e2
  have eq : Finset.univ.filter (fun t : Fin d => ∃ w i, pos w i = t ∧ P w) =
      ((Finset.univ.filter P) ×ˢ (Finset.univ : Finset (Fin n))).image (fun wi => pos wi.1 wi.2) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_product,
      and_true, Prod.exists]
    constructor
    · rintro ⟨w, i, e, hw⟩; exact ⟨w, i, hw, e⟩
    · rintro ⟨w, i, hw, e⟩; exact ⟨w, i, e, hw⟩
  rw [eq, Finset.card_image_of_injective _ inj, Finset.card_product, Finset.card_univ, Fintype.card_fin,
    Nat.mul_comm]

theorem graph_lower (p n q d : ℕ) (pos : Fin p → Fin n → Fin d) (u v : Fin q → Fin p)
    (C : Circuit) (o : Fin q → ℕ)
    (hpos : ∀ w w' i i', pos w i = pos w' i' → w = w' ∧ i = i')
    (loop : ∀ j, u j ≠ v j)
    (par : ∀ j k, j ≠ k → ¬ (u j = u k ∧ v j = v k) ∧ ¬ (u j = v k ∧ v j = u k))
    (fan : FanInTwo C)
    (spec : ∀ x : Fin d → Bool, ∀ j : Fin q, (C.wires (List.ofFn x)).getD (o j) false =
      (List.finRange n).any (fun i => x (pos (u j) i) && x (pos (v j) i))) :
    n * (∑ w : Fin p, min 2 (deg u v w)) + PEqualNP.NotBracket.notCount C ≤ C.size + q := by
  classical
  let f : (Fin d → Bool) → Fin q → Bool := fun x j => ip pos (u j) (v j) x
  let A : Finset (Fin d) := Finset.univ.filter (fun t : Fin d => ∃ w i, pos w i = t ∧ 1 ≤ deg u v w)
  let T : Finset (Fin d) := Finset.univ.filter (fun t : Fin d => ∃ w i, pos w i = t ∧ 2 ≤ deg u v w)
  have affect (w a : Fin p) (i : Fin n) (j : Fin q) (hE : E u v w a j) (haw : a ≠ w) :
      ∃ x, f (Function.update x (pos w i) false) j ≠ f (Function.update x (pos w i) true) j := by
    refine ⟨fun t => decide (t = pos a i), ?_⟩
    show ip pos (u j) (v j) _ ≠ ip pos (u j) (v j) _
    rw [ip_E pos u v hE, ip_E pos u v hE, single pos hpos w a i haw, single pos hpos w a i haw]
    decide
  have h := floor d q f C o fan (fun x j => spec x j) A T ?_ ?_ ?_
  · have cA : A.card = n * (Finset.univ.filter (fun w : Fin p => 1 ≤ deg u v w)).card :=
      card_pos_image pos hpos _
    have cT : T.card = n * (Finset.univ.filter (fun w : Fin p => 2 ≤ deg u v w)).card :=
      card_pos_image pos hpos _
    have sm : (∑ w : Fin p, min 2 (deg u v w)) =
        (Finset.univ.filter (fun w : Fin p => 1 ≤ deg u v w)).card +
        (Finset.univ.filter (fun w : Fin p => 2 ≤ deg u v w)).card := by
      rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro w _
      split_ifs <;> omega
    rw [sm, Nat.mul_add, ← cA, ← cT]
    exact h
  · intro t ht
    obtain ⟨w, i, rfl, hw⟩ := (Finset.mem_filter.mp ht).2
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 0 < deg u v w from hw)
    obtain ⟨a, hE, haw⟩ := E_of_inc u v loop (Finset.mem_filter.mp hj).2
    obtain ⟨x, hx⟩ := affect w a i j hE haw
    exact ⟨j, x, hx⟩
  · intro t ht
    obtain ⟨w, i, rfl, hw⟩ := (Finset.mem_filter.mp ht).2
    obtain ⟨j, a, j', a', ha, ha', _, haw, haw', hjj⟩ := two_nbrs u v loop par hw
    exact ⟨j, j', hjj, affect w a i j ha haw, affect w a' i j' ha' haw'⟩
  · intro t1 ht1 t2 ht2 hne
    obtain ⟨w1, i1, rfl, hw1⟩ := (Finset.mem_filter.mp ht1).2
    obtain ⟨w2, i2, rfl, hw2⟩ := (Finset.mem_filter.mp ht2).2
    obtain ⟨j1, a1, j2, a2, hE1, hE2, c1, c2, c3, c4, c5⟩ := pick u v loop par hw1 hw2
    refine ⟨fun t => decide (t = pos a1 i1 ∨ t = pos a2 i2), ?_⟩
    have key (bits : Fin 4) :
        f (pairInput (pos w1 i1) (pos w2 i2) (fun t => decide (t = pos a1 i1 ∨ t = pos a2 i2)) bits) j1 =
          bits.val.testBit 0 ∧
        f (pairInput (pos w1 i1) (pos w2 i2) (fun t => decide (t = pos a1 i1 ∨ t = pos a2 i2)) bits) j2 =
          bits.val.testBit 1 := by
      have hx : ∀ t, t ≠ pos w1 i1 → t ≠ pos w2 i2 →
          (pairInput (pos w1 i1) (pos w2 i2) (fun t => decide (t = pos a1 i1 ∨ t = pos a2 i2)) bits t = true ↔
            (t = pos a1 i1 ∨ t = pos a2 i2)) := by
        intro t e1 e2
        rw [pairInput_other _ _ _ _ _ e1 e2]
        exact decide_eq_true_iff
      have v1 : pairInput (pos w1 i1) (pos w2 i2) (fun t => decide (t = pos a1 i1 ∨ t = pos a2 i2)) bits
          (pos w1 i1) = bits.val.testBit 0 := by
        rw [pairInput, Function.update_of_ne hne, Function.update_self]
      have v2 : pairInput (pos w1 i1) (pos w2 i2) (fun t => decide (t = pos a1 i1 ∨ t = pos a2 i2)) bits
          (pos w2 i2) = bits.val.testBit 1 := by
        rw [pairInput, Function.update_self]
      constructor
      · show ip pos (u j1) (v j1) _ = _
        rw [ip_E pos u v hE1, sep pos hpos w1 a1 w2 a2 i1 i2 c1 c3 c4 c5 _ hx, v1]
      · show ip pos (u j2) (v j2) _ = _
        rw [ip_E pos u v hE2, sep pos hpos w2 a2 w1 a1 i2 i1 c2 c4 c3 (fun e => (c5 e.symm).symm) _
          (fun t e2 e1 => (hx t e1 e2).trans Or.comm), v2]
    intro b1 b2 same
    have s1 := congrFun same j1
    have s2 := congrFun same j2
    dsimp only at s1 s2
    rw [(key b1).1, (key b2).1] at s1
    rw [(key b1).2, (key b2).2] at s2
    exact bits_ext b1 b2 s1 s2

theorem handshake {p q : ℕ} (u v : Fin q → Fin p) (loop : ∀ j, u j ≠ v j) :
    (∑ w : Fin p, deg u v w) = 2 * q := by
  classical
  unfold deg
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  have each (j : Fin q) : (∑ w : Fin p, if u j = w ∨ v j = w then 1 else 0) = 2 := by
    rw [← Finset.card_filter]
    have : Finset.univ.filter (fun w : Fin p => u j = w ∨ v j = w) = {u j, v j} := by
      ext w
      simp [eq_comm]
    rw [this, Finset.card_pair (loop j)]
  simp [each, Nat.mul_comm]

theorem range_fin {n : ℕ} (g : ℕ → Bool) (h : Fin n → Bool) (e : ∀ i : Fin n, g i.val = h i) :
    (List.range n).any g = (List.finRange n).any h := by
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨k, hk, hg⟩
    exact ⟨⟨k, List.mem_range.mp hk⟩, List.mem_finRange _, by rw [← e]; exact hg⟩
  · rintro ⟨i, _, hh⟩
    exact ⟨i.val, List.mem_range.mpr i.isLt, by rw [e]; exact hh⟩

theorem exact_of_deg (p n q : ℕ) (u v : Fin q → Fin p) (loop : ∀ j, u j ≠ v j)
    (hdeg : ∀ w : Fin p, deg u v w ≤ 2) (s N : ℕ) (hN : n = 0 → N ≤ s)
    (h : n * (∑ w : Fin p, min 2 (deg u v w)) + N ≤ s + q) : q * (2 * n - 1) + N ≤ s := by
  have e : (∑ w : Fin p, min 2 (deg u v w)) = 2 * q := by
    rw [← handshake u v loop]
    apply Finset.sum_congr rfl
    intro w _
    exact Nat.min_eq_right (hdeg w)
  rw [e] at h
  rcases Nat.eq_zero_or_pos n with hn | hn
  · have h0 := hN hn
    subst hn
    simpa using h0
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have e2 : q * (2 * (m + 1) - 1) + q = (m + 1) * (2 * q) := by
      have : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      rw [this]
      ring
    omega

theorem graph_upper (p n q d : ℕ) (pos : Fin p → Fin n → Fin d) (u v : Fin q → Fin p) (hn : 0 < n) :
    ∃ (C : Circuit) (o : Fin q → ℕ), FanInTwo C ∧ PEqualNP.NotBracket.notCount C = 0 ∧
      C.size = q * (2 * n - 1) ∧ ∀ x : Fin d → Bool, ∀ j : Fin q,
        (C.wires (List.ofFn x)).getD (o j) false =
          (List.finRange n).any (fun i => x (pos (u j) i) && x (pos (v j) i)) := by
  let a : ℕ → ℕ → ℕ := fun j r => if h : j < q ∧ r < n then (pos (u ⟨j, h.1⟩) ⟨r, h.2⟩).val else 0
  let b : ℕ → ℕ → ℕ := fun j r => if h : j < q ∧ r < n then (pos (v ⟨j, h.1⟩) ⟨r, h.2⟩).val else 0
  refine ⟨plain d n q a b, fun j => d + ((2 * n - 1) * j.val + (2 * n - 2)), plain_fan d n q a b,
    plain_not d n q a b, ?_, ?_⟩
  · show (List.ofFn _).length = _
    rw [List.length_ofFn]
  · intro x j
    let y : ℕ → Bool := fun t => if h : t < d then x ⟨t, h⟩ else false
    have hx : x = fun i : Fin d => y i := by
      funext i
      simp [y]
    have hab : ∀ k, k < n → a j.val k < d ∧ b j.val k < d := by
      intro k hk
      have hjk : j.val < q ∧ k < n := ⟨j.isLt, hk⟩
      constructor
      · simp only [a, hjk, and_self, ↓reduceDIte]
        exact Fin.isLt _
      · simp only [b, hjk, and_self, ↓reduceDIte]
        exact Fin.isLt _
    have po := plain_out d n q a b hn y j.val j.isLt hab
    rw [hx]
    show W (plain d n q a b) d (d + ((2 * n - 1) * j.val + (2 * n - 2))) y = _
    rw [po]
    apply range_fin
    intro i
    have hji : j.val < q ∧ i.val < n := ⟨j.isLt, i.isLt⟩
    have ea : a j.val i.val = (pos (u j) i).val := by
      simp only [a, hji, and_self, ↓reduceDIte]
    have eb : b j.val i.val = (pos (v j) i).val := by
      simp only [b, hji, and_self, ↓reduceDIte]
    rw [ea, eb]

section Sem

open Classical

abbrev Fn := (ℕ → Bool) → Bool

def z0 : ℕ → Bool := fun _ => false

def N (f : Fn) : Fn := fun y => Bool.xor (f z0) (f y)

def Triv (f : Fn) : Prop :=
  (∃ c : Bool, f = fun _ => c) ∨ ∃ (i : ℕ) (s : Bool), f = fun y => Bool.xor s (y i)

def Step (A : Fn → Prop) (f : Fn) : Prop :=
  ∃ u v : Fn, A u ∧ A v ∧ ∃ s su sv : Bool,
    f = fun y => Bool.xor s (Bool.xor su (u y) && Bool.xor sv (v y))

def SC (S : Finset Fn) : Prop :=
  (∀ f ∈ S, ¬ Triv f ∧ f z0 = false) ∧
  ∀ T : Finset Fn, T ⊆ S → T.Nonempty →
    ∃ f ∈ T, Step (fun u => Triv u ∨ (u ∈ S ∧ u ∉ T)) f

def res (i : ℕ) (β : Bool) (f : Fn) : Fn := fun y => f (Function.update y i β)

def Ind (i : ℕ) (f : Fn) : Prop :=
  ∀ y, f (Function.update y i true) = f (Function.update y i false)

theorem bx1 : ∀ a b c : Bool, Bool.xor (Bool.xor a b) (Bool.xor a c) = Bool.xor b c := by decide

theorem bx2 : ∀ a b : Bool, Bool.xor a (Bool.xor a b) = b := by decide

theorem bx3 : ∀ s su sv a1 a2 b1 b2 : Bool,
    Bool.xor (Bool.xor s (Bool.xor su a1 && Bool.xor sv b1)) (Bool.xor s (Bool.xor su a2 && Bool.xor sv b2)) =
    Bool.xor (Bool.xor (Bool.xor s (Bool.xor su a1 && Bool.xor sv b1)) s)
      (Bool.xor (Bool.xor su a1) (Bool.xor a1 a2) && Bool.xor (Bool.xor sv b1) (Bool.xor b1 b2)) := by decide

theorem bx4 : ∀ s su t w : Bool, Bool.xor s (Bool.xor su (Bool.xor t (Bool.xor su t)) && w) = s := by decide

theorem bx5 : ∀ s sv t w : Bool, Bool.xor s (w && Bool.xor sv (Bool.xor t (Bool.xor sv t))) = s := by decide

theorem bx6 : ∀ w sa sb x y : Bool, Bool.xor w (Bool.xor sa x || Bool.xor sb y) =
    Bool.xor (Bool.xor w true) (Bool.xor (Bool.xor true sa) x && Bool.xor (Bool.xor true sb) y) := by decide

theorem upd_self {z : ℕ → Bool} {i : ℕ} {β : Bool} (h : z i = β) : Function.update z i β = z := by
  subst h; exact Function.update_eq_self i z

theorem N_z0 (f : Fn) : N f z0 = false := by simp [N]

theorem N_of_norm {f : Fn} (h : f z0 = false) : N f = f := by
  funext y; simp [N, h]

theorem f_eq_xor_N (f : Fn) : f = fun y => Bool.xor (f z0) (N f y) := by
  funext y; exact (bx2 (f z0) (f y)).symm

theorem N_xor (s : Bool) (f : Fn) : N (fun y => Bool.xor s (f y)) = N f := by
  funext y; exact bx1 s (f z0) (f y)

theorem N_const (κ : Bool) : N (fun _ => κ) = fun _ => false := by
  funext y; simp [N]

theorem triv_xor {f : Fn} (h : Triv f) (s : Bool) : Triv (fun y => Bool.xor s (f y)) := by
  rcases h with ⟨c, rfl⟩ | ⟨k, t, rfl⟩
  · exact Or.inl ⟨Bool.xor s c, rfl⟩
  · exact Or.inr ⟨k, Bool.xor s t, by funext y; simp⟩

theorem triv_N {f : Fn} (h : Triv f) : Triv (N f) := triv_xor h (f z0)

theorem triv_of_N {f : Fn} (h : Triv (N f)) : Triv f := by
  rw [f_eq_xor_N f]; exact triv_xor h (f z0)

theorem N_res_N (i : ℕ) (β : Bool) (f : Fn) : N (res i β (N f)) = N (res i β f) := by
  funext y
  exact bx1 (f z0) (f (Function.update z0 i β)) (f (Function.update y i β))

theorem res_of_ind {i : ℕ} {f : Fn} (h : Ind i f) (β : Bool) : res i β f = f := by
  funext y
  show f (Function.update y i β) = f y
  have a1 := h y
  have e : f (Function.update y i (y i)) = f y := by rw [Function.update_eq_self]
  rw [← e]
  cases β <;> cases y i
  · rfl
  · exact a1.symm
  · exact a1
  · rfl

theorem ind_step {i : ℕ} {u v : Fn} (hu : Ind i u) (hv : Ind i v) (s su sv : Bool) :
    Ind i (fun y => Bool.xor s (Bool.xor su (u y) && Bool.xor sv (v y))) := by
  intro y
  show Bool.xor s (Bool.xor su (u _) && Bool.xor sv (v _)) = Bool.xor s (Bool.xor su (u _) && Bool.xor sv (v _))
  rw [hu y, hv y]

theorem ind_of_N {i : ℕ} {f : Fn} (h : Ind i (N f)) : Ind i f := by
  intro y
  have := h y
  simp only [N] at this
  have e := congrArg (Bool.xor (f z0)) this
  rw [bx2, bx2] at e
  exact e

theorem res_pi (i : ℕ) (β s : Bool) : res i β (fun y => Bool.xor s (y i)) = fun _ => Bool.xor s β := by
  funext y; simp [res]

theorem triv_res {i : ℕ} {β : Bool} {f : Fn} (h : Triv f) : Triv (res i β f) := by
  rcases h with ⟨c, rfl⟩ | ⟨k, s, rfl⟩
  · exact Or.inl ⟨c, rfl⟩
  · by_cases hk : k = i
    · subst hk; exact Or.inl ⟨Bool.xor s β, res_pi k β s⟩
    · exact Or.inr ⟨k, s, by funext y; simp [res, Function.update_of_ne hk]⟩

theorem triv_dep {i : ℕ} {f : Fn} (h : Triv f) (hd : ¬ Ind i f) :
    ∃ s : Bool, f = fun y => Bool.xor s (y i) := by
  rcases h with ⟨c, rfl⟩ | ⟨k, s, rfl⟩
  · exact absurd (fun _ => rfl) hd
  · by_cases hk : k = i
    · subst hk; exact ⟨s, rfl⟩
    · exact absurd (fun y => by simp [Function.update_of_ne hk]) hd

theorem sc_cut {S : Finset Fn} (h : SC S) (i : ℕ) (β : Bool) : SC (((S.image (fun f => N (res i β f))).filter (fun f => ¬ Triv f))) := by
  refine ⟨fun f hf => ?_, ?_⟩
  · refine ⟨(Finset.mem_filter.mp hf).2, ?_⟩
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hf).1
    exact N_z0 _
  intro T' hT' hne
  have hTS : S.filter (fun f => N (res i β f) ∈ T') ⊆ S := Finset.filter_subset _ _
  have hTne : (S.filter (fun f => N (res i β f) ∈ T')).Nonempty := by
    obtain ⟨h0, hh0⟩ := hne
    obtain ⟨f, hfS, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (hT' hh0)).1
    exact ⟨f, Finset.mem_filter.mpr ⟨hfS, hh0⟩⟩
  obtain ⟨f, hfT, u, v, hu, hv, s, su, sv, hop⟩ := h.2 _ hTS hTne
  have hfT' := (Finset.mem_filter.mp hfT).2
  have conv : ∀ w : Fn, (Triv w ∨ (w ∈ S ∧ w ∉ S.filter (fun f => N (res i β f) ∈ T'))) →
      (Triv (N (res i β w)) ∨ (N (res i β w) ∈ ((S.image (fun f => N (res i β f))).filter (fun f => ¬ Triv f)) ∧ N (res i β w) ∉ T')) := by
    intro w hw
    rcases hw with hw | ⟨hwS, hwT⟩
    · exact Or.inl (triv_N (triv_res hw))
    · by_cases ht : Triv (N (res i β w))
      · exact Or.inl ht
      · refine Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hwS, ht⟩, ?_⟩
        intro hin; exact hwT (Finset.mem_filter.mpr ⟨hwS, hin⟩)
  refine ⟨N (res i β f), hfT', N (res i β u), N (res i β v), conv u hu, conv v hv,
    Bool.xor (Bool.xor s (Bool.xor su (res i β u z0) && Bool.xor sv (res i β v z0))) s,
    Bool.xor su (res i β u z0), Bool.xor sv (res i β v z0), ?_⟩
  rw [hop]
  funext y
  exact bx3 s su sv (res i β u z0) (res i β u y) (res i β v z0) (res i β v y)

theorem direct {S : Finset Fn} (h : SC S) {i : ℕ} {c : Fn} (hc : c ∈ S) (hd : ¬ Ind i c) :
    ∃ f ∈ S, ¬ Ind i f ∧ ∃ β κ, res i β f = fun _ => κ := by
  obtain ⟨f, hfD, u, v, hu, hv, s, su, sv, hop⟩ :=
    h.2 (S.filter (fun f => ¬ Ind i f)) (Finset.filter_subset _ _)
    ⟨c, Finset.mem_filter.mpr ⟨hc, hd⟩⟩
  have hfS := (Finset.mem_filter.mp hfD).1
  have hfd := (Finset.mem_filter.mp hfD).2
  have cls : ∀ w : Fn, (Triv w ∨ (w ∈ S ∧ w ∉ S.filter (fun f => ¬ Ind i f))) →
      (Ind i w ∨ ∃ t : Bool, w = fun y => Bool.xor t (y i)) := by
    intro w hw
    by_cases hdw : Ind i w
    · exact Or.inl hdw
    · rcases hw with hw | ⟨hwS, hwD⟩
      · exact Or.inr (triv_dep hw hdw)
      · exact absurd (Finset.mem_filter.mpr ⟨hwS, hdw⟩) hwD
  refine ⟨f, hfS, hfd, ?_⟩
  rcases cls u hu with hu' | ⟨t, rfl⟩
  · rcases cls v hv with hv' | ⟨t, rfl⟩
    · exact absurd (hop ▸ ind_step hu' hv' s su sv) hfd
    · refine ⟨Bool.xor sv t, s, ?_⟩
      rw [hop]; funext y
      show Bool.xor s (Bool.xor su (u _) && Bool.xor sv (Bool.xor t (Function.update y i (Bool.xor sv t) i))) = s
      rw [Function.update_self]; exact bx5 s sv t _
  · refine ⟨Bool.xor su t, s, ?_⟩
    rw [hop]; funext y
    show Bool.xor s (Bool.xor su (Bool.xor t (Function.update y i (Bool.xor su t) i)) && Bool.xor sv (v _)) = s
    rw [Function.update_self]; exact bx4 s su t _

theorem loss1 {S : Finset Fn} (h : SC S) {i : ℕ} {c : Fn} (hc : c ∈ S) (hd : ¬ Ind i c) :
    ∃ β, (((S.image (fun f => N (res i β f))).filter (fun f => ¬ Triv f))).card + 1 ≤ S.card := by
  obtain ⟨f, hfS, -, β, κ, hκ⟩ := direct h hc hd
  refine ⟨β, ?_⟩
  have sub : ((S.image (fun f => N (res i β f))).filter (fun f => ¬ Triv f)) ⊆ (S.erase f).image (fun f => N (res i β f)) := by
    intro g hg
    obtain ⟨hg1, hg2⟩ := Finset.mem_filter.mp hg
    obtain ⟨e, heS, rfl⟩ := Finset.mem_image.mp hg1
    have hne : e ≠ f := by
      rintro rfl; apply hg2; rw [hκ, N_const]; exact Or.inl ⟨false, rfl⟩
    exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hne, heS⟩)
  have c1 := Finset.card_le_card sub
  have c2 : ((S.erase f).image (fun f => N (res i β f))).card ≤ (S.erase f).card := Finset.card_image_le
  have c3 := Finset.card_erase_of_mem hfS
  have c4 : 0 < S.card := Finset.card_pos.mpr ⟨f, hfS⟩
  omega

theorem loss2 {S : Finset Fn} (h : SC S) {i : ℕ} {c : Fn} (hc : c ∈ S) (hd : ¬ Ind i c)
    (hnc : ∀ β κ, res i β c ≠ fun _ => κ) :
    ∃ β, (((S.image (fun f => N (res i β f))).filter (fun f => ¬ Triv f))).card + 2 ≤ S.card := by
  obtain ⟨f, hfS, hfd, β, κ, hκ⟩ := direct h hc hd
  refine ⟨β, ?_⟩
  have hcf : c ≠ f := by
    rintro rfl; exact hnc β κ hκ
  have hcD : c ∈ (S.filter (fun f => ¬ Ind i f)).erase f :=
    Finset.mem_erase.mpr ⟨hcf, Finset.mem_filter.mpr ⟨hc, hd⟩⟩
  obtain ⟨g, hgD, u, v, hu, hv, s, su, sv, hg⟩ := h.2 ((S.filter (fun f => ¬ Ind i f)).erase f)
    ((Finset.erase_subset _ _).trans (Finset.filter_subset _ _)) ⟨c, hcD⟩
  have hgf : g ≠ f := (Finset.mem_erase.mp hgD).1
  have hgS : g ∈ S := (Finset.mem_filter.mp (Finset.mem_erase.mp hgD).2).1
  have hgd : ¬ Ind i g := (Finset.mem_filter.mp (Finset.mem_erase.mp hgD).2).2
  have cls : ∀ w : Fn, (Triv w ∨ (w ∈ S ∧ w ∉ (S.filter (fun f => ¬ Ind i f)).erase f)) →
      ((Ind i w ∧ (Triv w ∨ (w ∈ S ∧ w ≠ f ∧ w ≠ g))) ∨ ∃ κ', res i β w = fun _ => κ') := by
    intro w hw
    by_cases hdw : Ind i w
    · left
      refine ⟨hdw, ?_⟩
      rcases hw with hw | ⟨hwS, -⟩
      · exact Or.inl hw
      · refine Or.inr ⟨hwS, ?_, ?_⟩
        · rintro rfl; exact hfd hdw
        · rintro rfl; exact hgd hdw
    · right
      rcases hw with hw | ⟨hwS, hwD⟩
      · obtain ⟨t, rfl⟩ := triv_dep hw hdw
        exact ⟨Bool.xor t β, res_pi i β t⟩
      · have : w = f := by
          by_contra hne
          exact hwD (Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨hwS, hdw⟩⟩)
        rw [this]; exact ⟨κ, hκ⟩
  have constR : ∀ κ' : Bool, res i β g = (fun _ => κ') →
      (Triv (N (res i β g)) ∨ ∃ w ∈ S, w ≠ f ∧ w ≠ g ∧ N (res i β w) = N (res i β g)) := by
    intro κ' e
    left; rw [e, N_const]; exact Or.inl ⟨false, rfl⟩
  have keepR : ∀ w : Fn, (Ind i w ∧ (Triv w ∨ (w ∈ S ∧ w ≠ f ∧ w ≠ g))) →
      ∀ s' : Bool, res i β g = (fun y => Bool.xor s' (w y)) →
      (Triv (N (res i β g)) ∨ ∃ w ∈ S, w ≠ f ∧ w ≠ g ∧ N (res i β w) = N (res i β g)) := by
    intro w hw s' e
    rcases hw.2 with ht | ⟨hwS, h1, h2⟩
    · left; rw [e]; exact triv_N (triv_xor ht s')
    · right
      refine ⟨w, hwS, h1, h2, ?_⟩
      rw [e, N_xor, res_of_ind hw.1]
  have hres : res i β g = fun y => Bool.xor s (Bool.xor su (res i β u y) && Bool.xor sv (res i β v y)) := by
    rw [hg]; rfl
  have R : Triv (N (res i β g)) ∨ ∃ w ∈ S, w ≠ f ∧ w ≠ g ∧ N (res i β w) = N (res i β g) := by
    rcases cls u hu with hu' | ⟨κu, hκu⟩
    · rcases cls v hv with hv' | ⟨κv, hκv⟩
      · exact absurd (hg ▸ ind_step hu'.1 hv'.1 s su sv) hgd
      · rw [hκv, res_of_ind hu'.1] at hres
        cases hb : Bool.xor sv κv
        · apply constR s
          rw [hres]; funext y; simp [hb]
        · apply keepR u hu' (Bool.xor s su)
          rw [hres]; funext y; simp [hb]
    · rw [hκu] at hres
      cases ha : Bool.xor su κu
      · apply constR s
        rw [hres]; funext y; simp [ha]
      · rcases cls v hv with hv' | ⟨κv, hκv⟩
        · rw [res_of_ind hv'.1] at hres
          apply keepR v hv' (Bool.xor s sv)
          rw [hres]; funext y; simp [ha]
        · rw [hκv] at hres
          exact constR _ hres
  have sub : ((S.image (fun f => N (res i β f))).filter (fun f => ¬ Triv f)) ⊆ ((S.erase f).erase g).image (fun f => N (res i β f)) := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_filter.mp hk
    obtain ⟨e, heS, rfl⟩ := Finset.mem_image.mp hk1
    have hne : e ≠ f := by
      rintro rfl; apply hk2; rw [hκ, N_const]; exact Or.inl ⟨false, rfl⟩
    by_cases heg : e = g
    · subst heg
      rcases R with ht | ⟨w, hwS, h1, h2, e2⟩
      · exact absurd ht hk2
      · rw [← e2]
        exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hwS⟩⟩)
    · exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨heg, Finset.mem_erase.mpr ⟨hne, heS⟩⟩)
  have c1 := Finset.card_le_card sub
  have c2 : (((S.erase f).erase g).image (fun f => N (res i β f))).card ≤ ((S.erase f).erase g).card :=
    Finset.card_image_le
  have c3 := Finset.card_erase_of_mem hfS
  have c4 := Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hgf, hgS⟩)
  have c5 : 1 < S.card := Finset.one_lt_card.mpr ⟨f, hfS, g, hgS, fun e => hgf e.symm⟩
  omega

def H1 (c : Fn) (V : Finset ℕ) : Prop :=
  ∀ i ∈ V, ∀ y : ℕ → Bool, ∃ y' : ℕ → Bool, (∀ t ∈ V, t ≠ i → y' t = y t) ∧
    c (Function.update y' i true) ≠ c (Function.update y' i false)

def H2 (c : Fn) (V : Finset ℕ) : Prop :=
  ∀ i ∈ V, ∀ (y : ℕ → Bool) (s : Bool), ∃ y' : ℕ → Bool, (∀ t ∈ V, t ≠ i → y' t = y t) ∧
    c y' ≠ Bool.xor s (y' i)

theorem h1_dep {c : Fn} {V : Finset ℕ} (h : H1 c V) {i : ℕ} (hi : i ∈ V) : ¬ Ind i c := by
  obtain ⟨y', -, hy'⟩ := h i hi (fun _ => false)
  exact fun hind => hy' (hind y')

theorem h1_res {c : Fn} {V : Finset ℕ} (h : H1 c V) {i0 : ℕ} (hi0 : i0 ∈ V) (β : Bool) :
    H1 (res i0 β c) (V.erase i0) := by
  intro i hi y
  obtain ⟨hne, hiV⟩ := Finset.mem_erase.mp hi
  obtain ⟨y', hy1, hy2⟩ := h i hiV (Function.update y i0 β)
  have hb : y' i0 = β := by rw [hy1 i0 hi0 (Ne.symm hne)]; simp
  refine ⟨y', ?_, ?_⟩
  · intro t ht hti
    obtain ⟨ht0, htV⟩ := Finset.mem_erase.mp ht
    rw [hy1 t htV hti, Function.update_of_ne ht0]
  · have e : ∀ b : Bool, res i0 β c (Function.update y' i b) = c (Function.update y' i b) := by
      intro b
      show c (Function.update (Function.update y' i b) i0 β) = _
      rw [upd_self (by rw [Function.update_of_ne (Ne.symm hne)]; exact hb)]
    rw [e true, e false]; exact hy2

theorem h2_res {c : Fn} {V : Finset ℕ} (h : H2 c V) {i0 : ℕ} (hi0 : i0 ∈ V) (β : Bool) :
    H2 (res i0 β c) (V.erase i0) := by
  intro i hi y s
  obtain ⟨hne, hiV⟩ := Finset.mem_erase.mp hi
  obtain ⟨y', hy1, hy2⟩ := h i hiV (Function.update y i0 β) s
  have hb : y' i0 = β := by rw [hy1 i0 hi0 (Ne.symm hne)]; simp
  refine ⟨y', ?_, ?_⟩
  · intro t ht hti
    obtain ⟨ht0, htV⟩ := Finset.mem_erase.mp ht
    rw [hy1 t htV hti, Function.update_of_ne ht0]
  · show c (Function.update y' i0 β) ≠ Bool.xor s (y' i)
    rw [upd_self hb]; exact hy2

theorem ind_res {i i0 : ℕ} {β : Bool} {f : Fn} (h : Ind i f) : Ind i (res i0 β f) := by
  intro y
  by_cases e : i = i0
  · subst e; show f (Function.update (Function.update y i true) i β) = f (Function.update (Function.update y i false) i β)
    simp
  · show f (Function.update (Function.update y i true) i0 β) = f (Function.update (Function.update y i false) i0 β)
    rw [Function.update_comm e, Function.update_comm e]; exact h _

theorem private_bound (q : ℕ) : ∀ (m : ℕ) (c : ℕ → Fn) (V : ℕ → Finset ℕ) (S : Finset Fn), SC S →
    ∑ j ∈ Finset.range q, (V j).card = m →
    (∀ j < q, ∀ j' < q, j ≠ j' → ∀ i ∈ V j', Ind i (c j)) →
    (∀ j < q, H1 (c j) (V j)) → (∀ j < q, H2 (c j) (V j)) →
    (∀ j < q, N (c j) ∈ S ∨ Triv (c j)) →
    ∑ j ∈ Finset.range q, (2 * (V j).card - 1) ≤ S.card := by
  intro m
  induction m with
  | zero =>
    intro c V S _ hm _ _ _ _
    have hz : ∀ j ∈ Finset.range q, (V j).card = 0 := Finset.sum_eq_zero_iff.mp hm
    rw [Finset.sum_eq_zero (fun j hj => by simp [hz j hj])]
    exact Nat.zero_le _
  | succ m ih =>
    intro c V S hS hm hpriv h1 h2 hmem
    have hex : ∃ j0 ∈ Finset.range q, (V j0).Nonempty := by
      by_contra hcon
      have : ∑ j ∈ Finset.range q, (V j).card = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        by_contra hne
        exact hcon ⟨j, hj, Finset.card_pos.mp (Nat.pos_of_ne_zero hne)⟩
      omega
    obtain ⟨j0, hj0r, i, hi⟩ := hex
    have hj0 : j0 < q := Finset.mem_range.mp hj0r
    have hdep0 : ¬ Ind i (c j0) := h1_dep (h1 j0 hj0) hi
    have hdep : ¬ Ind i (N (c j0)) := fun hh => hdep0 (ind_of_N hh)
    have hcS : N (c j0) ∈ S := by
      rcases hmem j0 hj0 with hin | ht
      · exact hin
      · exfalso
        obtain ⟨s, e⟩ := triv_dep ht hdep0
        obtain ⟨y', -, hy'⟩ := h2 j0 hj0 i hi (fun _ => false) s
        exact hy' (by rw [e])
    have hloss : ∃ β, (((S.image (fun f => N (res i β f))).filter (fun f => ¬ Triv f))).card + (if 2 ≤ (V j0).card then 2 else 1) ≤ S.card := by
      by_cases hbig : 2 ≤ (V j0).card
      · simp only [hbig, ite_true]
        apply loss2 hS hcS hdep
        intro β κ hκ
        obtain ⟨i', hi', hne⟩ : ∃ i' ∈ V j0, i' ≠ i := by
          by_contra hcon
          have hsub : V j0 ⊆ {i} := by
            intro t ht
            by_contra htn
            exact hcon ⟨t, ht, fun e => htn (by rw [e]; exact Finset.mem_singleton_self i)⟩
          have := Finset.card_le_card hsub
          simp at this
          omega
        have hh := h1_res (h1 j0 hj0) hi β
        have hdep' := h1_dep hh (Finset.mem_erase.mpr ⟨hne, hi'⟩)
        apply hdep'
        have hc : res i β (c j0) = fun _ => Bool.xor (c j0 z0) κ := by
          funext y
          have := congrFun hκ y
          simp only [res, N] at this
          show c j0 (Function.update y i β) = _
          rw [← this, bx2]
        rw [hc]; intro y; rfl
      · simp only [hbig, ite_false]
        exact loss1 hS hcS hdep
    obtain ⟨β, hβ⟩ := hloss
    have key := ih (fun j => res i β (c j)) (Function.update V j0 ((V j0).erase i)) (((S.image (fun f => N (res i β f))).filter (fun f => ¬ Triv f)))
      (sc_cut hS i β) ?_ ?_ ?_ ?_ ?_
    · have s1 := Finset.add_sum_erase (Finset.range q) (fun j => 2 * (V j).card - 1) hj0r
      have s2 := Finset.add_sum_erase (Finset.range q)
        (fun j => 2 * ((Function.update V j0 ((V j0).erase i)) j).card - 1) hj0r
      have s3 : ∑ j ∈ (Finset.range q).erase j0,
          (2 * ((Function.update V j0 ((V j0).erase i)) j).card - 1) =
          ∑ j ∈ (Finset.range q).erase j0, (2 * (V j).card - 1) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
      have s4 : ((Function.update V j0 ((V j0).erase i)) j0).card = (V j0).card - 1 := by
        rw [Function.update_self]; exact Finset.card_erase_of_mem hi
      have s5 : 0 < (V j0).card := Finset.card_pos.mpr ⟨i, hi⟩
      rw [s3, s4] at s2
      split_ifs at hβ <;> omega
    · have s1 := Finset.add_sum_erase (Finset.range q) (fun j => (V j).card) hj0r
      have s2 := Finset.add_sum_erase (Finset.range q)
        (fun j => ((Function.update V j0 ((V j0).erase i)) j).card) hj0r
      have s3 : ∑ j ∈ (Finset.range q).erase j0,
          ((Function.update V j0 ((V j0).erase i)) j).card =
          ∑ j ∈ (Finset.range q).erase j0, (V j).card := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
      have s4 : ((Function.update V j0 ((V j0).erase i)) j0).card = (V j0).card - 1 := by
        rw [Function.update_self]; exact Finset.card_erase_of_mem hi
      have s5 : 0 < (V j0).card := Finset.card_pos.mpr ⟨i, hi⟩
      rw [s3, s4] at s2
      omega
    · intro j hj j' hj' hne i' hi'
      apply ind_res
      apply hpriv j hj j' hj' hne
      by_cases e : j' = j0
      · subst e; rw [Function.update_self] at hi'; exact Finset.mem_of_mem_erase hi'
      · rw [Function.update_of_ne e] at hi'; exact hi'
    · intro j hj
      by_cases e : j = j0
      · subst e; rw [Function.update_self]; exact h1_res (h1 j hj) hi β
      · rw [Function.update_of_ne e]
        have : res i β (c j) = c j := res_of_ind (hpriv j hj j0 hj0 e i hi) β
        show H1 (res i β (c j)) (V j)
        rw [this]; exact h1 j hj
    · intro j hj
      by_cases e : j = j0
      · subst e; rw [Function.update_self]; exact h2_res (h2 j hj) hi β
      · rw [Function.update_of_ne e]
        have : res i β (c j) = c j := res_of_ind (hpriv j hj j0 hj0 e i hi) β
        show H2 (res i β (c j)) (V j)
        rw [this]; exact h2 j hj
    · intro j hj
      rcases hmem j hj with hin | ht
      · by_cases ht : Triv (N (res i β (c j)))
        · exact Or.inr (triv_of_N ht)
        · left
          refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨N (c j), hin, N_res_N i β (c j)⟩, ht⟩
      · exact Or.inr (triv_res ht)

theorem bx6' : ∀ sa sb x y : Bool, (Bool.xor sa x || Bool.xor sb y) =
    Bool.xor true (Bool.xor (Bool.xor true sa) x && Bool.xor (Bool.xor true sb) y) := by decide

theorem bx7 : ∀ sa x : Bool, Bool.xor sa x = Bool.xor false (Bool.xor sa x && Bool.xor sa x) := by decide

theorem bx8 : ∀ s e : Bool, (!(Bool.xor s e)) = Bool.xor (!s) e := by decide

theorem bx9 : ∀ w s0 r : Bool, Bool.xor w (Bool.xor s0 r) = Bool.xor (Bool.xor w s0) r := by decide

def aoList (C : Circuit) : List (Gate × ℕ) :=
  C.gates.zipIdx.filter (fun p => !isNot p.1)

theorem gset_card (C : Circuit) (d : ℕ) :
    (((((aoList C).map (fun p => N (W C d (d + p.2)))).toFinset).filter (fun f => ¬ Triv f))).card + PEqualNP.NotBracket.notCount C ≤ C.size := by
  have h0 : (((((aoList C).map (fun p => N (W C d (d + p.2)))).toFinset).filter (fun f => ¬ Triv f))).card ≤ (aoList C).length := by
    have a := Finset.card_filter_le (((aoList C).map (fun p => N (W C d (d + p.2)))).toFinset)
      (fun f => ¬ Triv f)
    have b := List.toFinset_card_le ((aoList C).map (fun p => N (W C d (d + p.2))))
    rw [List.length_map] at b
    exact a.trans b
  have h1 : (aoList C).length + (C.gates.filter isNot).length = C.gates.length :=
    ao_len C.gates isNot
  have h2 : PEqualNP.NotBracket.notCount C = (C.gates.filter isNot).length := by
    unfold PEqualNP.NotBracket.notCount
    congr 1
    apply List.filter_congr
    intro g _
    unfold isNot
    cases g.op <;> simp
  show _ ≤ C.gates.length
  omega

theorem gset_mem (C : Circuit) (d t : ℕ) (g : Gate) (hget : C.gates[t]? = some g)
    (hop : g.op ≠ GateOp.not) (ht : ¬ Triv (N (W C d (d + t)))) : N (W C d (d + t)) ∈ ((((aoList C).map (fun p => N (W C d (d + p.2)))).toFinset).filter (fun f => ¬ Triv f)) := by
  refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨(g, t), ?_, rfl⟩), ht⟩
  unfold aoList
  refine List.mem_filter.mpr ⟨List.mem_zipIdx_iff_getElem?.mpr hget, ?_⟩
  have hn : isNot g = false := by
    cases h : isNot g
    · rfl
    · exact absurd ((isNot_iff g).mp h) hop
  simp [hn]

theorem gset_norm (C : Circuit) (d : ℕ) (f : Fn) (hf : f ∈ ((((aoList C).map (fun p => N (W C d (d + p.2)))).toFinset).filter (fun f => ¬ Triv f))) : ¬ Triv f ∧ f z0 = false := by
  refine ⟨(Finset.mem_filter.mp hf).2, ?_⟩
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (Finset.mem_filter.mp hf).1)
  exact N_z0 _

theorem signed_wire (C : Circuit) (d : ℕ) (T : Finset Fn) (B : ℕ)
    (hmin : ∀ t, d + t < B → ∀ g, C.gates[t]? = some g → g.op ≠ GateOp.not →
      N (W C d (d + t)) ∉ T) :
    ∀ a, a < B → ∃ (s : Bool) (E : Fn), (Triv E ∨ (E ∈ ((((aoList C).map (fun p => N (W C d (d + p.2)))).toFinset).filter (fun f => ¬ Triv f)) ∧ E ∉ T)) ∧
      W C d a = fun y => Bool.xor s (E y) := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro haB
    by_cases ht : Triv (W C d a)
    · exact ⟨false, W C d a, Or.inl ht, by funext y; simp⟩
    · have h1 : d ≤ a := by
        by_contra hlt
        exact ht (Or.inr ⟨a, false, by rw [W_input C d a (by omega)]; funext y; simp⟩)
      have h2 : a < d + C.gates.length := by
        by_contra hge
        exact ht (Or.inl ⟨false, W_big C d a (by omega)⟩)
      have hlen : a - d < C.gates.length := by omega
      have hget : C.gates[a - d]? = some (C.gates[a - d]) := List.getElem?_eq_getElem hlen
      generalize C.gates[a - d] = g at hget
      have had : d + (a - d) = a := by omega
      by_cases hop : g.op = GateOp.not
      · have hval : W C d a = fun y => !((g.inputs.map fun b =>
            (if b < d + (a - d) then W C d b else fun _ => false) y).headD false) := by
          funext y
          have gv := gate_value C (fun i : Fin d => y i) (a - d) g hget
          rw [had] at gv
          show (C.wires (List.ofFn (fun i : Fin d => y i))).getD a false = _
          rw [gv, hop]
          show (!((g.inputs.map _).headD false)) = _
          congr 2
          apply List.map_congr_left
          intro b _
          by_cases h : b < a
          · have h' : b < d + (a - d) := by omega
            simp [h, h', W]
          · have h' : ¬ (b < d + (a - d)) := by omega
            simp [h, h']
        rcases hi : g.inputs with _ | ⟨b, rest⟩
        · exfalso; apply ht
          rw [hval, hi]; exact Or.inl ⟨true, by funext y; simp⟩
        · by_cases hb : b < d + (a - d)
          · obtain ⟨s, E, hE, e⟩ := ih b (by omega) (by omega)
            refine ⟨!s, E, hE, ?_⟩
            rw [hval, hi]; funext y
            simp only [List.map_cons, List.headD_cons, hb, ↓reduceIte]
            rw [e]; exact bx8 s (E y)
          · exfalso; apply ht
            rw [hval, hi]; exact Or.inl ⟨true, by funext y; simp [hb]⟩
      · refine ⟨W C d a z0, N (W C d a), ?_, f_eq_xor_N _⟩
        have hnt : ¬ Triv (N (W C d a)) := fun h => ht (triv_of_N h)
        right
        have hm := gset_mem C d (a - d) g hget hop (by rw [had]; exact hnt)
        rw [had] at hm
        refine ⟨hm, ?_⟩
        have := hmin (a - d) (by omega) g hget hop
        rw [had] at this; exact this

theorem gset_sc (C : Circuit) (d : ℕ) (fan : FanInTwo C) : SC (((((aoList C).map (fun p => N (W C d (d + p.2)))).toFinset).filter (fun f => ¬ Triv f))) := by
  refine ⟨gset_norm C d, ?_⟩
  intro T hT hne
  have hex : ∃ t, ∃ g, C.gates[t]? = some g ∧ g.op ≠ GateOp.not ∧ N (W C d (d + t)) ∈ T := by
    obtain ⟨f, hf⟩ := hne
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (Finset.mem_filter.mp (hT hf)).1)
    obtain ⟨hp1, hp2⟩ := List.mem_filter.mp hp
    refine ⟨p.2, p.1, List.mem_zipIdx_iff_getElem?.mp hp1, ?_, hf⟩
    intro hnot
    have := (isNot_iff p.1).mpr hnot
    simp [this] at hp2
  obtain ⟨g, hget, hop, hin⟩ := Nat.find_spec hex
  have hmin : ∀ t, d + t < d + Nat.find hex → ∀ g, C.gates[t]? = some g → g.op ≠ GateOp.not →
      N (W C d (d + t)) ∉ T := by
    intro t ht g' hg' hop' hmem
    exact Nat.find_min hex (by omega) ⟨g', hg', hop', hmem⟩
  have sw := signed_wire C d T (d + Nat.find hex) hmin
  generalize Nat.find hex = t0 at hget hin hmin sw
  have hgmem : g ∈ C.gates := List.mem_of_getElem? hget
  obtain ⟨hopS, hlen2⟩ := fan g hgmem
  have hop' : g.op = GateOp.and ∨ g.op = GateOp.or := by
    have : g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not := by simpa using hopS
    rcases this with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h hop
  have hval : W C d (d + t0) = fun y => g.op.eval (g.inputs.map fun a =>
      (if a < d + t0 then W C d a else fun _ => false) y) := by
    funext y
    have := gate_value C (fun i : Fin d => y i) t0 g hget
    show (C.wires (List.ofFn (fun i : Fin d => y i))).getD (d + t0) false = _
    rw [this]
    congr 1
    apply List.map_congr_left
    intro a _
    by_cases h : a < d + t0
    · simp [h, W]
    · simp [h]
  have hU : ∀ a : ℕ, ∃ (s : Bool) (E : Fn), (Triv E ∨ (E ∈ ((((aoList C).map (fun p => N (W C d (d + p.2)))).toFinset).filter (fun f => ¬ Triv f)) ∧ E ∉ T)) ∧
      (if a < d + t0 then W C d a else fun _ => false) = fun y => Bool.xor s (E y) := by
    intro a
    by_cases h : a < d + t0
    · simp only [h, ↓reduceIte]; exact sw a h
    · simp only [h, ↓reduceIte]
      exact ⟨false, fun _ => false, Or.inl (Or.inl ⟨false, rfl⟩), by funext y; rfl⟩
  have hform : ∃ (u v : Fn) (s0 su sv : Bool), (Triv u ∨ (u ∈ ((((aoList C).map (fun p => N (W C d (d + p.2)))).toFinset).filter (fun f => ¬ Triv f)) ∧ u ∉ T)) ∧
      (Triv v ∨ (v ∈ ((((aoList C).map (fun p => N (W C d (d + p.2)))).toFinset).filter (fun f => ¬ Triv f)) ∧ v ∉ T)) ∧
      W C d (d + t0) = fun y => Bool.xor s0 (Bool.xor su (u y) && Bool.xor sv (v y)) := by
    rcases hi : g.inputs with _ | ⟨a, _ | ⟨b, _ | ⟨e, rest⟩⟩⟩
    · rcases hop' with ho | ho
      · refine ⟨fun _ => false, fun _ => false, true, false, false,
          Or.inl (Or.inl ⟨false, rfl⟩), Or.inl (Or.inl ⟨false, rfl⟩), ?_⟩
        rw [hval]; funext y; simp [hi, ho, GateOp.eval]
      · refine ⟨fun _ => false, fun _ => false, false, false, false,
          Or.inl (Or.inl ⟨false, rfl⟩), Or.inl (Or.inl ⟨false, rfl⟩), ?_⟩
        rw [hval]; funext y; simp [hi, ho, GateOp.eval]
    · obtain ⟨sa, Ea, hEa, ea⟩ := hU a
      refine ⟨Ea, Ea, false, sa, sa, hEa, hEa, ?_⟩
      rw [hval]; funext y
      have e1 : (if a < d + t0 then W C d a else fun _ => false) y = Bool.xor sa (Ea y) := by rw [ea]
      rcases hop' with ho | ho
      · simp only [hi, ho, GateOp.eval, List.map_cons, List.map_nil, e1]
        rw [← bx7]; simp
      · simp only [hi, ho, GateOp.eval, List.map_cons, List.map_nil, e1]
        rw [← bx7]; simp
    · obtain ⟨sa, Ea, hEa, ea⟩ := hU a
      obtain ⟨sb, Eb, hEb, eb⟩ := hU b
      have e1 : ∀ y, (if a < d + t0 then W C d a else fun _ => false) y = Bool.xor sa (Ea y) := by
        intro y; rw [ea]
      have e2 : ∀ y, (if b < d + t0 then W C d b else fun _ => false) y = Bool.xor sb (Eb y) := by
        intro y; rw [eb]
      rcases hop' with ho | ho
      · refine ⟨Ea, Eb, false, sa, sb, hEa, hEb, ?_⟩
        rw [hval]; funext y
        simp only [hi, ho, GateOp.eval, List.map_cons, List.map_nil, e1, e2]
        simp
      · refine ⟨Ea, Eb, true, Bool.xor true sa, Bool.xor true sb, hEa, hEb, ?_⟩
        rw [hval]; funext y
        simp only [hi, ho, GateOp.eval, List.map_cons, List.map_nil, e1, e2]
        rw [← bx6']; simp
    · exfalso; rw [hi] at hlen2; simp at hlen2
  obtain ⟨u, v, s0, su, sv, hu, hv, hW⟩ := hform
  refine ⟨N (W C d (d + t0)), hin, u, v, hu, hv, Bool.xor (W C d (d + t0) z0) s0, su, sv, ?_⟩
  funext y
  show Bool.xor (W C d (d + t0) z0) (W C d (d + t0) y) = _
  rw [← bx9]
  congr 1
  rw [hW]

theorem peel : ∀ (m : ℕ) (c : Fn) (V : Finset ℕ) (S : Finset Fn), SC S → V.card = m →
    H1 c V → H2 c V → (N c ∈ S ∨ Triv c) →
    ∃ S' : Finset Fn, SC S' ∧ S'.card + (2 * V.card - 1) ≤ S.card ∧
      ∀ g : Fn, (∀ i ∈ V, Ind i g) → (N g ∈ S ∨ Triv g) → (N g ∈ S' ∨ Triv g) := by
  intro m
  induction m with
  | zero =>
    intro c V S hS hm _ _ _
    refine ⟨S, hS, ?_, fun g _ hg => hg⟩
    rw [hm]
    omega
  | succ m ih =>
    intro c V S hS hm h1 h2 hmem
    obtain ⟨i, hi⟩ : V.Nonempty := Finset.card_pos.mp (by omega)
    have hdep0 : ¬ Ind i c := h1_dep h1 hi
    have hdep : ¬ Ind i (N c) := fun hh => hdep0 (ind_of_N hh)
    have hcS : N c ∈ S := by
      rcases hmem with hin | ht
      · exact hin
      · exfalso
        obtain ⟨s, e⟩ := triv_dep ht hdep0
        obtain ⟨y', -, hy'⟩ := h2 i hi (fun _ => false) s
        exact hy' (by rw [e])
    have hloss : ∃ β, (((S.image (fun f => N (res i β f))).filter (fun f => ¬ Triv f))).card +
        (if 2 ≤ V.card then 2 else 1) ≤ S.card := by
      by_cases hbig : 2 ≤ V.card
      · simp only [hbig, ite_true]
        apply loss2 hS hcS hdep
        intro β κ hκ
        obtain ⟨i', hi', hne⟩ : ∃ i' ∈ V, i' ≠ i := by
          by_contra hcon
          have hsub : V ⊆ {i} := by
            intro t ht
            by_contra htn
            exact hcon ⟨t, ht, fun e => htn (by rw [e]; exact Finset.mem_singleton_self i)⟩
          have := Finset.card_le_card hsub
          simp at this
          omega
        have hh := h1_res h1 hi β
        have hdep' := h1_dep hh (Finset.mem_erase.mpr ⟨hne, hi'⟩)
        apply hdep'
        have hc : res i β c = fun _ => Bool.xor (c z0) κ := by
          funext y
          have := congrFun hκ y
          simp only [res, N] at this
          show c (Function.update y i β) = _
          rw [← this, bx2]
        rw [hc]; intro y; rfl
      · simp only [hbig, ite_false]
        exact loss1 hS hcS hdep
    obtain ⟨β, hβ⟩ := hloss
    have hcard : (V.erase i).card = V.card - 1 := Finset.card_erase_of_mem hi
    have hmem' : N (res i β c) ∈ ((S.image (fun f => N (res i β f))).filter (fun f => ¬ Triv f)) ∨
        Triv (res i β c) := by
      by_cases ht : Triv (N (res i β c))
      · exact Or.inr (triv_of_N ht)
      · left
        exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨N c, hcS, N_res_N i β c⟩, ht⟩
    obtain ⟨S', hS', hc', hp'⟩ := ih (res i β c) (V.erase i)
      ((S.image (fun f => N (res i β f))).filter (fun f => ¬ Triv f)) (sc_cut hS i β)
      (by omega) (h1_res h1 hi β) (h2_res h2 hi β) hmem'
    refine ⟨S', hS', ?_, ?_⟩
    · rw [hcard] at hc'
      split_ifs at hβ <;> omega
    · intro g hg hgm
      have hgi : res i β g = g := res_of_ind (hg i hi) β
      apply hp' g (fun t ht => hg t (Finset.mem_of_mem_erase ht))
      rcases hgm with hin | ht
      · by_cases ht : Triv (N g)
        · exact Or.inr (triv_of_N ht)
        · left
          refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨N g, hin, ?_⟩, ht⟩
          rw [N_res_N, hgi]
      · exact Or.inr ht

def cf {p n d : ℕ} (pos : Fin p → Fin n → Fin d) (a b : Fin p) : Fn :=
  fun y => (List.finRange n).any (fun i => y (pos a i).val && y (pos b i).val)

theorem cf_true {p n d : ℕ} (pos : Fin p → Fin n → Fin d) (a b : Fin p) (y : ℕ → Bool) :
    cf pos a b y = true ↔ ∃ i : Fin n, y (pos a i).val = true ∧ y (pos b i).val = true := by
  unfold cf
  rw [List.any_eq_true]
  constructor
  · rintro ⟨i, _, h⟩
    exact ⟨i, by simpa using h⟩
  · rintro ⟨i, h⟩
    exact ⟨i, List.mem_finRange i, by simpa using h⟩

theorem cf_z0 {p n d : ℕ} (pos : Fin p → Fin n → Fin d) (a b : Fin p) : cf pos a b z0 = false := by
  cases h : cf pos a b z0 with
  | false => rfl
  | true =>
    obtain ⟨i, h1, _⟩ := (cf_true pos a b z0).mp h
    simp [z0] at h1

def Vset {p n d : ℕ} (pos : Fin p → Fin n → Fin d) (w : Fin p) : Finset ℕ :=
  Finset.univ.image (fun i : Fin n => (pos w i).val)

theorem vset_card {p n d : ℕ} (pos : Fin p → Fin n → Fin d)
    (hpos : ∀ w w' i i', pos w i = pos w' i' → w = w' ∧ i = i') (w : Fin p) : (Vset pos w).card = n := by
  unfold Vset
  rw [Finset.card_image_of_injective]
  · simp
  · intro i i' e
    exact (hpos _ _ _ _ (Fin.ext e)).2

theorem vset_not {p n d : ℕ} (pos : Fin p → Fin n → Fin d)
    (hpos : ∀ w w' i i', pos w i = pos w' i' → w = w' ∧ i = i') {w a : Fin p} (haw : a ≠ w) (k : Fin n) :
    (pos a k).val ∉ Vset pos w := by
  intro h
  obtain ⟨i, -, e⟩ := Finset.mem_image.mp h
  exact haw (hpos _ _ _ _ (Fin.ext e)).1.symm

theorem cf_single {p n d : ℕ} (pos : Fin p → Fin n → Fin d)
    (hpos : ∀ w w' i i', pos w i = pos w' i' → w = w' ∧ i = i')
    (w a : Fin p) (i : Fin n) (haw : a ≠ w) (y' : ℕ → Bool)
    (hy : ∀ k : Fin n, y' (pos a k).val = decide (k = i)) (b : Bool) :
    cf pos w a (Function.update y' (pos w i).val b) = b := by
  apply Bool.eq_iff_iff.mpr
  rw [cf_true]
  have e1 (k : Fin n) : (pos a k).val ≠ (pos w i).val := fun e => haw (hpos _ _ _ _ (Fin.ext e)).1
  constructor
  · rintro ⟨k, hw, ha⟩
    rw [Function.update_of_ne (e1 k), hy] at ha
    have hk : k = i := of_decide_eq_true ha
    rw [hk, Function.update_self] at hw
    exact hw
  · intro hb
    refine ⟨i, ?_, ?_⟩
    · rw [Function.update_self]; exact hb
    · rw [Function.update_of_ne (e1 i), hy]; exact decide_eq_true rfl

theorem cf_h1 {p n d : ℕ} (pos : Fin p → Fin n → Fin d)
    (hpos : ∀ w w' i i', pos w i = pos w' i' → w = w' ∧ i = i')
    (w a : Fin p) (haw : a ≠ w) : H1 (cf pos w a) (Vset pos w) := by
  intro t ht y
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ht
  refine ⟨fun z => if z ∈ Vset pos w then y z else decide (z = (pos a i).val), ?_, ?_⟩
  · intro t' ht' _
    simp only [ht', ↓reduceIte]
  · have hy : ∀ k : Fin n, (fun z => if z ∈ Vset pos w then y z else decide (z = (pos a i).val))
        (pos a k).val = decide (k = i) := by
      intro k
      simp only [vset_not pos hpos haw k, ↓reduceIte]
      apply decide_eq_decide.mpr
      constructor
      · intro e; exact (hpos _ _ _ _ (Fin.ext e)).2
      · intro e; rw [e]
    rw [cf_single pos hpos w a i haw _ hy true, cf_single pos hpos w a i haw _ hy false]
    decide

theorem cf_h2 {p n d : ℕ} (pos : Fin p → Fin n → Fin d)
    (hpos : ∀ w w' i i', pos w i = pos w' i' → w = w' ∧ i = i')
    (w a : Fin p) (haw : a ≠ w) : H2 (cf pos w a) (Vset pos w) := by
  intro t ht y s
  refine ⟨fun z => if z = t then !s else if z ∈ Vset pos w then y z else false, ?_, ?_⟩
  · intro t' ht' hne
    simp only [hne, ht', ↓reduceIte]
  · have hc : cf pos w a (fun z => if z = t then !s else if z ∈ Vset pos w then y z else false) = false := by
      cases h : cf pos w a (fun z => if z = t then !s else if z ∈ Vset pos w then y z else false) with
      | false => rfl
      | true =>
        obtain ⟨k, _, hk⟩ := (cf_true pos w a _).mp h
        have hnt : (pos a k).val ≠ t := fun e => vset_not pos hpos haw k (e ▸ ht)
        simp only [hnt, vset_not pos hpos haw k, ↓reduceIte] at hk
        exact absurd hk (by decide)
    rw [hc]
    simp only [↓reduceIte]
    cases s <;> decide

theorem cf_ind {p n d : ℕ} (pos : Fin p → Fin n → Fin d)
    (hpos : ∀ w w' i i', pos w i = pos w' i' → w = w' ∧ i = i')
    (w a b : Fin p) (h1 : w ≠ a) (h2 : w ≠ b) : ∀ t ∈ Vset pos w, Ind t (cf pos a b) := by
  intro t ht y
  have ka : ∀ (β : Bool) (k : Fin n), Function.update y t β (pos a k).val = y (pos a k).val := by
    intro β k
    exact Function.update_of_ne (fun e : (pos a k).val = t => vset_not pos hpos (Ne.symm h1) k (by rw [e]; exact ht)) _ _
  have kb : ∀ (β : Bool) (k : Fin n), Function.update y t β (pos b k).val = y (pos b k).val := by
    intro β k
    exact Function.update_of_ne (fun e : (pos b k).val = t => vset_not pos hpos (Ne.symm h2) k (by rw [e]; exact ht)) _ _
  apply Bool.eq_iff_iff.mpr
  rw [cf_true, cf_true]
  simp only [ka, kb]

theorem cf_nontriv {p n d : ℕ} (pos : Fin p → Fin n → Fin d)
    (hpos : ∀ w w' i i', pos w i = pos w' i' → w = w' ∧ i = i')
    (a b : Fin p) (hn : 0 < n) (hab : a ≠ b) : ¬ Triv (cf pos a b) := by
  rintro (⟨c, hc⟩ | ⟨t, s, hs⟩)
  · have h0 := cf_z0 pos a b
    rw [hc] at h0
    have h1 : cf pos a b (fun _ => true) = true := (cf_true pos a b _).mpr ⟨⟨0, hn⟩, rfl, rfl⟩
    rw [hc] at h1
    rw [h0] at h1
    exact absurd h1 (by decide)
  · have h0 := cf_z0 pos a b
    rw [hs] at h0
    have hs0 : s = false := by simpa [z0] using h0
    have h1 := congrFun hs (fun z => decide (z = t))
    rw [hs0] at h1
    have h2 : cf pos a b (fun z => decide (z = t)) = true := by rw [h1]; simp
    obtain ⟨k, e1, e2⟩ := (cf_true pos a b _).mp h2
    have e1' := of_decide_eq_true e1
    have e2' := of_decide_eq_true e2
    exact hab (hpos _ _ _ _ (Fin.ext (e1'.trans e2'.symm))).1

theorem wire_mem (C : Circuit) (d a : ℕ) :
    N (W C d a) ∈ ((((aoList C).map (fun p => N (W C d (d + p.2)))).toFinset).filter (fun f => ¬ Triv f)) ∨
      Triv (W C d a) := by
  obtain ⟨s, E, hE, eW⟩ := signed_wire C d ∅ (a + 1)
    (fun _ _ _ _ _ => Finset.notMem_empty _) a (Nat.lt_succ_self _)
  rw [eW]
  rcases hE with ht | ⟨hin, -⟩
  · exact Or.inr (triv_xor ht s)
  · left
    rw [N_xor, N_of_norm (gset_norm C _ E hin).2]; exact hin

theorem peel_all {p n d r : ℕ} (pos : Fin p → Fin n → Fin d)
    (hpos : ∀ w w' i i', pos w i = pos w' i' → w = w' ∧ i = i')
    (u1 v1 : Fin r → Fin p) (loop1 : ∀ j, u1 j ≠ v1 j)
    (order : ∀ j k : Fin r, j < k → u1 j ≠ u1 k ∧ u1 j ≠ v1 k)
    (S0 : Finset Fn) (hS0 : SC S0)
    (hmem : ∀ j : Fin r, N (cf pos (u1 j) (v1 j)) ∈ S0 ∨ Triv (cf pos (u1 j) (v1 j))) :
    ∀ r', r' ≤ r → ∃ S : Finset Fn, SC S ∧ S.card + r' * (2 * n - 1) ≤ S0.card ∧
      (∀ j : Fin r, r' ≤ j.val → N (cf pos (u1 j) (v1 j)) ∈ S ∨ Triv (cf pos (u1 j) (v1 j))) ∧
      ∀ g : Fn, (∀ j : Fin r, ∀ t ∈ Vset pos (u1 j), Ind t g) → (N g ∈ S0 ∨ Triv g) → (N g ∈ S ∨ Triv g) := by
  intro r'
  induction r' with
  | zero =>
    intro _
    exact ⟨S0, hS0, by omega, fun j _ => hmem j, fun g _ hg => hg⟩
  | succ r' ih =>
    intro hr
    obtain ⟨S, hS, hc, hm, hp⟩ := ih (by omega)
    obtain ⟨S', hS', hc', hp'⟩ := peel n (cf pos (u1 ⟨r', by omega⟩) (v1 ⟨r', by omega⟩))
      (Vset pos (u1 ⟨r', by omega⟩)) S hS (vset_card pos hpos _)
      (cf_h1 pos hpos _ _ (Ne.symm (loop1 _))) (cf_h2 pos hpos _ _ (Ne.symm (loop1 _)))
      (hm ⟨r', by omega⟩ (Nat.le_refl _))
    rw [vset_card pos hpos] at hc'
    refine ⟨S', hS', ?_, ?_, ?_⟩
    · have := Nat.add_mul r' 1 (2 * n - 1)
      omega
    · intro j hj
      have hlt : (⟨r', by omega⟩ : Fin r) < j := by
        show r' < j.val
        omega
      obtain ⟨o1, o2⟩ := order _ _ hlt
      exact hp' _ (cf_ind pos hpos _ _ _ o1 o2) (hm j (by omega))
    · intro g hg hg0
      exact hp' g (hg _) (hp g hg hg0)

theorem step_mono {A B : Fn → Prop} (h : ∀ u, A u → B u) {f : Fn} (hf : Step A f) : Step B f := by
  obtain ⟨u, v, hu, hv, rest⟩ := hf
  exact ⟨u, v, h u hu, h v hv, rest⟩

theorem sc_enum (S : Finset Fn) (h : SC S) : ∀ k, k ≤ S.card → ∃ l : List Fn, l.length = k ∧ l.Nodup ∧
    (∀ f ∈ l, f ∈ S) ∧
    ∀ (i : ℕ) (f : Fn), l[i]? = some f → Step (fun u => Triv u ∨ ∃ i' : ℕ, i' < i ∧ l[i']? = some u) f := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨[], rfl, List.nodup_nil, by simp, by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨l, hl, hnd, hsub, hstep⟩ := ih (by omega)
    have hcard : l.toFinset.card = k := by rw [List.toFinset_card_of_nodup hnd, hl]
    have hne : (S \ l.toFinset).Nonempty := by
      apply Finset.sdiff_nonempty.mpr
      intro hsub'
      have := Finset.card_le_card hsub'
      omega
    obtain ⟨f, hfT, hf⟩ := h.2 (S \ l.toFinset) Finset.sdiff_subset hne
    have hfS := (Finset.mem_sdiff.mp hfT).1
    have hfl : f ∉ l := fun hh => (Finset.mem_sdiff.mp hfT).2 (List.mem_toFinset.mpr hh)
    refine ⟨l ++ [f], by simp [hl], ?_, ?_, ?_⟩
    · rw [List.nodup_append_comm]
      exact List.nodup_cons.mpr ⟨hfl, hnd⟩
    · intro g hg
      rcases List.mem_append.mp hg with hg | hg
      · exact hsub g hg
      · rw [List.mem_singleton.mp hg]; exact hfS
    · intro i g hig
      by_cases hi : i < l.length
      · have hig' : l[i]? = some g := by rwa [List.getElem?_append_left hi] at hig
        refine step_mono ?_ (hstep i g hig')
        rintro u (hu | ⟨i', hi', e⟩)
        · exact Or.inl hu
        · exact Or.inr ⟨i', hi', by rw [List.getElem?_append_left (by omega)]; exact e⟩
      · have hi2 : i = l.length := by
          have h1 : i < (l ++ [f]).length := (List.getElem?_eq_some_iff.mp hig).1
          simp at h1
          omega
        rw [hi2, List.getElem?_concat_length] at hig
        have hgf : f = g := Option.some.inj hig
        rw [← hgf, hi2]
        refine step_mono ?_ hf
        rintro u (hu | ⟨huS, huT⟩)
        · exact Or.inl hu
        · have hul : u ∈ l := by
            by_contra hn
            exact huT (Finset.mem_sdiff.mpr ⟨huS, fun hh => hn (List.mem_toFinset.mp hh)⟩)
          obtain ⟨i', hi', e⟩ := List.getElem_of_mem hul
          exact Or.inr ⟨i', hi', by rw [List.getElem?_append_left hi', List.getElem?_eq_getElem hi', e]⟩

def TrivD (D : ℕ) (u : Fn) : Prop :=
  (∃ c : Bool, u = fun _ => c) ∨ ∃ (t : ℕ) (s : Bool), t < D ∧ u = fun y => Bool.xor s (y t)

theorem trivD_of {u : Fn} (h : Triv u) : ∃ D, TrivD D u := by
  rcases h with ⟨c, e⟩ | ⟨t, s, e⟩
  · exact ⟨0, Or.inl ⟨c, e⟩⟩
  · exact ⟨t + 1, Or.inr ⟨t, s, by omega, e⟩⟩

theorem trivD_mono {D D' : ℕ} (h : D ≤ D') {u : Fn} (hu : TrivD D u) : TrivD D' u := by
  rcases hu with ⟨c, e⟩ | ⟨t, s, ht, e⟩
  · exact Or.inl ⟨c, e⟩
  · exact Or.inr ⟨t, s, by omega, e⟩

theorem bound_D (d0 : ℕ) (l : List Fn)
    (hstep : ∀ (i : ℕ) (f : Fn), l[i]? = some f → Step (fun u => Triv u ∨ ∃ i' : ℕ, i' < i ∧ l[i']? = some u) f) :
    ∀ k : ℕ, ∃ D, d0 ≤ D ∧ ∀ i : ℕ, i < k → ∀ f : Fn, l[i]? = some f →
      Step (fun u => TrivD D u ∨ ∃ i' : ℕ, i' < i ∧ l[i']? = some u) f := by
  intro k
  induction k with
  | zero => exact ⟨d0, Nat.le_refl _, fun i hi => by omega⟩
  | succ k ih =>
    obtain ⟨D, hD, hprev⟩ := ih
    cases hk : l[k]? with
    | none =>
      refine ⟨D, hD, ?_⟩
      intro i hi f hf
      by_cases hik : i < k
      · exact hprev i hik f hf
      · have : i = k := by omega
        rw [this, hk] at hf
        cases hf
    | some f0 =>
      obtain ⟨u, v, hu, hv, rest⟩ := hstep k f0 hk
      have hu' : ∃ Du, TrivD Du u ∨ ∃ i' : ℕ, i' < k ∧ l[i']? = some u := by
        rcases hu with ht | he
        · obtain ⟨Du, h⟩ := trivD_of ht
          exact ⟨Du, Or.inl h⟩
        · exact ⟨0, Or.inr he⟩
      have hv' : ∃ Dv, TrivD Dv v ∨ ∃ i' : ℕ, i' < k ∧ l[i']? = some v := by
        rcases hv with ht | he
        · obtain ⟨Dv, h⟩ := trivD_of ht
          exact ⟨Dv, Or.inl h⟩
        · exact ⟨0, Or.inr he⟩
      obtain ⟨Du, hDu⟩ := hu'
      obtain ⟨Dv, hDv⟩ := hv'
      refine ⟨D + Du + Dv, by omega, ?_⟩
      intro i hi f hf
      by_cases hik : i < k
      · refine step_mono ?_ (hprev i hik f hf)
        rintro w (hw | hw)
        · exact Or.inl (trivD_mono (by omega) hw)
        · exact Or.inr hw
      · have hik' : i = k := by omega
        rw [hik', hk] at hf
        have hff : f0 = f := Option.some.inj hf
        rw [← hff, hik']
        refine ⟨u, v, ?_, ?_, rest⟩
        · rcases hDu with h | h
          · exact Or.inl (trivD_mono (by omega) h)
          · exact Or.inr h
        · rcases hDv with h | h
          · exact Or.inl (trivD_mono (by omega) h)
          · exact Or.inr h

def Vw (D : ℕ) (l : List Fn) (a : ℕ) : Fn :=
  fun y => if a < D then y a else if a = D then true else if a = D + 1 then false
    else (l.getD ((a - D - 2) / 7) (fun _ => false)) y

def okW (D i a : ℕ) : Prop := a < D + 2 ∨ ∃ i', i' < i ∧ a = D + 2 + 7 * i' + 6

theorem operand_wire (D : ℕ) (l : List Fn) (i : ℕ) (u : Fn)
    (h : TrivD D u ∨ ∃ i' : ℕ, i' < i ∧ l[i']? = some u) :
    ∃ (a : ℕ) (s : Bool), okW D i a ∧ u = fun y => Bool.xor s (Vw D l a y) := by
  rcases h with (⟨c, e⟩ | ⟨t, s, ht, e⟩) | ⟨i', hi', e⟩
  · refine ⟨D, !c, Or.inl (by omega), ?_⟩
    rw [e]
    funext y
    simp [Vw]
  · refine ⟨t, s, Or.inl (by omega), ?_⟩
    rw [e]
    funext y
    simp [Vw, ht]
  · refine ⟨D + 2 + 7 * i' + 6, false, Or.inr ⟨i', hi', rfl⟩, ?_⟩
    funext y
    have h1 : ¬ (D + 2 + 7 * i' + 6 < D) := by omega
    have h2 : ¬ (D + 2 + 7 * i' + 6 = D) := by omega
    have h3 : ¬ (D + 2 + 7 * i' + 6 = D + 1) := by omega
    have h4 : (D + 2 + 7 * i' + 6 - D - 2) / 7 = i' := by omega
    simp only [Vw, h1, h2, h3, h4, ↓reduceIte, List.getD_eq_getElem?_getD, e, Option.getD_some, Bool.false_xor]

theorem bxa : ∀ a b c : Bool, Bool.xor a (Bool.xor b c) = Bool.xor (Bool.xor a b) c := by decide

theorem normal_form (D : ℕ) (l : List Fn) (i : ℕ) (f : Fn)
    (h : Step (fun u => TrivD D u ∨ ∃ i' : ℕ, i' < i ∧ l[i']? = some u) f) :
    ∃ (a b : ℕ) (sa sb s : Bool), okW D i a ∧ okW D i b ∧
      f = fun y => Bool.xor s (Bool.xor sa (Vw D l a y) && Bool.xor sb (Vw D l b y)) := by
  obtain ⟨u, v, hu, hv, s, su, sv, e⟩ := h
  obtain ⟨a, s1, ha, eu⟩ := operand_wire D l i u hu
  obtain ⟨b, s2, hb, ev⟩ := operand_wire D l i v hv
  refine ⟨a, b, Bool.xor su s1, Bool.xor sv s2, s, ha, hb, ?_⟩
  rw [e, eu, ev]
  funext y
  simp only [bxa]

def bGate (D : ℕ) (A B : ℕ → ℕ) (sa sb s : ℕ → Bool) (i r : ℕ) : Gate :=
  if r = 0 then ⟨GateOp.not, [A i]⟩
  else if r = 1 then ⟨GateOp.not, [D + (2 + 7 * i + 0)]⟩
  else if r = 2 then ⟨GateOp.not, [B i]⟩
  else if r = 3 then ⟨GateOp.not, [D + (2 + 7 * i + 2)]⟩
  else if r = 4 then ⟨GateOp.and, [if sa i = true then D + (2 + 7 * i + 0) else D + (2 + 7 * i + 1),
    if sb i = true then D + (2 + 7 * i + 2) else D + (2 + 7 * i + 3)]⟩
  else if r = 5 then ⟨GateOp.not, [D + (2 + 7 * i + 4)]⟩
  else ⟨GateOp.not, [if s i = true then D + (2 + 7 * i + 4) else D + (2 + 7 * i + 5)]⟩

def bCirc (D m : ℕ) (A B : ℕ → ℕ) (sa sb s : ℕ → Bool) : Circuit :=
  ⟨List.ofFn (fun p : Fin (2 + 7 * m) => if p.val = 0 then ⟨GateOp.not, []⟩
    else if p.val = 1 then ⟨GateOp.not, [D + 0]⟩
    else bGate D A B sa sb s ((p.val - 2) / 7) ((p.val - 2) % 7)), 0⟩

theorem bcirc_fan (D m : ℕ) (A B : ℕ → ℕ) (sa sb s : ℕ → Bool) : FanInTwo (bCirc D m A B sa sb s) := by
  intro g hg
  obtain ⟨p, rfl⟩ := List.mem_ofFn.mp hg
  unfold bGate
  split_ifs <;> simp

theorem bcirc_gate (D m : ℕ) (A B : ℕ → ℕ) (sa sb s : ℕ → Bool) (i r : ℕ) (hi : i < m) (hr : r < 7) :
    (bCirc D m A B sa sb s).gates[2 + 7 * i + r]? = some (bGate D A B sa sb s i r) := by
  have h1 : 2 + 7 * i + r < 2 + 7 * m := by omega
  have e2 : ¬ (2 + 7 * i + r = 1) := by omega
  have e3 : (2 + 7 * i + r - 2) / 7 = i := by omega
  have e4 : (2 + 7 * i + r - 2) % 7 = r := by omega
  simp [bCirc, h1, e2, e3, e4]

theorem gv_not1 (C : Circuit) (D p a : ℕ) (y : ℕ → Bool) (hp : C.gates[p]? = some ⟨GateOp.not, [a]⟩)
    (ha : a < D + p) : W C D (D + p) y = !(W C D a y) := by
  show (C.wires (List.ofFn (fun i : Fin D => y i))).getD (D + p) false = _
  rw [gate_value C (fun i : Fin D => y i) p _ hp]
  simp [GateOp.eval, ha, W]

theorem gv_not0 (C : Circuit) (D p : ℕ) (y : ℕ → Bool) (hp : C.gates[p]? = some ⟨GateOp.not, []⟩) :
    W C D (D + p) y = true := by
  show (C.wires (List.ofFn (fun i : Fin D => y i))).getD (D + p) false = _
  rw [gate_value C (fun i : Fin D => y i) p _ hp]
  simp [GateOp.eval]

theorem gv_and (C : Circuit) (D p a b : ℕ) (y : ℕ → Bool) (hp : C.gates[p]? = some ⟨GateOp.and, [a, b]⟩)
    (ha : a < D + p) (hb : b < D + p) : W C D (D + p) y = (W C D a y && W C D b y) := by
  show (C.wires (List.ofFn (fun i : Fin D => y i))).getD (D + p) false = _
  rw [gate_value C (fun i : Fin D => y i) p _ hp]
  simp [GateOp.eval, ha, hb, W]

theorem bfin : ∀ s sa sb x z : Bool,
    (!(if s = true then (if sa = true then !x else !(!x)) && (if sb = true then !z else !(!z))
      else !((if sa = true then !x else !(!x)) && (if sb = true then !z else !(!z))))) =
    Bool.xor s (Bool.xor sa x && Bool.xor sb z) := by decide

theorem bcirc_val (D : ℕ) (l : List Fn) (A B : ℕ → ℕ) (sa sb s : ℕ → Bool)
    (hA : ∀ i, i < l.length → okW D i (A i)) (hB : ∀ i, i < l.length → okW D i (B i))
    (hf : ∀ i, i < l.length → ∀ y, (l.getD i (fun _ => false)) y =
      Bool.xor (s i) (Bool.xor (sa i) (Vw D l (A i) y) && Bool.xor (sb i) (Vw D l (B i) y))) :
    ∀ i, i < l.length → ∀ y, W (bCirc D l.length A B sa sb s) D (D + (2 + 7 * i + 6)) y =
      (l.getD i (fun _ => false)) y := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi y
    have g0 : (bCirc D l.length A B sa sb s).gates[0]? = some ⟨GateOp.not, []⟩ := by
      simp [bCirc]
    have g1 : (bCirc D l.length A B sa sb s).gates[1]? = some ⟨GateOp.not, [D + 0]⟩ := by
      have : 1 < 2 + 7 * l.length := by omega
      simp [bCirc, this]
    have wT : W (bCirc D l.length A B sa sb s) D (D + 0) y = true := gv_not0 _ D 0 y g0
    have wF : W (bCirc D l.length A B sa sb s) D (D + 1) y = false := by
      rw [gv_not1 _ D 1 (D + 0) y g1 (by omega), wT]; rfl
    have wv : ∀ a, okW D i a → W (bCirc D l.length A B sa sb s) D a y = Vw D l a y := by
      rintro a (ha | ⟨i', hi', rfl⟩)
      · by_cases h1 : a < D
        · rw [W_input _ D a h1]
          simp [Vw, h1]
        · by_cases h2 : a = D
          · rw [h2]
            simpa [Vw] using wT
          · have h3 : a = D + 1 := by omega
            rw [h3]
            simpa [Vw] using wF
      · have e := ih i' hi' (by omega) y
        have e' : D + 2 + 7 * i' + 6 = D + (2 + 7 * i' + 6) := by omega
        rw [e', e]
        have h1 : ¬ (D + (2 + 7 * i' + 6) < D) := by omega
        have h2 : ¬ (D + (2 + 7 * i' + 6) = D) := by omega
        have h3 : ¬ (D + (2 + 7 * i' + 6) = D + 1) := by omega
        have h4 : (D + (2 + 7 * i' + 6) - D - 2) / 7 = i' := by omega
        simp only [Vw, h1, h2, h3, h4, ↓reduceIte]
    have hAi : A i < D + (2 + 7 * i + 0) := by
      rcases hA i hi with h | ⟨i', hi', e⟩ <;> omega
    have hBi : B i < D + (2 + 7 * i + 2) := by
      rcases hB i hi with h | ⟨i', hi', e⟩ <;> omega
    have w0 : W (bCirc D l.length A B sa sb s) D (D + (2 + 7 * i + 0)) y = !(Vw D l (A i) y) := by
      rw [gv_not1 _ D (2 + 7 * i + 0) (A i) y (by simpa [bGate] using bcirc_gate D l.length A B sa sb s i 0 hi (by omega)) hAi,
        wv _ (hA i hi)]
    have w1 : W (bCirc D l.length A B sa sb s) D (D + (2 + 7 * i + 1)) y = !(!(Vw D l (A i) y)) := by
      rw [gv_not1 _ D (2 + 7 * i + 1) (D + (2 + 7 * i + 0)) y
        (by simpa [bGate] using bcirc_gate D l.length A B sa sb s i 1 hi (by omega)) (by omega), w0]
    have w2 : W (bCirc D l.length A B sa sb s) D (D + (2 + 7 * i + 2)) y = !(Vw D l (B i) y) := by
      rw [gv_not1 _ D (2 + 7 * i + 2) (B i) y (by simpa [bGate] using bcirc_gate D l.length A B sa sb s i 2 hi (by omega)) hBi,
        wv _ (hB i hi)]
    have w3 : W (bCirc D l.length A B sa sb s) D (D + (2 + 7 * i + 3)) y = !(!(Vw D l (B i) y)) := by
      rw [gv_not1 _ D (2 + 7 * i + 3) (D + (2 + 7 * i + 2)) y
        (by simpa [bGate] using bcirc_gate D l.length A B sa sb s i 3 hi (by omega)) (by omega), w2]
    have w4 : W (bCirc D l.length A B sa sb s) D (D + (2 + 7 * i + 4)) y =
        ((if sa i = true then !(Vw D l (A i) y) else !(!(Vw D l (A i) y))) &&
         (if sb i = true then !(Vw D l (B i) y) else !(!(Vw D l (B i) y)))) := by
      rw [gv_and _ D (2 + 7 * i + 4) _ _ y
        (by simpa [bGate] using bcirc_gate D l.length A B sa sb s i 4 hi (by omega))
        (by split_ifs <;> omega) (by split_ifs <;> omega)]
      congr 1
      · split_ifs
        · exact w0
        · exact w1
      · split_ifs
        · exact w2
        · exact w3
    have w5 : W (bCirc D l.length A B sa sb s) D (D + (2 + 7 * i + 5)) y =
        !((if sa i = true then !(Vw D l (A i) y) else !(!(Vw D l (A i) y))) &&
         (if sb i = true then !(Vw D l (B i) y) else !(!(Vw D l (B i) y)))) := by
      rw [gv_not1 _ D (2 + 7 * i + 5) (D + (2 + 7 * i + 4)) y
        (by simpa [bGate] using bcirc_gate D l.length A B sa sb s i 5 hi (by omega)) (by omega), w4]
    rw [gv_not1 _ D (2 + 7 * i + 6) _ y
      (by simpa [bGate] using bcirc_gate D l.length A B sa sb s i 6 hi (by omega))
      (by split_ifs <;> omega), hf i hi y, ← bfin]
    congr 1
    by_cases hs : s i = true
    · simp only [hs, ↓reduceIte]
      exact w4
    · simp only [hs]
      exact w5

theorem bcirc_not (D m : ℕ) (A B : ℕ → ℕ) (sa sb s : ℕ → Bool) :
    (bCirc D m A B sa sb s).size ≤ PEqualNP.NotBracket.notCount (bCirc D m A B sa sb s) + m := by
  have h1 := not_len (bCirc D m A B sa sb s)
  have h2 : ((bCirc D m A B sa sb s).gates.zipIdx.filter (fun x => !isNot x.1)).length ≤ m := by
    have hnd : (((bCirc D m A B sa sb s).gates.zipIdx.filter (fun x => !isNot x.1)).map Prod.snd).Nodup := by
      have h0 : ((bCirc D m A B sa sb s).gates.zipIdx.map Prod.snd).Nodup := by
        rw [List.zipIdx_map_snd]
        exact List.nodup_range' _
      exact List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) h0
    have hsub : (((bCirc D m A B sa sb s).gates.zipIdx.filter (fun x => !isNot x.1)).map Prod.snd).toFinset ⊆
        (Finset.range m).image (fun i => 2 + 7 * i + 4) := by
      intro t ht
      obtain ⟨⟨g, t'⟩, hgt, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
      obtain ⟨hmem, hnn⟩ := List.mem_filter.mp hgt
      have hget : (bCirc D m A B sa sb s).gates[t']? = some g := List.mem_zipIdx_iff_getElem?.mp hmem
      have hlt : t' < 2 + 7 * m := by
        have := (List.getElem?_eq_some_iff.mp hget).1
        simpa [bCirc] using this
      have hg : isNot g = false := by simpa using hnn
      by_cases t0 : t' = 0
      · rw [t0] at hget
        have : g = ⟨GateOp.not, []⟩ := by
          have h := hget
          simp [bCirc] at h
          exact h.symm
        rw [this] at hg
        simp [isNot] at hg
      by_cases t1 : t' = 1
      · rw [t1] at hget
        have : g = ⟨GateOp.not, [D + 0]⟩ := by
          have h := hget
          have h1 : 1 < 2 + 7 * m := by omega
          simp [bCirc, h1] at h
          exact h.symm
        rw [this] at hg
        simp [isNot] at hg
      have hr : (t' - 2) % 7 < 7 := Nat.mod_lt _ (by decide)
      have hi : (t' - 2) / 7 < m := by omega
      have hform : t' = 2 + 7 * ((t' - 2) / 7) + (t' - 2) % 7 := by omega
      have hgate := bcirc_gate D m A B sa sb s ((t' - 2) / 7) ((t' - 2) % 7) hi hr
      rw [← hform, hget] at hgate
      have hgg : g = bGate D A B sa sb s ((t' - 2) / 7) ((t' - 2) % 7) := Option.some.inj hgate
      have h4 : (t' - 2) % 7 = 4 := by
        by_contra hne
        rw [hgg] at hg
        unfold bGate at hg
        split_ifs at hg <;> simp [isNot] at hg
      exact Finset.mem_image.mpr ⟨(t' - 2) / 7, Finset.mem_range.mpr hi, by omega⟩
    have c1 := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnd, List.length_map] at c1
    have c2 : ((Finset.range m).image (fun i => 2 + 7 * i + 4)).card ≤ (Finset.range m).card :=
      Finset.card_image_le
    rw [Finset.card_range] at c2
    omega
  show (bCirc D m A B sa sb s).gates.length ≤ _
  omega

theorem realize (d0 : ℕ) (S : Finset Fn) (hS : SC S) :
    ∃ (D : ℕ) (C : Circuit), d0 ≤ D ∧ FanInTwo C ∧ C.size ≤ PEqualNP.NotBracket.notCount C + S.card ∧
      ∀ f ∈ S, ∃ a, W C D a = f := by
  obtain ⟨l, hl, hnd, hsub, hstep⟩ := sc_enum S hS S.card (Nat.le_refl _)
  have hall : ∀ f ∈ S, f ∈ l := by
    have hsub' : l.toFinset ⊆ S := fun f hf => hsub f (List.mem_toFinset.mp hf)
    have hc : S.card ≤ l.toFinset.card := by rw [List.toFinset_card_of_nodup hnd, hl]
    have e := Finset.eq_of_subset_of_card_le hsub' hc
    intro f hf
    rw [← e] at hf
    exact List.mem_toFinset.mp hf
  obtain ⟨D, hD, hstepD⟩ := bound_D d0 l hstep l.length
  have H : ∀ i : ℕ, ∃ (a b : ℕ) (sa sb s : Bool), ∀ f : Fn, l[i]? = some f → (okW D i a ∧ okW D i b ∧
      f = fun y => Bool.xor s (Bool.xor sa (Vw D l a y) && Bool.xor sb (Vw D l b y))) := by
    intro i
    cases h : l[i]? with
    | none => exact ⟨0, 0, false, false, false, fun f hf => by cases hf⟩
    | some f0 =>
      have hi : i < l.length := (List.getElem?_eq_some_iff.mp h).1
      obtain ⟨a, b, sa, sb, s, h1, h2, h3⟩ := normal_form D l i f0 (hstepD i hi f0 h)
      exact ⟨a, b, sa, sb, s, fun f hf => by cases hf; exact ⟨h1, h2, h3⟩⟩
  choose A B sa sb s hdata using H
  have hgetD : ∀ i (hi : i < l.length), l.getD i (fun _ => false) = l[i] := by
    intro i hi
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  refine ⟨D, bCirc D l.length A B sa sb s, hD, bcirc_fan _ _ _ _ _ _ _, ?_, ?_⟩
  · rw [← hl]
    exact bcirc_not _ _ _ _ _ _ _
  · intro f hf
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem (hall f hf)
    refine ⟨D + (2 + 7 * i + 6), ?_⟩
    funext y
    rw [bcirc_val D l A B sa sb s
      (fun i hi => (hdata i l[i] (List.getElem?_eq_getElem hi)).1)
      (fun i hi => (hdata i l[i] (List.getElem?_eq_getElem hi)).2.1)
      (fun i hi y => by
        rw [hgetD i hi]
        exact congrFun (hdata i l[i] (List.getElem?_eq_getElem hi)).2.2 y) i hi y, hgetD i hi, e]

theorem pseudo_lower (p n r q d : ℕ) (pos : Fin p → Fin n → Fin d)
    (u1 v1 : Fin r → Fin p) (u2 v2 : Fin q → Fin p) (C : Circuit) (o1 : Fin r → ℕ) (o2 : Fin q → ℕ)
    (hpos : ∀ w w' i i', pos w i = pos w' i' → w = w' ∧ i = i')
    (loop1 : ∀ j, u1 j ≠ v1 j)
    (order : ∀ j k : Fin r, j < k → u1 j ≠ u1 k ∧ u1 j ≠ v1 k)
    (cross : ∀ (j : Fin r) (k : Fin q), u1 j ≠ u2 k ∧ u1 j ≠ v2 k)
    (loop2 : ∀ k, u2 k ≠ v2 k)
    (par2 : ∀ j k, j ≠ k → ¬ (u2 j = u2 k ∧ v2 j = v2 k) ∧ ¬ (u2 j = v2 k ∧ v2 j = u2 k))
    (fan : FanInTwo C)
    (spec1 : ∀ x : Fin d → Bool, ∀ j : Fin r, (C.wires (List.ofFn x)).getD (o1 j) false =
      (List.finRange n).any (fun i => x (pos (u1 j) i) && x (pos (v1 j) i)))
    (spec2 : ∀ x : Fin d → Bool, ∀ k : Fin q, (C.wires (List.ofFn x)).getD (o2 k) false =
      (List.finRange n).any (fun i => x (pos (u2 k) i) && x (pos (v2 k) i))) :
    r * (2 * n - 1) + n * (∑ w : Fin p, min 2 (deg u2 v2 w)) + PEqualNP.NotBracket.notCount C ≤ C.size + q := by
  have hN : PEqualNP.NotBracket.notCount C ≤ C.size := by
    have := not_len C
    show _ ≤ C.gates.length
    omega
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp
    omega
  · have hS0 := gset_sc C d fan
    have hcard0 := gset_card C d
    have e1 : ∀ j : Fin r, cf pos (u1 j) (v1 j) = W C d (o1 j) := by
      intro j
      funext y
      exact (spec1 (fun i : Fin d => y i) j).symm
    have e2 : ∀ k : Fin q, cf pos (u2 k) (v2 k) = W C d (o2 k) := by
      intro k
      funext y
      exact (spec2 (fun i : Fin d => y i) k).symm
    obtain ⟨S, hS, hc, -, hp⟩ := peel_all pos hpos u1 v1 loop1 order _ hS0
      (fun j => by rw [e1 j]; exact wire_mem C d (o1 j)) r (Nat.le_refl _)
    have hk : ∀ k : Fin q, cf pos (u2 k) (v2 k) ∈ S := by
      intro k
      have h := hp (cf pos (u2 k) (v2 k))
        (fun j t ht => cf_ind pos hpos (u1 j) (u2 k) (v2 k) (cross j k).1 (cross j k).2 t ht)
        (by rw [e2 k]; exact wire_mem C d (o2 k))
      rcases h with h | h
      · rwa [N_of_norm (cf_z0 pos (u2 k) (v2 k))] at h
      · exact absurd h (cf_nontriv pos hpos _ _ hn (loop2 k))
    obtain ⟨D, C', hdD, fan', hsz, hw⟩ := realize d S hS
    choose a ha using (fun k : Fin q => hw _ (hk k))
    have hpos' : ∀ (w w' : Fin p) (i i' : Fin n),
        Fin.castLE hdD (pos w i) = Fin.castLE hdD (pos w' i') → w = w' ∧ i = i' := by
      intro w w' i i' e
      apply hpos
      apply Fin.ext
      have := congrArg Fin.val e
      simpa using this
    have gl := graph_lower p n q D (fun w i => Fin.castLE hdD (pos w i)) u2 v2 C' a hpos' loop2 par2 fan' (by
      intro x k
      let y : ℕ → Bool := fun t => if h : t < D then x ⟨t, h⟩ else false
      have hx : x = fun i : Fin D => y i := by
        funext i
        simp [y]
      rw [hx]
      exact congrFun (ha k) y)
    omega

theorem pseudo_exact (p n r q : ℕ) (u2 v2 : Fin q → Fin p) (loop2 : ∀ k, u2 k ≠ v2 k)
    (hdeg : ∀ w : Fin p, deg u2 v2 w ≤ 2) (sz N : ℕ) (hN : N ≤ sz)
    (h : r * (2 * n - 1) + n * (∑ w : Fin p, min 2 (deg u2 v2 w)) + N ≤ sz + q) :
    (r + q) * (2 * n - 1) + N ≤ sz := by
  have h1 := exact_of_deg p n q u2 v2 loop2 hdeg sz (r * (2 * n - 1) + N)
    (by intro h0; subst h0; simpa using hN) (by omega)
  have h2 := Nat.add_mul r q (2 * n - 1)
  omega

theorem pseudo_upper (p n r q d : ℕ) (pos : Fin p → Fin n → Fin d)
    (u1 v1 : Fin r → Fin p) (u2 v2 : Fin q → Fin p) (hn : 0 < n) :
    ∃ (C : Circuit) (o1 : Fin r → ℕ) (o2 : Fin q → ℕ), FanInTwo C ∧ PEqualNP.NotBracket.notCount C = 0 ∧
      C.size = (r + q) * (2 * n - 1) ∧
      (∀ x : Fin d → Bool, ∀ j : Fin r, (C.wires (List.ofFn x)).getD (o1 j) false =
        (List.finRange n).any (fun i => x (pos (u1 j) i) && x (pos (v1 j) i))) ∧
      (∀ x : Fin d → Bool, ∀ k : Fin q, (C.wires (List.ofFn x)).getD (o2 k) false =
        (List.finRange n).any (fun i => x (pos (u2 k) i) && x (pos (v2 k) i))) := by
  obtain ⟨C, o, fan, hnot, hsz, spec⟩ := graph_upper p n (r + q) d pos (Fin.append u1 u2) (Fin.append v1 v2) hn
  refine ⟨C, fun j => o (Fin.castAdd q j), fun k => o (Fin.natAdd r k), fan, hnot, hsz, ?_, ?_⟩
  · intro x j
    have := spec x (Fin.castAdd q j)
    simpa only [Fin.append_left] using this
  · intro x k
    have := spec x (Fin.natAdd r k)
    simpa only [Fin.append_right] using this

end Sem

end PEqualNP.Outside.L_meta_136082_aux.base

namespace PEqualNP.Outside.L_meta_136082_aux.base_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open scoped BigOperators
def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w =
      wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

theorem split_at {α : Type} : ∀ (l : List α) (p : ℕ) (g : α), l[p]? = some g →
    ∃ pre post, l = pre ++ g :: post ∧ pre.length = p := by
  intro l
  induction l with
  | nil => intro p g h; simp at h
  | cons x l ih =>
    intro p g h
    cases p with
    | zero =>
      simp at h
      subst h
      exact ⟨[], l, rfl, rfl⟩
    | succ p =>
      simp at h
      obtain ⟨pre, post, rfl, rfl⟩ := ih p g h
      exact ⟨x :: pre, post, rfl, rfl⟩

theorem getD_ofFn {α : Type} (m : ℕ) (F : Fin m → α) (d : α) (j : Fin m) :
    (List.ofFn F).getD j d = F j := by
  simp

theorem gate_value {d : ℕ} (C : Circuit) (x : Fin d → Bool) (p : Nat) (g : Gate)
    (hp : C.gates[p]? = some g) :
    (C.wires (List.ofFn x)).getD (d + p) false =
      g.op.eval (g.inputs.map fun a =>
        if a < d + p then (C.wires (List.ofFn x)).getD a false else false) := by
  obtain ⟨pre, post, hgs, plen⟩ := split_at C.gates p g hp
  let w := wiresFrom pre (List.ofFn x)
  have wl : w.length = d + p := by simp [w, length_wiresFrom, plen]
  simp only [Circuit.wires, hgs, List.foldl_append, List.foldl_cons]
  change (wiresFrom post (w ++ [g.op.eval (g.inputs.map (fun i => w.getD i false))])).getD
        (d + p) false = _
  rw [getD_wiresFrom _ _ _ (by simp [wl])]
  have headValue : (w ++ [g.op.eval (g.inputs.map (fun i => w.getD i false))]).getD (d + p) false =
      g.op.eval (g.inputs.map (fun i => w.getD i false)) := by rw [← wl]; simp
  rw [headValue]
  congr 1
  apply List.map_congr_left
  intro a ha
  by_cases h : a < d + p
  · rw [ite_eq_left (by simpa [wl] using h)]
    change w.getD a false = (wiresFrom post
           (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])).getD a false
    rw [getD_wiresFrom post (w ++ [_]) a (by simp [wl]; omega)]
    rw [List.getD_append _ _ _ _ (by simpa [wl] using h)]
  · rw [ite_eq_right (by simpa [wl] using h), List.getD_eq_default _ _ (by omega)]

def W (C : Circuit) (d : ℕ) (p : ℕ) : (ℕ → Bool) → Bool :=
  fun y => (C.wires (List.ofFn (fun i : Fin d => y i))).getD p false

theorem W_input (C : Circuit) (d p : ℕ) (hp : p < d) : W C d p = fun y => y p := by
  funext y
  show (wiresFrom C.gates (List.ofFn (fun i : Fin d => y i))).getD p false = y p
  rw [getD_wiresFrom _ _ _ (by simpa using hp)]
  simp [hp]

def plainGate (D n : ℕ) (a b : ℕ → ℕ → ℕ) (j r : ℕ) : Gate :=
  if r < n then ⟨GateOp.and, [a j r, b j r]⟩
  else ⟨GateOp.or, [D + ((2 * n - 1) * j + (if r = n then 0 else r - 1)),
                    D + ((2 * n - 1) * j + (r - n + 1))]⟩

def plain (D n q : ℕ) (a b : ℕ → ℕ → ℕ) : Circuit :=
  ⟨List.ofFn (fun p : Fin (q * (2 * n - 1)) => plainGate D n a b (p.val / (2 * n - 1)) (p.val % (2 * n - 1))), 0⟩

theorem plain_fan (D n q : ℕ) (a b : ℕ → ℕ → ℕ) : FanInTwo (plain D n q a b) := by
  intro g hg
  obtain ⟨p, rfl⟩ := List.mem_ofFn.mp hg
  unfold plainGate
  split_ifs <;> simp

theorem plain_val (D n q : ℕ) (a b : ℕ → ℕ → ℕ) (y : ℕ → Bool) (j : ℕ) (hj : j < q)
    (hab : ∀ k, k < n → a j k < D ∧ b j k < D) : ∀ r, r < 2 * n - 1 →
    W (plain D n q a b) D (D + ((2 * n - 1) * j + r)) y =
      if r < n then (y (a j r) && y (b j r))
      else (List.range (r - n + 2)).any (fun k => y (a j k) && y (b j k)) := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro hr
    have hp : (2 * n - 1) * j + r < q * (2 * n - 1) := by
      have h1 : (2 * n - 1) * (j + 1) ≤ (2 * n - 1) * q := Nat.mul_le_mul_left _ (by omega)
      have h2 : (2 * n - 1) * (j + 1) = (2 * n - 1) * j + (2 * n - 1) := Nat.mul_succ _ _
      have h3 : (2 * n - 1) * q = q * (2 * n - 1) := Nat.mul_comm _ _
      omega
    have hdiv : ((2 * n - 1) * j + r) / (2 * n - 1) = j := by
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr]; rfl
    have hmod : ((2 * n - 1) * j + r) % (2 * n - 1) = r := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    have hg : (plain D n q a b).gates[(2 * n - 1) * j + r]? = some (plainGate D n a b j r) := by
      simp [plain, hp, hdiv, hmod]
    have gv := gate_value (plain D n q a b) (fun i : Fin D => y i) ((2 * n - 1) * j + r) _ hg
    show (Circuit.wires (plain D n q a b) (List.ofFn (fun i : Fin D => y i))).getD
      (D + ((2 * n - 1) * j + r)) false = _
    rw [gv]
    by_cases hrn : r < n
    · have e1 : (Circuit.wires (plain D n q a b) (List.ofFn (fun i : Fin D => y i))).getD (a j r) false = y (a j r) :=
        congrFun (W_input (plain D n q a b) D (a j r) (hab r hrn).1) y
      have hk2 := (hab r hrn).2
      have hk1 := (hab r hrn).1
      have e2 : (Circuit.wires (plain D n q a b) (List.ofFn (fun i : Fin D => y i))).getD
          (b j r) false = y (b j r) :=
        congrFun (W_input (plain D n q a b) D _ hk2) y
      have a1 : a j r < D + ((2 * n - 1) * j + r) := by omega
      have a2 : b j r < D + ((2 * n - 1) * j + r) := by omega
      simp only [plainGate, hrn, ↓reduceIte, GateOp.eval, List.map_cons, List.map_nil, a1, a2, e1, e2]
      simp
    · have hn2 : 2 ≤ n := by omega
      have b2 := ih (r - n + 1) (by omega) (by omega)
      have c2 : (Circuit.wires (plain D n q a b) (List.ofFn (fun i : Fin D => y i))).getD
          (D + ((2 * n - 1) * j + (r - n + 1))) false =
          (y (a j (r - n + 1)) && y (b j (r - n + 1))) := by
        have := b2
        simp only [show r - n + 1 < n by omega, ↓reduceIte] at this
        exact this
      have a2 : D + ((2 * n - 1) * j + (r - n + 1)) < D + ((2 * n - 1) * j + r) := by omega
      simp only [plainGate, hrn, ↓reduceIte, GateOp.eval, List.map_cons, List.map_nil]
      by_cases hre : r = n
      · have hre' : (if r = n then 0 else r - 1) = 0 := by simp [hre]
        have b1 := ih 0 (by omega) (by omega)
        have c1 : (Circuit.wires (plain D n q a b) (List.ofFn (fun i : Fin D => y i))).getD
            (D + ((2 * n - 1) * j + 0)) false = (y (a j 0) && y (b j 0)) := by
          have := b1
          simp only [show 0 < n by omega, ↓reduceIte] at this
          exact this
        have a1 : D + ((2 * n - 1) * j + 0) < D + ((2 * n - 1) * j + r) := by omega
        rw [hre']
        simp only [a1, a2, c1, c2, ↓reduceIte]
        subst hre
        simp [List.range_succ]
      · have hre' : (if r = n then 0 else r - 1) = r - 1 := by simp [hre]
        have b1 := ih (r - 1) (by omega) (by omega)
        have c1 : (Circuit.wires (plain D n q a b) (List.ofFn (fun i : Fin D => y i))).getD
            (D + ((2 * n - 1) * j + (r - 1))) false =
            (List.range (r - n + 1)).any (fun k => y (a j k) && y (b j k)) := by
          have := b1
          simp only [show ¬ (r - 1 < n) by omega, ↓reduceIte] at this
          rw [show r - 1 - n + 2 = r - n + 1 by omega] at this
          exact this
        have a1 : D + ((2 * n - 1) * j + (r - 1)) < D + ((2 * n - 1) * j + r) := by omega
        rw [hre']
        simp only [a1, a2, c1, c2, ↓reduceIte]
        rw [show r - n + 2 = (r - n + 1) + 1 by omega, List.range_succ (n := r - n + 1), List.any_append]
        simp

theorem plain_out (D n q : ℕ) (a b : ℕ → ℕ → ℕ) (hn : 0 < n) (y : ℕ → Bool) (j : ℕ) (hj : j < q)
    (hab : ∀ k, k < n → a j k < D ∧ b j k < D) :
    W (plain D n q a b) D (D + ((2 * n - 1) * j + (2 * n - 2))) y =
      (List.range n).any (fun k => y (a j k) && y (b j k)) := by
  rw [plain_val D n q a b y j hj hab (2 * n - 2) (by omega)]
  by_cases h1 : n = 1
  · subst h1; simp
  · have : ¬ (2 * n - 2 < n) := by omega
    simp only [this, ↓reduceIte]
    have : 2 * n - 2 - n + 2 = n := by omega
    rw [this]

theorem plain_not (D n q : ℕ) (a b : ℕ → ℕ → ℕ) : PEqualNP.NotBracket.notCount (plain D n q a b) = 0 := by
  unfold PEqualNP.NotBracket.notCount
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro g hg
  obtain ⟨p, rfl⟩ := List.mem_ofFn.mp hg
  unfold plainGate
  split_ifs <;> simp

theorem range_fin {n : ℕ} (g : ℕ → Bool) (h : Fin n → Bool) (e : ∀ i : Fin n, g i.val = h i) :
    (List.range n).any g = (List.finRange n).any h := by
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨k, hk, hg⟩
    exact ⟨⟨k, List.mem_range.mp hk⟩, List.mem_finRange _, by rw [← e]; exact hg⟩
  · rintro ⟨i, _, hh⟩
    exact ⟨i.val, List.mem_range.mpr i.isLt, by rw [e]; exact hh⟩

theorem graph_upper (p n q d : ℕ) (pos : Fin p → Fin n → Fin d) (u v : Fin q → Fin p) (hn : 0 < n) :
    ∃ (C : Circuit) (o : Fin q → ℕ), FanInTwo C ∧ PEqualNP.NotBracket.notCount C = 0 ∧
      C.size = q * (2 * n - 1) ∧ ∀ x : Fin d → Bool, ∀ j : Fin q,
        (C.wires (List.ofFn x)).getD (o j) false =
          (List.finRange n).any (fun i => x (pos (u j) i) && x (pos (v j) i)) := by
  let a : ℕ → ℕ → ℕ := fun j r => if h : j < q ∧ r < n then (pos (u ⟨j, h.1⟩) ⟨r, h.2⟩).val else 0
  let b : ℕ → ℕ → ℕ := fun j r => if h : j < q ∧ r < n then (pos (v ⟨j, h.1⟩) ⟨r, h.2⟩).val else 0
  refine ⟨plain d n q a b, fun j => d + ((2 * n - 1) * j.val + (2 * n - 2)), plain_fan d n q a b,
    plain_not d n q a b, ?_, ?_⟩
  · show (List.ofFn _).length = _
    rw [List.length_ofFn]
  · intro x j
    let y : ℕ → Bool := fun t => if h : t < d then x ⟨t, h⟩ else false
    have hx : x = fun i : Fin d => y i := by
      funext i
      simp [y]
    have hab : ∀ k, k < n → a j.val k < d ∧ b j.val k < d := by
      intro k hk
      have hjk : j.val < q ∧ k < n := ⟨j.isLt, hk⟩
      constructor
      · simp only [a, hjk, and_self, ↓reduceDIte]
        exact Fin.isLt _
      · simp only [b, hjk, and_self, ↓reduceDIte]
        exact Fin.isLt _
    have po := plain_out d n q a b hn y j.val j.isLt hab
    rw [hx]
    show W (plain d n q a b) d (d + ((2 * n - 1) * j.val + (2 * n - 2))) y = _
    rw [po]
    apply range_fin
    intro i
    have hji : j.val < q ∧ i.val < n := ⟨j.isLt, i.isLt⟩
    have ea : a j.val i.val = (pos (u j) i).val := by
      simp only [a, hji, and_self, ↓reduceDIte]
    have eb : b j.val i.val = (pos (v j) i).val := by
      simp only [b, hji, and_self, ↓reduceDIte]
    rw [ea, eb]

theorem graph_upper_all (p n q d : ℕ) (pos : Fin p → Fin n → Fin d) (u v : Fin q → Fin p) :
    ∃ (C : Circuit) (o : Fin q → ℕ), FanInTwo C ∧ PEqualNP.NotBracket.notCount C = 0 ∧
      C.size = q * (2 * n - 1) ∧ ∀ x : Fin d → Bool, ∀ j : Fin q,
        (C.wires (List.ofFn x)).getD (o j) false =
          (List.finRange n).any (fun i => x (pos (u j) i) && x (pos (v j) i)) := by
  cases n with
  | succ n => exact graph_upper p (n+1) q d pos u v (by omega)
  | zero =>
    let C : Circuit := ⟨[],0⟩
    refine ⟨C,fun _ => d,?_,rfl,by simp [C,Circuit.size],?_⟩
    · intro g hg
      simp [C] at hg
    · intro x j
      change (List.ofFn x).getD d false = false
      simp [List.getD_eq_getElem?_getD]

abbrev Pin := Option ℕ × Bool
abbrev SignedGate := Pin × Pin

def literal (a : ℕ) : Pin := (some a, false)
def constant (b : Bool) : Pin := (none, b)
def negate (p : Pin) : Pin := (p.1, !p.2)
def pinVal (w : List Bool) (p : Pin) : Bool :=
  Bool.xor p.2 (p.1.elim false (fun a => w.getD a false))

def fitsPin (d : ℕ) (p : Pin) : Prop := ∀ a, p.1 = some a → a < d

def ordered (d : ℕ) : List SignedGate → Prop
  | [] => True
  | g :: gs => fitsPin d g.1 ∧ fitsPin d g.2 ∧ ordered (d+1) gs

def signedWires : List SignedGate → List Bool → List Bool
  | [], w => w
  | g :: gs, w => signedWires gs (w ++ [pinVal w g.1 && pinVal w g.2])

def pinAt (ps : List Pin) (a : ℕ) : Pin := ps.getD a (constant false)

theorem val_constant (w : List Bool) (b : Bool) : pinVal w (constant b) = b := by
  cases b <;> rfl

theorem val_negate (w : List Bool) (p : Pin) : pinVal w (negate p) = !pinVal w p := by
  rcases p with ⟨p,s⟩
  cases s <;> simp [pinVal, negate]

theorem fits_const (d : ℕ) (b : Bool) : fitsPin d (constant b) := by
  simp [fitsPin, constant]

theorem valid_at {d : ℕ} {ps : List Pin} (h : ∀ p ∈ ps, fitsPin d p) (a : ℕ) :
    fitsPin d (pinAt ps a) := by
  by_cases ha : a < ps.length
  · simpa [pinAt, ha] using h ps[a] (List.getElem_mem ha)
  · simpa [pinAt, ha] using fits_const d false

theorem val_at (w : List Bool) (ps : List Pin) (a : ℕ) :
    pinVal w (pinAt ps a) = (ps.map (pinVal w)).getD a false := by
  by_cases ha : a < ps.length <;> simp [pinAt, ha, val_constant]

theorem val_append (w : List Bool) (p : Pin) (hp : fitsPin w.length p) (b : Bool) :
    pinVal (w ++ [b]) p = pinVal w p := by
  rcases p with ⟨_|a,s⟩
  · rfl
  · have ha := hp a rfl
    simp [pinVal, List.getElem?_append, ha]

def sourceWires (gs : List Gate) (w : List Bool) :=
  gs.foldl (fun v g => v ++ [g.op.eval (g.inputs.map (fun a => v.getD a false))]) w

def ordinaryGate (g : Gate) : Bool := match g.op with
  | .not => false
  | _ => true

theorem compile_suffix (gs : List Gate)
    (fan : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2)
    (d : ℕ) (ps : List Pin) (valid : ∀ p ∈ ps, fitsPin d p) :
    ∃ (net : List SignedGate) (outs : List Pin),
      ordered d net ∧ (∀ p ∈ outs, fitsPin (d + net.length) p) ∧
      net.length = (gs.filter ordinaryGate).length ∧
      ∀ w : List Bool, w.length = d →
        outs.map (pinVal (signedWires net w)) = sourceWires gs (ps.map (pinVal w)) := by
  induction gs generalizing d ps with
  | nil => exact ⟨[], ps, trivial, by simpa using valid, rfl, fun _ _ => rfl⟩
  | cons g gs ih =>
    obtain ⟨op, len⟩ := fan g (by simp)
    have rest := fun h (hh : h ∈ gs) => fan h (List.mem_cons_of_mem _ hh)
    let readPin (i : ℕ) (b : Bool) := (g.inputs[i]?).elim (constant b) (pinAt ps)
    have readValid (i : ℕ) (b : Bool) : fitsPin d (readPin i b) := by
      unfold readPin
      cases g.inputs[i]? with
      | none => exact fits_const _ _
      | some a => exact valid_at valid a
    have binary (s : Bool) (ho : g.op = if s then GateOp.or else GateOp.and) :
        ∃ (net : List SignedGate) (outs : List Pin),
          ordered d net ∧ (∀ p ∈ outs, fitsPin (d + net.length) p) ∧
          net.length = ((g :: gs).filter ordinaryGate).length ∧
          ∀ w : List Bool, w.length = d →
            outs.map (pinVal (signedWires net w)) = sourceWires (g :: gs) (ps.map (pinVal w)) := by
      let pin (i : ℕ) := if s then negate (readPin i (!s)) else readPin i (!s)
      let out : Pin := (some d, s)
      have ok (i : ℕ) : fitsPin d (pin i) := by
        cases s <;> exact readValid i _
      have okOut : ∀ p ∈ ps ++ [out], fitsPin (d+1) p := by
        intro p hp a eqn
        rcases List.mem_append.mp hp with h | h
        · exact Nat.lt_succ_of_lt (valid p h a eqn)
        · obtain rfl : p = out := by simpa using h
          have : d = a := Option.some.inj eqn
          omega
      obtain ⟨net, outs, ord, v, size, works⟩ := ih rest (d+1) (ps ++ [out]) okOut
      refine ⟨(pin 0, pin 1) :: net, outs, ⟨ok 0, ok 1, ord⟩, by simpa only [List.length_cons, Nat.add_right_comm d 1, Nat.add_assoc] using v, ?_, ?_⟩
      · cases s <;> simp [ordinaryGate, ho, size]
      · intro w hw
        let b := pinVal w (pin 0) && pinVal w (pin 1)
        change outs.map (pinVal (signedWires net (w ++ [b]))) = _
        rw [works _ (by simp [hw])]
        change sourceWires gs _ = sourceWires gs _
        congr 1
        rw [List.map_append]
        congr 1
        · apply List.map_congr_left
          intro p hp
          apply val_append
          simpa [hw] using valid p hp
        · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
          have last : pinVal (w ++ [b]) out = Bool.xor s b := by
            simp [pinVal, out, ← hw]
          rw [last]
          have parts : ∀ (l : List ℕ), l.length ≤ 2 → l = [] ∨ (∃ a, l = [a]) ∨ ∃ a c, l = [a,c] := by
            intro l hl
            rcases l with _ | ⟨a, _ | ⟨c, _ | ⟨e,t⟩⟩⟩
            · exact Or.inl rfl
            · exact Or.inr (Or.inl ⟨_,rfl⟩)
            · exact Or.inr (Or.inr ⟨_,_,rfl⟩)
            · simp at hl
          rcases parts g.inputs len with h | ⟨a,h⟩ | ⟨a,c,h⟩ <;>
            cases s <;> simp [b, pin, readPin, h, ho, GateOp.eval, val_at, val_constant, val_negate]
    rcases op with h | h | h
    · exact binary false h
    · exact binary true h
    · let p := negate (readPin 0 false)
      have ok : ∀ a ∈ ps ++ [p], fitsPin d a := by
        intro a ha
        rcases List.mem_append.mp ha with mem | mem
        · exact valid a mem
        · obtain rfl : a = p := by simpa using mem
          exact readValid 0 false
      obtain ⟨net,outs,ord,v,size,works⟩ := ih rest d (ps ++ [p]) ok
      refine ⟨net,outs,ord,v,by simpa [List.filter_cons, ordinaryGate, h] using size, ?_⟩
      intro w hw
      rw [works w hw]
      change sourceWires gs _ = sourceWires gs _
      congr 1
      rw [List.map_append]
      congr 1
      cases eqn : g.inputs <;> simp [p, readPin, eqn, h, GateOp.eval, val_negate, val_constant, val_at]

theorem signed_bridge (d : ℕ) (C : Circuit) (fan : FanInTwo C) :
    ∃ (net : List SignedGate) (o : ℕ → Pin), ordered d net ∧
      net.length + PEqualNP.NotBracket.notCount C = C.size ∧
      (∀ a, fitsPin (d + net.length) (o a)) ∧
      ∀ (x : Fin d → Bool) (a : ℕ),
        pinVal (signedWires net (List.ofFn x)) (o a) = (C.wires (List.ofFn x)).getD a false := by
  let ps := (List.range d).map literal
  have valid : ∀ p ∈ ps, fitsPin d p := by
    intro p hp
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
    intro k eqn
    have : a = k := Option.some.inj eqn
    simpa [← this] using List.mem_range.mp ha
  obtain ⟨net, outs, ord, vo, size, works⟩ := compile_suffix C.gates (by
    intro g hg
    exact fan g hg) d ps valid
  refine ⟨net,pinAt outs,ord,?_,valid_at vo,?_⟩
  · rw [size]
    change (C.gates.filter ordinaryGate).length + (C.gates.filter _).length = C.gates.length
    induction C.gates with
    | nil => rfl
    | cons g gs ih =>
      cases h : g.op <;> simp [ordinaryGate, h] <;> omega
  · intro x a
    rw [val_at, works _ (by simp)]
    have start : ps.map (pinVal (List.ofFn x)) = List.ofFn x := by
      apply List.ext_getElem
      · simp [ps]
      · intro i hi hj
        have lt : i < d := by simpa using hj
        simp [ps, literal, pinVal, lt]
    rw [start]
    rfl

theorem signed_prefix (gs : List SignedGate) (w : List Bool) :
    ∃ t, signedWires gs w = w ++ t := by
  induction gs generalizing w with
  | nil => exact ⟨[], by simp [signedWires]⟩
  | cons g gs ih =>
    obtain ⟨t,ht⟩ := ih (w ++ [pinVal w g.1 && pinVal w g.2])
    exact ⟨_ :: t, by simpa [signedWires, List.append_assoc] using ht⟩

def isNot (g : Gate) : Bool :=
  match g.op with
  | GateOp.not => true
  | _ => false

theorem isNot_iff (g : Gate) : isNot g = true ↔ g.op = GateOp.not := by
  unfold isNot
  cases g.op <;> simp

theorem ao_len (l : List Gate) (p : Gate → Bool) :
    (l.zipIdx.filter (fun x => !p x.1)).length + (l.filter p).length = l.length := by
  have h1 : (l.zipIdx.filter (fun x => !p x.1)).length = l.countP (fun g => !p g) := by
    rw [← List.countP_eq_length_filter]
    have : l.zipIdx.countP (fun x => !p x.1) = (l.zipIdx.map Prod.fst).countP (fun g => !p g) := by
      rw [List.countP_map]; rfl
    rw [this, List.zipIdx_map_fst]
  have h3 := List.length_eq_countP_add_countP p (l := l)
  have h4 : l.countP (fun a => decide ¬ p a = true) = l.countP (fun g => !p g) := by
    apply List.countP_congr
    intro g _
    simp
  have h5 : (l.filter p).length = l.countP p := List.countP_eq_length_filter.symm
  omega

theorem not_len (C : Circuit) :
    (C.gates.zipIdx.filter (fun x => !isNot x.1)).length + PEqualNP.NotBracket.notCount C = C.gates.length := by
  have h1 := ao_len C.gates isNot
  have h2 : PEqualNP.NotBracket.notCount C = (C.gates.filter isNot).length := by
    unfold PEqualNP.NotBracket.notCount
    congr 1
    apply List.filter_congr
    intro g _
    unfold isNot
    cases g.op <;> simp
  omega

def gin (g : Gate) : List ℕ := if isNot g = true then g.inputs.take 1 else g.inputs

theorem eval_gin (g : Gate) (F G : ℕ → Bool) (h : ∀ a ∈ gin g, F a = G a) :
    g.op.eval (g.inputs.map F) = g.op.eval (g.inputs.map G) := by
  unfold gin at h
  by_cases hn : isNot g = true
  · rw [ite_eq_left hn] at h
    rw [(isNot_iff g).mp hn]
    cases hi : g.inputs with
    | nil => rfl
    | cons a t =>
      rw [hi] at h
      have := h a (by simp)
      simp [GateOp.eval, this]
  · rw [ite_eq_right hn] at h
    exact congrArg g.op.eval (List.map_congr_left h)

theorem gin_len (g : Gate) (h : g.inputs.length ≤ 2) :
    (gin g).length ≤ (if isNot g = true then 1 else 2) := by
  unfold gin
  split_ifs
  · simp
  · exact h

abbrev Slot (d q : ℕ) (C : Circuit) := Fin (d + C.gates.length + q)

def inp (d q : ℕ) (C : Circuit) (i : Fin d) : Slot d q C :=
  ⟨i.val, by have := i.isLt; omega⟩

def out (d q : ℕ) (C : Circuit) (i : Fin q) : Slot d q C :=
  ⟨d + C.gates.length + i.val, by have := i.isLt; omega⟩

theorem inp_inj (d q : ℕ) (C : Circuit) : Function.Injective (inp d q C) :=
  fun _ _ h => Fin.ext (congrArg (fun v : Slot d q C => v.val) h)

theorem out_inj (d q : ℕ) (C : Circuit) : Function.Injective (out d q C) := by
  intro i j h
  have h' := congrArg Fin.val h
  apply Fin.ext
  change d + C.gates.length + i.val = d + C.gates.length + j.val at h'
  omega

def reads {d q : ℕ} (C : Circuit) (o : Fin q → ℕ) (b : Slot d q C) : List ℕ :=
  if h₀ : b.val < d then [] else
  if h : b.val < d + C.gates.length then
    gin (C.gates[b.val - d]'(by omega))
  else [o ⟨b.val - (d + C.gates.length), by have := b.isLt; omega⟩]

def raw {d q : ℕ} (C : Circuit) (o : Fin q → ℕ) (a b : Slot d q C) : Prop :=
  a.val < b.val ∧ a.val < d + C.gates.length ∧ a.val ∈ reads C o b

def alive {d q : ℕ} (C : Circuit) (o : Fin q → ℕ) (a : Slot d q C) : Prop :=
  ∃ j : Fin q, Relation.ReflTransGen (raw C o) a (out d q C j)

def liveRead {d q : ℕ} (C : Circuit) (o : Fin q → ℕ) (a b : Slot d q C) : Prop :=
  raw C o a b ∧ alive C o b

theorem live_read_source {d q : ℕ} {C : Circuit} {o : Fin q → ℕ} {a b : Slot d q C}
    (h : liveRead C o a b) : alive C o a := by
  obtain ⟨j, path⟩ := h.2
  exact ⟨j, path.head h.1⟩

theorem out_always_alive {d q : ℕ} (C : Circuit) (o : Fin q → ℕ) (j : Fin q) :
    alive C o (out d q C j) := ⟨j, .refl⟩

theorem live_read_step {d q : ℕ} {C : Circuit} {o : Fin q → ℕ} {a : Slot d q C}
    (ha : alive C o a) (hn : a.val < d + C.gates.length) :
    ∃ b, liveRead C o a b := by
  obtain ⟨j, path⟩ := ha
  have ne : a ≠ out d q C j := by
    intro h; subst a
    change d + C.gates.length + j.val < d + C.gates.length at hn
    omega
  rcases Relation.ReflTransGen.cases_head path with h | ⟨b, edge, rest⟩
  · exact (ne h).elim
  · exact ⟨b, edge, j, rest⟩

theorem from_out_impossible {d q : ℕ} {C : Circuit} {o : Fin q → ℕ}
    (j : Fin q) (b : Slot d q C) : ¬ liveRead C o (out d q C j) b := by
  intro h
  have bad := h.1.2.1
  change d + C.gates.length + j.val < d + C.gates.length at bad
  omega

def oN {q : ℕ} (o : Fin q → ℕ) (k : ℕ) : ℕ := if h : k < q then o ⟨k, h⟩ else 0

def value {d q : ℕ} (C : Circuit) (o : Fin q → ℕ) (x : Fin d → Bool) (a : Slot d q C) : Bool :=
  if a.val < d + C.gates.length then (C.wires (List.ofFn x)).getD a.val false
  else (C.wires (List.ofFn x)).getD (oN o (a.val - (d + C.gates.length))) false

theorem inp_value {d q : ℕ} (C : Circuit) (o : Fin q → ℕ) (x : Fin d → Bool) (i : Fin d) :
    value C o x (inp d q C i) = x i := by
  have hi : i.val < d + C.gates.length := by have := i.isLt; omega
  unfold value
  split
  · change (wiresFrom C.gates (List.ofFn x)).getD i.val false = x i
    rw [getD_wiresFrom _ _ _ (by simp)]
    exact getD_ofFn d x false i
  · rename_i bad
    exact (bad hi).elim

theorem out_value {d q : ℕ} (C : Circuit) (o : Fin q → ℕ) (x : Fin d → Bool) (j : Fin q) :
    value C o x (out d q C j) = (C.wires (List.ofFn x)).getD (o j) false := by
  have hn : ¬ d + C.gates.length + j.val < d + C.gates.length := by omega
  unfold value
  split
  · rename_i bad
    exact (hn bad).elim
  · simp [out, oN]

theorem raw_difference {d q : ℕ} {C : Circuit} {o : Fin q → ℕ} (x y : Fin d → Bool) (b : Slot d q C)
    (nonInput : ∀ i, b ≠ inp d q C i) (diff : value C o x b ≠ value C o y b) :
    ∃ a, raw C o a b ∧ value C o x a ≠ value C o y a := by
  classical
  have hb : ¬ b.val < d := by
    intro lt
    exact nonInput ⟨b.val, lt⟩ (Fin.ext rfl)
  by_cases hgate : b.val < d + C.gates.length
  · let p := b.val - d
    have hpos : b.val = d + p := by dsimp [p]; omega
    have hp : p < C.gates.length := by omega
    let g := C.gates[p]
    have hget : C.gates[p]? = some g := List.getElem?_eq_getElem hp
    have ds : ∃ a ∈ gin g, a < b.val ∧
        (C.wires (List.ofFn x)).getD a false ≠ (C.wires (List.ofFn y)).getD a false := by
      by_contra none
      apply diff
      have bnd : d + p < d + C.gates.length := by omega
      simp only [value, hpos, ite_eq_left bnd, gate_value C x p g hget, gate_value C y p g hget]
      apply eval_gin
      intro a am
      by_cases hl : a < b.val
      · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
        by_contra hne
        exact none ⟨a, am, hl, hne⟩
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    obtain ⟨a, am, al, delta⟩ := ds
    let w : Slot d q C := ⟨a, by omega⟩
    have wlt : w.val < d + C.gates.length := by change a < _; omega
    refine ⟨w, ⟨al, wlt, ?_⟩, ?_⟩
    · simpa only [reads, dite_eq_right hb, dite_eq_left hgate] using am
    · simpa only [value, ite_eq_left wlt] using delta
  · let j : Fin q := ⟨b.val - (d + C.gates.length), by have := b.isLt; omega⟩
    have hoN : oN o (b.val - (d + C.gates.length)) = o j := by
      have hlt : b.val - (d + C.gates.length) < q := j.isLt
      simp only [oN, hlt, ↓reduceDIte, j]
    have oj : o j < d + C.gates.length := by
      by_contra! beyond
      apply diff
      simp only [value, ite_eq_right hgate, hoN]
      change (wiresFrom C.gates (List.ofFn x)).getD (o j) false =
         (wiresFrom C.gates (List.ofFn y)).getD (o j) false
      rw [List.getD_eq_default _ _ (by simp [length_wiresFrom]; omega),
          List.getD_eq_default _ _ (by simp [length_wiresFrom]; omega)]
    let w : Slot d q C := ⟨o j, by omega⟩
    refine ⟨w, ⟨by dsimp [w]; omega, oj, ?_⟩, ?_⟩
    · simp [reads, hb, hgate, w, j]
    · have wlt : w.val < d + C.gates.length := oj
      simpa only [value, ite_eq_left wlt, ite_eq_right hgate, hoN] using diff

theorem live_before {d q : ℕ} {C : Circuit} {o : Fin q → ℕ} {a b : Slot d q C}
    (h : liveRead C o a b) : a < b := h.1.1

theorem raw_to_live_path {d q : ℕ} {C : Circuit} {o : Fin q → ℕ} {a b : Slot d q C}
    (path : Relation.ReflTransGen (raw C o) a b) (hj : alive C o b) :
    Relation.ReflTransGen (liveRead C o) a b := by
  induction path with
  | refl => exact .refl
  | @tail b c p e ih =>
    have aliveB := live_read_source (show liveRead C o b c from ⟨e, hj⟩)
    exact (ih aliveB).tail ⟨e, hj⟩

def notAt {d q : ℕ} (C : Circuit) (u : Slot d q C) : Prop :=
  ∃ g, C.gates[u.val - d]? = some g ∧ isNot g = true

def liveG {d q : ℕ} (C : Circuit) (o : Fin q → ℕ) (u : Slot d q C) : Prop :=
  d ≤ u.val ∧ u.val < d + C.gates.length ∧ alive C o u

open Classical in
theorem read_card {d q : ℕ} (C : Circuit) (o : Fin q → ℕ) (v : Slot d q C) :
    (Finset.univ.filter (fun u => liveRead C o u v)).card ≤ (reads C o v).length := by
  have sub : (Finset.univ.filter (fun u => liveRead C o u v)).image Fin.val ⊆ (reads C o v).toFinset := by
    intro a ha
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
    have edge := (Finset.mem_filter.mp hu).2
    exact List.mem_toFinset.mpr edge.1.2.2
  have le := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ Fin.val_injective] at le
  exact le.trans (List.toFinset_card_le _)

theorem indicator_sum {α : Type} [Fintype α] [DecidableEq α] (s : Finset α) (n : ℕ) :
    (∑ a, (if a ∈ s then n else 0)) = n * s.card := by
  rw [← Finset.sum_filter]
  simp [Nat.mul_comm]

open Classical in
theorem atMostIn {d q : ℕ} (C : Circuit) (o : Fin q → ℕ) (fit : FanInTwo C) (v : Slot d q C) :
    (Finset.univ.filter (fun u => liveRead C o u v)).card ≤
      (if v ∈ Finset.univ.filter (fun u => liveG C o u ∧ ¬ notAt C u) then 2 else 0) +
      (if v ∈ Finset.univ.filter (fun u => liveG C o u ∧ notAt C u) then 1 else 0) +
      (if v ∈ Finset.univ.map ⟨out d q C, out_inj d q C⟩ then 1 else 0) := by
  by_cases aliveV : alive C o v
  · by_cases hv0 : v.val < d
    · have zero : (Finset.univ.filter (fun u => liveRead C o u v)).card ≤ 0 := by
        simpa [reads, hv0] using read_card C o v
      exact zero.trans (Nat.zero_le _)
    · by_cases hv1 : v.val < d + C.gates.length
      · have lg : liveG C o v := ⟨by omega, hv1, aliveV⟩
        have idx : v.val - d < C.gates.length := by omega
        have ih : (Finset.univ.filter (fun u => liveRead C o u v)).card ≤ (gin (C.gates[v.val - d]'idx)).length := by
          simpa [reads, hv0, hv1] using read_card C o v
        have legal := (fit _ (List.getElem_mem idx)).2
        have gl := gin_len _ legal
        by_cases hnot : isNot (C.gates[v.val - d]'idx) = true
        · have na : notAt C v := ⟨_, List.getElem?_eq_getElem idx, hnot⟩
          rw [ite_eq_left hnot] at gl
          have m : v ∈ Finset.univ.filter (fun u => liveG C o u ∧ notAt C u) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, lg, na⟩
          rw [ite_eq_left m]
          omega
        · have na : ¬ notAt C v := by
            rintro ⟨g, hg, hn⟩
            rw [List.getElem?_eq_getElem idx] at hg
            exact hnot ((Option.some.inj hg) ▸ hn)
          rw [ite_eq_right hnot] at gl
          have m : v ∈ Finset.univ.filter (fun u => liveG C o u ∧ ¬ notAt C u) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, lg, na⟩
          rw [ite_eq_left m]
          omega
      · let j : Fin q := ⟨v.val - (d + C.gates.length), by have := v.isLt; omega⟩
        have hs : out d q C j = v := by
          apply Fin.ext
          change d + C.gates.length + (v.val - (d + C.gates.length)) = v.val
          omega
        have sv : v ∈ Finset.univ.map ⟨out d q C, out_inj d q C⟩ :=
          Finset.mem_map.mpr ⟨j, Finset.mem_univ _, hs⟩
        have ih : (Finset.univ.filter (fun u => liveRead C o u v)).card ≤ 1 := by
          simpa [reads, hv0, hv1] using read_card C o v
        rw [ite_eq_left sv]
        omega
  · have empty : Finset.univ.filter (fun u => liveRead C o u v) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro u hu
      exact aliveV (Finset.mem_filter.mp hu).2.2
    simp [empty]

open Classical in
theorem ao_card {d q : ℕ} (C : Circuit) (o : Fin q → ℕ) :
    (Finset.univ.filter (fun u : Slot d q C => liveG C o u ∧ ¬ notAt C u)).card +
      PEqualNP.NotBracket.notCount C ≤ C.gates.length := by
  let den : Slot d q C → ℕ := fun u => u.val - d
  have inj : Set.InjOn den (Finset.univ.filter (fun u : Slot d q C => liveG C o u ∧ ¬ notAt C u)) := by
    intro a ha b hb eq
    have h1 := (Finset.mem_filter.mp ha).2.1.1
    have h2 := (Finset.mem_filter.mp hb).2.1.1
    apply Fin.ext
    dsimp [den] at eq
    omega
  have incl : (Finset.univ.filter (fun u : Slot d q C => liveG C o u ∧ ¬ notAt C u)).image den ⊆
      ((C.gates.zipIdx.filter (fun x => !isNot x.1)).map Prod.snd).toFinset := by
    intro j hj
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨_, ⟨lo, bound, _⟩, na⟩ := Finset.mem_filter.mp hu
    have idx : u.val - d < C.gates.length := by omega
    have hget : C.gates[u.val - d]? = some (C.gates[u.val - d]'idx) := List.getElem?_eq_getElem idx
    have hn : isNot (C.gates[u.val - d]'idx) = false := by
      cases h : isNot (C.gates[u.val - d]'idx)
      · rfl
      · exact absurd ⟨_, hget, h⟩ na
    refine List.mem_toFinset.mpr (List.mem_map.mpr ⟨(C.gates[u.val - d]'idx, u.val - d), ?_, rfl⟩)
    refine List.mem_filter.mpr ⟨List.mem_zipIdx_iff_getElem?.mpr hget, ?_⟩
    simp [hn]
  have bc := Finset.card_le_card incl
  rw [Finset.card_image_of_injOn inj] at bc
  have b2 := List.toFinset_card_le ((C.gates.zipIdx.filter (fun x => !isNot x.1)).map Prod.snd)
  rw [List.length_map] at b2
  have b3 := not_len C
  omega

open Classical in
theorem enoughSlots {d q : ℕ} (C : Circuit) (o : Fin q → ℕ) (fit : FanInTwo C)
    (A T : Finset (Fin d))
    (ha : ∀ i ∈ A, alive C o (inp d q C i))
    (label : Fin d → Slot d q C) (inj : Set.InjOn label T)
    (fork : ∀ i ∈ T, ∃ a b, a ≠ b ∧ liveRead C o (label i) a ∧ liveRead C o (label i) b) :
    A.card + T.card + PEqualNP.NotBracket.notCount C ≤ C.gates.length + q := by
  let forks : Finset (Slot d q C) := T.image label
  let ins : Finset (Slot d q C) := A.map ⟨inp d q C, inp_inj d q C⟩
  let LG : Finset (Slot d q C) := Finset.univ.filter (fun u => liveG C o u)
  let LA : Finset (Slot d q C) := Finset.univ.filter (fun u => liveG C o u ∧ ¬ notAt C u)
  let LN : Finset (Slot d q C) := Finset.univ.filter (fun u => liveG C o u ∧ notAt C u)
  let sinks : Finset (Slot d q C) := Finset.univ.map ⟨out d q C, out_inj d q C⟩
  have pointwise (v : Slot d q C) : (if v ∈ ins then 1 else 0) +
      (if v ∈ LG then 1 else 0) + (if v ∈ forks then 1 else 0)
        ≤ (Finset.univ.filter (fun w => liveRead C o v w)).card := by
    have lowerFork : v ∈ forks → 2 ≤ (Finset.univ.filter (fun w => liveRead C o v w)).card := by
      intro hv
      obtain ⟨i, hi, h⟩ := Finset.mem_image.mp hv
      obtain ⟨a, b, ne, ra, rb⟩ := fork i hi
      have inc : ({a,b} : Finset (Slot d q C)) ⊆ Finset.univ.filter (fun w => liveRead C o v w) := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ ra⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ rb⟩
      simpa [ne] using Finset.card_le_card inc
    have lowerLive (h : alive C o v) (hn : v.val < d + C.gates.length) :
        1 ≤ (Finset.univ.filter (fun w => liveRead C o v w)).card := by
      obtain ⟨b, e⟩ := live_read_step h hn
      exact Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e⟩⟩
    by_cases vi : v ∈ ins
    · obtain ⟨i, hiA, hi⟩ := Finset.mem_map.mp vi
      change inp d q C i = v at hi
      have lt : v.val < d := by rw [← hi]; exact i.isLt
      have ng : v ∉ LG := fun h => Nat.not_le_of_lt lt (Finset.mem_filter.mp h).2.1
      rw [ite_eq_left vi, ite_eq_right ng]
      split_ifs with vf
      · exact lowerFork vf
      · exact lowerLive (hi ▸ ha i hiA) (by omega)
    · rw [ite_eq_right vi]
      by_cases vg : v ∈ LG
      · obtain ⟨_, lt, hh⟩ := (Finset.mem_filter.mp vg).2
        rw [ite_eq_left vg]
        split_ifs with vf
        · exact lowerFork vf
        · exact lowerLive hh lt
      · rw [ite_eq_right vg]
        split_ifs with vf
        · exact (by decide : 1 ≤ 2).trans (lowerFork vf)
        · exact Nat.zero_le _
  have lower := Finset.sum_le_sum (s := Finset.univ) (fun v _ => pointwise v)
  have upper := Finset.sum_le_sum (s := Finset.univ) (fun v _ => atMostIn (d := d) C o fit v)
  have balance : (∑ u : Slot d q C, (Finset.univ.filter (fun w => liveRead C o u w)).card) =
      ∑ v : Slot d q C, (Finset.univ.filter (fun u => liveRead C o u v)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have ci : ins.card = A.card := by simp [ins]
  have cf : forks.card = T.card := Finset.card_image_of_injOn inj
  have co : sinks.card = q := by simp [sinks]
  have split : LA.card + LN.card = LG.card := by
    have h1 : LA = LG.filter (fun u => ¬ notAt C u) := by
      ext u; simp [LA, LG]
    have h2 : LN = LG.filter (fun u => notAt C u) := by
      ext u; simp [LN, LG]
    rw [h1, h2, Nat.add_comm]
    exact Finset.card_filter_add_card_filter_not _
  have aoc : LA.card + PEqualNP.NotBracket.notCount C ≤ C.gates.length := ao_card C o
  simp only [Finset.sum_add_distrib, indicator_sum] at lower upper
  rw [balance] at lower
  change 1 * ins.card + 1 * LG.card + 1 * forks.card ≤ _ at lower
  change _ ≤ 2 * LA.card + 1 * LN.card + 1 * sinks.card at upper
  omega

def Branches {m : ℕ} (reads : Fin m → Fin m → Prop) (v : Fin m) : Prop :=
  ∃ a b, reads v a ∧ reads v b ∧ a ≠ b

def Follow {m : ℕ} (reads : Fin m → Fin m → Prop) (v w : Fin m) : Prop :=
  reads v w ∧ ¬ Branches reads v

def Avoid {m : ℕ} (reads : Fin m → Fin m → Prop) (cut v w : Fin m) : Prop :=
  reads v w ∧ v ≠ cut ∧ w ≠ cut

open Relation

theorem follow_unique {m : Nat} {reads : Fin m → Fin m → Prop} {v a b : Fin m}
    (step : Follow reads v a) (other : reads v b) : a = b := by
  by_contra different
  exact step.2 ⟨a, b, step.1, other, different⟩

theorem exists_boundary {m : Nat} (reads : Fin m → Fin m → Prop)
    (forward : ∀ {a b}, reads a b → a < b) (v : Fin m) :
    ∃ cut : Fin m, (Branches reads cut ∨ ∀ w, ¬ reads cut w) ∧ ReflTransGen (Follow reads) v cut := by
  classical
  let distance (w : Fin m) := m - w.val
  induction v using (measure distance).wf.induction with
  | h v ih =>
    by_cases branches : Branches reads v
    · exact ⟨v, Or.inl branches, ReflTransGen.refl⟩
    by_cases goes : ∃ next, reads v next
    · obtain ⟨next, edge⟩ := goes
      have increase := forward edge
      have nextLt : distance next < distance v := by
        dsimp [distance]
        have bound := next.isLt
        change v.val < next.val at increase
        omega
      obtain ⟨cut, stop, route⟩ := ih next nextLt
      exact ⟨cut, stop, route.head ⟨edge, branches⟩⟩
    · exact ⟨v, Or.inr (fun w h => goes ⟨w, h⟩), ReflTransGen.refl⟩

theorem through {m : Nat} {reads : Fin m → Fin m → Prop} {source cut out : Fin m}
    (route : ReflTransGen (Follow reads) source cut) (dead : ∀ w, ¬ reads out w)
    (path : ReflTransGen reads source out) : ReflTransGen reads cut out := by
  refine ReflTransGen.head_induction_on (motive := fun a _ =>
    ReflTransGen reads a out → ReflTransGen reads cut out) route (fun h => h) ?_ path
  intro a c step tail ih h
  rcases h.cases_head with he | ⟨d, edge, next⟩
  · exact (dead c (he ▸ step.1)).elim
  · have hd := follow_unique step edge
    subst d
    exact ih next

theorem dead_only_self {m : Nat} {reads : Fin m → Fin m → Prop} {a b : Fin m}
    (dead : ∀ w, ¬ reads a w) (route : ReflTransGen reads a b) : a = b := by
  rcases route.cases_head with equal | ⟨next, edge, _⟩
  · exact equal
  · exact (dead next edge).elim

theorem cannot_avoid {m : Nat} {reads : Fin m → Fin m → Prop} {source cut out : Fin m}
    (route : ReflTransGen (Follow reads) source cut) (dead : ∀ w, ¬ reads out w)
    (path : ReflTransGen (Avoid reads cut) source out) : source = cut := by
  refine ReflTransGen.head_induction_on (motive := fun a _ =>
    ReflTransGen (Avoid reads cut) a out → a = cut) route (fun _ => rfl) ?_ path
  intro a c step tail ih h
  rcases h.cases_head with he | ⟨d, edge, next⟩
  · exact (dead c (he ▸ step.1)).elim
  · have hd := follow_unique step edge.1
    subst d
    exact (edge.2.2 (ih next)).elim

theorem trace {m n : Nat} {reads : Fin m → Fin m → Prop} {inputWire : Fin n → Fin m}
    (forward : ∀ {a b}, reads a b → a < b) {x y : Fin m → Bool}
    (localStep : ∀ b, (∀ i, inputWire i ≠ b) → x b ≠ y b → ∃ a, reads a b ∧ x a ≠ y a)
    {out : Fin m} (different : x out ≠ y out) :
    ∃ i, x (inputWire i) ≠ y (inputWire i) ∧ ReflTransGen reads (inputWire i) out := by
  classical
  have track : ∀ k (b : Fin m), b.val = k → x b ≠ y b →
      ∃ i, x (inputWire i) ≠ y (inputWire i) ∧ ReflTransGen reads (inputWire i) b := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro b hb diff
      by_cases atInput : ∃ i, inputWire i = b
      · obtain ⟨i, rfl⟩ := atInput
        exact ⟨i, diff, ReflTransGen.refl⟩
      · obtain ⟨a, edge, ha⟩ := localStep b (fun i he => atInput ⟨i, he⟩) diff
        have order : a.val < b.val := forward edge
        obtain ⟨i, hi, path⟩ := ih a.val (order.trans_eq hb) a rfl ha
        exact ⟨i, hi, path.tail edge⟩
  exact track out.val out rfl different

theorem trace_avoiding {m n : Nat} {reads : Fin m → Fin m → Prop}
    {inputWire : Fin n → Fin m} (forward : ∀ {a b}, reads a b → a < b)
    {x y : Fin m → Bool}
    (localStep : ∀ b, (∀ i, inputWire i ≠ b) → x b ≠ y b → ∃ a, reads a b ∧ x a ≠ y a)
    {out cut : Fin m} (sameCut : x cut = y cut) (different : x out ≠ y out) :
    ∃ i, x (inputWire i) ≠ y (inputWire i) ∧ ReflTransGen (Avoid reads cut) (inputWire i) out := by
  classical
  have track : ∀ k (b : Fin m), b.val = k → x b ≠ y b →
      ∃ i, x (inputWire i) ≠ y (inputWire i) ∧ ReflTransGen (Avoid reads cut) (inputWire i) b := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro b hb diff
      by_cases atInput : ∃ i, inputWire i = b
      · obtain ⟨i, rfl⟩ := atInput
        exact ⟨i, diff, ReflTransGen.refl⟩
      · obtain ⟨a, edge, ha⟩ := localStep b (fun i he => atInput ⟨i, he⟩) diff
        have order : a.val < b.val := forward edge
        obtain ⟨i, hi, path⟩ := ih a.val (order.trans_eq hb) a rfl ha
        have aOff : a ≠ cut := by rintro rfl; exact ha sameCut
        have bOff : b ≠ cut := by rintro rfl; exact diff sameCut
        exact ⟨i, hi, path.tail ⟨edge, aOff, bOff⟩⟩
  exact track out.val out rfl different

theorem branch_labels_three {m n q : ℕ} (reads : Fin m → Fin m → Prop)
    (forward : ∀ {a b}, reads a b → a < b)
    (inputWire : Fin n → Fin m) (outputWire : Fin q → Fin m)
    (outInjective : Function.Injective outputWire)
    (sinks : ∀ j w, ¬ reads (outputWire j) w)
    (T : Finset (Fin n))
    (reachable : ∀ i ∈ T, ∃ j k : Fin q, j ≠ k ∧ ReflTransGen reads (inputWire i) (outputWire j) ∧
      ReflTransGen reads (inputWire i) (outputWire k))
    (val : (Fin n → Bool) → Fin m → Bool)
    (onInput : ∀ x i, val x (inputWire i) = x i)
    (localStep : ∀ x y b, (∀ i, inputWire i ≠ b) → val x b ≠ val y b →
      ∃ a, reads a b ∧ val x a ≠ val y a)
    (separation : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ∃ rows : Fin 3 → Fin n → Bool,
      (∀ a b k, k ≠ i → k ≠ j → rows a k = rows b k) ∧
      Function.Injective (fun a => fun d : Fin q => val (rows a) (outputWire d))) :
    ∃ label : Fin n → Fin m, Set.InjOn label T ∧ ∀ i ∈ T, Branches reads (label i) := by
  classical
  let label (i : Fin n) := Classical.choose (exists_boundary reads forward (inputWire i))
  have boundary (i : Fin n) := Classical.choose_spec (exists_boundary reads forward (inputWire i))
  have route (i : Fin n) : ReflTransGen (Follow reads) (inputWire i) (label i) := (boundary i).2
  have branches (i : Fin n) (hi : i ∈ T) : Branches reads (label i) := by
    rcases (boundary i).1 with fork | dead
    · exact fork
    · obtain ⟨j, k, hjk, pathJ, pathK⟩ := reachable i hi
      have atJ := dead_only_self dead (through (route i) (sinks j) pathJ)
      have atK := dead_only_self dead (through (route i) (sinks k) pathK)
      exact (hjk (outInjective (atJ.symm.trans atK))).elim
  refine ⟨label, ?_, branches⟩
  intro i hi j hj equal
  by_contra hij
  obtain ⟨rows, unchanged, distinct⟩ := separation i hi j hj hij
  have cutInj : Function.Injective (fun a : Fin 3 => val (rows a) (label i)) := by
    intro a b sameCut
    apply distinct
    funext d
    by_contra hd
    obtain ⟨p, different, path⟩ := trace_avoiding forward (localStep (rows a) (rows b)) sameCut hd
    have pIn : p = i ∨ p = j := by
      by_contra! h
      apply different
      rw [onInput, onInput]
      exact unchanged a b p h.1 h.2
    rcases pIn with hpi | hpj
    · have pathI : ReflTransGen (Avoid reads (label i)) (inputWire i) (outputWire d) := by
        simpa only [hpi] using path
      have atCut := cannot_avoid (route i) (sinks d) pathI
      apply different
      rw [hpi, atCut]
      exact sameCut
    · have pathJ : ReflTransGen (Avoid reads (label j)) (inputWire j) (outputWire d) := by
        simpa only [hpj, equal] using path
      have atCut := cannot_avoid (route j) (sinks d) pathJ
      apply different
      rw [hpj, atCut, ← equal]
      exact sameCut
  have count : 3 ≤ 2 := by
    simpa using Fintype.card_le_of_injective (fun a : Fin 3 => val (rows a) (label i)) cutInj
  omega

theorem floor_three (d q : ℕ) (f : (Fin d → Bool) → Fin q → Bool) (C : Circuit) (o : Fin q → ℕ)
    (legal : FanInTwo C)
    (out : ∀ x j, (C.wires (List.ofFn x)).getD (o j) false = f x j)
    (A T : Finset (Fin d))
    (affectsOne : ∀ i ∈ A, ∃ j x, f (Function.update x i false) j ≠ f (Function.update x i true) j)
    (affectsTwo : ∀ i ∈ T, ∃ j k : Fin q, j ≠ k ∧
      (∃ x, f (Function.update x i false) j ≠ f (Function.update x i true) j) ∧
      (∃ x, f (Function.update x i false) k ≠ f (Function.update x i true) k))
    (pairSeparates : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ∃ rows : Fin 3 → Fin d → Bool,
      (∀ a b k, k ≠ i → k ≠ j → rows a k = rows b k) ∧
      Function.Injective (fun a => f (rows a))) :
    A.card + T.card + PEqualNP.NotBracket.notCount C ≤ C.size + q := by
  classical
  have correct (x : Fin d → Bool) (j : Fin q) :
      value C o x (PEqualNP.Outside.L_meta_136082_aux.base_aux.out d q C j) = f x j := by
    rw [out_value]
    exact out x j
  have reachesRaw (i : Fin d) (j : Fin q) (row : Fin d → Bool)
      (different : f (Function.update row i false) j ≠ f (Function.update row i true) j) :
      ReflTransGen (raw C o) (inp d q C i) (PEqualNP.Outside.L_meta_136082_aux.base_aux.out d q C j) := by
    let x := Function.update row i false
    let y := Function.update row i true
    have diff : value C o x (PEqualNP.Outside.L_meta_136082_aux.base_aux.out d q C j) ≠
        value C o y (PEqualNP.Outside.L_meta_136082_aux.base_aux.out d q C j) := by
      simpa only [correct] using different
    obtain ⟨k, changed, path⟩ := trace (reads := raw C o) (inputWire := inp d q C)
      (fun h => h.1)
      (fun b h => raw_difference x y b (fun l e => h l e.symm)) diff
    have hk : k = i := by
      by_contra hn
      apply changed
      simp only [inp_value, x, y, Function.update_of_ne hn]
    simpa only [hk] using path
  have inputAlive (i : Fin d) (hi : i ∈ A) : alive C o (inp d q C i) := by
    obtain ⟨j, row, diff⟩ := affectsOne i hi
    exact ⟨j, reachesRaw i j row diff⟩
  have reach (i : Fin d) (hi : i ∈ T) : ∃ j k : Fin q, j ≠ k ∧
      ReflTransGen (liveRead C o) (inp d q C i) (PEqualNP.Outside.L_meta_136082_aux.base_aux.out d q C j) ∧
      ReflTransGen (liveRead C o) (inp d q C i) (PEqualNP.Outside.L_meta_136082_aux.base_aux.out d q C k) := by
    obtain ⟨j, k, hjk, ⟨x, hx⟩, ⟨y, hy⟩⟩ := affectsTwo i hi
    exact ⟨j, k, hjk,
      raw_to_live_path (reachesRaw i j x hx) (out_always_alive C o j),
      raw_to_live_path (reachesRaw i k y hy) (out_always_alive C o k)⟩
  let val (x : Fin d → Bool) (a : Slot d q C) : Bool :=
    if a.val < d ∨ alive C o a then value C o x a else false
  have input (x : Fin d → Bool) (i : Fin d) : val x (inp d q C i) = x i := by
    have hlt : (inp d q C i).val < d ∨ alive C o (inp d q C i) := Or.inl i.isLt
    simpa only [val, ite_eq_left hlt] using inp_value C o x i
  have output (x : Fin d → Bool) (j : Fin q) :
      val x (PEqualNP.Outside.L_meta_136082_aux.base_aux.out d q C j) = f x j := by
    have hal : (PEqualNP.Outside.L_meta_136082_aux.base_aux.out d q C j).val < d ∨
        alive C o (PEqualNP.Outside.L_meta_136082_aux.base_aux.out d q C j) := Or.inr (out_always_alive C o j)
    simpa only [val, ite_eq_left hal] using correct x j
  have localStep (x y : Fin d → Bool) (b : Slot d q C)
      (nonInput : ∀ i, inp d q C i ≠ b) (different : val x b ≠ val y b) :
      ∃ a, liveRead C o a b ∧ val x a ≠ val y a := by
    have hb : ¬ b.val < d := by
      intro lt
      exact nonInput ⟨b.val, lt⟩ (Fin.ext rfl)
    by_cases aliveB : alive C o b
    · have hc : b.val < d ∨ alive C o b := Or.inr aliveB
      have hd : value C o x b ≠ value C o y b := by
        simpa only [val, ite_eq_left hc] using different
      obtain ⟨a, step, changes⟩ := raw_difference x y b (fun i e => nonInput i e.symm) hd
      have liveStep : liveRead C o a b := ⟨step, aliveB⟩
      have aliveA : a.val < d ∨ alive C o a := Or.inr (live_read_source liveStep)
      exact ⟨a, liveStep, by simpa only [val, ite_eq_left aliveA] using changes⟩
    · have hc : ¬ (b.val < d ∨ alive C o b) := by
        rintro (h | h)
        · exact hb h
        · exact aliveB h
      exact absurd (by simp only [val, ite_eq_right hc]) different
  have separated (i : Fin d) (hi : i ∈ T) (j : Fin d) (hj : j ∈ T) (hne : i ≠ j) :
      ∃ rows : Fin 3 → Fin d → Bool,
      (∀ a b k, k ≠ i → k ≠ j → rows a k = rows b k) ∧
      Function.Injective (fun a => fun e : Fin q => val (rows a) (PEqualNP.Outside.L_meta_136082_aux.base_aux.out d q C e)) := by
    obtain ⟨rows, unchanged, injective⟩ := pairSeparates i hi j hj hne
    refine ⟨rows, unchanged, ?_⟩
    · intro a b same
      apply injective
      funext e
      simpa only [output] using congrFun same e
  obtain ⟨label, injective, branches⟩ :=
    branch_labels_three (liveRead C o) (fun h => live_before h) (inp d q C)
      (PEqualNP.Outside.L_meta_136082_aux.base_aux.out d q C)
      (out_inj d q C) (fun j b => from_out_impossible j b) T reach val input localStep separated
  have h := enoughSlots C o legal A T inputAlive label injective (by
    intro i hi
    obtain ⟨a, b, ra, rb, ne⟩ := branches i hi
    exact ⟨a, b, ne, ra, rb⟩)
  exact h

abbrev Ref (ι : Type) := Option (ι ⊕ ℕ)
abbrev Lit (ι : Type) := Ref ι × Bool
abbrev Term (ι : Type) := Bool × Lit ι × Lit ι
abbrev Op (ι : Type) := Lit ι ⊕ Term ι
abbrev Signals (ι : Type) := ℕ → (ι → Bool) → Bool

def lit {ι} (x : ι → Bool) (v : ℕ → Bool) (p : Lit ι) : Bool :=
  Bool.xor p.2 (p.1.elim false (Sum.elim x v))

def termVal {ι} (x : ι → Bool) (v : ℕ → Bool) (t : Term ι) : Bool :=
  Bool.xor t.1 (lit x v t.2.1 && lit x v t.2.2)

def act {ι} (x : ι → Bool) (v : ℕ → Bool) (t : Op ι) : Bool :=
  t.elim (lit x v) (termVal x v)

def negBy {ι} (b : Bool) (p : Lit ι) : Lit ι := (p.1,Bool.xor b p.2)

theorem lit_negBy {ι} (x : ι → Bool) (v : ℕ → Bool) (s : Bool) (p : Lit ι) :
    lit x v (negBy s p) = Bool.xor s (lit x v p) := by
  simp only [lit,negBy,Bool.xor_assoc]

def Prior {ι} (S : Finset ℕ) (t : ℕ) (p : Lit ι) : Prop :=
  ∀ j, p.1 = some (.inr j) → j ∈ S ∧ j < t

def Inside {ι} (S : Finset ℕ) (p : Lit ι) : Prop :=
  ∀ j, p.1 = some (.inr j) → j ∈ S

def TermOk {ι} (S : Finset ℕ) (k : ℕ) (t : Term ι) : Prop :=
  Prior S k t.2.1 ∧ Prior S k t.2.2

def OpOk {ι} (S : Finset ℕ) (k : ℕ) (t : Op ι) : Prop :=
  t.elim (Prior S k) (TermOk S k)

def Supports {ι κ : Type} (F : (ι → Bool) → κ → Bool) (S : Finset ℕ) : Prop :=
  ∃ (v : Signals ι) (g : ℕ → Term ι) (o : κ → Lit ι),
    (∀ k ∈ S, TermOk S k (g k)) ∧ (∀ j, Inside S (o j)) ∧
    (∀ k ∈ S, ∀ x, v k x = termVal x (fun t => v t x) (g k)) ∧
    ∀ x j, F x j = lit x (fun t => v t x) (o j)

def sparseValue {ι} (g : ℕ → Op ι) (z : ι → Bool) (k : ℕ) : Bool :=
  act z (fun t => if _h : t < k then sparseValue g z t else false) (g k)
termination_by k

theorem lit_congr {ι} {x y : ι → Bool} {v w : ℕ → Bool} {p : Lit ι}
    (hv : ∀ k, p.1 = some (.inr k) → v k = w k)
    (hx : ∀ i, p.1 = some (.inl i) → x i = y i) : lit x v p = lit y w p := by
  rcases p with ⟨_|(i|k),s⟩
  · rfl
  · exact congrArg (Bool.xor s) (hx i rfl)
  · exact congrArg (Bool.xor s) (hv k rfl)

theorem act_congr {ι} {z : ι → Bool} {v w : ℕ → Bool} {S : Finset ℕ} {k : ℕ} {g : Op ι}
    (ok : OpOk S k g) (h : ∀ t ∈ S, t < k → v t = w t) : act z v g = act z w g := by
  have eqn (p : Lit ι) (hp : Prior S k p) : lit z v p = lit z w p :=
    lit_congr (fun t e => h t (hp t e).1 (hp t e).2) (fun _ _ => rfl)
  rcases g with p | g
  · exact eqn p ok
  · change TermOk S k g at ok
    simp only [act,Sum.elim_inr,termVal,eqn _ ok.1,eqn _ ok.2]

theorem sparse_eq {ι} {S : Finset ℕ} {g : ℕ → Op ι} {k : ℕ} (ok : OpOk S k (g k)) (x) :
    sparseValue g x k = act x (sparseValue g x) (g k) := by
  rw [sparseValue]
  exact act_congr ok (fun t _ ht => by simp [ht])

theorem sparse_unique {ι} {S : Finset ℕ} {g : ℕ → Op ι} {z : ι → Bool} {w : ℕ → Bool}
    (ok : ∀ k ∈ S, OpOk S k (g k)) (eqn : ∀ k ∈ S, w k = act z w (g k)) :
    ∀ k ∈ S, sparseValue g z k = w k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    rw [sparse_eq (ok k hk),eqn k hk]
    exact act_congr (ok k hk) (fun j hj lt => ih j lt hj)

theorem compress_ops {ι κ : Type} (F : (ι → Bool) → κ → Bool) (S K : Finset ℕ)
    (v : Signals ι) (g : ℕ → Op ι) (o : κ → Lit ι)
    (ok : ∀ t ∈ S, OpOk S t (g t)) (ends : ∀ j, Inside S (o j))
    (node : ∀ t ∈ S, ∀ x, v t x = act x (fun j => v j x) (g t))
    (output : ∀ x j, F x j = lit x (fun k => v k x) (o j))
    (kept : ∀ t ∈ S, ∀ a, g t = .inr a → t ∈ K) : Supports F (S ∩ K) := by
  classical
  let same (p q : Lit ι) := ∀ x, lit x (fun j => v j x) p = lit x (fun j => v j x) q
  have contract (bound : ℕ) : ∀ p : Lit ι, Prior S bound p →
      ∃ q : Lit ι, Prior (S ∩ K) bound q ∧ same p q := by
    induction bound using Nat.strong_induction_on with
    | ind bound ih =>
      rintro ⟨r,b⟩ hp
      rcases r with _ | (i|k)
      · exact ⟨_,by simp [Prior],fun _ => rfl⟩
      · exact ⟨_,by simp [Prior],fun _ => rfl⟩
      · obtain ⟨hs,lt⟩ := hp k rfl
        by_cases hk : k ∈ K
        · exact ⟨(some (.inr k),b),by simpa [Prior] using And.intro (And.intro hs hk) lt,fun _ => rfl⟩
        · cases h : g k with
          | inr gate => exact False.elim (hk (kept k hs gate h))
          | inl p =>
            have op := ok k hs
            rw [h] at op
            obtain ⟨q,hq,eqn⟩ := ih k lt p op
            refine ⟨negBy b q,fun t e => ⟨(hq t e).1,lt_trans (hq t e).2 lt⟩,?_⟩
            intro x
            change Bool.xor b (v k x) = _
            rw [node k hs, h,lit_negBy]
            exact congrArg (Bool.xor b) (eqn x)
  have global (p : Lit ι) (hp : Inside S p) : ∃ q, Inside (S ∩ K) q ∧ same p q := by
    let B := S.sup id + 1
    have before : Prior S B p := by
      intro k e
      exact ⟨hp k e,Nat.lt_succ_of_le (Finset.le_sup (f := id) (hp k e))⟩
    obtain ⟨q,hq,eqn⟩ := contract B p before
    exact ⟨q,fun t h => (hq t h).1,eqn⟩
  have gate (k : ℕ) (hk : k ∈ S ∩ K) : ∃ a : Term ι, TermOk (S ∩ K) k a ∧
      ∀ x, v k x = termVal x (fun t => v t x) a := by
    have hs := (Finset.mem_inter.mp hk).1
    have og := ok k hs
    cases h : g k with
    | inr a =>
      rw [h] at og
      change TermOk S k a at og
      obtain ⟨p,hp,ep⟩ := contract k _ og.1
      obtain ⟨q,hq,eq⟩ := contract k _ og.2
      refine ⟨(a.1,p,q),⟨hp,hq⟩,?_⟩
      intro x
      rw [node k hs, h]
      simp only [act,Sum.elim_inr,termVal,ep x,eq x]
    | inl p =>
      rw [h] at og
      obtain ⟨q,hq,eqn⟩ := contract k p og
      refine ⟨(false,q,q),⟨hq,hq⟩,?_⟩
      intro x
      rw [node k hs,h]
      simpa [act,termVal] using eqn x
  choose a ha using gate
  choose p hp using fun j => global (o j) (ends j)
  let gates (k : ℕ) : Term ι := if h : k ∈ S ∩ K then a k h else (false,(none,false),(none,false))
  exact ⟨v,gates,p,fun k hk => by simpa only [gates,dite_eq_left hk] using (ha k hk).1,fun j => (hp j).1,
    fun k hk x => by simpa only [gates,dite_eq_left hk] using (ha k hk).2 x, fun x j => (output x j).trans ((hp j).2 x)⟩

def uses {ι} (r : Ref ι) (a : Term ι) := a.2.1.1 = r ∨ a.2.2.1 = r

def subPin {ι} (sub : Ref ι → Option Bool) (p : Lit ι) : Lit ι :=
  match sub p.1 with
  | none => p
  | some b => (none,Bool.xor p.2 b)

def foldTerm {ι} (g : Term ι) : Op ι :=
  let (s,p,q) := g
  if p.1.isNone then .inl (if p.2 then negBy s q else (none,s))
  else if q.1.isNone then .inl (if q.2 then negBy s p else (none,s))
  else .inr g

theorem fold_ok {ι} {S : Finset ℕ} {k : ℕ} {g : Term ι} (ok : TermOk S k g) :
    OpOk S k (foldTerm g) := by
  rcases g with ⟨s,⟨_|p,b⟩,⟨_|q,c⟩⟩ <;> cases b <;> cases c <;>
    first | exact ok | exact ok.1 | exact ok.2

theorem fold_value {ι} (x : ι → Bool) (v : ℕ → Bool) (g : Term ι) :
    act x v (foldTerm g) = termVal x v g := by
  rcases g with ⟨s,⟨_|p,b⟩,⟨_|q,c⟩⟩ <;> cases b <;> cases c <;>
    simp [act,foldTerm,termVal,lit,negBy]

theorem fold_binary {ι} {g a : Term ι} (h : foldTerm g = .inr a) :
    g.2.1.1 ≠ none ∧ g.2.2.1 ≠ none := by
  rcases g with ⟨s,⟨_|p,b⟩,⟨_|q,c⟩⟩ <;> simp_all [foldTerm]

theorem sub_prior {ι} {S : Finset ℕ} {t} {p : Lit ι} (h : Prior S t p) (sub : Ref ι → Option Bool) :
    Prior S t (subPin sub p) := by
  unfold subPin
  split
  · exact h
  · exact fun _ e => by cases e

theorem sub_inside {ι} {S : Finset ℕ} {p : Lit ι} (h : Inside S p) (sub : Ref ι → Option Bool) :
    Inside S (subPin sub p) := by
  unfold subPin
  split
  · exact h
  · exact fun _ e => by cases e

def readers {ι} [DecidableEq ι] (S : Finset ℕ) (g : ℕ → Term ι) (r : Ref ι) :=
  S.filter fun t => (g t).2.1.1 = r ∨ (g t).2.2.1 = r

theorem cut_savings {ι κ : Type} [DecidableEq ι] {F : (ι → Bool) → κ → Bool} {S : Finset ℕ}
    {v : Signals ι} {g : ℕ → Term ι} {o : κ → Lit ι}
    (ok : ∀ k ∈ S, TermOk S k (g k)) (ends : ∀ j, Inside S (o j))
    (node : ∀ k ∈ S, ∀ x, v k x = termVal x (fun t => v t x) (g k))
    (output : ∀ x j, F x j = lit x (fun t => v t x) (o j))
    (i : ι) (b : Bool) (forced : Finset ℕ) (c : ℕ → Bool)
    (hc : ∀ t ∈ forced, ∀ x, v t (Function.update x i b) = c t) :
    ∃ T, Supports (fun x => F (Function.update x i b)) T ∧
      T ⊆ S \ (readers S g (some (.inl i)) ∪ forced.biUnion (fun k => readers S g (some (.inr k)))) := by
  classical
  let sub : Ref ι → Option Bool
    | some (.inl j) => if j = i then some b else none
    | some (.inr k) => if k ∈ forced then some (c k) else none
    | none => some false
  let gate (k : ℕ) : Term ι := ((g k).1,subPin sub (g k).2.1,subPin sub (g k).2.2)
  let v' : Signals ι := fun k x => v k (Function.update x i b)
  let K := S \ (readers S g (some (.inl i)) ∪ forced.biUnion (fun k => readers S g (some (.inr k))))
  have evalPin (p : Lit ι) (x : ι → Bool) :
      lit (Function.update x i b) (fun t => v' t x) p = lit x (fun t => v' t x) (subPin sub p) := by
    rcases p with ⟨_|(j|k),s⟩
    · cases s <;> rfl
    · by_cases e : j = i
      · subst j
        have h : sub (some (.inl i)) = some b := ite_eq_left rfl
        simp only [subPin,h,lit,Option.elim_some,Sum.elim_inl,Function.update_self,Option.elim_none,Bool.xor_false]
      · have h : sub (some (.inl j)) = none := ite_eq_right e
        simp only [subPin,h,lit,Option.elim_some,Sum.elim_inl,Function.update_of_ne e]
    · by_cases e : k ∈ forced
      · have h : sub (some (.inr k)) = some (c k) := ite_eq_left e
        simp only [subPin,h,lit,Option.elim_some,Sum.elim_inr,Option.elim_none,Bool.xor_false,v',hc k e]
      · have h : sub (some (.inr k)) = none := ite_eq_right e
        simp only [subPin,h,lit,Option.elim_some,Sum.elim_inr]
  refine ⟨S ∩ K,?_,Finset.inter_subset_right⟩
  apply compress_ops _ S K v' (fun k => foldTerm (gate k)) (fun j => subPin sub (o j))
  · intro k hk
    exact fold_ok ⟨sub_prior (ok k hk).1 sub, sub_prior (ok k hk).2 sub⟩
  · exact fun j => sub_inside (ends j) sub
  · intro k hk x
    rw [fold_value]
    change v k (Function.update x i b) = _
    rw [node k hk]
    exact congrArg (Bool.xor (g k).1) (congrArg₂ Bool.and (evalPin _ x) (evalPin _ x))
  · exact fun x j => (output _ j).trans (evalPin _ x)
  · intro k hk a ha
    obtain ⟨hp,hq⟩ := fold_binary ha
    have clear (r : Ref ι) (hr : (sub r).isSome) : ¬ uses r (g k) := by
      obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp hr
      rintro (e|e)
      · exact hp (by simp only [gate,subPin,e,hb])
      · exact hq (by simp only [gate,subPin,e,hb])
    apply Finset.mem_sdiff.mpr
    refine ⟨hk,?_⟩
    rw [Finset.mem_union, Finset.mem_biUnion]
    rintro (h | ⟨t,ht,h⟩)
    · exact clear (some (.inl i)) (by change (if i = i then some b else none).isSome = true; simp) (Finset.mem_filter.mp h).2
    · exact clear (some (.inr t)) (by change (if t ∈ forced then some (c t) else none).isSome = true; simp [ht]) (Finset.mem_filter.mp h).2

def Minimal {ι κ} (F : (ι → Bool) → κ → Bool) (S : Finset ℕ) : Prop :=
  Supports F S ∧ ∀ T, Supports F T → S.card ≤ T.card

theorem get_minimal {ι κ} {F : (ι → Bool) → κ → Bool} {S : Finset ℕ} (h : Supports F S) :
    ∃ T, Minimal F T ∧ T.card ≤ S.card := by
  classical
  let P (m : ℕ) := ∃ T : Finset ℕ, Supports F T ∧ T.card = m
  have ex : ∃ m, P m := ⟨_,S,h,rfl⟩
  obtain ⟨T,ht,sz⟩ := Nat.find_spec ex
  have best (U : Finset ℕ) (hu : Supports F U) := Nat.find_min' ex (show P U.card from ⟨U,hu,rfl⟩)
  exact ⟨T,⟨ht,fun U hu => sz.trans_le (best U hu)⟩,sz.trans_le (best S h)⟩

theorem used_gate {ι κ} [DecidableEq ι] {F : (ι → Bool) → κ → Bool} {S : Finset ℕ}
    (minS : Minimal F S) {v : Signals ι} {g : ℕ → Term ι} {o : κ → Lit ι}
    (ok : ∀ k ∈ S, TermOk S k (g k)) (ends : ∀ j, Inside S (o j))
    (node : ∀ k ∈ S, ∀ x, v k x = termVal x (fun t => v t x) (g k))
    (output : ∀ x j, F x j = lit x (fun t => v t x) (o j))
    {k : ℕ} (hk : k ∈ S) (hidden : ∀ j, (o j).1 ≠ some (.inr k)) :
    (readers S g (some (.inr k))).Nonempty := by
  classical
  by_contra empty
  have prune {p : Lit ι} (hp : Inside S p) (no : p.1 ≠ some (.inr k)) : Inside (S.erase k) p := by
    intro t ht
    exact Finset.mem_erase.mpr ⟨fun e => no (e ▸ ht),hp t ht⟩
  have supports : Supports F (S.erase k) := by
    refine ⟨v,g,o,?_,fun j => prune (ends j) (hidden j),fun t ht => node t (Finset.mem_of_mem_erase ht),output⟩
    intro t ht
    have hs := Finset.mem_of_mem_erase ht
    have no : ¬ uses (some (.inr k)) (g t) := fun h => empty ⟨t,Finset.mem_filter.mpr ⟨hs,h⟩⟩
    have aux (p : Lit ι) (hp : Prior S t p) (no : p.1 ≠ some (.inr k)) : Prior (S.erase k) t p :=
      fun j e => ⟨prune (fun a ea => (hp a ea).1) no j e,(hp j e).2⟩
    exact ⟨aux _ (ok t hs).1 (fun h => no (Or.inl h)), aux _ (ok t hs).2 (fun h => no (Or.inr h))⟩
  exact (Nat.not_le_of_lt (Finset.card_erase_lt_of_mem hk)) (minS.2 _ supports)

def forceAt {ι} [DecidableEq ι] (r : Ref ι) (g : Term ι) : Bool :=
  if g.2.1.1 = r then g.2.1.2 else g.2.2.2

theorem forced_reader {ι} [DecidableEq ι] {x : ι → Bool} {v : ℕ → Bool} {r : Ref ι} {g : Term ι}
    (reads : uses r g) (h : r.elim false (Sum.elim x v) = forceAt r g) :
    termVal x v g = g.1 := by
  unfold termVal
  by_cases e : g.2.1.1 = r
  · simp only [forceAt,e,ite_true] at h
    simp [lit,e,h]
  · have e' := reads.resolve_left e
    simp only [forceAt,ite_eq_right e] at h
    simp [lit,e',h]

theorem reader_forces {ι κ} [DecidableEq ι] {F : (ι → Bool) → κ → Bool} {S : Finset ℕ}
    {v : Signals ι} {g : ℕ → Term ι} {o : κ → Lit ι}
    (node : ∀ k ∈ S, ∀ x, v k x = termVal x (fun t => v t x) (g k))
    (output : ∀ x j, F x j = lit x (fun t => v t x) (o j))
    (i : ι) (rich : ∀ j b y, ∃ x, x i = b ∧ F x j = y) :
    (∀ j, (o j).1 ≠ some (.inl i)) ∧
    ∀ t ∈ readers S g (some (.inl i)), ∀ j, (o j).1 ≠ some (.inr t) := by
  constructor
  · intro j eqn
    obtain ⟨x,hx,hy⟩ := rich j false (!(o j).2)
    rw [output] at hy
    simp [lit,eqn,hx] at hy
  · intro t ht j e
    obtain ⟨hs,hr⟩ := Finset.mem_filter.mp ht
    obtain ⟨x,hx,hy⟩ := rich j (forceAt (some (.inl i)) (g t)) (!(Bool.xor (o j).2 (g t).1))
    have f := forced_reader (x := x) (v := fun k => v k x) (r := some (.inl i)) (g := g t) hr hx
    rw [output] at hy
    simp [lit,e,node t hs x,f] at hy

theorem row_transfer {ι} [DecidableEq ι] {S : Finset ℕ} {g : ℕ → Term ι} {v : Signals ι}
    (ok : ∀ k ∈ S, TermOk S k (g k))
    (node : ∀ k ∈ S, ∀ x, v k x = termVal x (fun t => v t x) (g k))
    {i : ι} {z y : ι → Bool} (same : ∀ j, j ≠ i → z j = y j)
    (gateSame : ∀ k ∈ readers S g (some (.inl i)), v k z = v k y) :
    ∀ k ∈ S, v k z = v k y := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    by_cases e : uses (some (.inl i)) (g k)
    · exact gateSame k (Finset.mem_filter.mpr ⟨hk,e⟩)
    rw [node k hk z,node k hk y]
    have eqn (p : Lit ι) (hp : Prior S k p) (ne : p.1 ≠ some (.inl i)) :
        lit z (fun t => v t z) p = lit y (fun t => v t y) p :=
      lit_congr (fun j h => ih j (hp j h).2 (hp j h).1) (fun j h => same j (fun he => ne (he ▸ h)))
    simp only [termVal,eqn _ (ok k hk).1 (fun h => e (Or.inl h)), eqn _ (ok k hk).2 (fun h => e (Or.inr h))]

section

variable {ι V : Type} [DecidableEq ι]

def Cube (S : Set ι) (z y : ι → Bool) : Prop := ∀ i, i ∉ S → y i = z i

def Flip (x : ι → Bool) (i : ι) := Function.update x i (!(x i))

def Sensitive (F : (ι → Bool) → V) (S : Set ι) (z : ι → Bool) : Prop :=
  ∀ y, Cube S z y → ∀ i ∈ S, F y ≠ F (Flip y i)

def Promise (F G : (ι → Bool) → V) (D B : Set ι) (base : ι → Bool) : Prop :=
  ∀ S ⊆ B, ∀ z, (∀ i ∈ D, z i = base i) → (∀ i ∈ B, i ∉ S → z i = base i) →
    Sensitive F S z → G z = F z

theorem promise_fix {F G : (ι → Bool) → V} {D B : Set ι} {base : ι → Bool}
    (old : Promise F G D B base) {i : ι} (hd : i ∉ D) (hb : i ∉ B) (b : Bool) :
    Promise F (fun z => G (Function.update z i b)) (insert i D) B (Function.update base i b) := by
  intro S sub z fixed baseline sens
  have hzi : z i = b := by simpa using fixed i (Set.mem_insert i D)
  have same : Function.update z i b = z := by
    rw [← hzi, Function.update_eq_self]
  change G (Function.update z i b) = F z
  rw [same]
  apply old S sub z _ _ sens
  · intro j hj
    have hji : j ≠ i := fun e => hd (e ▸ hj)
    simpa [hji] using fixed j (Set.mem_insert_of_mem i hj)
  · intro j hj hjs
    have hji : j ≠ i := fun e => hb (e ▸ hj)
    simpa [hji] using baseline j hj hjs

omit [DecidableEq ι] in
theorem cube_refl (S : Set ι) (z : ι → Bool) : Cube S z z := fun _ _ => rfl

theorem cube_flip {S : Set ι} {z : ι → Bool} {i : ι} (hi : i ∈ S) :
    Cube S z (Flip z i) := by
  intro j hj
  have ne : j ≠ i := fun e => hj (e.symm ▸ hi)
  exact Function.update_of_ne ne _ _

theorem promise_bypass {F G H : (ι → Bool) → V} {D B : Set ι} {base : ι → Bool}
    (old : Promise F G D B base) {i : ι} (hd : i ∉ D) (hb : i ∉ B) (b : Bool)
    (atBase : ∀ z, z i = b → H z = G z)
    (transmit : ∀ z, G z ≠ G (Flip z i) → H z = G z) :
    Promise F H D (insert i B) (Function.update base i b) := by
  classical
  intro S sub z fixed baseline sens
  let R := S \ {i}
  have subR : R ⊆ B := by
    intro j hj
    exact (sub hj.1).resolve_left (by simpa using hj.2)
  have slice (y : ι → Bool) (inside : Cube S z y) (same : ∀ j, j ≠ i → y j = z j) :
      G y = F y := by
    apply old R subR y
    · intro j hj
      have ne : j ≠ i := fun e => hd (e ▸ hj)
      simpa [same j ne, ne] using fixed j hj
    · intro j hj hr
      have ne : j ≠ i := fun e => hb (e ▸ hj)
      have hs : j ∉ S := fun h => hr ⟨h, ne⟩
      simpa [same j ne, ne] using baseline j (Set.mem_insert_of_mem i hj) hs
    · intro w hw j hj
      apply sens w _ j hj.1
      intro k hk
      exact (hw k (fun h => hk h.1)).trans (inside k hk)
  have here := slice z (cube_refl S z) (fun _ _ => rfl)
  by_cases hi : i ∈ S
  · have there := slice (Flip z i) (cube_flip hi) (fun _ ne => Function.update_of_ne ne _ _)
    have diff := sens z (cube_refl S z) i hi
    rw [← here, ← there] at diff
    exact (transmit z diff).trans here
  · exact (atBase z (by simpa using baseline i (Set.mem_insert i B) hi)).trans here

end

theorem bypass_reader {ι κ} [DecidableEq ι] {F G : (ι → Bool) → κ → Bool} {S : Finset ℕ}
    {v : Signals ι} {g : ℕ → Term ι} {o : κ → Lit ι}
    (ok : ∀ k ∈ S, TermOk S k (g k)) (ends : ∀ j, Inside S (o j))
    (node : ∀ k ∈ S, ∀ x, v k x = termVal x (fun t => v t x) (g k))
    (output : ∀ x j, G x j = lit x (fun t => v t x) (o j))
    {D B : Set ι} {base : ι → Bool} (inv : Promise F G D B base)
    {i : ι} (hd : i ∉ D) (hb : i ∉ B) (hidden : ∀ j, (o j).1 ≠ some (.inl i))
    {k : ℕ} (only : readers S g (some (.inl i)) = {k}) :
    ∃ b H T, Supports H T ∧ T.card + 1 ≤ S.card ∧
      Promise F H D (insert i B) (Function.update base i b) := by
  classical
  have hk : k ∈ readers S g (some (.inl i)) := by simp [only]
  obtain ⟨hs,hr⟩ := Finset.mem_filter.mp hk
  let b := forceAt (some (.inl i)) (g k)
  let sign := Bool.xor (g k).1 b
  let p : Lit ι := (some (.inl i),sign)
  let ops (t : ℕ) : Op ι := if t = k then .inl p else .inr (g t)
  let H (x : ι → Bool) (j : κ) := lit x (sparseValue ops x) (o j)
  have valid (t : ℕ) (ht : t ∈ S) : OpOk S t (ops t) := by
    by_cases h : t = k
    · simpa only [ops,ite_eq_left h, OpOk,Sum.elim_inl,Prior,p] using
        (show ∀ j : ℕ, some (Sum.inl i : ι ⊕ ℕ) = some (.inr j) → j ∈ S ∧ j < t from fun _ e => by cases e)
    · simpa only [ops,ite_eq_right h,OpOk,Sum.elim_inr] using ok t ht
  have support := compress_ops H S (S.erase k) (fun t x => sparseValue ops x t) ops o valid ends
    (fun t ht x => sparse_eq (valid t ht) x) (fun _ _ => rfl) (by
      intro t ht a e
      by_cases ne : t = k
      · simp [ops,ne] at e
      · exact Finset.mem_erase.mpr ⟨ne,ht⟩)
  refine ⟨b,H,_,support,?_,?_⟩
  · have h := Finset.card_le_card (Finset.inter_subset_right (s₁ := S) (s₂ := S.erase k))
    have lt := Finset.card_erase_lt_of_mem hs
    omega
  have forced (z : ι → Bool) (hz : z i = b) : v k z = (g k).1 :=
    (node k hs z).trans (forced_reader hr hz)
  have agree (z : ι → Bool) (good : v k z = Bool.xor sign (z i)) : H z = G z := by
    have same := sparse_unique (z := z) (w := fun j => v j z) valid (by
      intro t ht
      by_cases e : t = k
      · subst t
        simpa only [ops,ite_true,act,Sum.elim_inl,lit,p,Option.elim_some] using good
      · simpa only [ops,ite_eq_right e,act,Sum.elim_inr] using node t ht z)
    funext j
    rw [output]
    exact lit_congr (fun t e => same t (ends j t e)) (fun _ _ => rfl)
  apply promise_bypass inv hd hb b
  · intro z hz
    apply agree
    rw [forced z hz,hz]
    simp [sign]
  · intro z diff
    have changes : v k z ≠ v k (Flip z i) := by
      intro same
      apply diff
      have allSame := row_transfer ok node (i := i) (z := z) (y := Flip z i)
        (fun j hj => (Function.update_of_ne hj _ _).symm) (by
          intro t ht
          have : t = k := by simpa [only] using ht
          exact this ▸ same)
      funext j
      rw [output,output]
      apply lit_congr (fun t e => allSame t (ends j t e))
      intro l e
      have ne : l ≠ i := fun h => hidden j (h ▸ e)
      exact (Function.update_of_ne ne _ _).symm
    apply agree
    by_cases hz : z i = b
    · rw [forced z hz,hz]
      simp [sign]
    · have flip : Flip z i i = b := by
        simp only [Flip,Function.update_self]
        revert hz; cases z i <;> cases b <;> decide
      rw [forced _ flip] at changes
      change v k z = ((g k).1 ^^ b ^^ z i)
      revert changes hz
      cases v k z <;> cases (g k).1 <;> cases z i <;> cases b <;> decide

def otherPin {ι} [DecidableEq ι] (r : Ref ι) (g : Term ι) : Lit ι :=
  if g.2.1.1 = r then g.2.2 else g.2.1

theorem read_view {ι} [DecidableEq ι] {r : Ref ι} {g : Term ι} (use : uses r g)
    (x : ι → Bool) (w : ℕ → Bool) :
    termVal x w g = Bool.xor g.1 ((Bool.xor (forceAt r g) (r.elim false (Sum.elim x w))) && lit x w (otherPin r g)) := by
  by_cases h : g.2.1.1 = r
  · simp [termVal,forceAt,otherPin,lit,h]
  · have h' := use.resolve_left h
    simp [termVal,forceAt,otherPin,lit,h,h',Bool.and_comm]

theorem other_ok {ι} [DecidableEq ι] {S : Finset ℕ} {t : ℕ} {g : Term ι}
    (h : TermOk S t g) (r : Ref ι) : Prior S t (otherPin r g) := by
  unfold otherPin
  split
  · exact h.2
  · exact h.1

theorem other_ref {ι} [DecidableEq ι] {r a : Ref ι} (ne : r ≠ a) {g : Term ι}
    (u : uses r g) (h : uses a g) : (otherPin r g).1 = a := by
  unfold otherPin
  split
  next eqn => exact h.resolve_left (fun e => ne (eqn.symm.trans e))
  next eqn => exact h.resolve_right (fun e => ne ((u.resolve_left eqn).symm.trans e))

def cofactorPin {ι} [DecidableEq ι] (r : Ref ι) (b : Bool) (g : Term ι) : Lit ι :=
  if forceAt r g = b then (none,g.1) else negBy g.1 (otherPin r g)

theorem cofactor_ok {ι} [DecidableEq ι] {S : Finset ℕ} {t : ℕ} {g : Term ι} (r : Ref ι)
    (b : Bool) (ok : TermOk S t g) : Prior S t (cofactorPin r b g) := by
  unfold cofactorPin
  split
  · exact fun _ e => by cases e
  · exact other_ok ok r

theorem cofactor_val {ι} [DecidableEq ι] {r : Ref ι} {g : Term ι} (hr : uses r g)
    (x : ι → Bool) (w : ℕ → Bool) :
    termVal x w g = lit x w (cofactorPin r (r.elim false (Sum.elim x w)) g) := by
  rw [read_view hr]
  unfold cofactorPin
  split
  next eqn => simp [eqn,lit]
  next ne =>
    rw [lit_negBy]
    have one : Bool.xor (forceAt r g) (r.elim false (Sum.elim x w)) = true := by
      revert ne
      cases forceAt r g <;> cases r.elim false (Sum.elim x w) <;> decide
    simp [one]

theorem normalize_two {ι} [DecidableEq ι] {S : Finset ℕ} {v : Signals ι} {g : ℕ → Term ι}
    (ok : ∀ k ∈ S, TermOk S k (g k))
    (node : ∀ k ∈ S, ∀ x, v k x = termVal x (fun t => v t x) (g k))
    (i : ι) {a b : ℕ} (lt : a < b) (two : readers S g (some (.inl i)) = {a,b}) :
    ∃ g' : ℕ → Term ι, (∀ k ∈ S, TermOk S k (g' k)) ∧
      (∀ k ∈ S, ∀ x, v k x = termVal x (fun t => v t x) (g' k)) ∧
      readers S g' (some (.inl i)) = {a,b} ∧ ¬ uses (some (.inr a)) (g' b) := by
  classical
  let r : Ref ι := some (.inl i)
  have ha : a ∈ readers S g r := by change _ ∈ readers S g (some (.inl i)); rw [two]; simp
  have hb : b ∈ readers S g r := by change _ ∈ readers S g (some (.inl i)); rw [two]; simp
  obtain ⟨as,ar⟩ := Finset.mem_filter.mp ha
  obtain ⟨bs,br⟩ := Finset.mem_filter.mp hb
  by_cases edge : uses (some (.inr a)) (g b)
  · let co := cofactorPin r (!(forceAt r (g b))) (g a)
    let inner := otherPin r (g b)
    let t : Term ι := ((g b).1,(r,forceAt r (g b)),negBy inner.2 co)
    let g' := Function.update g b t
    have oldRef : inner.1 = some (.inr a) := other_ref (by simp [r]) br edge
    have coOk : Prior S a co := cofactor_ok r _ (ok a as)
    have tok : TermOk S b t := by
      constructor
      · intro j e
        cases e
      · exact fun j e => ⟨(coOk j e).1,lt_trans (coOk j e).2 lt⟩
    have branch (x : ι → Bool) : termVal x (fun t => v t x) (g b) = termVal x (fun t => v t x) t := by
      rw [read_view (r := r) br]
      change _ = Bool.xor (g b).1 ((Bool.xor (forceAt r (g b)) (x i)) && lit x _ (negBy inner.2 co))
      change Bool.xor (g b).1 ((Bool.xor (forceAt r (g b)) (x i)) && lit x _ inner) = _
      by_cases hx : x i = forceAt r (g b)
      · simp [hx]
      · have flip : x i = !(forceAt r (g b)) := by
          revert hx
          cases x i <;> cases forceAt r (g b) <;> decide
        have ca := cofactor_val (r := r) (g := g a) ar x (fun t => v t x)
        change termVal x _ (g a) = lit x _ (cofactorPin r (x i) (g a)) at ca
        rw [flip] at ca
        have same : lit x (fun t => v t x) inner = lit x (fun t => v t x) (negBy inner.2 co) := by
          rw [lit_negBy]
          exact congrArg (Bool.xor inner.2) (by simpa only [lit,oldRef,Option.elim_some,Sum.elim_inr] using (node a as x).trans ca)
        rw [same]
    refine ⟨g',?_,?_,?_,?_⟩
    · intro k hk
      by_cases h : k = b
      · subst k
        simpa only [g',Function.update_self] using tok
      · simpa only [g',Function.update_of_ne h] using ok k hk
    · intro k hk x
      by_cases h : k = b
      · subst k
        simpa only [g',Function.update_self] using (node b hk x).trans (branch x)
      · simpa only [g',Function.update_of_ne h] using node k hk x
    · rw [← two]
      ext k
      by_cases h : k = b
      · subst k
        exact iff_of_true (Finset.mem_filter.mpr ⟨bs,Or.inl (by simp only [g',Function.update_self,t,r])⟩) hb
      · simp only [readers,Finset.mem_filter,g',Function.update_of_ne h]
    · rw [show g' b = t from Function.update_self ..]
      rintro (e|e)
      · cases e
      · exact (Nat.lt_irrefl a) (coOk a e).2
  · exact ⟨g,ok,node,two,edge⟩

theorem uses_before {ι} {S : Finset ℕ} {k j} {g : Term ι} (ok : TermOk S k g)
    (use : uses (some (.inr j)) g) : j < k := by
  rcases use with e | e
  · exact (ok.1 j e).2
  · exact (ok.2 j e).2

theorem other_used {ι} [DecidableEq ι] (r : Ref ι) (g : Term ι) : uses (otherPin r g).1 g := by
  unfold otherPin
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem shared_impossible {ι κ} [DecidableEq ι] {F : (ι → Bool) → κ → Bool} {S : Finset ℕ}
    (minS : Minimal F S) {v : Signals ι} {g : ℕ → Term ι} {o : κ → Lit ι}
    (ok : ∀ k ∈ S, TermOk S k (g k)) (ends : ∀ j, Inside S (o j))
    (node : ∀ k ∈ S, ∀ x, v k x = termVal x (fun t => v t x) (g k))
    (output : ∀ x j, F x j = lit x (fun t => v t x) (o j))
    (i : ι) {a b q : ℕ} (lt : a < b) (ha : a ∈ S) (hb : b ∈ S)
    (ua : uses (some (.inl i)) (g a)) (ub : uses (some (.inl i)) (g b))
    (za : forceAt (some (.inl i)) (g a) = false) (zb : forceAt (some (.inl i)) (g b) = false)
    (sa : readers S g (some (.inr a)) = {q}) (sb : readers S g (some (.inr b)) = {q})
    (oa : ∀ j, (o j).1 ≠ some (.inr a)) (ob : ∀ j, (o j).1 ≠ some (.inr b)) : False := by
  classical
  let r : Ref ι := some (.inl i)
  let A : Ref ι := some (.inr a)
  let B : Ref ι := some (.inr b)
  have hsa : q ∈ readers S g A := by change q ∈ readers S g (some (.inr a)); simp [sa]
  have hsb : q ∈ readers S g B := by change q ∈ readers S g (some (.inr b)); simp [sb]
  obtain ⟨hq,uqA⟩ := Finset.mem_filter.mp hsa
  have uqB := (Finset.mem_filter.mp hsb).2
  have bq := uses_before (ok q hq) (j := b) uqB
  have aq := lt_trans lt bq
  have off {t j : ℕ} (hs : t ∈ S) (one : readers S g (some (.inr j)) = {q}) (hne : t ≠ q) :
      ¬ uses (some (.inr j)) (g t) := by
    intro used
    have mem : t ∈ readers S g (some (.inr j)) := Finset.mem_filter.mpr ⟨hs,used⟩
    exact hne (by simpa [one] using mem)
  let p := otherPin r (g a)
  let z := otherPin r (g b)
  let s := forceAt A (g q)
  let t := (otherPin A (g q)).2
  have rightRef : (otherPin A (g q)).1 = B :=
    other_ref (by simp [A,B,lt.ne]) uqA uqB
  let inner : Term ι := ((g q).1,negBy (Bool.xor s (g a).1) p,negBy (Bool.xor t (g b).1) z)
  let c := Bool.xor (g q).1 (Bool.xor s (g a).1 && Bool.xor t (g b).1)
  let outer : Term ι := (c,(r,false),(B,c))
  let val (k : ℕ) (x : ι → Bool) := if k = b then termVal x (fun k => v k x) inner else v k x
  let gg (k : ℕ) := if k = q then outer else if k = b then inner else g k
  have old {k : ℕ} (ne : k ≠ b) (x) : val k x = v k x := ite_eq_right ne
  have eqPin {p : Lit ι} (nof : p.1 ≠ B) (x : ι → Bool) :
      lit x (fun k => val k x) p = lit x (fun k => v k x) p :=
    lit_congr (fun k hk => old (fun e => nof (by simpa only [B,e] using hk)) x) (fun _ _ => rfl)
  have eqGate {g : Term ι} (nof : ¬ uses B g) (x : ι → Bool) :
      termVal x (fun k => val k x) g = termVal x (fun k => v k x) g := by
    simp only [termVal,eqPin (fun h => nof (Or.inl h)) x,eqPin (fun h => nof (Or.inr h)) x]
  have prune {k : ℕ} {p : Lit ι} (good : Prior S k p) (no : p.1 ≠ A) : Prior (S.erase a) k p :=
    fun j h => ⟨Finset.mem_erase.mpr ⟨fun e => no (by simpa only [A,e] using h),(good j h).1⟩,(good j h).2⟩
  have pruneT {k : ℕ} {gate : Term ι} (good : TermOk S k gate) (no : ¬ uses A gate) : TermOk (S.erase a) k gate :=
    ⟨prune good.1 (fun h => no (Or.inl h)),prune good.2 (fun h => no (Or.inr h))⟩
  have pinP := other_ok (ok a ha) r
  have pinZ := other_ok (ok b hb) r
  have innerOk : TermOk S b inner := ⟨fun j h => ⟨(pinP j h).1,lt_trans (pinP j h).2 lt⟩,pinZ⟩
  have noA : ¬ uses A inner := by
    rintro (h|h)
    · exact (Nat.lt_irrefl a) (pinP a h).2
    · have u := other_used r (g b)
      change z.1 = A at h
      change uses z.1 (g b) at u
      rw [h] at u
      exact off hb sa bq.ne u
  have outerOk : TermOk (S.erase a) q outer := by
    constructor
    · intro j e
      cases e
    intro j eqn
    have e : b = j := Sum.inr.inj (Option.some.inj eqn)
    subst j
    exact ⟨Finset.mem_erase.mpr ⟨lt.ne.symm,hb⟩,bq⟩
  have qeval (x : ι → Bool) : v q x = termVal x (fun k => val k x) outer := by
    have ea := (node a ha x).trans (read_view ua x _)
    have eb := (node b hb x).trans (read_view ub x _)
    have eq := (node q hq x).trans (read_view (r := A) uqA x _)
    change v a x = Bool.xor (g a).1 (Bool.xor (forceAt r (g a)) (x i) && lit x _ p) at ea
    change v b x = Bool.xor (g b).1 (Bool.xor (forceAt r (g b)) (x i) && lit x _ z) at eb
    change v q x = Bool.xor (g q).1 (Bool.xor s (v a x) && lit x _ (otherPin A (g q))) at eq
    rw [za] at ea
    rw [zb] at eb
    have ep : lit x (fun k => v k x) (otherPin A (g q)) = Bool.xor t (v b x) := by
      simp only [lit,rightRef,B,Option.elim_some,Sum.elim_inr,t]
    rw [ep,ea,eb] at eq
    rw [eq]
    change _ = Bool.xor c (Bool.xor false (x i) && Bool.xor c (val b x))
    rw [show val b x = termVal x (fun k => v k x) inner from ite_eq_left rfl]
    simp only [inner,termVal,lit_negBy,Bool.false_xor,c]
    generalize x i = d
    generalize (g q).1 = sg
    generalize (g a).1 = sa
    generalize (g b).1 = sb
    generalize lit x (fun k => v k x) p = vp
    generalize lit x (fun k => v k x) z = vz
    revert d sg sa sb vp vz
    generalize s = sx
    generalize t = tx
    revert sx tx
    decide
  have supp : Supports F (S.erase a) := by
    refine ⟨val,gg,o,?_,?_,?_,?_⟩
    · intro k hk
      have hs := Finset.mem_of_mem_erase hk
      by_cases e : k = q
      · simpa [gg,e] using outerOk
      by_cases f : k = b
      · simpa [gg,f,bq.ne] using pruneT innerOk noA
      simpa [gg,e,f] using pruneT (ok k hs) (off hs sa e)
    · intro j k h
      exact Finset.mem_erase.mpr ⟨fun e => oa j (e ▸ h),ends j k h⟩
    · intro k hk x
      have hs := Finset.mem_of_mem_erase hk
      by_cases e : k = q
      · simpa only [e,gg,ite_true,old bq.ne.symm] using qeval x
      by_cases f : k = b
      · subst k
        have noB : ¬ uses B inner := fun h => (Nat.lt_irrefl b) (uses_before innerOk h)
        simpa only [val,gg,ite_true,ite_eq_right bq.ne] using (eqGate noB x).symm
      simpa only [old f,gg,ite_eq_right e,ite_eq_right f] using (node k hs x).trans (eqGate (off hs sb e) x).symm
    · intro x j
      exact (output x j).trans (eqPin (ob j) x).symm
  exact (Nat.not_le_of_lt (Finset.card_erase_lt_of_mem ha)) (minS.2 _ supp)

theorem cut_count {ι κ : Type} [DecidableEq ι] {F : (ι → Bool) → κ → Bool} {S : Finset ℕ}
    {v : Signals ι} {g : ℕ → Term ι} {o : κ → Lit ι}
    (ok : ∀ k ∈ S, TermOk S k (g k)) (ends : ∀ j, Inside S (o j))
    (node : ∀ k ∈ S, ∀ x, v k x = termVal x (fun t => v t x) (g k))
    (output : ∀ x j, F x j = lit x (fun t => v t x) (o j))
    (i : ι) (b : Bool) (forced E : Finset ℕ)
    (hc : ∀ t ∈ forced, t ∈ readers S g (some (.inl i)) ∧ forceAt (some (.inl i)) (g t) = b)
    (hits : E ⊆ readers S g (some (.inl i)) ∪ forced.biUnion (fun t => readers S g (some (.inr t)))) :
    ∃ T, Supports (fun x => F (Function.update x i b)) T ∧ T.card + E.card ≤ S.card := by
  obtain ⟨T,supp,sub⟩ := cut_savings ok ends node output i b forced (fun t => (g t).1) (by
    intro t ht x
    obtain ⟨mem,hb⟩ := hc t ht
    obtain ⟨hs,use⟩ := Finset.mem_filter.mp mem
    exact (node t hs _).trans (forced_reader use (by simpa only [Option.elim_some,Sum.elim_inl,Function.update_self] using hb.symm)))
  have eS : E ⊆ S := by
    intro t ht
    rcases Finset.mem_union.mp (hits ht) with h | h
    · exact (Finset.mem_filter.mp h).1
    · obtain ⟨_,_,h⟩ := Finset.mem_biUnion.mp h
      exact (Finset.mem_filter.mp h).1
  have dis : Disjoint T E := Finset.disjoint_left.mpr (fun t ht he => (Finset.mem_sdiff.mp (sub ht)).2 (hits he))
  have all := Finset.card_le_card (Finset.union_subset (fun t ht => (Finset.mem_sdiff.mp (sub ht)).1) eS)
  rw [Finset.card_union_of_disjoint dis] at all
  exact ⟨T,supp,all⟩

theorem distinct_successors {A B : Finset ℕ} (ha : A.Nonempty) (hb : B.Nonempty)
    (no : ∀ q, A = {q} → B = {q} → False) : ∃ t ∈ A, ∃ z ∈ B, t ≠ z := by
  by_contra! fail
  obtain ⟨t,ht⟩ := ha
  obtain ⟨z,hz⟩ := hb
  apply no t
  · ext w
    simp only [Finset.mem_singleton]
    exact ⟨fun h => (fail w h z hz).trans (fail t ht z hz).symm,fun e => e ▸ ht⟩
  · ext w
    simp only [Finset.mem_singleton]
    exact ⟨fun h => (fail t ht w h).symm,fun e => e ▸ ((fail t ht z hz) ▸ hz)⟩

def CutBudget {ι κ : Type} [DecidableEq ι] (G : (ι → Bool) → κ → Bool) (m : ℕ) (i : ι) (b : Bool) (d : ℕ) :=
  ∃ T, Supports (fun x => G (Function.update x i b)) T ∧ T.card + d ≤ m

theorem two_step {ι κ : Type} [DecidableEq ι] {G : (ι → Bool) → κ → Bool} {S : Finset ℕ}
    (minS : Minimal G S) {v : Signals ι} {g : ℕ → Term ι} {o : κ → Lit ι}
    (ok : ∀ k ∈ S, TermOk S k (g k)) (ends : ∀ j, Inside S (o j))
    (node : ∀ k ∈ S, ∀ x, v k x = termVal x (fun t => v t x) (g k))
    (output : ∀ x j, G x j = lit x (fun t => v t x) (o j))
    (i : ι) (rich : ∀ j b y, ∃ x, x i = b ∧ G x j = y) {a b : ℕ}
    (lt : a < b) (two : readers S g (some (.inl i)) = {a,b}) :
    CutBudget G S.card i true 3 ∨ CutBudget G S.card i false 4 := by
  classical
  obtain ⟨g,ok,node,two,no⟩ := normalize_two ok node i lt two
  let r : Ref ι := some (.inl i)
  let R := readers S g r
  have eqR : R = {a,b} := two
  have ra : a ∈ R := by simp [eqR]
  have rb : b ∈ R := by simp [eqR]
  let succ (t : ℕ) := readers S g (some (.inr t))
  have hidden := (reader_forces node output i rich).2
  have has (t : ℕ) (ht : t ∈ R) : (succ t).Nonempty :=
    used_gate minS ok ends node output (Finset.mem_filter.mp ht).1 (hidden t ht)
  have outside (t : ℕ) (ht : t ∈ R) (k : ℕ) (hk : k ∈ succ t) : k ∉ R := by
    obtain ⟨ks,kr⟩ := Finset.mem_filter.mp hk
    have hlt := uses_before (ok k ks) (j := t) kr
    rw [eqR,Finset.mem_insert,Finset.mem_singleton] at ht ⊢
    rintro (rfl|rfl) <;> rcases ht with rfl | rfl <;> first | omega | exact no kr
  have sizeR : R.card = 2 := by rw [eqR,Finset.card_pair lt.ne]
  by_cases found : ∃ t ∈ R, forceAt r (g t) = true
  · left
    obtain ⟨t,ht,force⟩ := found
    obtain ⟨k,hk⟩ := has t ht
    have ne := outside t ht k hk
    obtain ⟨T,supp,budget⟩ := cut_count ok ends node output i true {t} (insert k R)
      (by simpa only [Finset.mem_singleton,forall_eq] using And.intro ht force) (by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | mem
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t,by simp,hk⟩)
        · exact Finset.mem_union_left _ mem)
    exact ⟨T,supp,by simpa [Finset.card_insert_of_notMem ne,sizeR] using budget⟩
  · right
    have force (t : ℕ) (ht : t ∈ R) : forceAt r (g t) = false := by
      cases e : forceAt r (g t)
      · rfl
      · exact False.elim (found ⟨t,ht,e⟩)
    obtain ⟨k,hk,z,hz,ne⟩ := distinct_successors (has a ra) (has b rb) (fun q h1 h2 =>
      shared_impossible minS ok ends node output i lt (Finset.mem_filter.mp ra).1 (Finset.mem_filter.mp rb).1
        (Finset.mem_filter.mp ra).2 (Finset.mem_filter.mp rb).2 (force a ra) (force b rb)
        h1 h2 (hidden a ra) (hidden b rb))
    have kz : k ∉ insert z R := by simp [ne,outside a ra k hk]
    have zr := outside b rb z hz
    obtain ⟨T,supp,budget⟩ := cut_count ok ends node output i false R (insert k (insert z R))
      (fun t ht => ⟨ht,force t ht⟩) (by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | mem
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a,ra,hk⟩)
        rcases Finset.mem_insert.mp mem with rfl | mem
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨b,rb,hz⟩)
        · exact Finset.mem_union_left _ mem)
    exact ⟨T,supp,by simpa only [Finset.card_insert_of_notMem kz,Finset.card_insert_of_notMem zr,sizeR] using budget⟩

theorem reader_step {ι κ : Type} [DecidableEq ι] {F G : (ι → Bool) → κ → Bool}
    {S : Finset ℕ} (supp : Supports G S) {D B : Set ι} {base : ι → Bool}
    (inv : Promise F G D B base) {i : ι} (hd : i ∉ D) (hb : i ∉ B)
    (rich : ∀ j b y, ∃ x, x i = b ∧ G x j = y)
    (dep : ∃ x, G (Function.update x i false) ≠ G (Function.update x i true)) :
    (∃ b H T, Supports H T ∧ T.card + 1 ≤ S.card ∧
      Promise F H D (insert i B) (Function.update base i b)) ∨
    CutBudget G S.card i true 3 ∨ CutBudget G S.card i false 4 := by
  classical
  obtain ⟨U,minU,le⟩ := get_minimal supp
  obtain ⟨v,g,o,ok,ends,node,output⟩ := minU.1
  let r : Ref ι := some (.inl i)
  let R := readers U g r
  have hidden := (reader_forces node output i rich).1
  by_cases empty : R = ∅
  · obtain ⟨z,changeAt⟩ := dep
    exfalso
    apply changeAt
    let x := Function.update z i false
    let y := Function.update z i true
    have same (j : ι) (h : j ≠ i) : x j = y j := by simp only [x,y,Function.update_of_ne h]
    have eqn := row_transfer ok node same (by intro k hk; change k ∈ R at hk; simp [empty] at hk)
    funext j
    rw [output,output]
    apply lit_congr (fun k h => eqn k (ends j k h))
    exact fun k h => same k (fun e => hidden j (e ▸ h))
  by_cases one : R.card = 1
  · obtain ⟨k,hk⟩ := Finset.card_eq_one.mp one
    obtain ⟨b,H,T,sup,sz,inv'⟩ := bypass_reader ok ends node output inv hd hb hidden hk
    exact Or.inl ⟨b,H,T,sup,sz.trans le,inv'⟩
  right
  by_cases two : R.card = 2
  · obtain ⟨a,b,ne,h⟩ := Finset.card_eq_two.mp two
    have either : CutBudget G U.card i true 3 ∨ CutBudget G U.card i false 4 := by
      rcases lt_or_gt_of_ne ne with lt | gt
      · exact two_step minU ok ends node output i rich lt h
      · exact two_step minU ok ends node output i rich gt (by simpa only [Finset.pair_comm b a] using h)
    rcases either with ⟨T,sup,sz⟩ | ⟨T,sup,sz⟩
    · exact Or.inl ⟨T,sup,sz.trans le⟩
    · exact Or.inr ⟨T,sup,sz.trans le⟩
  · left
    have pos : 0 < R.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
    obtain ⟨T,sup,sz⟩ := cut_count ok ends node output i true ∅ R (by simp) (fun _ h => Finset.mem_union_left _ h)
    exact ⟨T,sup,by omega⟩

def Carries (d : ℕ) (gs : List Gate) (f : (Fin d → Bool) → Bool) : Prop :=
  ∃ a, a < d + gs.length ∧ ∀ x, (sourceWires gs (List.ofFn x)).getD a false = f x

def Both (d : ℕ) (gs : List Gate) (f : (Fin d → Bool) → Bool) : Prop :=
  ∀ s : Bool, Carries d gs (fun x => Bool.xor s (f x))

def OpenFan (gs : List Gate) := FanInTwo (⟨gs,0⟩ : Circuit)

theorem fan_append_one {gs : List Gate} (h : OpenFan gs) (g : Gate)
    (hg : (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2) : OpenFan (gs ++ [g]) := by
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · exact h a ha
  · obtain rfl : a = g := by simpa using ha
    exact hg

theorem source_length (gs : List Gate) (w : List Bool) : (sourceWires gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [sourceWires]
  | cons g gs ih =>
    change (sourceWires gs (w ++ [_])).length = _
    rw [ih]
    simp
    omega

theorem carries_append {d gs f} (h : Carries d gs f) (g : Gate) : Carries d (gs ++ [g]) f := by
  obtain ⟨a,ha,hh⟩ := h
  refine ⟨a,by simp; omega,?_⟩
  intro x
  simp only [sourceWires,List.foldl_append,List.foldl_cons,List.foldl_nil]
  change ((sourceWires gs (List.ofFn x)) ++ [_]).getD a false = _
  rw [List.getD_append _ _ _ _ (by simpa [source_length] using ha),hh]

theorem carries_new (d : ℕ) (gs : List Gate) (g : Gate) :
    Carries d (gs ++ [g]) (fun x => g.op.eval (g.inputs.map fun a => (sourceWires gs (List.ofFn x)).getD a false)) := by
  refine ⟨d+gs.length,by simp,?_⟩
  intro x
  simp only [sourceWires,List.foldl_append,List.foldl_cons,List.foldl_nil]
  have len := source_length gs (List.ofFn x)
  rw [List.length_ofFn] at len
  change ((sourceWires gs (List.ofFn x)) ++ [_]).getD (d+gs.length) false = _
  rw [← len]
  simp

theorem input_carried (d : ℕ) (gs : List Gate) (j : Fin d) : Carries d gs (fun x => x j) := by
  refine ⟨j,by have h := j.isLt; omega,?_⟩
  intro x
  exact (getD_wiresFrom gs (List.ofFn x) j (by simp)).trans (getD_ofFn ..)

theorem negate_carried {d gs f} (h : Carries d gs f) :
    ∃ g : Gate, g.op = .not ∧ g.inputs.length ≤ 2 ∧ Both d (gs ++ [g]) f := by
  obtain ⟨a,ha,eqn⟩ := h
  let g : Gate := ⟨.not,[a]⟩
  refine ⟨g,rfl,by change 1 ≤ 2; decide,?_⟩
  intro b
  cases b
  · simpa only [Bool.false_xor] using carries_append (f := f) ⟨a,ha,eqn⟩ g
  · have he := carries_new d gs g
    change Carries d (gs ++ [g]) (fun x => !( (sourceWires gs (List.ofFn x)).getD a false)) at he
    simpa only [eqn,Bool.true_xor] using he

theorem start_bank (d : ℕ) :
    ∃ gs, OpenFan gs ∧ (gs.filter ordinaryGate).length = 0 ∧ Both d gs (fun _ => false) ∧
      ∀ j : Fin d, Both d gs (fun x => x j) := by
  classical
  have aux (A : Finset (Fin d)) :
      ∃ gs, OpenFan gs ∧ (gs.filter ordinaryGate).length = 0 ∧ Both d gs (fun _ => false) ∧
        ∀ j ∈ A, Both d gs (fun x => x j) := by
    induction A using Finset.induction_on with
    | empty =>
      let g : Gate := ⟨.not,[]⟩
      have yes : Carries d [g] (fun _ => true) := by simpa [g,GateOp.eval] using carries_new d [] g
      obtain ⟨h,op,hl,both⟩ := negate_carried yes
      refine ⟨[g] ++ [h],fan_append_one (gs := [g]) (by intro a ha; simp at ha; subst a; exact ⟨Or.inr (Or.inr rfl),Nat.zero_le _⟩) h ⟨Or.inr (Or.inr op),hl⟩,?_,?_,by simp⟩
      · simp [g,ordinaryGate,op]
      · intro s
        cases s <;> first | simpa using both true | simpa using both false
    | insert j A hj ih =>
      obtain ⟨gs,fan,sz,c,known⟩ := ih
      obtain ⟨g,op,len,now⟩ := negate_carried (input_carried d gs j)
      refine ⟨gs ++ [g],fan_append_one fan g ⟨Or.inr (Or.inr op),len⟩,?_,
        fun s => carries_append (c s) g,?_⟩
      · simpa [ordinaryGate,op] using sz
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | mem
        · exact now
        · exact fun s => carries_append (known i mem s) g
  simpa using aux Finset.univ

theorem build_bank {d : ℕ} (S : Finset ℕ) (v : Signals (Fin d)) (g : ℕ → Term (Fin d))
    (ok : ∀ k ∈ S, TermOk S k (g k))
    (node : ∀ k ∈ S, ∀ x, v k x = termVal x (fun t => v t x) (g k)) :
    ∃ gs, OpenFan gs ∧ (gs.filter ordinaryGate).length = S.card ∧ Both d gs (fun _ => false) ∧
      (∀ j : Fin d, Both d gs (fun x => x j)) ∧ ∀ k ∈ S, Both d gs (v k) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | nonempty
    · obtain ⟨gs,fa,sz,c,inp⟩ := start_bank d
      exact ⟨gs,fa,sz,c,inp,by simp⟩
    let k := S.max' nonempty
    have hk : k ∈ S := Finset.max'_mem _ _
    have maxk (t) (ht : t ∈ S) : t ≤ k := Finset.le_max' _ _ ht
    let A := S.erase k
    have prior (t : ℕ) (ht : t ∈ A) (p : Lit (Fin d)) (hp : Prior S t p) : Prior A t p := by
      intro j e
      have hj := hp j e
      have lt := lt_of_lt_of_le hj.2 (maxk t (Finset.mem_of_mem_erase ht))
      exact ⟨Finset.mem_erase.mpr ⟨lt.ne,hj.1⟩,hj.2⟩
    obtain ⟨gs,fan,sz,c,inp,prev⟩ := ih A (Finset.erase_ssubset hk)
      (fun t ht => ⟨prior t ht _ (ok t (Finset.mem_of_mem_erase ht)).1,prior t ht _ (ok t (Finset.mem_of_mem_erase ht)).2⟩)
      (fun t ht => node t (Finset.mem_of_mem_erase ht))
    have operand (p : Lit (Fin d)) (hp : Prior S k p) : Carries d gs (fun x => lit x (fun t => v t x) p) := by
      rcases p with ⟨_|(i|j),s⟩
      · exact c s
      · exact inp i s
      · have hj := hp j rfl
        exact prev j (Finset.mem_erase.mpr ⟨hj.2.ne,hj.1⟩) s
    obtain ⟨a,_,ea⟩ := operand _ (ok k hk).1
    obtain ⟨b,_,eb⟩ := operand _ (ok k hk).2
    let gate : Gate := ⟨.and,[a,b]⟩
    let f := fun x => lit x (fun j => v j x) (g k).2.1 && lit x (fun j => v j x) (g k).2.2
    have product : Carries d (gs ++ [gate]) f := by
      have he := carries_new d gs gate
      simpa only [gate,GateOp.eval,List.map_cons,List.map_nil,List.all_cons,List.all_nil,id_eq,Bool.and_true,ea,eb,f] using he
    obtain ⟨h,op,len,hboth⟩ := negate_carried product
    have liftP {f : (Fin d → Bool) → Bool} (h' : Both d gs f) : Both d ((gs ++ [gate]) ++ [h]) f :=
      fun s => carries_append (carries_append (h' s) gate) h
    refine ⟨_,fan_append_one (fan_append_one fan gate ⟨Or.inl rfl,by rfl⟩) h ⟨Or.inr (Or.inr op),len⟩,?_,liftP c,fun j => liftP (inp j),?_⟩
    · have hsz := Finset.card_erase_add_one hk
      simpa only [List.filter_append,List.filter_cons,List.filter_nil,ordinaryGate,gate,op,List.length_append,List.length_cons,List.length_nil,ite_true,ite_false,Bool.false_eq_true,Nat.zero_add,Nat.add_zero,sz,A] using hsz
    · intro j hj
      by_cases e : j = k
      · subst j
        intro s
        have eqn : (fun x => Bool.xor s (v k x)) = fun x => Bool.xor (Bool.xor s (g k).1) (f x) := by
          funext x
          rw [node k hk]
          exact (Bool.xor_assoc ..).symm
        rw [eqn]
        exact hboth _
      · exact liftP (prev j (Finset.mem_erase.mpr ⟨e,hj⟩))

theorem pin_extends {p : Pin} {w : List Bool} (h : fitsPin w.length p) (tail : List Bool) :
    pinVal (w ++ tail) p = pinVal w p := by
  rcases p with ⟨_|a,s⟩
  · rfl
  · have ha := h a rfl
    simp [pinVal,List.getElem?_append,ha]

theorem signed_gate_eq (gs : List SignedGate) (w : List Bool) (ord : ordered w.length gs)
    (k : ℕ) (hk : k < gs.length) :
    fitsPin (w.length+k) gs[k].1 ∧ fitsPin (w.length+k) gs[k].2 ∧
    (signedWires gs w).getD (w.length+k) false =
      (pinVal (signedWires gs w) gs[k].1 && pinVal (signedWires gs w) gs[k].2) := by
  induction gs generalizing w k with
  | nil => simp at hk
  | cons g gs ih =>
    let b := pinVal w g.1 && pinVal w g.2
    have len : (w ++ [b]).length = w.length+1 := by simp
    have next : ordered (w ++ [b]).length gs := len ▸ ord.2.2
    cases k with
    | zero =>
      obtain ⟨tail,ht⟩ := signed_prefix gs (w ++ [b])
      have h : signedWires (g :: gs) w = w ++ (b :: tail) := by
        simpa only [signedWires,b,List.append_assoc,List.singleton_append] using ht
      refine ⟨ord.1,ord.2.1,?_⟩
      rw [h]
      simp only [Nat.add_zero,List.getElem_cons_zero,pin_extends ord.1,pin_extends ord.2.1]
      simp [List.getD_eq_getElem?_getD,b]
    | succ k =>
      have h := ih (w ++ [b]) next k (by simpa using hk)
      simpa only [len,Nat.add_right_comm w.length 1,Nat.add_assoc,List.getElem_cons_succ,signedWires,b] using h

def sparsePin (d : ℕ) (p : Pin) : Lit (Fin d) :=
  (p.1.map (fun a => if h : a < d then .inl ⟨a,h⟩ else .inr (a-d)),p.2)

theorem sparsePin_prior {d k m : ℕ} {p : Pin} (hk : k ≤ m) (h : fitsPin (d+k) p) :
    Prior (Finset.range m) k (sparsePin d p) := by
  rcases p with ⟨_|a,s⟩
  · simp [sparsePin,Prior]
  · have lt := h a rfl
    by_cases ha : a < d
    · simp [sparsePin,Prior,ha]
    · intro j e
      have : a-d = j := by simpa [sparsePin,ha] using e
      exact ⟨Finset.mem_range.mpr (by omega),by omega⟩

theorem sparsePin_value (d : ℕ) (gs : List SignedGate) (x : Fin d → Bool) (p : Pin) :
    let w := signedWires gs (List.ofFn x)
    pinVal w p = lit x (fun k => w.getD (d+k) false) (sparsePin d p) := by
  dsimp only
  rcases p with ⟨_|a,s⟩
  · rfl
  · by_cases h : a < d
    · obtain ⟨tail,ht⟩ := signed_prefix gs (List.ofFn x)
      have hl : a < (List.ofFn x).length := by simpa using h
      simp only [pinVal,Option.elim_some,ht,List.getD_append _ _ _ _ hl,lit,sparsePin,Option.map_some,
        dite_eq_left h,Sum.elim_inl]
      simp [h]
    · simp [pinVal,lit,sparsePin,h,show d+(a-d)=a by omega]

theorem signed_support {d : ℕ} {κ : Type} (gs : List SignedGate) (ord : ordered d gs)
    (out : κ → Pin) (vo : ∀ j, fitsPin (d+gs.length) (out j)) :
    Supports (fun (x : Fin d → Bool) j => pinVal (signedWires gs (List.ofFn x)) (out j)) (Finset.range gs.length) := by
  let v (k : ℕ) (x : Fin d → Bool) := (signedWires gs (List.ofFn x)).getD (d+k) false
  let gate (k : ℕ) : Term (Fin d) :=
    if h : k < gs.length then (false,sparsePin d gs[k].1,sparsePin d gs[k].2) else (false,(none,false),(none,false))
  refine ⟨v,gate,fun j => sparsePin d (out j),?_,?_,?_,?_⟩
  · intro k hk
    have lt := Finset.mem_range.mp hk
    let w := List.replicate d false
    have len : w.length = d := by simp [w]
    have h := signed_gate_eq gs w (len ▸ ord) k lt
    rw [len] at h
    simpa only [gate,dite_eq_left lt,TermOk] using And.intro (sparsePin_prior lt.le h.1) (sparsePin_prior lt.le h.2.1)
  · intro j k h
    exact (sparsePin_prior (Nat.le_refl _) (vo j) k h).1
  · intro k hk x
    have lt := Finset.mem_range.mp hk
    have h := (signed_gate_eq gs (List.ofFn x) (by simpa using ord) k lt).2.2
    simp only [List.length_ofFn] at h
    simpa only [v,gate,dite_eq_left lt,termVal,Bool.false_xor,← sparsePin_value] using h
  · exact fun x j => sparsePin_value d gs x (out j)

def mapLit {ι η} (f : ι → η) (p : Lit ι) : Lit η := (p.1.map (Sum.map f id),p.2)

theorem support_map {ι η κ τ : Type} {F : (ι → Bool) → κ → Bool} {S : Finset ℕ}
    (h : Supports F S) (f : ι → η) (out : τ → κ) :
    Supports (fun x j => F (x ∘ f) (out j)) S := by
  obtain ⟨v,g,o,ok,ends,node,output⟩ := h
  have back (p : Lit ι) (j : ℕ) (e : (mapLit f p).1 = some (.inr j)) : p.1 = some (.inr j) := by
    rcases p with ⟨_|(k|k),s⟩ <;> simp_all [mapLit]
  have eval (x : η → Bool) (w : ℕ → Bool) (p : Lit ι) : lit x w (mapLit f p) = lit (x ∘ f) w p := by
    rcases p with ⟨_|(i|k),s⟩ <;> rfl
  refine ⟨fun k x => v k (x ∘ f),fun k => ((g k).1,mapLit f (g k).2.1,mapLit f (g k).2.2),
    fun j => mapLit f (o (out j)),?_,?_,?_,?_⟩
  · intro k hk
    exact ⟨fun j e => (ok k hk).1 j (back _ j e), fun j e => (ok k hk).2 j (back _ j e)⟩
  · exact fun j k e => ends _ k (back _ k e)
  · intro k hk x
    simpa only [termVal,eval] using node k hk (x ∘ f)
  · intro x j
    rw [eval]
    exact output _ _

theorem bank_circuit {d q : ℕ} {G : (Fin d → Bool) → Fin q → Bool} {S : Finset ℕ} (h : Supports G S) :
    ∃ (C : Circuit) (o : Fin q → ℕ), FanInTwo C ∧ C.size = S.card + PEqualNP.NotBracket.notCount C ∧
      ∀ x j, (C.wires (List.ofFn x)).getD (o j) false = G x j := by
  classical
  obtain ⟨v,g,o,ok,ends,node,output⟩ := h
  obtain ⟨gs,fan,cost,c,inp,prev⟩ := build_bank S v g ok node
  have avail (j : Fin q) : Carries d gs (fun x => G x j) := by
    have value : (fun x => G x j) = (fun x => lit x (fun k => v k x) (o j)) := funext (fun x => output x j)
    rw [value]
    rcases eqn : o j with ⟨_|(i|k),s⟩
    · exact c s
    · exact inp i s
    · exact prev k (ends j k (by rw [eqn])) s
  choose refs _ works using avail
  refine ⟨⟨gs,0⟩,refs,fan,?_,fun x j => works j x⟩
  rw [← cost]
  change gs.length = (gs.filter ordinaryGate).length + (gs.filter _).length
  have account (l : List Gate) : l.length = (l.filter ordinaryGate).length + PEqualNP.NotBracket.notCount ⟨l,0⟩ := by
    change l.length = (l.filter ordinaryGate).length + (l.filter _).length
    induction l with
    | nil => rfl
    | cons g gs ih =>
      cases h : g.op <;> simp [ordinaryGate,h] <;> omega
  exact account gs

theorem sparse_floor {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {G : (ι → Bool) → κ → Bool} {S : Finset ℕ} (supp : Supports G S) (L T : Finset ι)
    (one : ∀ t ∈ L, ∃ i x, G (Function.update x t false) i ≠ G (Function.update x t true) i)
    (affects : ∀ t ∈ T, ∃ i j : κ, i ≠ j ∧
      (∃ x, G (Function.update x t false) i ≠ G (Function.update x t true) i) ∧
      ∃ x, G (Function.update x t false) j ≠ G (Function.update x t true) j)
    (pairs : ∀ t ∈ T, ∀ u ∈ T, t ≠ u → ∃ rows : Fin 3 → ι → Bool,
       (∀ a b k, k ≠ t → k ≠ u → rows a k = rows b k) ∧ Function.Injective (fun a => G (rows a))) :
    L.card + T.card ≤ S.card + Fintype.card κ := by
  classical
  let d := Fintype.card ι
  let q := Fintype.card κ
  let e : ι ≃ Fin d := Fintype.equivFin ι
  let w : κ ≃ Fin q := Fintype.equivFin κ
  let F (x : Fin d → Bool) (j : Fin q) := G (x ∘ e) (w.symm j)
  have realize : Supports F S := support_map supp e w.symm
  obtain ⟨C,o,fan,sz,works⟩ := bank_circuit realize
  let A := T.map e.toEmbedding
  have equiv (i : Fin d) : i ∈ A ↔ e.symm i ∈ T := by
    change i ∈ T.map e.toEmbedding ↔ _
    simp
  have upd (x : ι → Bool) (i : Fin d) (b : Bool) :
      Function.update (x ∘ e.symm) i b ∘ e = Function.update x (e.symm i) b := by
    funext j
    by_cases h : e j = i
    · have he := e.symm_apply_eq.mpr h.symm
      simp [Function.comp_apply,h,he]
    · have he : j ≠ e.symm i := fun h' => h (e.eq_symm_apply.mp h')
      simp [Function.comp_apply,h,he]
  have inf (i : Fin d) (hi : i ∈ A) : ∃ a b : Fin q, a ≠ b ∧
      (∃ x, F (Function.update x i false) a ≠ F (Function.update x i true) a) ∧
      ∃ x, F (Function.update x i false) b ≠ F (Function.update x i true) b := by
    obtain ⟨a,b,ne,⟨x,hx⟩,⟨y,hy⟩⟩ := affects _ ((equiv i).mp hi)
    exact ⟨w a,w b,fun h => ne (w.injective h),
      ⟨x ∘ e.symm,by simpa only [F,upd,w.symm_apply_apply] using hx⟩,
      ⟨y ∘ e.symm,by simpa only [F,upd,w.symm_apply_apply] using hy⟩⟩
  have rhs := floor_three d q F C o fan works (L.map e.toEmbedding) A (by
    intro i hi
    have hi' : e.symm i ∈ L := by simpa using hi
    obtain ⟨j,x,diff⟩ := one _ hi'
    exact ⟨w j,x ∘ e.symm,by simpa only [F,upd,w.symm_apply_apply] using diff⟩) inf (by
      intro t ht u hu ne
      obtain ⟨rows,same,inj⟩ := pairs _ ((equiv t).mp ht) _ ((equiv u).mp hu) (fun h => ne (e.symm.injective h))
      refine ⟨fun a => rows a ∘ e.symm,?_,?_⟩
      · intro a b k kt ku
        exact same a b _ (fun h => kt (e.symm.injective h)) (fun h => ku (e.symm.injective h))
      · intro a b he
        apply inj
        funext j
        have hh := congrFun he (w j)
        simpa [F,Function.comp_assoc] using hh)
  have count : A.card = T.card := Finset.card_map ..
  change L.card + T.card ≤ S.card + q
  rw [Finset.card_map] at rhs
  omega

def partialPin {ι η} (f : ι → Option η) (p : Lit ι) : Lit η :=
  (p.1.bind (Sum.elim (fun i => (f i).map Sum.inl) (fun j => some (.inr j))),p.2)

theorem support_partial {ι η κ : Type} {F : (ι → Bool) → κ → Bool} {S : Finset ℕ}
    (net : Supports F S) (f : ι → Option η) :
    Supports (fun x j => F (fun i => (f i).elim false x) j) S := by
  obtain ⟨v,g,o,ok,ends,node,output⟩ := net
  have back (p : Lit ι) (j : ℕ) (eqn : (partialPin f p).1 = some (.inr j)) :
      p.1 = some (.inr j) := by
    rcases p with ⟨_|(i|k),s⟩
    · cases eqn
    · cases h : f i <;> simp [partialPin,h] at eqn
    · have : k = j := Sum.inr.inj (Option.some.inj eqn)
      simp [this]
  have eval (x : η → Bool) (w : ℕ → Bool) (p : Lit ι) :
      lit x w (partialPin f p) = lit (fun i => (f i).elim false x) w p := by
    rcases p with ⟨_|(i|k),s⟩
    · rfl
    · cases h : f i <;> simp [partialPin,lit,h]
    · rfl
  refine ⟨fun k x => v k (fun i => (f i).elim false x),
    fun k => ((g k).1,partialPin f (g k).2.1,partialPin f (g k).2.2),
    fun j => partialPin f (o j),?_,?_,?_,?_⟩
  · intro k hk
    exact ⟨fun j h => (ok k hk).1 j (back _ j h),fun j h => (ok k hk).2 j (back _ j h)⟩
  · exact fun j k h => ends j k (back _ k h)
  · intro k hk x
    simpa only [termVal,eval] using node k hk (fun i => (f i).elim false x)
  · intro x j
    rw [eval]
    exact output _ _

theorem support_masks {ι : Type} {q N : ℕ} {F : (ι → Bool) → Fin q → Bool}
    (net : Supports F (Finset.range N)) (mask : Fin q → ι) :
    Supports (fun x j => F x j || x (mask j)) (Finset.range (N+q)) := by
  obtain ⟨v,g,o,ok,ends,node,output⟩ := net
  let newGate (j : Fin q) : Term ι := (true,negBy true (o j),(some (.inl (mask j)),true))
  let gate (k : ℕ) := if k < N then g k else if h : k-N < q then newGate ⟨k-N,h⟩ else g k
  let val (k : ℕ) (x : ι → Bool) := if k < N then v k x else
    if h : k-N < q then F x ⟨k-N,h⟩ || x (mask ⟨k-N,h⟩) else false
  have widen {k : ℕ} {p : Lit ι} (h : Prior (Finset.range N) k p) :
      Prior (Finset.range (N+q)) k p := fun j e =>
    ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp (h j e).1; omega),(h j e).2⟩
  have eval {p : Lit ι} (inside : Inside (Finset.range N) p) (x : ι → Bool) :
      lit x (fun k => val k x) p = lit x (fun k => v k x) p :=
    lit_congr (fun k h => by simp [val,Finset.mem_range.mp (inside k h)]) (fun _ _ => rfl)
  refine ⟨val,gate,fun j => (some (.inr (N+j.val)),false),?_,?_,?_,?_⟩
  · intro k hk
    by_cases old : k < N
    · rw [show gate k = g k by simp [gate,old]]
      exact ⟨widen (ok k (Finset.mem_range.mpr old)).1,widen (ok k (Finset.mem_range.mpr old)).2⟩
    · have lt := Finset.mem_range.mp hk
      have idx : k-N < q := by omega
      simp only [gate,ite_eq_right old,dite_eq_left idx]
      constructor
      · intro j e
        have := Finset.mem_range.mp (ends ⟨k-N,idx⟩ j e)
        exact ⟨Finset.mem_range.mpr (by omega),by omega⟩
      · intro j e
        cases e
  · intro j k e
    have eqn : N+j.val = k := Sum.inr.inj (Option.some.inj e)
    exact Finset.mem_range.mpr (by have := j.isLt; omega)
  · intro k hk x
    by_cases old : k < N
    · have mem := Finset.mem_range.mpr old
      simp only [val,gate,ite_eq_left old]
      rw [node k mem x]
      unfold termVal
      rw [← eval (fun j h => ((ok k mem).1 j h).1) x,← eval (p := (g k).2.2) (fun j h => ((ok k mem).2 j h).1) x]
    · have lt := Finset.mem_range.mp hk
      have idx : k-N < q := by omega
      let j : Fin q := ⟨k-N,idx⟩
      change val k x = termVal x (fun t => val t x) (gate k)
      rw [show gate k = newGate j by simp [gate,old,idx,j]]
      change val k x = Bool.xor true (lit x _ (negBy true (o j)) && Bool.xor true (x (mask j)))
      rw [lit_negBy,eval (ends j),← output]
      change (if k < N then _ else _) = _
      simp [old,idx,j,Bool.not_and]
  · intro x j
    change _ = Bool.xor false (val (N+j.val) x)
    simp [val,j.isLt]

def Influences {ι κ : Type} [DecidableEq ι] (G : (ι → Bool) → κ → Bool) (i : ι) (e : κ) :=
  ∃ x, G (Function.update x i false) e ≠ G (Function.update x i true) e

def Separates {ι κ : Type} (G : (ι → Bool) → κ → Bool) (i j : ι) :=
  ∃ rows : Fin 3 → ι → Bool, (∀ a b k, k ≠ i → k ≠ j → rows a k = rows b k) ∧
    Function.Injective (fun a => G (rows a))

theorem sparse_floor_active {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {G : (ι → Bool) → κ → Bool} {S : Finset ℕ} (net : Supports G S)
    (A T : Finset ι) (active : Finset κ)
    (constant : ∀ e ∉ active, ∀ x y, G x e = G y e)
    (one : ∀ i ∈ A, ∃ e, Influences G i e)
    (two : ∀ i ∈ T, ∃ e f, e ≠ f ∧ Influences G i e ∧ Influences G i f)
    (pairs : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Separates G i j) :
    A.card + T.card ≤ S.card + active.card := by
  classical
  let H (x : ι → Bool) (e : active) := G x e
  have small : Supports H S := support_map net id Subtype.val
  have keep {i e} (h : Influences G i e) : e ∈ active := by
    obtain ⟨x,diff⟩ := h
    by_contra he
    exact diff (constant e he _ _)
  have bound := sparse_floor small A T (by
    intro i hi
    obtain ⟨e,h⟩ := one i hi
    exact ⟨⟨e,keep h⟩,h⟩) (by
    intro i hi
    obtain ⟨e,f,ne,he,hf⟩ := two i hi
    exact ⟨⟨e,keep he⟩,⟨f,keep hf⟩,fun h => ne (congrArg Subtype.val h),he,hf⟩) (by
    intro i hi j hj ne
    obtain ⟨rows,same,inj⟩ := pairs i hi j hj ne
    refine ⟨rows,same,fun {a b} h => inj ?_⟩
    funext e
    by_cases he : e ∈ active
    · exact congrFun h ⟨e,he⟩
    · exact constant e he _ _)
  simpa using bound

theorem weighted_floor {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {G : (ι → Bool) → κ → Bool} {S : Finset ℕ} (net : Supports G S)
    (weight : ι → ℕ) (bound : ∀ i, weight i ≤ 2)
    (live : ∀ i, 1 ≤ weight i → ∃ e, Influences G i e)
    (strong : ∀ i, 2 ≤ weight i → ∃ e f, e ≠ f ∧ Influences G i e ∧ Influences G i f)
    (pairs : ∀ i j, 2 ≤ weight i → 2 ≤ weight j → i ≠ j → Separates G i j) :
    ∑ i, weight i ≤ S.card + Fintype.card κ := by
  classical
  have floor := sparse_floor net (Finset.univ.filter fun i => 1 ≤ weight i)
    (Finset.univ.filter fun i => 2 ≤ weight i)
    (fun i hi => live i (Finset.mem_filter.mp hi).2)
    (fun i hi => strong i (Finset.mem_filter.mp hi).2)
    (fun i hi j hj => pairs i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2)
  simp only [Finset.card_filter, ← Finset.sum_add_distrib] at floor
  convert floor using 1
  apply Finset.sum_congr rfl
  intro i _
  have := bound i
  split_ifs <;> omega

section

variable {p q n : ℕ} (u v : Fin q → Fin p)

def Ends (e : Fin q) (a b : Fin p) : Prop :=
  (u e = a ∧ v e = b) ∨ (v e = a ∧ u e = b)

theorem ends_swap {e a b} (h : Ends u v e a b) : Ends u v e b a := by
  unfold Ends at *
  tauto

def incident (a : Fin p) := Finset.univ.filter (fun e : Fin q => u e = a ∨ v e = a)

def ordinaryEdges (T : Finset (Fin p)) :=
  Finset.univ.filter (fun e : Fin q => u e ∉ T ∧ v e ∉ T)

def ordinaryDegree (T : Finset (Fin p)) (a : Fin p) :=
  ((ordinaryEdges u v T).filter fun e => u e = a ∨ v e = a).card

theorem incidence_sum (L : Finset (Fin q)) (W : Finset (Fin p))
    (loopless : ∀ e, u e ≠ v e) :
    (∑ a ∈ W, (L.filter (fun e => u e = a ∨ v e = a)).card) =
      ∑ e ∈ L, ((if u e ∈ W then 1 else 0) + (if v e ∈ W then 1 else 0)) := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  have split (a : Fin p) : (if u e = a ∨ v e = a then 1 else 0 : ℕ) =
      (if a = u e then 1 else 0) + (if a = v e then 1 else 0) := by
    have := loopless e
    split_ifs <;> grind
  simp only [split, Finset.sum_add_distrib]
  simp

theorem edge_partition (T : Finset (Fin p)) (loopless : ∀ e, u e ≠ v e)
    (two : ∀ t ∈ T, (incident u v t).card = 2)
    (indep : ∀ e, ¬ (u e ∈ T ∧ v e ∈ T)) :
    (ordinaryEdges u v T).card + 2 * T.card = q := by
  have h := incidence_sum u v Finset.univ T loopless
  change (∑ t ∈ T, (incident u v t).card) = _ at h
  rw [Finset.sum_congr rfl two] at h
  have tot : (ordinaryEdges u v T).card +
      (∑ e : Fin q, ((if u e ∈ T then 1 else 0) + (if v e ∈ T then 1 else 0))) = q := by
    simp only [ordinaryEdges, Finset.card_filter, ← Finset.sum_add_distrib]
    calc
      _ = ∑ _ : Fin q, (1 : ℕ) := by
        apply Finset.sum_congr rfl
        intro e _
        have := indep e
        split_ifs <;> grind
      _ = q := by simp
  simpa [h.symm, Nat.mul_comm] using tot

theorem ordinary_degree_sum (T : Finset (Fin p)) (loopless : ∀ e, u e ≠ v e) :
    ∑ a, ordinaryDegree u v T a = 2 * (ordinaryEdges u v T).card := by
  simpa [ordinaryDegree, Nat.mul_comm] using
    incidence_sum u v (ordinaryEdges u v T) Finset.univ loopless

theorem count_identity (T : Finset (Fin p)) (loopless : ∀ e, u e ≠ v e)
    (two : ∀ t ∈ T, (incident u v t).card = 2)
    (indep : ∀ e, ¬ (u e ∈ T ∧ v e ∈ T)) :
    n * (2 * (ordinaryEdges u v T).card + 4 * T.card) - q = q * (2 * n - 1) := by
  have h := edge_partition u v T loopless two indep
  have h' : 2 * (ordinaryEdges u v T).card + 4 * T.card = 2 * q := by omega
  rw [h', Nat.mul_sub, Nat.mul_one]
  congr 1
  ring

def graphValue (x : Fin p × Fin n → Bool) (e : Fin q) :=
  (List.finRange n).any (fun i => x (u e,i) && x (v e,i))

theorem eval_edge {a b : Fin p} {e : Fin q} (edge : Ends u v e a b)
    (x : Fin p × Fin n → Bool) :
    graphValue u v x e = (List.finRange n).any (fun i => x (a,i) && x (b,i)) := by
  rcases edge with ⟨h,g⟩ | ⟨g,h⟩
  · simp [graphValue,h,g]
  · simp [graphValue,h,g,Bool.and_comm]

def mark (k : Fin n) (b : Bool) (l : Fin n) := decide (l = k) && b

theorem eval_selector {a b : Fin p} {e : Fin q} (edge : Ends u v e a b)
    {x : Fin p × Fin n → Bool} {k : Fin n} {c : Bool}
    (sel : ∀ l, x (a,l) = mark k c l) :
    graphValue u v x e = (c && x (b,k)) := by
  rw [eval_edge u v edge]
  apply Bool.eq_iff_iff.mpr
  simp [List.any_eq_true, sel, mark, and_assoc]

theorem incident_neighbor {w : Fin p} {e : Fin q} (he : e ∈ incident u v w)
    (loopless : ∀ j, u j ≠ v j) : ∃ a ≠ w, Ends u v e w a := by
  rcases (Finset.mem_filter.mp he).2 with h | h
  · exact ⟨v e, fun eq => loopless e (h.trans eq.symm), Or.inl ⟨h,rfl⟩⟩
  · exact ⟨u e, fun eq => loopless e (eq.trans h.symm), Or.inr ⟨h,rfl⟩⟩

theorem two_neighbors {w : Fin p} (two : 2 ≤ (incident u v w).card)
    (loopless : ∀ j, u j ≠ v j)
    (simple : ∀ j k, j ≠ k → ¬ (u j = u k ∧ v j = v k) ∧ ¬ (u j = v k ∧ v j = u k)) :
    ∃ e f a b, e ≠ f ∧ a ≠ w ∧ b ≠ w ∧ a ≠ b ∧ Ends u v e w a ∧ Ends u v f w b := by
  obtain ⟨e,he,f,hf,ne⟩ := Finset.one_lt_card.mp (show 1 < _ from two)
  obtain ⟨a,aw,ea⟩ := incident_neighbor u v he loopless
  obtain ⟨b,bw,fb⟩ := incident_neighbor u v hf loopless
  refine ⟨e,f,a,b,ne,aw,bw,?_,ea,fb⟩
  have := simple e f ne
  unfold Ends at ea fb
  grind

def firstBit (a : Fin 3) : Bool := decide (a ≠ 0)
def lastBit (a : Fin 3) : Bool := decide (a = 2)

end

abbrev Bit (p n : ℕ) := Fin p × Fin n
abbrev Aug (p n q : ℕ) := Bit p n ⊕ Fin q
abbrev State (p n : ℕ) := Bit p n → Fin 5

def bypass (a : Fin 5) := a = 1 ∨ a = 2
def viable (a : Fin 5) := a = 1 ∨ a = 2 ∨ a = 4
def anchor (a : Fin 5) : Bool := decide (a = 2 ∨ a = 4)
def saved (a : Fin 5) : ℕ := if a = 0 then 0 else if a = 3 then 4 else if a = 4 then 3 else 1
def branches (a : Fin 5) : ℕ := if a = 1 ∨ a = 2 then 2 else 0

theorem bit_account : ∀ a : Fin 5, saved a + branches a + (if a = 1 ∨ a = 2 ∨ a = 4 then 1 else 0) =
    (if a = 0 then 0 else 4) := by decide

section

variable {p n q : ℕ} (u v : Fin q → Fin p) (T : Finset (Fin p)) (m : Fin p → Fin p)

def targetSet (s : State p n) (k : Fin n) (w : Fin p) :=
  (T.filter fun t => s (t,k) = 1 ∨ s (t,k) = 2 ∨ s (t,k) = 4).filter fun t => m t = w

def reserve (s : State p n) (z : Bit p n) :=
  ordinaryDegree u v T z.1 + (targetSet T m s z.2 z.1).card + branches (s z)

theorem target_sum (s : State p n) (k : Fin n) :
    ∑ w, (targetSet T m s k w).card =
    ∑ t ∈ T, if s (t,k) = 1 ∨ s (t,k) = 2 ∨ s (t,k) = 4 then 1 else 0 := by
  let L := T.filter fun t => s (t,k) = 1 ∨ s (t,k) = 2 ∨ s (t,k) = 4
  have h := Finset.sum_fiberwise L m (fun _ => (1 : ℕ))
  rw [← Finset.card_filter]
  simpa [targetSet,L] using h

theorem reserve_account (s : State p n) (done : ∀ w k, s (w,k) ≠ 0 ↔ w ∈ T)
    (loopless : ∀ e, u e ≠ v e) :
    (∑ z, reserve u v T m s z) + (∑ z, saved (s z)) =
    n * (2 * (ordinaryEdges u v T).card + 4 * T.card) := by
  have per (k : Fin n) : (∑ w, (reserve u v T m s (w,k) + saved (s (w,k)))) =
      2 * (ordinaryEdges u v T).card + 4 * T.card := by
    simp only [reserve, Finset.sum_add_distrib, ordinary_degree_sum u v T loopless,target_sum]
    have attach (f : Fin p → ℕ) (hz : ∀ w, w ∉ T → f w = 0) :
        ∑ w, f w = ∑ w ∈ T, f w := Finset.sum_subset (Finset.subset_univ T)
          (fun w _ h => hz w h) |>.symm
    rw [attach (fun w => branches (s (w,k))) (by
      intro w hw; simp [show s (w,k) = 0 by simpa using mt (done w k).mp hw,branches]),
      attach (fun w => saved (s (w,k))) (by
      intro w hw; simp [show s (w,k) = 0 by simpa using mt (done w k).mp hw,saved])]
    have credit := Finset.sum_congr (s₁ := T) rfl (fun w hw =>
      (bit_account (s (w,k))).trans (ite_eq_right ((done w k).mpr hw)))
    simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at credit
    simp only [Nat.cast_id] at credit
    omega
  rw [← Finset.sum_add_distrib,Fintype.sum_prod_type,Finset.sum_comm]
  simp [per]

def augmented (x : Aug p n q → Bool) (e : Fin q) := graphValue u v (x ∘ Sum.inl) e || x (.inr e)

def kind (s : State p n) : Aug p n q → Fin 5 := Sum.elim s (fun _ => 0)
def fixed (s : State p n) : Set (Aug p n q) := {z | 3 ≤ kind s z}
def bypassed (s : State p n) : Set (Aug p n q) := {z | bypass (kind s z)}
def base (s : State p n) (z : Aug p n q) := anchor (kind s z)

def Invariant (s : State p n) (G : (Aug p n q → Bool) → Fin q → Bool) :=
  Promise (augmented u v) G (fixed s) (bypassed s) (base s)

def legalState (s : State p n) := ∀ w k, w ∉ T → s (w,k) = 0

theorem graph_seed {d : ℕ} (pos : Fin p → Fin n → Fin d)
    (inj : ∀ w w' i i', pos w i = pos w' i' → w = w' ∧ i = i')
    (C : Circuit) (o : Fin q → ℕ) (fan : FanInTwo C)
    (spec : ∀ x : Fin d → Bool, ∀ e, (C.wires (List.ofFn x)).getD (o e) false =
      (List.finRange n).any (fun i => x (pos (u e) i) && x (pos (v e) i))) :
    ∃ S, Supports (@augmented p n q u v) S ∧ S.card + PEqualNP.NotBracket.notCount C = C.size + q := by
  classical
  let layout (z : Bit p n) := pos z.1 z.2
  have embed : Function.Injective layout := fun a b h =>
    Prod.ext (inj _ _ _ _ h).1 (inj _ _ _ _ h).2
  let f (j : Fin d) : Option (Aug p n q) := (Function.partialInv layout j).map Sum.inl
  have readAt (w : Fin p) (k : Fin n) : f (pos w k) = some (.inl (w,k)) := by
    change (Function.partialInv layout (layout (w,k))).map Sum.inl = _
    rw [Function.partialInv_left embed]; rfl
  obtain ⟨gs,pins,ord,cost,bounds,he⟩ := signed_bridge d C fan
  have net := signed_support gs ord (fun e => pins (o e)) (fun e => bounds (o e))
  have renamed := support_partial net f
  have realizes : Supports (fun x : Aug p n q → Bool => graphValue u v (x ∘ Sum.inl)) (Finset.range gs.length) := by
    convert renamed using 1
    funext x e
    simp only [he,spec,readAt,Option.elim_some,graphValue,Function.comp_apply]
  exact ⟨_,support_masks realizes Sum.inr,by simp; omega⟩

end

section

variable {p n q : ℕ} {u v : Fin q → Fin p} {T : Finset (Fin p)}
  {m : Fin p → Fin p} {s : State p n}

def Adj (u v : Fin q → Fin p) (w a : Fin p) := ∃ e, Ends u v e w a

theorem adj_swap {w a : Fin p} (edge : Adj u v w a) : Adj u v a w := by
  obtain ⟨e,he⟩ := edge
  exact ⟨e,ends_swap u v he⟩

def Certificate (u v : Fin q → Fin p) (T : Finset (Fin p)) (m : Fin p → Fin p) :=
  (∀ e, u e ≠ v e) ∧
  (∀ j k, j ≠ k → ¬ (u j = u k ∧ v j = v k) ∧ ¬ (u j = v k ∧ v j = u k)) ∧
  (∀ t ∈ T, (incident u v t).card = 2) ∧
  (∀ e, ¬ (u e ∈ T ∧ v e ∈ T)) ∧
  (∀ w, w ∉ T → ordinaryDegree u v T w ≤ 2) ∧
  (∀ t ∈ T, m t ∉ T ∧ Adj u v t (m t) ∧ ordinaryDegree u v T (m t) ≤ 1) ∧
  (∀ t ∈ T, ∀ a ∈ T, m t = m a → t = a) ∧
  (∀ t ∈ T, ∀ a ∈ T, t ≠ a → Adj u v (m t) (m a) →
    Adj u v t (m a) ∨ Adj u v a (m t) ∨
    ∀ b c, Adj u v t b → b ≠ m t → Adj u v a c → c ≠ m a → b ≠ c)

theorem Certificate.selected_degree (C : Certificate u v T m) (t) (ht : t ∈ T) :
    (incident u v t).card = 2 := C.2.2.1 t ht

theorem Certificate.independent (C : Certificate u v T m) (e) :
    ¬ (u e ∈ T ∧ v e ∈ T) := C.2.2.2.1 e

theorem Certificate.reduced_degree (C : Certificate u v T m) (w) (hw : w ∉ T) :
    ordinaryDegree u v T w ≤ 2 := C.2.2.2.2.1 w hw

theorem Certificate.mate (C : Certificate u v T m) (t) (ht : t ∈ T) :
    m t ∉ T ∧ Adj u v t (m t) ∧ ordinaryDegree u v T (m t) ≤ 1 := C.2.2.2.2.2.1 t ht

theorem Certificate.unique_mate (C : Certificate u v T m) (t) (ht : t ∈ T) (a) (ha : a ∈ T) :
    m t = m a → t = a := C.2.2.2.2.2.2.1 t ht a ha

theorem Certificate.compatible (C : Certificate u v T m) (t) (ht : t ∈ T) (a) (ha : a ∈ T)
    (ne : t ≠ a) (edge : Adj u v (m t) (m a)) : Adj u v t (m a) ∨ Adj u v a (m t) ∨
    ∀ b c, Adj u v t b → b ≠ m t → Adj u v a c → c ≠ m a → b ≠ c :=
  C.2.2.2.2.2.2.2 t ht a ha ne edge

def Ordinary (u v : Fin q → Fin p) (T : Finset (Fin p)) (w a : Fin p) :=
  a ∉ T ∧ Adj u v w a

theorem adj_ne (C : Certificate u v T m) {w a} (edge : Adj u v w a) : w ≠ a := by
  obtain ⟨e,h⟩ := edge
  have := C.1 e
  unfold Ends at h
  grind

theorem outside_adj (C : Certificate u v T m) {t w} (ht : t ∈ T) (e : Adj u v t w) : w ∉ T := by
  obtain ⟨j,h⟩ := e
  have := C.independent j
  unfold Ends at h
  grind

theorem t_neighbors (C : Certificate u v T m) {t} (ht : t ∈ T) :
    ∃ a b, a ≠ b ∧ Ordinary u v T t a ∧ Ordinary u v T t b := by
  obtain ⟨e,f,a,b,_,_,_,ab,ea,fb⟩ := two_neighbors u v (C.selected_degree _ ht).ge C.1 C.2.1
  exact ⟨a,b,ab,⟨outside_adj C ht ⟨_,ea⟩,_,ea⟩,⟨outside_adj C ht ⟨_,fb⟩,_,fb⟩⟩

theorem other_neighbor (C : Certificate u v T m) {t} (ht : t ∈ T) (w : Fin p) :
    ∃ a, a ≠ w ∧ Ordinary u v T t a := by
  obtain ⟨a,b,ab,ea,eb⟩ := t_neighbors C ht
  by_cases h : a = w
  · exact ⟨b,h ▸ ab.symm,eb⟩
  · exact ⟨a,h,ea⟩

theorem degree_one {w : Fin p} (h : 1 ≤ ordinaryDegree u v T w) :
    ∃ a, Ordinary u v T w a := by
  obtain ⟨e,he⟩ := Finset.card_pos.mp (show 0 < _ from h)
  obtain ⟨ho,hinc⟩ := Finset.mem_filter.mp he
  have hh := (Finset.mem_filter.mp ho).2
  rcases hinc with hu | hv
  · exact ⟨v e,hh.2,e,Or.inl ⟨hu,rfl⟩⟩
  · exact ⟨u e,hh.1,e,Or.inr ⟨hv,rfl⟩⟩

theorem degree_two {w : Fin p} (C : Certificate u v T m) (h : 2 ≤ ordinaryDegree u v T w) :
    ∃ a b, a ≠ b ∧ Ordinary u v T w a ∧ Ordinary u v T w b := by
  obtain ⟨e,he,f,hf,ne⟩ := Finset.one_lt_card.mp (show 1 < _ from h)
  have get (j : Fin q) (hj : j ∈ (ordinaryEdges u v T).filter fun g => u g = w ∨ v g = w) :
      ∃ a, a ∉ T ∧ Ends u v j w a := by
    obtain ⟨ho,hinc⟩ := Finset.mem_filter.mp hj
    have hh := (Finset.mem_filter.mp ho).2
    rcases hinc with hu | hv
    · exact ⟨v j,hh.2,Or.inl ⟨hu,rfl⟩⟩
    · exact ⟨u j,hh.1,Or.inr ⟨hv,rfl⟩⟩
  obtain ⟨a,ha,ea⟩ := get e he
  obtain ⟨b,hb,fb⟩ := get f hf
  refine ⟨a,b,?_,⟨ha,e,ea⟩,⟨hb,f,fb⟩⟩
  have := C.2.1 e f ne
  unfold Ends at ea fb
  grind

def Matched (T : Finset (Fin p)) (m : Fin p → Fin p) (s : State p n) (w : Fin p) (k : Fin n) :=
  ∃ t ∈ T, m t = w ∧ viable (s (t,k))

theorem target_mem {w k t} :
    t ∈ targetSet T m s k w ↔ t ∈ T ∧ m t = w ∧ viable (s (t,k)) := by
  simp [targetSet,viable,and_left_comm,and_comm]

theorem target_bound (C : Certificate u v T m) (w k) : (targetSet T m s k w).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  obtain ⟨ha,ea,_⟩ := target_mem.mp ha
  obtain ⟨hb,eb,_⟩ := target_mem.mp hb
  exact C.unique_mate a ha b hb (ea.trans eb.symm)

theorem pos_target {w k} (h : 0 < (targetSet T m s k w).card) : Matched T m s w k := by
  obtain ⟨t,ht⟩ := Finset.card_pos.mp h
  exact ⟨t,target_mem.mp ht⟩

theorem at_selected (C : Certificate u v T m) {t} (ht : t ∈ T) (k : Fin n) :
    reserve u v T m s (t,k) = branches (s (t,k)) := by
  have dz : ordinaryDegree u v T t = 0 := by
    simp only [ordinaryDegree,Finset.card_eq_zero,Finset.filter_eq_empty_iff]
    intro e he inc
    have := (Finset.mem_filter.mp he).2
    grind
  have tz : (targetSet T m s k t).card = 0 := by
    by_contra! hp
    obtain ⟨a,ha,eqn,_⟩ := pos_target (Nat.pos_of_ne_zero hp)
    exact (C.mate a ha).1 (eqn.symm ▸ ht)
  simp [reserve,dz,tz]

theorem ordinary_reserve (legal : legalState T s) {w} (hw : w ∉ T) (k : Fin n) :
    reserve u v T m s (w,k) = ordinaryDegree u v T w + (targetSet T m s k w).card := by
  simp [reserve,legal w k hw,branches]

theorem reserve_bound (C : Certificate u v T m) (legal : legalState T s) (z : Bit p n) :
    reserve u v T m s z ≤ 2 := by
  rcases z with ⟨w,k⟩
  by_cases hw : w ∈ T
  · rw [at_selected C hw]
    unfold branches
    split <;> decide
  rw [ordinary_reserve legal hw]
  by_cases h : 0 < (targetSet T m s k w).card
  · obtain ⟨t,ht,rfl,_⟩ := pos_target h
    have := (C.mate t ht).2.2
    have := target_bound (s := s) C (m t) k
    omega
  · have := C.reduced_degree w hw
    omega

def StrongAt (u v : Fin q → Fin p) (T : Finset (Fin p)) (m : Fin p → Fin p)
    (s : State p n) (w : Fin p) (k : Fin n) :=
  (∃ a b, a ≠ b ∧ Ordinary u v T w a ∧ Ordinary u v T w b) ∨
  (∃ a, Ordinary u v T w a) ∧ Matched T m s w k

theorem strong_at (C : Certificate u v T m) (legal : legalState T s) {w k}
    (hw : w ∉ T) (h : 2 ≤ reserve u v T m s (w,k)) : StrongAt u v T m s w k := by
  rw [ordinary_reserve legal hw] at h
  by_cases two : 2 ≤ ordinaryDegree u v T w
  · exact Or.inl (degree_two C two)
  · have bound := target_bound (s := s) C w k
    exact Or.inr ⟨degree_one (by omega),pos_target (by omega)⟩

def Guard (u v : Fin q → Fin p) (T : Finset (Fin p)) (s : State p n)
    (x : Bit p n → Bool) (z : Bit p n) :=
  ∃ a, Ordinary u v T z.1 a ∧ x (a,z.2) = true ∧
    ∀ l, l ≠ z.2 → x (a,l) = false ∨ (x (z.1,l) = false ∧ x (z.1,l) = anchor (s (z.1,l)))

def Certified (u v : Fin q → Fin p) (T : Finset (Fin p)) (s : State p n) (x : Bit p n → Bool) :=
  (∀ z, 3 ≤ s z → x z = anchor (s z)) ∧
  (∀ z, bypass (s z) → x z ≠ anchor (s z) → Guard u v T s x z)

def plainInput (x : Bit p n → Bool) : Aug p n q → Bool := Sum.elim x (fun _ => false)

theorem correct_certified {G} (inv : Invariant u v s G) (legal : legalState T s)
    {x} (ok : Certified u v T s x) :
    G (plainInput x) = graphValue u v x := by
  let X : Aug p n q → Bool := plainInput x
  let M : Set (Aug p n q) := {i | i ∈ bypassed s ∧ X i ≠ base s i}
  have off (a : Fin p) (ha : a ∉ T) (k : Fin n) : Sum.inl (a,k) ∉ M := by
    intro h
    have bad := h.1
    simp [bypassed,kind,bypass,legal a k ha] at bad
  have mask (e : Fin q) : Sum.inr e ∉ M := by
    intro h
    have bad := h.1
    simp [bypassed,kind,bypass] at bad
  have eqn : G X = augmented u v X := by
    apply inv M (fun _ hi => hi.1) X
    · rintro (z|e) hz
      · exact ok.1 z hz
      · simp [fixed,kind] at hz
    · intro i hi hm
      by_contra h
      exact hm ⟨hi,h⟩
    · rintro y hy (z|e) hz
      · obtain ⟨a,⟨ha,e,edge⟩,on,clear⟩ := ok.2 z hz.1 hz.2
        have valAt (r : Aug p n q → Bool) (cube : Cube M X r) :
            augmented u v r e = r (.inl z) := by
          have em := cube _ (mask e)
          change r (.inr e) = false at em
          simp only [augmented,em,Bool.or_false,eval_edge u v (ends_swap u v edge)]
          apply Bool.eq_iff_iff.mpr
          simp only [List.any_eq_true,List.mem_finRange,true_and,Bool.and_eq_true,Function.comp_apply]
          have aa : ∀ k, r (.inl (a,k)) = x (a,k) := fun k => cube _ (off a ha k)
          constructor
          · rintro ⟨k,ak,tk⟩
            by_cases h : k = z.2
            · simpa [h] using tk
            · rcases clear k h with c | ⟨c,anch⟩
              · simp [aa,c] at ak
              · have stay : Sum.inl (z.1,k) ∉ M := fun h => h.2 anch
                have rzero := cube _ stay
                change r (.inl (z.1,k)) = x (z.1,k) at rzero
                simp [rzero,c] at tk
          · intro t
            exact ⟨z.2,(aa _).trans on,t⟩
        have next : Cube M X (Flip y (.inl z)) := by
          intro j hj
          have ne : j ≠ .inl z := fun h => hj (h ▸ hz)
          exact (Function.update_of_ne ne _ _).trans (hy j hj)
        intro same
        have h := congrFun same e
        rw [valAt y hy,valAt _ next] at h
        simp [Flip] at h
      · exact (mask e hz).elim
  funext e
  exact (congrFun eqn e).trans (Bool.or_false _)

end

section

variable {p n q : ℕ} {u v : Fin q → Fin p} {T : Finset (Fin p)} {s : State p n}

def point (T : Finset (Fin p)) (r h : Bit p n → Bool) (z : Bit p n) :=
  if z.1 ∈ T then h z else r z

def anchors (s : State p n) (z : Bit p n) := anchor (s z)

def patch (h : Bit p n → Bool) (z : Bit p n) (b : Bool) (i : Bit p n) :=
  if i = z then b else h i

def Permits (s : State p n) (z : Bit p n) (b : Bool) := 3 ≤ s z → b = anchor (s z)

theorem permits_viable {z : Bit p n} (h : viable (s z)) : Permits s z true := by
  unfold Permits
  rcases h with h | h | h <;> rw [h] <;> decide

theorem permits_free {z : Bit p n} (h : s z < 3) (b : Bool) : Permits s z b := fun k => False.elim (by omega)

theorem legal_point {r h : Bit p n → Bool} (legal : legalState T s)
    (perm : ∀ z, z.1 ∈ T → Permits s z (h z))
    (guard : ∀ z, z.1 ∈ T → bypass (s z) → h z ≠ anchor (s z) → Guard u v T s (point T r h) z) :
    Certified u v T s (point T r h) := by
  constructor
  · rintro ⟨w,k⟩ hk
    by_cases ht : w ∈ T
    · simpa [point,ht] using perm (w,k) ht hk
    · rw [legal w k ht] at hk
      exact False.elim ((by decide : ¬ (3 : Fin 5) ≤ 0) hk)
  · rintro ⟨w,k⟩ byp moved
    by_cases ht : w ∈ T
    · exact guard _ ht byp (by simpa [point,ht] using moved)
    · simp [legal w k ht,bypass] at byp

theorem cert_anchor (legal : legalState T s) (r : Bit p n → Bool) :
    Certified u v T s (point T r (anchors s)) :=
  legal_point legal (fun _ _ _ => rfl) (fun _ _ _ h => (h rfl).elim)

theorem cert_one (legal : legalState T s) (r : Bit p n → Bool) (i : Bit p n) (b : Bool)
    (permit : Permits s i b)
    (g : b ≠ anchor (s i) → Guard u v T s (point T r (patch (anchors s) i b)) i) :
    Certified u v T s (point T r (patch (anchors s) i b)) := by
  apply legal_point legal
  · intro z _ hz
    by_cases h : z = i
    · simpa [patch,h] using permit (h ▸ hz)
    · simp [patch,h,anchors]
  · intro z _ _ moved
    by_cases h : z = i
    · subst z
      exact g (by simpa [patch] using moved)
    · simp [patch,h,anchors] at moved

theorem cert_two (legal : legalState T s) (r : Bit p n → Bool) (i j : Bit p n) (a b : Bool)
    (ne : i ≠ j) (pa : Permits s i a) (pb : Permits s j b)
    (ga : Guard u v T s (point T r (patch (patch (anchors s) i a) j b)) i)
    (gb : Guard u v T s (point T r (patch (patch (anchors s) i a) j b)) j) :
    Certified u v T s (point T r (patch (patch (anchors s) i a) j b)) := by
  apply legal_point legal
  · intro z _ hz
    by_cases h : z = j
    · simpa [patch,h] using pb (h ▸ hz)
    · by_cases h' : z = i
      · subst z; simpa [patch,ne] using pa hz
      · simp [patch,h,h',anchors]
  · intro z _ _ moved
    by_cases h : z = j
    · exact h ▸ gb
    · by_cases h' : z = i
      · exact h' ▸ ga
      · simp [patch,h,h',anchors] at moved

theorem unit_guard {x : Bit p n → Bool} {a t : Fin p} {k : Fin n}
    (adj : Ordinary u v T t a) (sel : ∀ l, x (a,l) = mark k true l) :
    Guard u v T s x (t,k) :=
  ⟨a,adj,by simp [sel,mark],fun l hl => Or.inl (by simp [sel,mark,hl])⟩

def Respects (u v : Fin q → Fin p) (T : Finset (Fin p)) (s : State p n)
    (F : (Bit p n → Bool) → Fin q → Bool) :=
  ∀ x, Certified u v T s x → F x = graphValue u v x

theorem display_rows {ι κ : Type} [DecidableEq ι] {F : (ι → Bool) → κ → Bool}
    {rows : Bool → ι → Bool} {z : ι} {e : κ} (atZ : ∀ b, rows b z = b)
    (same : ∀ b i, i ≠ z → rows b i = rows false i) (obs : ∀ b, F (rows b) e = b) :
    Influences F z e := by
  refine ⟨rows false,?_⟩
  have atRow (b : Bool) : Function.update (rows false) z b = rows b := by
    funext i
    by_cases h : i = z
    · simp [h,atZ]
    · rw [Function.update_of_ne h,same b i h]
  rw [atRow,atRow,obs,obs]
  decide

theorem distinct_edges {t a b : Fin p} {e f : Fin q} (ea : Ends u v e t a)
    (fb : Ends u v f t b) (ne : a ≠ b) : e ≠ f := by
  unfold Ends at ea fb
  grind

theorem ordinary_display {F : (Bit p n → Bool) → Fin q → Bool}
    (resp : Respects u v T s F) (legal : legalState T s)
    {w a : Fin p} {e : Fin q} (hw : w ∉ T) (ha : a ∉ T) (ne : a ≠ w)
    (edge : Ends u v e w a) (k : Fin n) : Influences F (w,k) e := by
  let r (b : Bool) (z : Bit p n) := if z = (w,k) then b else decide (z = (a,k))
  let rows b := point T (r b) (anchors s)
  apply display_rows (rows := rows)
  · intro b; simp [rows,point,r,hw]
  · intro b i hi; simp [rows,point,r,hi]
  · intro b
    rw [congrFun (resp _ (cert_anchor legal _)) e,
      eval_selector u v (ends_swap u v edge) (k := k) (c := true) (by intro l; simp [point,r,ha,ne,mark])]
    simp [point,r,hw]

theorem selected_display {F : (Bit p n → Bool) → Fin q → Bool}
    (resp : Respects u v T s F) (legal : legalState T s)
    {t a : Fin p} {e : Fin q} (ht : t ∈ T) (ha : a ∉ T)
    (edge : Ends u v e t a) (k : Fin n) (free : s (t,k) < 3) : Influences F (t,k) e := by
  let r (z : Bit p n) := mark k true z.2
  let rows b := point T r (patch (anchors s) (t,k) b)
  have sel (b l) : rows b (a,l) = mark k true l := by simp [rows,point,ha,r]
  apply display_rows (rows := rows)
  · intro b; simp [rows,point,patch,ht]
  · intro b i hi; simp [rows,point,patch,hi]
  · intro b
    have cert : Certified u v T s (rows b) := cert_one legal _ _ _ (permits_free free b)
      (fun _ => unit_guard ⟨ha,e,edge⟩ (sel b))
    rw [congrFun (resp _ cert) e,eval_selector u v (ends_swap u v edge) (sel b)]
    simp [rows,point,patch,ht]

theorem matched_display {F : (Bit p n → Bool) → Fin q → Bool}
    (resp : Respects u v T s F) (legal : legalState T s)
    {w t z : Fin p} {e : Fin q} (hw : w ∉ T) (ht : t ∈ T) (zw : z ≠ w)
    (edge : Ends u v e w t) (guard : Ordinary u v T t z) (k : Fin n)
    (vi : viable (s (t,k))) : Influences F (w,k) e := by
  let r (b : Bool) (i : Bit p n) := if i.1 = w then mark k b i.2 else mark k true i.2
  let rows b := point T (r b) (patch (anchors s) (t,k) true)
  have sel (b l) : rows b (z,l) = mark k true l := by simp [rows,r,point,guard.1,zw]
  apply display_rows (rows := rows)
  · intro b; simp [rows,point,r,hw,mark]
  · rintro b ⟨i,l⟩ h
    by_cases iw : i = w
    · subst i
      have lk : l ≠ k := fun h' => h (Prod.ext rfl h')
      simp [rows,point,r,hw,mark,lk]
    · simp [rows,point,r,iw]
  · intro b
    have cert : Certified u v T s (rows b) := cert_one legal _ _ _ (permits_viable vi)
      (fun _ => unit_guard guard (sel b))
    rw [congrFun (resp _ cert) e,eval_selector u v edge (k := k) (c := b)
      (by intro l; simp [rows,point,hw,r])]
    simp [rows,point,ht,patch]

end

section

variable {p n q : ℕ} {u v : Fin q → Fin p} {T : Finset (Fin p)} {s : State p n}
  {F : (Bit p n → Bool) → Fin q → Bool}

theorem eval_at_two {w a : Fin p} {e : Fin q} (edge : Ends u v e w a)
    (x : Bit p n → Bool) (k l : Fin n)
    (clear : ∀ i, i ≠ k → i ≠ l → x (w,i) = false) :
    graphValue u v x e = ((x (w,k) && x (a,k)) || (x (w,l) && x (a,l))) := by
  rw [eval_edge u v edge]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,List.mem_finRange,true_and,Bool.and_eq_true,Bool.or_eq_true]
  constructor
  · rintro ⟨j,hw,ha⟩
    by_cases jk : j = k
    · subst j; exact Or.inl ⟨hw,ha⟩
    by_cases jl : j = l
    · subst j; exact Or.inr ⟨hw,ha⟩
    simp [clear j jk jl] at hw
  · rintro (h|h)
    · exact ⟨k,h⟩
    · exact ⟨l,h⟩

theorem three_inj {α : Type} (f : Fin 3 → α) (h01 : f 0 ≠ f 1)
    (h02 : f 0 ≠ f 2) (h12 : f 1 ≠ f 2) : Function.Injective f := by
  intro i j eqn
  fin_cases i <;> fin_cases j <;> first | rfl | exact (h01 eqn).elim | exact (h01 eqn.symm).elim | exact (h02 eqn).elim | exact (h02 eqn.symm).elim | exact (h12 eqn).elim | exact (h12 eqn.symm).elim

theorem separate_rows (resp : Respects u v T s F) {x y : Bit p n}
    (rows : Fin 3 → Bit p n → Bool) (same : ∀ a b z, z ≠ x → z ≠ y → rows a z = rows b z)
    (cert : ∀ j, Certified u v T s (rows j)) (e f : Fin q)
    (h01 : graphValue u v (rows 0) e ≠ graphValue u v (rows 1) e)
    (h02 : graphValue u v (rows 0) f ≠ graphValue u v (rows 2) f)
    (h12 : graphValue u v (rows 1) f ≠ graphValue u v (rows 2) f) : Separates F x y := by
  refine ⟨rows,same,three_inj _ ?_ ?_ ?_⟩
  · intro h; exact h01 (congrFun ((resp _ (cert 0)).symm.trans (h.trans (resp _ (cert 1)))) e)
  · intro h; exact h02 (congrFun ((resp _ (cert 0)).symm.trans (h.trans (resp _ (cert 2)))) f)
  · intro h; exact h12 (congrFun ((resp _ (cert 1)).symm.trans (h.trans (resp _ (cert 2)))) f)

theorem separates_swap {ι κ : Type} {H : (ι → Bool) → κ → Bool} {x y : ι}
    (h : Separates H x y) : Separates H y x := by
  obtain ⟨rows,same,inj⟩ := h
  exact ⟨rows,fun a b k hy hx => same a b k hx hy,inj⟩

theorem two_selected (resp : Respects u v T s F) (legal : legalState T s)
    {a b t d : Fin p} {k l : Fin n} (ha : a ∉ T) (hb : b ∉ T) (ht : t ∈ T) (hd : d ∈ T)
    (hab : a ≠ b) (edge1 : Adj u v a t) (edge2 : Adj u v b d)
    (hne : (t,k) ≠ (d,l)) (ft : s (t,k) < 3) (fd : s (d,l) < 3) :
    Separates F (t,k) (d,l) := by
  have hba := hab.symm
  let initialRow (slot : Bit p n) := decide (slot = (a,k) ∨ slot = (b,l))
  let rows (j : Fin 3) := point T initialRow (patch (patch (anchors s) (t,k) (firstBit j)) (d,l) (lastBit j))
  have same (iRow jRow : Fin 3) (slot : Bit p n) (hx : slot ≠ (t,k)) (hy : slot ≠ (d,l)) : rows iRow slot = rows jRow slot := by
    simp [rows,point,patch,hx,hy]
  have cert (j : Fin 3) : Certified u v T s (rows j) := by
    apply cert_two legal _ _ _ _ _ hne (permits_free ft _) (permits_free fd _)
    · apply unit_guard ⟨ha,adj_swap edge1⟩
      intro i; simp [point,initialRow,hab,ha,mark]
    · apply unit_guard ⟨hb,adj_swap edge2⟩
      intro i; simp [point,initialRow,hba,hb,mark]
  obtain ⟨e,he⟩ := edge1
  have left (j : Fin 3) := eval_at_two he (rows j) k l (by
    intro i hik hil
    simp [rows,point,ha,initialRow,hik,hil])
  obtain ⟨f,hf⟩ := edge2
  have right (j : Fin 3) := eval_at_two hf (rows j) k l (by
    intro i hik hil
    simp [rows,point,hb,initialRow,hik,hil])
  apply separate_rows resp rows same cert e f
  · rw [left,left]
    by_cases hIdx : k = l <;>
    by_cases hVert : t = d <;>
    simp [rows,point,patch,initialRow,anchors,firstBit,lastBit, *] <;> grind
  · rw [right,right]
    by_cases hIdx : k = l <;>
    by_cases hVert : t = d <;>
    simp [rows,point,patch,initialRow,anchors,firstBit,lastBit, *]
  · rw [right,right]
    by_cases hIdx : k = l <;>
    by_cases hVert : t = d <;>
    simp [rows,point,patch,initialRow,anchors,firstBit,lastBit, *]

theorem mixed_outer (resp : Respects u v T s F) (legal : legalState T s)
    {a w b t : Fin p} {k l : Fin n} (ha : a ∉ T) (hw : w ∉ T) (hb : b ∉ T) (ht : t ∈ T)
    (haw : a ≠ w) (hbw : b ≠ w) (edge1 : Adj u v a t) (edge2 : Adj u v w b)
    (compatible : a ≠ b ∨ k = l) (ft : s (t,k) < 3) :
    Separates F (t,k) (w,l) := by
  have hwa := haw.symm
  have hwb := hbw.symm
  let initialRow (slot : Bit p n) := decide (slot = (a,k) ∨ slot = (b,l))
  let rows (j : Fin 3) := point T (patch initialRow (w,l) (lastBit j)) (patch (anchors s) (t,k) (firstBit j))
  have same (iRow jRow : Fin 3) (slot : Bit p n) (hx : slot ≠ (t,k)) (hy : slot ≠ (w,l)) : rows iRow slot = rows jRow slot := by
    simp [rows,point,patch,hx,hy]
  have cert (j : Fin 3) : Certified u v T s (rows j) := by
    apply cert_one legal _ _ _ (permits_free ft _)
    intro _
    apply unit_guard ⟨ha,adj_swap edge1⟩
    intro i
    rcases compatible with hab | hkl
    · simp [point,ha,patch,initialRow,haw,hab,mark]
    · subst l; simp [point,ha,patch,initialRow,haw,mark]
  obtain ⟨e,he⟩ := edge1
  have left (j : Fin 3) := eval_at_two he (rows j) k l (by
    intro i hik hil
    simp [rows,point,ha,patch,initialRow,hik,hil])
  obtain ⟨f,hf⟩ := edge2
  have right (j : Fin 3) := eval_at_two hf (rows j) k l (by
    intro i hik hil
    simp [rows,point,hw,patch,initialRow,hik,hil])
  apply separate_rows resp rows same cert e f
  · rw [left,left]
    rcases compatible with hab | hkl <;>
    by_cases hIdx : k = l <;>
    simp [rows,point,patch,initialRow,anchors,firstBit,lastBit, *]; grind
  · rw [right,right]
    rcases compatible with hab | hkl <;>
    by_cases hIdx : k = l <;>
    simp [rows,point,patch,initialRow,firstBit,lastBit, *]
  · rw [right,right]
    rcases compatible with hab | hkl <;>
    by_cases hIdx : k = l <;>
    simp [rows,point,patch,initialRow,firstBit,lastBit, *]

theorem mixed_incident (resp : Respects u v T s F) (legal : legalState T s)
    {w a t : Fin p} {k l : Fin n} (hw : w ∉ T) (ha : a ∉ T) (ht : t ∈ T)
    (haw : a ≠ w) (hkl : k ≠ l) (edge1 : Adj u v w t) (edge2 : Adj u v a w)
    (ft : s (t,k) < 3) :
    Separates F (t,k) (w,l) := by
  have hwa := haw.symm
  have hlk := hkl.symm
  let initialRow (slot : Bit p n) := decide (slot = (w,k) ∨ slot = (a,l))
  let rows (j : Fin 3) := point T (patch initialRow (w,l) (lastBit j)) (patch (anchors s) (t,k) (if j = 2 then anchor (s (t,k)) else firstBit j))
  have same (iRow jRow : Fin 3) (slot : Bit p n) (hx : slot ≠ (t,k)) (hy : slot ≠ (w,l)) : rows iRow slot = rows jRow slot := by
    simp [rows,point,patch,hx,hy]
  have cert (j : Fin 3) : Certified u v T s (rows j) := by
    apply cert_one legal _ _ _ (permits_free ft _)
    intro moved
    have hj : j ≠ 2 := fun h => moved (by simp [h])
    apply unit_guard ⟨hw,adj_swap edge1⟩
    intro i
    simp [point,hw,patch,initialRow,hwa,lastBit,hj,mark]
    by_cases hi : i = l <;> simp [hi,hlk]
  obtain ⟨e,he⟩ := edge1
  have left (j : Fin 3) := eval_at_two he (rows j) k l (by
    intro i hik hil
    simp [rows,point,hw,patch,initialRow,hik,hil])
  obtain ⟨f,hf⟩ := edge2
  have right (j : Fin 3) := eval_at_two hf (rows j) k l (by
    intro i hik hil
    simp [rows,point,ha,patch,initialRow,hik,hil])
  apply separate_rows resp rows same cert e f
  · rw [left,left]
    simp [rows,point,patch,initialRow,anchors,firstBit,lastBit, *]
  · rw [right,right]
    simp [rows,point,patch,initialRow,firstBit,lastBit, *]
  · rw [right,right]
    simp [rows,point,patch,initialRow,firstBit,lastBit, *]

theorem ordinary_outer (resp : Respects u v T s F) (legal : legalState T s)
    {w z a b : Fin p} {k l : Fin n} (hw : w ∉ T) (hz : z ∉ T) (ha : a ∉ T) (hb : b ∉ T)
    (hwz : w ≠ z) (haw : a ≠ w) (haz : a ≠ z) (hbw : b ≠ w) (hbz : b ≠ z) (edge1 : Adj u v w a) (edge2 : Adj u v z b) :
    Separates F (w,k) (z,l) := by
  have hzw := hwz.symm
  have hwa := haw.symm
  have hza := haz.symm
  have hwb := hbw.symm
  have hzb := hbz.symm
  let initialRow (slot : Bit p n) := decide (slot = (a,k) ∨ slot = (b,l))
  let rows (j : Fin 3) := point T (patch (patch initialRow (w,k) (firstBit j)) (z,l) (lastBit j)) (anchors s)
  have same (iRow jRow : Fin 3) (slot : Bit p n) (hx : slot ≠ (w,k)) (hy : slot ≠ (z,l)) : rows iRow slot = rows jRow slot := by
    simp [rows,point,patch,hx,hy]
  have cert (j : Fin 3) : Certified u v T s (rows j) := by
    exact cert_anchor legal _
  obtain ⟨e,he⟩ := edge1
  have left (j : Fin 3) := eval_at_two he (rows j) k l (by
    intro i hik hil
    simp [rows,point,hw,patch,initialRow,hik,hil])
  obtain ⟨f,hf⟩ := edge2
  have right (j : Fin 3) := eval_at_two hf (rows j) k l (by
    intro i hik hil
    simp [rows,point,hz,patch,initialRow,hik,hil])
  apply separate_rows resp rows same cert e f
  · rw [left,left]
    by_cases hIdx : k = l <;>
    simp [rows,point,patch,initialRow,firstBit,lastBit, *]
  · rw [right,right]
    by_cases hIdx : k = l <;>
    simp [rows,point,patch,initialRow,firstBit,lastBit, *]
  · rw [right,right]
    by_cases hIdx : k = l <;>
    simp [rows,point,patch,initialRow,firstBit,lastBit, *]

theorem ordinary_same_two (resp : Respects u v T s F) (legal : legalState T s)
    {w a b : Fin p} {k l : Fin n} (hw : w ∉ T) (ha : a ∉ T) (hb : b ∉ T)
    (hwa : w ≠ a) (hwb : w ≠ b) (hab : a ≠ b) (hkl : k ≠ l) (edge1 : Adj u v a w) (edge2 : Adj u v b w) :
    Separates F (w,k) (w,l) := by
  have haw := hwa.symm
  have hbw := hwb.symm
  have hba := hab.symm
  have hlk := hkl.symm
  let initialRow (slot : Bit p n) := decide (slot = (a,k) ∨ slot = (b,l))
  let rows (j : Fin 3) := point T (patch (patch initialRow (w,k) (firstBit j)) (w,l) (lastBit j)) (anchors s)
  have same (iRow jRow : Fin 3) (slot : Bit p n) (hx : slot ≠ (w,k)) (hy : slot ≠ (w,l)) : rows iRow slot = rows jRow slot := by
    simp [rows,point,patch,hx,hy]
  have cert (j : Fin 3) : Certified u v T s (rows j) := by
    exact cert_anchor legal _
  obtain ⟨e,he⟩ := edge1
  have left (j : Fin 3) := eval_at_two he (rows j) k l (by
    intro i hik hil
    simp [rows,point,ha,patch,initialRow,hik,hil])
  obtain ⟨f,hf⟩ := edge2
  have right (j : Fin 3) := eval_at_two hf (rows j) k l (by
    intro i hik hil
    simp [rows,point,hb,patch,initialRow,hik,hil])
  apply separate_rows resp rows same cert e f
  · rw [left,left]
    simp [rows,point,patch,initialRow,firstBit,lastBit, *]
  · rw [right,right]
    simp [rows,point,patch,initialRow,firstBit,lastBit, *]
  · rw [right,right]
    simp [rows,point,patch,initialRow,firstBit,lastBit, *]

theorem same_anchor_on (resp : Respects u v T s F) (legal : legalState T s)
    {w a t : Fin p} {k l : Fin n} (hw : w ∉ T) (ha : a ∉ T) (ht : t ∈ T)
    (hwa : w ≠ a) (hkl : k ≠ l) (edge1 : Adj u v w t) (edge2 : Adj u v a w)
    (on : anchor (s (t,k)) = true) :
    Separates F (w,k) (w,l) := by
  have haw := hwa.symm
  have hlk := hkl.symm
  let initialRow (slot : Bit p n) := decide (slot = (a,l))
  let rows (j : Fin 3) := point T (patch (patch initialRow (w,k) (firstBit j)) (w,l) (lastBit j)) (anchors s)
  have same (iRow jRow : Fin 3) (slot : Bit p n) (hx : slot ≠ (w,k)) (hy : slot ≠ (w,l)) : rows iRow slot = rows jRow slot := by
    simp [rows,point,patch,hx,hy]
  have cert (j : Fin 3) : Certified u v T s (rows j) := by
    exact cert_anchor legal _
  obtain ⟨e,he⟩ := edge1
  have left (j : Fin 3) := eval_at_two he (rows j) k l (by
    intro i hik hil
    simp [rows,point,hw,patch,initialRow,hik,hil])
  obtain ⟨f,hf⟩ := edge2
  have right (j : Fin 3) := eval_at_two hf (rows j) k l (by
    intro i hik hil
    simp [rows,point,ha,patch,initialRow,hik,hil])
  apply separate_rows resp rows same cert e f
  · rw [left,left]
    simp [rows,point,patch,initialRow,anchors,firstBit,lastBit, *]
  · rw [right,right]
    simp [rows,point,patch,initialRow,firstBit,lastBit, *]
  · rw [right,right]
    simp [rows,point,patch,initialRow,firstBit,lastBit, *]

theorem same_anchor_off (resp : Respects u v T s F) (legal : legalState T s)
    {w a b t : Fin p} {k l : Fin n} (hw : w ∉ T) (ha : a ∉ T) (hb : b ∉ T) (ht : t ∈ T)
    (hwa : w ≠ a) (hwb : w ≠ b) (hkl : k ≠ l) (edge1 : Adj u v w a) (edge2 : Adj u v w t) (edge3 : Adj u v b t)
    (zero : anchor (s (t,l)) = false) (vt : viable (s (t,k))) :
    Separates F (w,k) (w,l) := by
  have haw := hwa.symm
  have hbw := hwb.symm
  have hlk := hkl.symm
  let initialRow (slot : Bit p n) := decide (slot = (a,k) ∨ slot = (a,l) ∨ slot = (b,k))
  let rows (j : Fin 3) := point T (patch (patch initialRow (w,k) (lastBit j)) (w,l) (firstBit j)) (patch (anchors s) (t,k) (true))
  have same (iRow jRow : Fin 3) (slot : Bit p n) (hx : slot ≠ (w,k)) (hy : slot ≠ (w,l)) : rows iRow slot = rows jRow slot := by
    simp [rows,point,patch,hx,hy]
  have cert (j : Fin 3) : Certified u v T s (rows j) := by
    apply cert_one legal _ _ _ (permits_viable vt)
    intro _
    refine ⟨b,⟨hb,adj_swap edge3⟩,?_,?_⟩
    · simp [point,patch,hb,hbw,initialRow]
    · intro i hik
      by_cases hil : i = l
      · subst i; right; simp [point,ht,patch,hlk,anchors,zero]
      · left; simp [point,hb,patch,hbw,initialRow,hik,hil]
  obtain ⟨e,he⟩ := edge1
  have left (j : Fin 3) := eval_at_two he (rows j) k l (by
    intro i hik hil
    simp [rows,point,hw,patch,initialRow,hik,hil])
  obtain ⟨f,hf⟩ := edge2
  have right (j : Fin 3) := eval_at_two hf (rows j) k l (by
    intro i hik hil
    simp [rows,point,hw,patch,initialRow,hik,hil])
  apply separate_rows resp rows same cert e f
  · rw [left,left]
    simp [rows,point,patch,initialRow,firstBit,lastBit, *]
  · rw [right,right]
    simp [rows,point,patch,initialRow,anchors,firstBit,lastBit, *]
  · rw [right,right]
    simp [rows,point,patch,initialRow,anchors,firstBit,lastBit, *]

theorem adjacent_other (resp : Respects u v T s F) (legal : legalState T s)
    {w z a : Fin p} {k l : Fin n} (hw : w ∉ T) (hz : z ∉ T) (ha : a ∉ T)
    (hwz : w ≠ z) (haw : a ≠ w) (haz : a ≠ z) (hkl : k ≠ l) (edge1 : Adj u v a w) (edge2 : Adj u v w z) :
    Separates F (w,k) (z,l) := by
  have hzw := hwz.symm
  have hwa := haw.symm
  have hza := haz.symm
  have hlk := hkl.symm
  let initialRow (slot : Bit p n) := decide (slot = (a,k) ∨ slot = (w,l))
  let rows (j : Fin 3) := point T (patch (patch initialRow (w,k) (firstBit j)) (z,l) (lastBit j)) (anchors s)
  have same (iRow jRow : Fin 3) (slot : Bit p n) (hx : slot ≠ (w,k)) (hy : slot ≠ (z,l)) : rows iRow slot = rows jRow slot := by
    simp [rows,point,patch,hx,hy]
  have cert (j : Fin 3) : Certified u v T s (rows j) := by
    exact cert_anchor legal _
  obtain ⟨e,he⟩ := edge1
  have left (j : Fin 3) := eval_at_two he (rows j) k l (by
    intro i hik hil
    simp [rows,point,ha,patch,initialRow,hik,hil])
  obtain ⟨f,hf⟩ := edge2
  have right (j : Fin 3) := eval_at_two hf (rows j) k l (by
    intro i hik hil
    simp [rows,point,hw,patch,initialRow,hik,hil])
  apply separate_rows resp rows same cert e f
  · rw [left,left]
    simp [rows,point,patch,initialRow,firstBit,lastBit, *]
  · rw [right,right]
    simp [rows,point,patch,initialRow,firstBit,lastBit, *]
  · rw [right,right]
    simp [rows,point,patch,initialRow,firstBit,lastBit, *]

theorem adjacent_ordinary_one (resp : Respects u v T s F) (legal : legalState T s)
    {w z a : Fin p} {k : Fin n} (hw : w ∉ T) (hz : z ∉ T) (ha : a ∉ T)
    (hwz : w ≠ z) (haw : a ≠ w) (haz : a ≠ z) (edge1 : Adj u v a w) (edge2 : Adj u v w z) :
    Separates F (w,k) (z,k) := by
  have hzw := hwz.symm
  have hwa := haw.symm
  have hza := haz.symm
  let initialRow (slot : Bit p n) := decide (slot = (a,k))
  let rows (j : Fin 3) := point T (patch (patch initialRow (w,k) (firstBit j)) (z,k) (decide (j ≠ 1))) (anchors s)
  have same (iRow jRow : Fin 3) (slot : Bit p n) (hx : slot ≠ (w,k)) (hy : slot ≠ (z,k)) : rows iRow slot = rows jRow slot := by
    simp [rows,point,patch,hx,hy]
  have cert (j : Fin 3) : Certified u v T s (rows j) := by
    exact cert_anchor legal _
  obtain ⟨e,he⟩ := edge1
  have left (j : Fin 3) := eval_at_two he (rows j) k k (by
    intro i hik hil
    simp [rows,point,ha,patch,initialRow,hik])
  obtain ⟨f,hf⟩ := edge2
  have right (j : Fin 3) := eval_at_two hf (rows j) k k (by
    intro i hik hil
    simp [rows,point,hw,patch,initialRow,hik])
  apply separate_rows resp rows same cert e f
  · rw [left,left]
    simp [rows,point,patch,initialRow,firstBit, *]
  · rw [right,right]
    simp [rows,point,patch,initialRow,firstBit, *]
  · rw [right,right]
    simp [rows,point,patch,initialRow,firstBit, *]

theorem adjacent_one_index (resp : Respects u v T s F) (legal : legalState T s)
    {w z a t : Fin p} {k : Fin n} (hw : w ∉ T) (hz : z ∉ T) (ha : a ∉ T) (ht : t ∈ T)
    (hwz : w ≠ z) (haw : a ≠ w) (edge1 : Adj u v w t) (edge2 : Adj u v w z) (edge3 : Adj u v a t)
    (vt : viable (s (t,k))) :
    Separates F (w,k) (z,k) := by
  have hzw := hwz.symm
  have hwa := haw.symm
  let initialRow (slot : Bit p n) := decide (slot = (a,k))
  let rows (j : Fin 3) := point T (patch (patch initialRow (w,k) (firstBit j)) (z,k) (decide (j ≠ 1))) (patch (anchors s) (t,k) (true))
  have same (iRow jRow : Fin 3) (slot : Bit p n) (hx : slot ≠ (w,k)) (hy : slot ≠ (z,k)) : rows iRow slot = rows jRow slot := by
    simp [rows,point,patch,hx,hy]
  have cert (j : Fin 3) : Certified u v T s (rows j) := by
    apply cert_one legal _ _ _ (permits_viable vt)
    intro _
    by_cases hj : j = 0
    · subst j
      apply unit_guard ⟨ha,adj_swap edge3⟩
      intro i
      by_cases haz : a = z
      · subst a; simp [point,hz,patch,hzw,initialRow,mark]
      · simp [point,ha,patch,haz,haw,initialRow,mark]
    · apply unit_guard ⟨hw,adj_swap edge1⟩
      intro i; simp [point,hw,patch,hwz,initialRow,hwa,mark,firstBit,hj]
  obtain ⟨e,he⟩ := edge1
  have left (j : Fin 3) := eval_at_two he (rows j) k k (by
    intro i hik hil
    simp [rows,point,hw,patch,initialRow,hik])
  obtain ⟨f,hf⟩ := edge2
  have right (j : Fin 3) := eval_at_two hf (rows j) k k (by
    intro i hik hil
    simp [rows,point,hw,patch,initialRow,hik])
  apply separate_rows resp rows same cert e f
  · rw [left,left]
    simp [rows,point,patch,initialRow,firstBit, *]
  · rw [right,right]
    simp [rows,point,patch,initialRow,firstBit, *]
  · rw [right,right]
    simp [rows,point,patch,initialRow,firstBit, *]

theorem adjacent_two_selectors (resp : Respects u v T s F) (legal : legalState T s)
    {w z a b t d : Fin p} {k l : Fin n} (hw : w ∉ T) (hz : z ∉ T) (ha : a ∉ T) (hb : b ∉ T) (ht : t ∈ T) (hd : d ∈ T)
    (hwz : w ≠ z) (haw : a ≠ w) (haz : a ≠ z) (hbw : b ≠ w) (hbz : b ≠ z) (hab : a ≠ b) (htd : t ≠ d) (hkl : k ≠ l) (edge1 : Adj u v w t) (edge2 : Adj u v z d) (edge3 : Adj u v a t) (edge4 : Adj u v b d)
    (vt : viable (s (t,k))) (vd : viable (s (d,l))) :
    Separates F (w,k) (z,l) := by
  have hzw := hwz.symm
  have hwa := haw.symm
  have hza := haz.symm
  have hwb := hbw.symm
  have hzb := hbz.symm
  have hba := hab.symm
  have hdt := htd.symm
  have hlk := hkl.symm
  let initialRow (slot : Bit p n) := decide (slot = (a,k) ∨ slot = (b,l))
  let rows (j : Fin 3) := point T (patch (patch initialRow (w,k) (firstBit j)) (z,l) (lastBit j)) (patch (patch (anchors s) (t,k) (true)) (d,l) (true))
  have same (iRow jRow : Fin 3) (slot : Bit p n) (hx : slot ≠ (w,k)) (hy : slot ≠ (z,l)) : rows iRow slot = rows jRow slot := by
    simp [rows,point,patch,hx,hy]
  have cert (j : Fin 3) : Certified u v T s (rows j) := by
    apply cert_two legal _ _ _ _ _ (by simp [htd]) (permits_viable vt) (permits_viable vd)
    · apply unit_guard ⟨ha,adj_swap edge3⟩
      intro i; simp [point,patch,ha,haw,haz,initialRow,hab,mark]
    · apply unit_guard ⟨hb,adj_swap edge4⟩
      intro i; simp [point,patch,hb,hbw,hbz,initialRow,hba,mark]
  obtain ⟨e,he⟩ := edge1
  have left (j : Fin 3) := eval_at_two he (rows j) k l (by
    intro i hik hil
    simp [rows,point,hw,patch,initialRow,hik,hil])
  obtain ⟨f,hf⟩ := edge2
  have right (j : Fin 3) := eval_at_two hf (rows j) k l (by
    intro i hik hil
    simp [rows,point,hz,patch,initialRow,hik,hil])
  apply separate_rows resp rows same cert e f
  · rw [left,left]
    simp [rows,point,patch,initialRow,anchors,firstBit,lastBit, *]
  · rw [right,right]
    simp [rows,point,patch,initialRow,anchors,firstBit,lastBit, *]
  · rw [right,right]
    simp [rows,point,patch,initialRow,anchors,firstBit,lastBit, *]

theorem common_off (resp : Respects u v T s F) (legal : legalState T s)
    {w z t : Fin p} {k l : Fin n} (hw : w ∉ T) (hz : z ∉ T) (ht : t ∈ T)
    (hwz : w ≠ z) (hkl : k ≠ l) (edge1 : Adj u v w z) (edge2 : Adj u v w t) (edge3 : Adj u v z t)
    (zero : anchor (s (t,l)) = false) (vt : viable (s (t,k))) :
    Separates F (w,k) (z,l) := by
  have hzw := hwz.symm
  have hlk := hkl.symm
  let initialRow (slot : Bit p n) := decide (slot = (w,l) ∨ slot = (z,k))
  let rows (j : Fin 3) := point T (patch (patch initialRow (w,k) (lastBit j)) (z,l) (firstBit j)) (patch (anchors s) (t,k) (true))
  have same (iRow jRow : Fin 3) (slot : Bit p n) (hx : slot ≠ (w,k)) (hy : slot ≠ (z,l)) : rows iRow slot = rows jRow slot := by
    simp [rows,point,patch,hx,hy]
  have cert (j : Fin 3) : Certified u v T s (rows j) := by
    apply cert_one legal _ _ _ (permits_viable vt)
    intro _
    refine ⟨z,⟨hz,adj_swap edge3⟩,?_,?_⟩
    · simp [point,patch,hz,hzw,hkl,initialRow]
    · intro i hik
      by_cases hil : i = l
      · subst i; right; simp [point,patch,ht,hlk,anchors,zero]
      · left; simp [point,patch,hz,hzw,initialRow,hik,hil]
  obtain ⟨e,he⟩ := edge1
  have left (j : Fin 3) := eval_at_two he (rows j) k l (by
    intro i hik hil
    simp [rows,point,hw,patch,initialRow,hik,hil])
  obtain ⟨f,hf⟩ := edge2
  have right (j : Fin 3) := eval_at_two hf (rows j) k l (by
    intro i hik hil
    simp [rows,point,hw,patch,initialRow,hik,hil])
  apply separate_rows resp rows same cert e f
  · rw [left,left]
    simp [rows,point,patch,initialRow,firstBit,lastBit, *]
  · rw [right,right]
    simp [rows,point,patch,initialRow,anchors,firstBit,lastBit, *]
  · rw [right,right]
    simp [rows,point,patch,initialRow,anchors,firstBit,lastBit, *]

theorem common_on (resp : Respects u v T s F) (legal : legalState T s)
    {w z t : Fin p} {k l : Fin n} (hw : w ∉ T) (hz : z ∉ T) (ht : t ∈ T)
    (hwz : w ≠ z) (hkl : k ≠ l) (edge1 : Adj u v w t) (edge2 : Adj u v z t)
    (onK : anchor (s (t,k)) = true) (onL : anchor (s (t,l)) = true) :
    Separates F (w,k) (z,l) := by
  have hzw := hwz.symm
  have hlk := hkl.symm
  let initialRow (slot : Bit p n) := false
  let rows (j : Fin 3) := point T (patch (patch initialRow (w,k) (firstBit j)) (z,l) (lastBit j)) (anchors s)
  have same (iRow jRow : Fin 3) (slot : Bit p n) (hx : slot ≠ (w,k)) (hy : slot ≠ (z,l)) : rows iRow slot = rows jRow slot := by
    simp [rows,point,patch,hx,hy]
  have cert (j : Fin 3) : Certified u v T s (rows j) := by
    exact cert_anchor legal _
  obtain ⟨e,he⟩ := edge1
  have left (j : Fin 3) := eval_at_two he (rows j) k l (by
    intro i hik hil
    simp [rows,point,hw,patch,initialRow,hik,hil])
  obtain ⟨f,hf⟩ := edge2
  have right (j : Fin 3) := eval_at_two hf (rows j) k l (by
    intro i hik hil
    simp [rows,point,hz,patch,initialRow,hik,hil])
  apply separate_rows resp rows same cert e f
  · rw [left,left]
    simp [rows,point,patch,initialRow,anchors,firstBit,lastBit, *]
  · rw [right,right]
    simp [rows,point,patch,initialRow,anchors,firstBit,lastBit, *]
  · rw [right,right]
    simp [rows,point,patch,initialRow,anchors,firstBit,lastBit, *]

theorem common_rise (resp : Respects u v T s F) (legal : legalState T s)
    {w z t : Fin p} {k l : Fin n} (hw : w ∉ T) (hz : z ∉ T) (ht : t ∈ T)
    (hwz : w ≠ z) (hkl : k ≠ l) (edge1 : Adj u v w z) (edge2 : Adj u v z t)
    (offK : anchor (s (t,k)) = false) (onL : anchor (s (t,l)) = true) :
    Separates F (w,k) (z,l) := by
  have hzw := hwz.symm
  have hlk := hkl.symm
  let initialRow (slot : Bit p n) := decide (slot = (z,k))
  let rows (j : Fin 3) := point T (patch (patch initialRow (w,k) (firstBit j)) (z,l) (lastBit j)) (anchors s)
  have same (iRow jRow : Fin 3) (slot : Bit p n) (hx : slot ≠ (w,k)) (hy : slot ≠ (z,l)) : rows iRow slot = rows jRow slot := by
    simp [rows,point,patch,hx,hy]
  have cert (j : Fin 3) : Certified u v T s (rows j) := by
    exact cert_anchor legal _
  obtain ⟨e,he⟩ := edge1
  have left (j : Fin 3) := eval_at_two he (rows j) k l (by
    intro i hik hil
    simp [rows,point,hw,patch,initialRow,hik,hil])
  obtain ⟨f,hf⟩ := edge2
  have right (j : Fin 3) := eval_at_two hf (rows j) k l (by
    intro i hik hil
    simp [rows,point,hz,patch,initialRow,hik,hil])
  apply separate_rows resp rows same cert e f
  · rw [left,left]
    simp [rows,point,patch,initialRow,firstBit,lastBit, *]
  · rw [right,right]
    simp [rows,point,patch,initialRow,anchors,firstBit,lastBit, *]
  · rw [right,right]
    simp [rows,point,patch,initialRow,anchors,firstBit,lastBit, *]

end

section

variable {p n q : ℕ} {u v : Fin q → Fin p} {T : Finset (Fin p)} {s : State p n}
  {m : Fin p → Fin p} {G : (Aug p n q → Bool) → Fin q → Bool}

theorem inv_baseline (inv : Invariant u v s G) (x : Aug p n q → Bool)
    (agrees : ∀ z, s z ≠ 0 → x (.inl z) = anchor (s z)) :
    G x = augmented u v x := by
  apply inv ∅ (Set.empty_subset _) x
  · rintro (z|j) hz
    · exact agrees z (fun e => by simp [fixed,kind,e] at hz)
    · simp [fixed,kind] at hz
  · rintro (z|j) hz _
    · exact agrees z (fun e => by simp [bypassed,kind,e,bypass] at hz)
    · simp [bypassed,kind,bypass] at hz
  · intro _ _ _ h
    exact h.elim

theorem cleared {x : Aug p n q → Bool} (indep : ∀ e, ¬ (u e ∈ T ∧ v e ∈ T))
    (zero : ∀ w, w ∉ T → ∀ k, x (.inl (w,k)) = false) (e : Fin q) :
    augmented u v x e = x (.inr e) := by
  have clear : graphValue u v (x ∘ Sum.inl) e = false := by
    by_cases h : u e ∈ T
    · have hv : v e ∉ T := fun hv => indep e ⟨h,hv⟩
      simp [graphValue,Function.comp_apply,zero _ hv]
    · simp [graphValue,Function.comp_apply,zero _ h]
  simp [augmented,clear]

theorem mask_rich (inv : Invariant u v s G) (legal : legalState T s)
    (C : Certificate u v T m) {z : Bit p n} (ht : z.1 ∈ T) (free : s z = 0) :
    ∀ e b y, ∃ x, x (.inl z) = b ∧ G x e = y := by
  intro e b y
  let x : Aug p n q → Bool := Sum.elim (patch (anchors s) z b) (fun _ => y)
  have agrees (i : Bit p n) (h : s i ≠ 0) : x (.inl i) = anchor (s i) := by
    have ne : i ≠ z := fun eqn => h (eqn ▸ free)
    simp [x,patch,ne,anchors]
  refine ⟨x,by simp [x,patch],(congrFun (inv_baseline inv x agrees) e).trans ?_⟩
  apply cleared C.independent
  intro w hw k
  have ne : (w,k) ≠ z := by
    intro h
    have h' : w = z.1 := congrArg Prod.fst h
    exact hw (h'.symm ▸ ht)
  simp [x,patch,ne,anchors,legal w k hw,anchor]

theorem mask_live (inv : Invariant u v s G) (C : Certificate u v T m) (legal : legalState T s)
    (j : Fin q) : Influences G (.inr j) j := by
  let x : Aug p n q → Bool := plainInput (anchors s)
  let row b := Function.update x (.inr j) b
  have valAt (b : Bool) : G (row b) j = b := by
    have agrees (i : Bit p n) (_ : s i ≠ 0) : row b (.inl i) = anchor (s i) := by
      exact Function.update_of_ne (by intro h; cases h) _ _
    rw [congrFun (inv_baseline inv _ agrees) j,cleared C.independent]
    · simp [row]
    · intro w hw k
      rw [show row b (.inl (w,k)) = anchor (s (w,k)) from Function.update_of_ne (by intro h; cases h) _ _, legal w k hw]
      rfl
  exact ⟨x,by change G (row false) j ≠ G (row true) j; rw [valAt,valAt]; decide⟩

theorem lift_influence {z : Bit p n} {e : Fin q}
    (h : Influences (fun x => G (plainInput x)) z e) : Influences G (.inl z) e := by
  obtain ⟨x,h⟩ := h
  have eqn (b : Bool) : Function.update (plainInput (q := q) x) (.inl z) b = plainInput (Function.update x z b) := by
    funext i
    rcases i with j|j
    · by_cases eqn : j = z <;> simp [plainInput,eqn]
    · simp [plainInput]
  exact ⟨plainInput x,by simpa only [eqn] using h⟩

theorem lift_pair {i j : Bit p n} (h : Separates (fun x => G (plainInput x)) i j) :
    Separates G (.inl i) (.inl j) := by
  obtain ⟨rows,same,inj⟩ := h
  refine ⟨fun a => plainInput (rows a),?_,inj⟩
  rintro a b (k|k) hi hj
  · exact same a b k (fun h => hi (congrArg Sum.inl h)) (fun h => hj (congrArg Sum.inl h))
  · rfl

def newKind (cut value : Bool) : Fin 5 :=
  if cut then (if value then 4 else 3) else (if value then 2 else 1)

theorem record_invariant (i : Bit p n) (b cut : Bool) (free : s i = 0)
    (h : Promise (augmented u v) G (if cut then insert (.inl i) (fixed s) else fixed s)
      (if cut then bypassed s else insert (.inl i) (bypassed s)) (Function.update (base s) (.inl i) b)) :
    Invariant u v (Function.update s i (newKind cut b)) G := by
  let t := Function.update s i (newKind cut b)
  have d : fixed (q := q) t = (if cut then insert (.inl i) (fixed s) else fixed s) := by
    ext1 z
    rcases z with j|j
    · by_cases hj : j = i
      · subst j
        cases cut <;> cases b <;>
          simp only [t, fixed, kind, newKind, free, Set.mem_insert_iff, Set.mem_ofPred_eq, Sum.elim_inl,
            Function.update_self, Bool.false_eq_true, ite_false, ite_true, true_or, eq_self] <;> decide
      · cases cut <;>
          simp only [t, fixed, kind, Set.mem_insert_iff, Set.mem_ofPred_eq, Sum.elim_inl, Sum.inl.injEq,
            Function.update_of_ne hj, hj, Bool.false_eq_true, ite_false, ite_true, false_or]
    · cases cut <;>
        simp only [t, fixed, kind, Set.mem_insert_iff, Set.mem_ofPred_eq, Sum.elim_inr, Sum.inr_ne_inl,
          Bool.false_eq_true, ite_false, ite_true, false_or]
  have bb : bypassed (q := q) t = (if cut then bypassed s else insert (.inl i) (bypassed s)) := by
    ext1 z
    rcases z with j|j
    · by_cases hj : j = i
      · subst j
        cases cut <;> cases b <;>
          simp only [t, bypassed, bypass, kind, newKind, free, Set.mem_insert_iff, Set.mem_ofPred_eq,
            Sum.elim_inl, Function.update_self, Bool.false_eq_true, ite_false, ite_true, or_true,
            true_or, eq_self] <;> decide
      · cases cut <;>
          simp only [t, bypassed, kind, Set.mem_insert_iff, Set.mem_ofPred_eq, Sum.elim_inl,
            Sum.inl.injEq, Function.update_of_ne hj, hj, Bool.false_eq_true, ite_false, ite_true,
            false_or]
    · cases cut <;>
        simp only [t, bypassed, kind, Set.mem_insert_iff, Set.mem_ofPred_eq, Sum.elim_inr,
          Sum.inr_ne_inl, Bool.false_eq_true, ite_false, ite_true, false_or]
  have anchorEq : base (q := q) t = Function.update (base s) (.inl i) b := by
    funext z
    rcases z with j|j
    · by_cases hj : j = i
      · subst j; cases cut <;> cases b <;> simp [base,t,kind,newKind,anchor]
      · simp [base,t,kind,hj]
    · simp [base,t,kind]
  change Promise _ _ (fixed t) (bypassed t) (base t)
  rwa [d,bb,anchorEq]

theorem iterate_bits (C : Certificate u v T m) {initial : Finset ℕ}
    (net : Supports (@augmented p n q u v) initial) (P : Finset (Bit p n))
    (inside : ∀ i ∈ P, i.1 ∈ T) :
    ∃ (s : State p n), ∃ G S, (∀ i, s i ≠ 0 ↔ i ∈ P) ∧ Supports G S ∧
      Invariant u v s G ∧ S.card + ∑ z, saved (s z) ≤ initial.card := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0,_,initial,by simp,net,fun _ _ _ _ _ _ => rfl,?_⟩
    simp [saved]
  | @insert i P fresh ih =>
    obtain ⟨s,G,S,state,supp,inv,budget⟩ := ih (fun j hj => inside _ (Finset.mem_insert_of_mem hj))
    have ht := inside i (Finset.mem_insert_self ..)
    have free : s i = 0 := by simpa using mt (state i).mp fresh
    have legal : legalState T s := by
      intro w k hw
      by_contra bad
      exact hw (inside (w,k) (Finset.mem_insert_of_mem ((state _).mp bad)))
    have hd : Sum.inl i ∉ fixed (q := q) s := by simp [fixed,kind,free]
    have hb : Sum.inl i ∉ bypassed (q := q) s := by simp [bypassed,bypass,kind,free]
    obtain ⟨w,_,hw⟩ := other_neighbor C ht i.1
    obtain ⟨e,edge⟩ := hw.2
    have resp : Respects u v T s (fun x => G (plainInput x)) := fun _ => correct_certified inv legal
    have inf := lift_influence (selected_display resp legal ht hw.1 edge i.2 (by rw [show (i.1,i.2) = i from rfl,free]; decide))
    obtain ⟨x,diff⟩ := inf
    have dep : ∃ x, G (Function.update x (.inl i) false) ≠ G (Function.update x (.inl i) true) :=
      ⟨x,fun h => diff (congrFun h e)⟩
    have finish (cut b : Bool) (H U) (sup : Supports H U)
        (next : Invariant u v (Function.update s i (newKind cut b)) H)
        (cost : U.card + saved (newKind cut b) ≤ S.card) :
        ∃ (s : State p n), ∃ G S, (∀ j, s j ≠ 0 ↔ j ∈ insert i P) ∧ Supports G S ∧
          Invariant u v s G ∧ S.card + ∑ z, saved (s z) ≤ initial.card := by
      refine ⟨_,H,U,?_,sup,next,?_⟩
      · intro j
        by_cases ji : j = i
        · subst j; cases cut <;> cases b <;> simp [newKind]
        · simp [ji,state]
      · have add (j : Bit p n) : saved (Function.update s i (newKind cut b) j) =
            saved (s j) + (if j = i then saved (newKind cut b) else 0) := by
          by_cases ji : j = i <;> simp [ji,free,saved]
        simp only [add,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
        omega
    rcases reader_step supp inv hd hb (mask_rich inv legal C ht free) dep with
      ⟨b,H,U,sup,cost,next⟩ | ⟨U,sup,cost⟩ | ⟨U,sup,cost⟩
    · apply finish false b H U sup (record_invariant i b false free next)
      cases b <;> simpa [saved,newKind] using cost
    · exact finish true true _ U sup (record_invariant i true true free (promise_fix inv hd hb true)) cost
    · exact finish true false _ U sup (record_invariant i false true free (promise_fix inv hd hb false)) cost

end

section

variable {p n q : ℕ} {u v : Fin q → Fin p} {T : Finset (Fin p)} {m : Fin p → Fin p}
  {s : State p n} {F : (Bit p n → Bool) → Fin q → Bool}

theorem selected_free {z : Bit p n} (h : 0 < branches (s z)) : s z < 3 := by
  unfold branches at h
  split at h
  · rename_i ok
    rcases ok with ok|ok <;> rw [ok] <;> decide
  · omega

theorem influence_at (C : Certificate u v T m) (resp : Respects u v T s F)
    (legal : legalState T s) (i : Bit p n) :
    (1 ≤ reserve u v T m s i → ∃ e, Influences F i e) ∧
    (2 ≤ reserve u v T m s i → ∃ e f, e ≠ f ∧ Influences F i e ∧ Influences F i f) := by
  rcases i with ⟨w,k⟩
  by_cases hw : w ∈ T
  · rw [at_selected C hw]
    have two (h : 0 < branches (s (w,k))) : ∃ e f, e ≠ f ∧ Influences F (w,k) e ∧ Influences F (w,k) f := by
      obtain ⟨a,b,ne,⟨ha,e,ea⟩,⟨hb,f,fb⟩⟩ := t_neighbors C hw
      exact ⟨e,f,distinct_edges ea fb ne,selected_display resp legal hw ha ea k (selected_free h),
        selected_display resp legal hw hb fb k (selected_free h)⟩
    exact ⟨fun h => by obtain ⟨e,_,_,h,_⟩ := two h; exact ⟨e,h⟩, fun h => two (by omega)⟩
  · have display {a : Fin p} (adj : Ordinary u v T w a) : ∃ e, Ends u v e w a ∧ Influences F (w,k) e := by
      obtain ⟨e,ea⟩ := adj.2
      exact ⟨e,ea,ordinary_display resp legal hw adj.1 (adj_ne C adj.2).symm ea k⟩
    have target (mat : Matched T m s w k) : ∃ t ∈ T, ∃ e, Ends u v e w t ∧ Influences F (w,k) e := by
      obtain ⟨t,ht,rfl,vi⟩ := mat
      obtain ⟨a,aw,other⟩ := other_neighbor C ht (m t)
      obtain ⟨e,et⟩ := adj_swap (C.mate t ht).2.1
      exact ⟨t,ht,e,et,matched_display resp legal hw ht aw et other k vi⟩
    constructor
    · intro h
      rw [ordinary_reserve legal hw] at h
      by_cases pos : 1 ≤ ordinaryDegree u v T w
      · obtain ⟨a,ha⟩ := degree_one pos
        obtain ⟨e,_,h⟩ := display ha
        exact ⟨e,h⟩
      · obtain ⟨_,_,e,_,hi⟩ := target (pos_target (by omega))
        exact ⟨e,hi⟩
    · intro h
      rcases strong_at C legal hw h with ⟨a,b,ab,ha,hb⟩ | ⟨⟨a,ha⟩,mat⟩
      · obtain ⟨e,ea,le⟩ := display ha
        obtain ⟨f,fb,lf⟩ := display hb
        exact ⟨e,f,distinct_edges ea fb ab,le,lf⟩
      · obtain ⟨e,ea,le⟩ := display ha
        obtain ⟨t,ht,f,ft,lf⟩ := target mat
        exact ⟨e,f,distinct_edges ea ft (fun h => ha.1 (h.symm ▸ ht)),le,lf⟩

theorem strong_neighbor {w k} (h : StrongAt u v T m s w k) : ∃ a, Ordinary u v T w a := by
  rcases h with ⟨a,_,_,ha,_⟩ | ⟨ha,_⟩
  · exact ⟨a,ha⟩
  · exact ha

theorem must_match {w k} (h : StrongAt u v T m s w k) (z : Fin p)
    (only : ¬ ∃ a, a ≠ z ∧ Ordinary u v T w a) : Matched T m s w k := by
  rcases h with ⟨a,b,ab,ha,hb⟩ | ⟨_,mat⟩
  · by_cases az : a = z
    · exact (only ⟨b,az ▸ ab.symm,hb⟩).elim
    · exact (only ⟨a,az,ha⟩).elim
  · exact mat

theorem mixed_pair (C : Certificate u v T m) (resp : Respects u v T s F)
    (legal : legalState T s) {t w k l} (ht : t ∈ T) (hw : w ∉ T) (free : s (t,k) < 3)
    (strong : StrongAt u v T m s w l) : Separates F (t,k) (w,l) := by
  obtain ⟨b,ob⟩ := strong_neighbor strong
  have bw := (adj_ne C ob.2).symm
  by_cases tw : Adj u v t w
  · by_cases kl : k = l
    · obtain ⟨a,aw,oa⟩ := other_neighbor C ht w
      exact mixed_outer resp legal oa.1 hw ob.1 ht aw bw (adj_swap oa.2) ob.2 (Or.inr kl) free
    · exact mixed_incident resp legal hw ob.1 ht bw kl (adj_swap tw) (adj_swap ob.2) free
  · obtain ⟨a,ab,oa⟩ := other_neighbor C ht b
    have aw : a ≠ w := fun h => tw (h ▸ oa.2)
    exact mixed_outer resp legal oa.1 hw ob.1 ht aw bw (adj_swap oa.2) ob.2 (Or.inl ab) free

theorem same_vertex_pair (C : Certificate u v T m) (resp : Respects u v T s F)
    (legal : legalState T s) {w k l} (hw : w ∉ T) (kl : k ≠ l)
    (sk : StrongAt u v T m s w k) (sl : StrongAt u v T m s w l) : Separates F (w,k) (w,l) := by
  have fromTwo (h : ∃ a b, a ≠ b ∧ Ordinary u v T w a ∧ Ordinary u v T w b) :
      Separates F (w,k) (w,l) := by
    obtain ⟨a,b,ab,oa,ob⟩ := h
    exact ordinary_same_two resp legal hw oa.1 ob.1 (adj_ne C oa.2) (adj_ne C ob.2) ab kl (adj_swap oa.2) (adj_swap ob.2)
  rcases sk with h|⟨⟨a,oa⟩,t,ht,mt,vk⟩
  · exact fromTwo h
  rcases sl with h|⟨_,d,hd,md,vl⟩
  · exact fromTwo h
  have td := C.unique_mate t ht d hd (mt.trans md.symm)
  subst d
  have wt : Adj u v w t := mt ▸ adj_swap (C.mate t ht).2.1
  by_cases onK : anchor (s (t,k)) = true
  · exact same_anchor_on resp legal hw oa.1 ht (adj_ne C oa.2) kl wt (adj_swap oa.2) onK
  by_cases onL : anchor (s (t,l)) = true
  · exact separates_swap (same_anchor_on resp legal hw oa.1 ht (adj_ne C oa.2) kl.symm wt (adj_swap oa.2) onL)
  obtain ⟨b,bw,ob⟩ := other_neighbor C ht w
  exact same_anchor_off resp legal hw oa.1 ob.1 ht (adj_ne C oa.2) bw.symm kl oa.2 wt (adj_swap ob.2)
    (Bool.eq_false_iff.mpr onL) vk

theorem adjacent_with_other (C : Certificate u v T m) (resp : Respects u v T s F)
    (legal : legalState T s) {w z k l} (hw : w ∉ T) (hz : z ∉ T)
    (edge : Adj u v w z) (other : ∃ a, a ≠ z ∧ Ordinary u v T w a) :
    Separates F (w,k) (z,l) := by
  obtain ⟨a,az,oa⟩ := other
  by_cases kl : k = l
  · subst l
    exact adjacent_ordinary_one resp legal hw hz oa.1 (adj_ne C edge) (adj_ne C oa.2).symm az (adj_swap oa.2) edge
  · exact adjacent_other resp legal hw hz oa.1 (adj_ne C edge) (adj_ne C oa.2).symm az kl (adj_swap oa.2) edge

theorem common_pair (C : Certificate u v T m) (resp : Respects u v T s F)
    (legal : legalState T s) {w z t k l} (hw : w ∉ T) (hz : z ∉ T) (ht : t ∈ T)
    (edge : Adj u v w z) (wt : Adj u v w t) (zt : Adj u v z t)
    (kl : k ≠ l) (vi : viable (s (t,k))) : Separates F (w,k) (z,l) := by
  cases hL : anchor (s (t,l)) with
  | false => exact common_off resp legal hw hz ht (adj_ne C edge) kl edge wt zt hL vi
  | true =>
    cases hK : anchor (s (t,k)) with
    | false => exact common_rise resp legal hw hz ht (adj_ne C edge) kl edge zt hK hL
    | true => exact common_on resp legal hw hz ht (adj_ne C edge) kl wt zt hK hL

theorem ordinary_pair_certified (C : Certificate u v T m) (resp : Respects u v T s F)
    (legal : legalState T s) {w z k l} (hw : w ∉ T) (hz : z ∉ T) (wz : w ≠ z)
    (sk : StrongAt u v T m s w k) (sl : StrongAt u v T m s z l) : Separates F (w,k) (z,l) := by
  by_cases edge : Adj u v w z
  · by_cases other : ∃ a, a ≠ z ∧ Ordinary u v T w a
    · exact adjacent_with_other C resp legal hw hz edge other
    by_cases oth : ∃ b, b ≠ w ∧ Ordinary u v T z b
    · exact separates_swap (adjacent_with_other C resp legal hz hw (adj_swap edge) oth)
    obtain ⟨t,ht,mt,vk⟩ := must_match sk z other
    obtain ⟨d,hd,md,vl⟩ := must_match sl w oth
    have wt : Adj u v w t := mt ▸ adj_swap (C.mate t ht).2.1
    have zd : Adj u v z d := md ▸ adj_swap (C.mate d hd).2.1
    obtain ⟨a,aw,oa⟩ := other_neighbor C ht w
    by_cases kl : k = l
    · subst l
      exact adjacent_one_index resp legal hw hz oa.1 ht wz aw wt edge (adj_swap oa.2) vk
    have td : t ≠ d := fun h => wz (mt.symm.trans ((congrArg m h).trans md))
    have cond := C.compatible t ht d hd td (by simpa only [mt,md] using edge)
    simp only [mt,md] at cond
    rcases cond with common | common | distinct
    · exact common_pair C resp legal hw hz ht edge wt (adj_swap common) kl vk
    · exact separates_swap (common_pair C resp legal hz hw hd (adj_swap edge) zd (adj_swap common) (Ne.symm kl) vl)
    by_cases az : a = z
    · exact common_pair C resp legal hw hz ht edge wt (az ▸ adj_swap oa.2) kl vk
    obtain ⟨b,bz,ob⟩ := other_neighbor C hd z
    by_cases bw : b = w
    · exact separates_swap (common_pair C resp legal hz hw hd (adj_swap edge) zd (bw ▸ adj_swap ob.2) (Ne.symm kl) vl)
    exact adjacent_two_selectors resp legal hw hz oa.1 ob.1 ht hd wz aw az bw bz
      (distinct a b oa.2 aw ob.2 bz) td kl wt zd (adj_swap oa.2) (adj_swap ob.2) vk vl
  · obtain ⟨a,oa⟩ := strong_neighbor sk
    obtain ⟨b,ob⟩ := strong_neighbor sl
    have az : a ≠ z := fun h => edge (h ▸ oa.2)
    have bw : b ≠ w := fun h => edge (h ▸ adj_swap ob.2)
    exact ordinary_outer resp legal hw hz oa.1 ob.1 wz (adj_ne C oa.2).symm az bw (adj_ne C ob.2).symm oa.2 ob.2

theorem residual_pairs (C : Certificate u v T m) (resp : Respects u v T s F)
    (legal : legalState T s) (i j : Bit p n) (hi : 2 ≤ reserve u v T m s i)
    (hj : 2 ≤ reserve u v T m s j) (ne : i ≠ j) : Separates F i j := by
  rcases i with ⟨w,k⟩
  rcases j with ⟨z,l⟩
  by_cases hw : w ∈ T
  · rw [at_selected C hw] at hi
    have fw := selected_free (z := (w,k)) (s := s) (by omega)
    by_cases hz : z ∈ T
    · rw [at_selected C hz] at hj
      obtain ⟨a,_,oa⟩ := other_neighbor C hw w
      obtain ⟨b,ba,ob⟩ := other_neighbor C hz a
      exact two_selected resp legal oa.1 ob.1 hw hz ba.symm (adj_swap oa.2) (adj_swap ob.2) ne fw
        (selected_free (by omega))
    · exact mixed_pair C resp legal hw hz fw (strong_at C legal hz hj)
  · by_cases hz : z ∈ T
    · rw [at_selected C hz] at hj
      exact separates_swap (mixed_pair C resp legal hz hw (selected_free (by omega)) (strong_at C legal hw hi))
    · by_cases wz : w = z
      · subst z
        exact same_vertex_pair C resp legal hw (fun h => ne (Prod.ext rfl h)) (strong_at C legal hw hi) (strong_at C legal hw hj)
      · exact ordinary_pair_certified C resp legal hw hz wz (strong_at C legal hw hi) (strong_at C legal hz hj)

end

section

variable {p n q d : ℕ} {u v : Fin q → Fin p} {T : Finset (Fin p)} {m : Fin p → Fin p}

theorem ordinary_degree_eq {w : Fin p} (hw : w ∉ T) : ordinaryDegree u v T w =
    (Finset.univ.filter (fun e : Fin q => (u e = w ∧ v e ∉ T) ∨ (v e = w ∧ u e ∉ T))).card := by
  unfold ordinaryDegree
  congr 1
  ext e
  simp only [ordinaryEdges,Finset.mem_filter,Finset.mem_univ,true_and]
  grind

theorem certificate_lower (C : Certificate u v T m) (pos : Fin p → Fin n → Fin d)
    (inj : ∀ w w' i i', pos w i = pos w' i' → w = w' ∧ i = i')
    (net : Circuit) (o : Fin q → ℕ) (fan : FanInTwo net)
    (spec : ∀ x : Fin d → Bool, ∀ e, (net.wires (List.ofFn x)).getD (o e) false =
      (List.finRange n).any (fun i => x (pos (u e) i) && x (pos (v e) i))) :
    q * (2*n-1) + PEqualNP.NotBracket.notCount net ≤ net.size := by
  obtain ⟨initial,seed,cost⟩ := graph_seed u v pos inj net o fan spec
  let P : Finset (Bit p n) := Finset.univ.filter (fun z => z.1 ∈ T)
  obtain ⟨s,G,S,state,supp,inv,budget⟩ := iterate_bits C seed P (fun _ h => (Finset.mem_filter.mp h).2)
  have done (w k) : s (w,k) ≠ 0 ↔ w ∈ T := by simpa [P] using state (w,k)
  have legal : legalState T s := fun w k hw => by simpa using mt (done w k).mp hw
  let H (x : Bit p n → Bool) := G (plainInput x)
  have resp : Respects u v T s H := fun _ => correct_certified inv legal
  let weight : Aug p n q → ℕ := Sum.elim (reserve u v T m s) (fun _ => 1)
  have inf := influence_at C resp legal
  have floor := weighted_floor supp weight (by
    rintro (i|i)
    · exact reserve_bound C legal i
    · exact (by decide : 1 ≤ 2)) (by
    rintro (i|j) hi
    · obtain ⟨e,h⟩ := (inf i).1 hi
      exact ⟨e,lift_influence h⟩
    · exact ⟨j,mask_live inv C legal j⟩) (by
    rintro (i|j) hi
    · obtain ⟨e,f,ne,le,lf⟩ := (inf i).2 hi
      exact ⟨e,f,ne,lift_influence le,lift_influence lf⟩
    · exact False.elim ((by decide : ¬ 2 ≤ 1) hi)) (by
    rintro (i|i) (j|j) hi hj ne
    · exact lift_pair (residual_pairs C resp legal i j hi hj (fun h => ne (congrArg Sum.inl h)))
    · exact False.elim ((by decide : ¬ 2 ≤ 1) hj)
    · exact False.elim ((by decide : ¬ 2 ≤ 1) hi)
    · exact False.elim ((by decide : ¬ 2 ≤ 1) hi))
  rw [Fintype.sum_sum_type] at floor
  simp [weight] at floor
  have account := reserve_account u v T m s done C.1
  have balance := count_identity (n := n) u v T C.1 C.selected_degree C.independent
  have bound : PEqualNP.NotBracket.notCount net ≤ net.size := by
    have h := not_len net
    change _ ≤ net.gates.length
    omega
  omega

end

theorem cert_lower :
    ∀ (p n q d : ℕ) (pos : Fin p → Fin n → Fin d) (u v : Fin q → Fin p) (T : Finset (Fin p)) (m : Fin p → Fin p)
      (C : PEqualNP.CircuitLowerBounds.Circuit) (o : Fin q → ℕ),
      (∀ (w w' : Fin p) (i i' : Fin n), pos w i = pos w' i' → w = w' ∧ i = i') →
      (∀ k : Fin q, u k ≠ v k) →
      (∀ j k : Fin q, j ≠ k → ¬ (u j = u k ∧ v j = v k) ∧ ¬ (u j = v k ∧ v j = u k)) →
      (∀ t ∈ T, (Finset.univ.filter (fun k : Fin q => u k = t ∨ v k = t)).card = 2) →
      (∀ k : Fin q, ¬ (u k ∈ T ∧ v k ∈ T)) →
      (∀ w : Fin p, w ∉ T →
        (Finset.univ.filter (fun k : Fin q => (u k = w ∧ v k ∉ T) ∨ (v k = w ∧ u k ∉ T))).card ≤ 2) →
      (∀ t ∈ T, m t ∉ T ∧ (∃ k : Fin q, (u k = t ∧ v k = m t) ∨ (v k = t ∧ u k = m t)) ∧
        (Finset.univ.filter (fun k : Fin q => (u k = m t ∧ v k ∉ T) ∨ (v k = m t ∧ u k ∉ T))).card ≤ 1) →
      (∀ t ∈ T, ∀ s ∈ T, m t = m s → t = s) →
      (∀ t ∈ T, ∀ s ∈ T, t ≠ s → (∃ k : Fin q, (u k = m t ∧ v k = m s) ∨ (v k = m t ∧ u k = m s)) →
        (∃ k : Fin q, (u k = t ∧ v k = m s) ∨ (v k = t ∧ u k = m s)) ∨
        (∃ k : Fin q, (u k = s ∧ v k = m t) ∨ (v k = s ∧ u k = m t)) ∨
        (∀ a b : Fin p, (∃ k : Fin q, (u k = t ∧ v k = a) ∨ (v k = t ∧ u k = a)) → a ≠ m t →
          (∃ k : Fin q, (u k = s ∧ v k = b) ∨ (v k = s ∧ u k = b)) → b ≠ m s → a ≠ b)) →
      PEqualNP.MetaComplexity.FanInTwo C →
      (∀ x : Fin d → Bool, ∀ k : Fin q, (C.wires (List.ofFn x)).getD (o k) false =
        (List.finRange n).any (fun i => x (pos (u k) i) && x (pos (v k) i))) →
      q * (2 * n - 1) + PEqualNP.NotBracket.notCount C ≤ C.size := by
  intro p n q d pos u v T m C o inj loopless simple degree independent reduced target injective compatible fan spec
  apply PEqualNP.Outside.L_meta_136082_aux.base_aux.certificate_lower (T := T) (m := m) _ pos inj C o fan spec
  refine ⟨loopless,simple,degree,independent,?_,?_,injective,compatible⟩
  · intro w hw
    rw [PEqualNP.Outside.L_meta_136082_aux.base_aux.ordinary_degree_eq hw]
    exact reduced w hw
  · intro t ht
    obtain ⟨hw,adj,bound⟩ := target t ht
    exact ⟨hw,adj,(PEqualNP.Outside.L_meta_136082_aux.base_aux.ordinary_degree_eq hw).trans_le bound⟩

end PEqualNP.Outside.L_meta_136082_aux.base_aux

namespace PEqualNP.Outside.L_meta_136082_aux.base

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open scoped BigOperators

theorem uni_lower (p n r q d : ℕ) (pos : Fin p → Fin n → Fin d)
    (u1 v1 : Fin r → Fin p) (u2 v2 : Fin q → Fin p) (T : Finset (Fin p)) (m : Fin p → Fin p) (C : Circuit) (o1 : Fin r → ℕ) (o2 : Fin q → ℕ)
    (hpos : ∀ w w' i i', pos w i = pos w' i' → w = w' ∧ i = i')
    (loop1 : ∀ j, u1 j ≠ v1 j)
    (order : ∀ j k : Fin r, j < k → u1 j ≠ u1 k ∧ u1 j ≠ v1 k)
    (cross : ∀ (j : Fin r) (k : Fin q), u1 j ≠ u2 k ∧ u1 j ≠ v2 k)
    (loop2 : ∀ k, u2 k ≠ v2 k)
    (par2 : ∀ j k, j ≠ k → ¬ (u2 j = u2 k ∧ v2 j = v2 k) ∧ ¬ (u2 j = v2 k ∧ v2 j = u2 k))
    (h1a : ∀ t ∈ T, (Finset.univ.filter (fun k : Fin q => u2 k = t ∨ v2 k = t)).card = 2)
    (h1b : ∀ k : Fin q, ¬ (u2 k ∈ T ∧ v2 k ∈ T))
    (h2 : ∀ w : Fin p, w ∉ T →
      (Finset.univ.filter (fun k : Fin q => (u2 k = w ∧ v2 k ∉ T) ∨ (v2 k = w ∧ u2 k ∉ T))).card ≤ 2)
    (h3 : ∀ t ∈ T, m t ∉ T ∧ (∃ k : Fin q, (u2 k = t ∧ v2 k = m t) ∨ (v2 k = t ∧ u2 k = m t)) ∧
      (Finset.univ.filter (fun k : Fin q => (u2 k = m t ∧ v2 k ∉ T) ∨ (v2 k = m t ∧ u2 k ∉ T))).card ≤ 1)
    (hinj : ∀ t ∈ T, ∀ s ∈ T, m t = m s → t = s)
    (h4 : ∀ t ∈ T, ∀ s ∈ T, t ≠ s → (∃ k : Fin q, (u2 k = m t ∧ v2 k = m s) ∨ (v2 k = m t ∧ u2 k = m s)) →
      (∃ k : Fin q, (u2 k = t ∧ v2 k = m s) ∨ (v2 k = t ∧ u2 k = m s)) ∨
      (∃ k : Fin q, (u2 k = s ∧ v2 k = m t) ∨ (v2 k = s ∧ u2 k = m t)) ∨
      (∀ a b : Fin p, (∃ k : Fin q, (u2 k = t ∧ v2 k = a) ∨ (v2 k = t ∧ u2 k = a)) → a ≠ m t →
        (∃ k : Fin q, (u2 k = s ∧ v2 k = b) ∨ (v2 k = s ∧ u2 k = b)) → b ≠ m s → a ≠ b))
    (fan : FanInTwo C)
    (spec1 : ∀ x : Fin d → Bool, ∀ j : Fin r, (C.wires (List.ofFn x)).getD (o1 j) false =
      (List.finRange n).any (fun i => x (pos (u1 j) i) && x (pos (v1 j) i)))
    (spec2 : ∀ x : Fin d → Bool, ∀ k : Fin q, (C.wires (List.ofFn x)).getD (o2 k) false =
      (List.finRange n).any (fun i => x (pos (u2 k) i) && x (pos (v2 k) i))) :
    (r + q) * (2 * n - 1) + PEqualNP.NotBracket.notCount C ≤ C.size := by
  classical
  have hN : PEqualNP.NotBracket.notCount C ≤ C.size := by
    have := not_len C
    show _ ≤ C.gates.length
    omega
  have hmul := Nat.add_mul r q (2 * n - 1)
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp
    omega
  · have hS0 := gset_sc C d fan
    have hcard0 := gset_card C d
    have e1 : ∀ j : Fin r, cf pos (u1 j) (v1 j) = W C d (o1 j) := by
      intro j
      funext y
      exact (spec1 (fun i : Fin d => y i) j).symm
    have e2 : ∀ k : Fin q, cf pos (u2 k) (v2 k) = W C d (o2 k) := by
      intro k
      funext y
      exact (spec2 (fun i : Fin d => y i) k).symm
    obtain ⟨S, hS, hc, -, hp⟩ := peel_all pos hpos u1 v1 loop1 order _ hS0
      (fun j => by rw [e1 j]; exact wire_mem C d (o1 j)) r (Nat.le_refl _)
    have hk : ∀ k : Fin q, cf pos (u2 k) (v2 k) ∈ S := by
      intro k
      have h := hp (cf pos (u2 k) (v2 k))
        (fun j t ht => cf_ind pos hpos (u1 j) (u2 k) (v2 k) (cross j k).1 (cross j k).2 t ht)
        (by rw [e2 k]; exact wire_mem C d (o2 k))
      rcases h with h | h
      · rwa [N_of_norm (cf_z0 pos (u2 k) (v2 k))] at h
      · exact absurd h (cf_nontriv pos hpos _ _ hn (loop2 k))
    obtain ⟨D, C', hdD, fan', hsz, hw⟩ := realize d S hS
    choose a ha using (fun k : Fin q => hw _ (hk k))
    have hpos' : ∀ (w w' : Fin p) (i i' : Fin n),
        Fin.castLE hdD (pos w i) = Fin.castLE hdD (pos w' i') → w = w' ∧ i = i' := by
      intro w w' i i' e
      apply hpos
      apply Fin.ext
      have := congrArg Fin.val e
      simpa using this
    have gl := PEqualNP.Outside.L_meta_136082_aux.base_aux.cert_lower p n q D (fun w i => Fin.castLE hdD (pos w i)) u2 v2 T m C' a hpos' loop2 par2 h1a h1b h2 h3 hinj h4 fan' (by
      intro x k
      let y : ℕ → Bool := fun t => if h : t < D then x ⟨t, h⟩ else false
      have hx : x = fun i : Fin D => y i := by
        funext i
        simp [y]
      rw [hx]
      exact congrFun (ha k) y)
    omega

end PEqualNP.Outside.L_meta_136082_aux.base

namespace PEqualNP.Outside.L_meta_136082_aux

theorem base : (∀ (p n r q d : ℕ) (pos : Fin p → Fin n → Fin d) (u1 v1 : Fin r → Fin p) (u2 v2 : Fin q → Fin p) (T : Finset (Fin p)) (m : Fin p → Fin p) (C : PEqualNP.CircuitLowerBounds.Circuit) (o1 : Fin r → ℕ) (o2 : Fin q → ℕ), (∀ (w w' : Fin p) (i i' : Fin n), pos w i = pos w' i' → w = w' ∧ i = i') → (∀ j : Fin r, u1 j ≠ v1 j) → (∀ j k : Fin r, j < k → u1 j ≠ u1 k ∧ u1 j ≠ v1 k) → (∀ (j : Fin r) (k : Fin q), u1 j ≠ u2 k ∧ u1 j ≠ v2 k) → (∀ k : Fin q, u2 k ≠ v2 k) → (∀ j k : Fin q, j ≠ k → ¬ (u2 j = u2 k ∧ v2 j = v2 k) ∧ ¬ (u2 j = v2 k ∧ v2 j = u2 k)) → (∀ t ∈ T, (Finset.univ.filter (fun k : Fin q => u2 k = t ∨ v2 k = t)).card = 2) → (∀ k : Fin q, ¬ (u2 k ∈ T ∧ v2 k ∈ T)) → (∀ w : Fin p, w ∉ T → (Finset.univ.filter (fun k : Fin q => (u2 k = w ∧ v2 k ∉ T) ∨ (v2 k = w ∧ u2 k ∉ T))).card ≤ 2) → (∀ t ∈ T, m t ∉ T ∧ (∃ k : Fin q, (u2 k = t ∧ v2 k = m t) ∨ (v2 k = t ∧ u2 k = m t)) ∧ (Finset.univ.filter (fun k : Fin q => (u2 k = m t ∧ v2 k ∉ T) ∨ (v2 k = m t ∧ u2 k ∉ T))).card ≤ 1) → (∀ t ∈ T, ∀ s ∈ T, m t = m s → t = s) → (∀ t ∈ T, ∀ s ∈ T, t ≠ s → (∃ k : Fin q, (u2 k = m t ∧ v2 k = m s) ∨ (v2 k = m t ∧ u2 k = m s)) → (∃ k : Fin q, (u2 k = t ∧ v2 k = m s) ∨ (v2 k = t ∧ u2 k = m s)) ∨ (∃ k : Fin q, (u2 k = s ∧ v2 k = m t) ∨ (v2 k = s ∧ u2 k = m t)) ∨ (∀ a b : Fin p, (∃ k : Fin q, (u2 k = t ∧ v2 k = a) ∨ (v2 k = t ∧ u2 k = a)) → a ≠ m t → (∃ k : Fin q, (u2 k = s ∧ v2 k = b) ∨ (v2 k = s ∧ u2 k = b)) → b ≠ m s → a ≠ b)) → PEqualNP.MetaComplexity.FanInTwo C → (∀ x : Fin d → Bool, ∀ j : Fin r, (C.wires (List.ofFn x)).getD (o1 j) false = (List.finRange n).any (fun i => x (pos (u1 j) i) && x (pos (v1 j) i))) → (∀ x : Fin d → Bool, ∀ k : Fin q, (C.wires (List.ofFn x)).getD (o2 k) false = (List.finRange n).any (fun i => x (pos (u2 k) i) && x (pos (v2 k) i))) → (r + q) * (2 * n - 1) + PEqualNP.NotBracket.notCount C ≤ C.size) ∧ (∀ (p n r q d : ℕ) (pos : Fin p → Fin n → Fin d) (u1 v1 : Fin r → Fin p) (u2 v2 : Fin q → Fin p), 0 < n → ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (o1 : Fin r → ℕ) (o2 : Fin q → ℕ), PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.NotBracket.notCount C = 0 ∧ C.size = (r + q) * (2 * n - 1) ∧ (∀ x : Fin d → Bool, ∀ j : Fin r, (C.wires (List.ofFn x)).getD (o1 j) false = (List.finRange n).any (fun i => x (pos (u1 j) i) && x (pos (v1 j) i))) ∧ (∀ x : Fin d → Bool, ∀ k : Fin q, (C.wires (List.ofFn x)).getD (o2 k) false = (List.finRange n).any (fun i => x (pos (u2 k) i) && x (pos (v2 k) i)))) := by
  refine ⟨?_, fun p n r q d pos u1 v1 u2 v2 hn =>
    PEqualNP.Outside.L_meta_136082_aux.base.pseudo_upper p n r q d pos u1 v1 u2 v2 hn⟩
  intro p n r q d pos u1 v1 u2 v2 T m C o1 o2 hpos loop1 order cross loop2 par2 h1a h1b h2 h3 hinj h4 fan spec1 spec2
  exact PEqualNP.Outside.L_meta_136082_aux.base.uni_lower p n r q d pos u1 v1 u2 v2 T m C o1 o2 hpos loop1 order cross loop2 par2
    h1a h1b h2 h3 hinj h4 fan spec1 spec2

end PEqualNP.Outside.L_meta_136082_aux

namespace PEqualNP.Outside.L_meta_136082_aux

open PEqualNP.Outside.L_meta_136082_aux.base_aux

theorem degree_card {p q : Nat} (u v : Fin q → Fin p)
    (joined : Fin p → Fin p → Bool)
    (adj : ∀ w a, joined w a = true ↔ Adj u v w a)
    (simple : ∀ e f, e ≠ f →
      ¬ ((u e = u f ∧ v e = v f) ∨ (u e = v f ∧ v e = u f)))
    (w : Fin p) (U : Finset (Fin p)) :
    (Finset.univ.filter (fun e => (u e = w ∧ v e ∈ U) ∨ (v e = w ∧ u e ∈ U))).card =
      (U.filter (fun a => joined w a = true)).card := by
  let other (e : Fin q) := if u e = w then v e else u e
  have edge (e : Fin q) (h : (u e = w ∧ v e ∈ U) ∨ (v e = w ∧ u e ∈ U)) :
      other e ∈ U ∧ Ends u v e w (other e) := by
    dsimp [other, Ends]
    split <;> grind
  apply Finset.card_bij (fun e _ => other e)
  · intro e he
    obtain ⟨mem, ends⟩ := edge e (Finset.mem_filter.mp he).2
    exact Finset.mem_filter.mpr ⟨mem, (adj w _).mpr ⟨e, ends⟩⟩
  · intro e he f hf eq
    have he' := (edge e (Finset.mem_filter.mp he).2).2
    have hf' := (edge f (Finset.mem_filter.mp hf).2).2
    by_contra ne
    have := simple e f ne
    unfold Ends at he' hf'
    grind
  · intro a ha
    obtain ⟨mem, joined'⟩ := Finset.mem_filter.mp ha
    obtain ⟨e, ends⟩ := (adj w a).mp joined'
    unfold Ends at ends
    refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · grind
    · dsimp [other]
      split <;> grind

end PEqualNP.Outside.L_meta_136082_aux

open PEqualNP.Outside.L_meta_136082_aux.base_aux PEqualNP.Outside.L_meta_136082_aux in
theorem PEqualNP.Outside.L_meta_136082 : (∀ (p n r q d : Nat) (pos : Fin p → Fin n → Fin d)
  (u₁ v₁ : Fin r → Fin p) (u₂ v₂ : Fin q → Fin p),
  (∀ u v i j, pos u i = pos v j → u = v ∧ i = j) →
  (∀ j, u₁ j ≠ v₁ j) →
  (∀ j k, j < k → u₁ j ≠ u₁ k ∧ u₁ j ≠ v₁ k) →
  (∀ j k, u₁ j ≠ u₂ k ∧ u₁ j ≠ v₂ k) →
  (∀ k, u₂ k ≠ v₂ k) →
  (∀ j k, j ≠ k → ¬((u₂ j = u₂ k ∧ v₂ j = v₂ k) ∨ (u₂ j = v₂ k ∧ v₂ j = u₂ k))) →
  let joined := fun a b : Fin p =>
    (List.finRange q).any (fun e =>
      (u₂ e == a && v₂ e == b) || (u₂ e == b && v₂ e == a))
  ∀ (T : Finset (Fin p)) (mate : Fin p → Fin p),
  let degreeIn := fun (w : Fin p) (U : Finset (Fin p)) =>
    (U.filter (fun v => joined w v = true)).card
  let rest := Finset.univ \ T
  (∀ t ∈ T, degreeIn t Finset.univ = 2) →
  (∀ t ∈ T, ∀ s ∈ T, joined t s = false) →
  (∀ w ∈ rest, degreeIn w rest ≤ 2) →
  (∀ t ∈ T, mate t ∈ rest ∧ joined t (mate t) = true ∧ degreeIn (mate t) rest ≤ 1) →
  (∀ t ∈ T, ∀ s ∈ T, mate t = mate s → t = s) →
  (∀ t ∈ T, ∀ s ∈ T, t ≠ s → joined (mate t) (mate s) = true →
    joined t (mate s) = true ∨ joined s (mate t) = true ∨
      ∀ a b : Fin p, joined t a = true → a ≠ mate t → joined s b = true → b ≠ mate s → a ≠ b) →
  let computes := fun (C : PEqualNP.CircuitLowerBounds.Circuit)
      (o₁ : Fin r → Nat) (o₂ : Fin q → Nat) =>
    ∀ x : Fin d → Bool,
      let out := fun u v : Fin p =>
        (List.finRange n).any (fun i => x (pos u i) && x (pos v i))
      (∀ j, (C.wires (List.ofFn x)).getD (o₁ j) false = out (u₁ j) (v₁ j)) ∧
      (∀ k, (C.wires (List.ofFn x)).getD (o₂ k) false = out (u₂ k) (v₂ k))
  (∀ (C : PEqualNP.CircuitLowerBounds.Circuit) (o₁ : Fin r → Nat) (o₂ : Fin q → Nat),
    PEqualNP.MetaComplexity.FanInTwo C → computes C o₁ o₂ →
    (r+q)*(2*n-1) + PEqualNP.NotBracket.notCount C ≤ C.size)) ∧
(∀ (p n r q d : Nat) (pos : Fin p → Fin n → Fin d)
  (u₁ v₁ : Fin r → Fin p) (u₂ v₂ : Fin q → Fin p),
  let computes := fun (C : PEqualNP.CircuitLowerBounds.Circuit)
      (o₁ : Fin r → Nat) (o₂ : Fin q → Nat) =>
    ∀ x : Fin d → Bool,
      let out := fun u v : Fin p =>
        (List.finRange n).any (fun i => x (pos u i) && x (pos v i))
      (∀ j, (C.wires (List.ofFn x)).getD (o₁ j) false = out (u₁ j) (v₁ j)) ∧
      (∀ k, (C.wires (List.ofFn x)).getD (o₂ k) false = out (u₂ k) (v₂ k))
  (0 < n → ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (o₁ : Fin r → Nat) (o₂ : Fin q → Nat),
    PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.NotBracket.notCount C = 0 ∧
    C.size = (r+q)*(2*n-1) ∧ computes C o₁ o₂)) := by
  constructor
  · intro p n r q d pos u₁ v₁ u₂ v₂ inj loop₁ order cross loop₂ simple joined T mate
      degreeIn rest degreeT independent degreeRest mateSpec mateInj compat computes C o₁ o₂ fan spec
    have adj (w a : Fin p) : joined w a = true ↔ Adj u₂ v₂ w a := by
      simp [joined, List.any_eq_true, Adj, Ends, and_comm]
    have memRest (a : Fin p) : a ∈ rest ↔ a ∉ T := by simp [rest]
    have full (w : Fin p) : degreeIn w Finset.univ =
        (Finset.univ.filter (fun e => u₂ e = w ∨ v₂ e = w)).card := by
      simpa [degreeIn] using (degree_card u₂ v₂ joined adj simple w Finset.univ).symm
    have outside (w : Fin p) : degreeIn w rest =
        (Finset.univ.filter (fun e => (u₂ e = w ∧ v₂ e ∉ T) ∨ (v₂ e = w ∧ u₂ e ∉ T))).card := by
      simpa only [degreeIn, memRest] using (degree_card u₂ v₂ joined adj simple w rest).symm
    apply PEqualNP.Outside.L_meta_136082_aux.base.1 p n r q d pos u₁ v₁ u₂ v₂ T mate C o₁ o₂
      inj loop₁ order cross loop₂ _ _ _ _ _ mateInj _ fan
      (fun x => (spec x).1) (fun x => (spec x).2)
    · intro j k h
      exact not_or.mp (simple j k h)
    · simpa only [full] using degreeT
    · rintro e ⟨hu, hv⟩
      have h := (adj (u₂ e) (v₂ e)).mpr ⟨e, Or.inl ⟨rfl, rfl⟩⟩
      rw [independent _ hu _ hv] at h
      contradiction
    · simpa only [memRest, outside] using degreeRest
    · simpa only [memRest, adj, Adj, Ends, outside] using mateSpec
    · simpa only [adj, Adj, Ends] using compat
  · intro p n r q d pos u₁ v₁ u₂ v₂ computes hn
    obtain ⟨C, o₁, o₂, fan, neg, size, h₁, h₂⟩ :=
      PEqualNP.Outside.L_meta_136082_aux.base.2 p n r q d pos u₁ v₁ u₂ v₂ hn
    exact ⟨C, o₁, o₂, fan, neg, size, fun x => ⟨h₁ x, h₂ x⟩⟩
