import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171404

namespace Table

section

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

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

def pairPush (w : List Bool) (g : Gate) := w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def higher (k : ℕ) (g : Gate) : Gate := ⟨g.op, g.inputs.map (k + ·)⟩

lemma after (pre w : List Bool) (gs : List Gate) :
    (gs.map (higher pre.length)).foldl pairPush (pre ++ w) = pre ++ gs.foldl pairPush w := by
  induction gs generalizing w with
  | nil => rfl
  | cons g tail ih =>
    simp only [List.map_cons, List.foldl_cons]
    have h (i : ℕ) : (pre ++ w).getD (pre.length + i) false = w.getD i false := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append]
    have eq : pairPush (pre ++ w) (higher pre.length g) = pre ++ pairPush w g := by
      simp only [pairPush, higher, List.map_map, Function.comp_def, h, List.append_assoc]
    rw [eq, ih]

def pairing {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) : Gate :=
  ⟨GateOp.or, [i.val, n + (p i).val]⟩

lemma earlier {n : ℕ} (p : Equiv.Perm (Fin n)) (u v : Fin n) (l : List (Fin n)) (extra : List Bool) :
    (l.map (pairing p)).foldl pairPush (oneEach u v ++ extra) =
      oneEach u v ++ (extra ++ l.map fun i => decide (i = u ∨ i = p.symm v)) := by
  induction l generalizing extra with
  | nil => simp
  | cons i rest ih =>
    simp only [List.map_cons, List.foldl_cons]
    have val1 : (oneEach u v ++ extra).getD i.val false = decide (i = u) := by
      simp [oneEach, List.getD_eq_getElem?_getD, List.getElem?_append, i.isLt]
    have val2 : (oneEach u v ++ extra).getD (n + (p i).val) false = decide (p i = v) := by
      simp [oneEach, List.getD_eq_getElem?_getD, List.getElem?_append, (p i).isLt]
    have eq : pairPush (oneEach u v ++ extra) (pairing p i) =
        oneEach u v ++ (extra ++ [decide (i = u ∨ i = p.symm v)]) := by
      simp only [pairPush, pairing, List.map_cons, List.map_nil, GateOp.eval, List.any_cons, List.any_nil, id_eq, Bool.or_false, List.append_assoc, val1, val2]
      simp [Equiv.eq_symm_apply]
    rw [eq, ih]
    simp

def liftC {n : ℕ} (p : Equiv.Perm (Fin n)) (C : Circuit) : Circuit :=
  ⟨(List.finRange n).map (pairing p) ++ C.gates.map (higher (n+n)), n+n+C.output⟩

lemma liftEval {n : ℕ} (p : Equiv.Perm (Fin n)) (C : Circuit) (u v : Fin n) :
    (liftC p C).eval (oneEach u v) =
    C.eval (List.ofFn fun i : Fin n => decide (i = u ∨ i = p.symm v)) := by
  have h := earlier p u v (List.finRange n) []
  simp only [List.append_nil, List.nil_append] at h
  have hl : (oneEach u v).length = n+n := by simp [oneEach]
  change (((List.finRange n).map (pairing p) ++ C.gates.map (higher (n+n))).foldl pairPush (oneEach u v)).getD (n+n+C.output) false = _
  rw [List.foldl_append, h, ← hl, after]
  rw [← List.ofFn_eq_map]
  simp [List.getD_eq_getElem?_getD, List.getElem?_append, Circuit.eval, Circuit.wires]
  rfl

lemma liftMono {n : ℕ} (p : Equiv.Perm (Fin n)) (C : Circuit) (hc : Monotone2 C) : Monotone2 (liftC p C) := by
  intro g hg
  rcases List.mem_append.mp hg with h | h
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
    simp [pairing]
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
    simpa [higher] using hc q hq

theorem cover : (∀ (n s : ℕ) (H : Fin n → Fin n → Bool) (π : Equiv.Perm (Fin n)), (∀ a b, H a b = H b a) → (∀ a, H a a = false) → (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ (∀ a : Fin n, C.eval (List.ofFn fun i : Fin n => decide (i = a)) = false) ∧ (∀ a b : Fin n, a ≠ b → C.eval (List.ofFn fun i : Fin n => decide (i = a ∨ i = b)) = H a b)) → PEqualNP.Represents.RepSizeAtMost (fun u v : Fin n => H u (π.symm v)) (n + s)) := by
  intro n s H p _ diag hc
  obtain ⟨C, hm, hs, one, two⟩ := hc
  refine ⟨liftC p C, liftMono p C hm, ?_, ?_⟩
  · simpa [liftC, Circuit.size] using Nat.add_le_add_left hs n
  · intro u v
    change (liftC p C).eval (oneEach u v) = H u (p.symm v)
    rw [liftEval]
    by_cases h : u = p.symm v
    · rw [← h, diag]
      simpa using one u
    · exact two u _ h

theorem repMono {n m s t : ℕ} (A : Fin n → Fin m → Bool) (h : RepSizeAtMost A s) (hst : s ≤ t) :
    RepSizeAtMost A t := by
  obtain ⟨C, h1, h2, h3⟩ := h
  exact ⟨C, h1, by omega, h3⟩


open Classical

def wf (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wf_snoc (gs : List Gate) (g : Gate) (w : List Bool) :
    wf (gs ++ [g]) w = wf gs w ++ [g.op.eval (g.inputs.map fun i => (wf gs w).getD i false)] := by
  simp [wf, List.foldl_append]

def V {n : ℕ} (fs : List ((Fin n → Bool) → Bool)) (x : Fin n → Bool) : List Bool :=
  List.ofFn x ++ fs.map (fun f => f x)

def Sem {n : ℕ} (gs : List Gate) (fs : List ((Fin n → Bool) → Bool)) : Prop :=
  ∀ x : Fin n → Bool, wf gs (List.ofFn x) = V fs x

def Val {n : ℕ} (fs : List ((Fin n → Bool) → Bool)) (i : ℕ) (F : (Fin n → Bool) → Bool) : Prop :=
  i < n + fs.length ∧ ∀ x, (V fs x).getD i false = F x

theorem V_append {n : ℕ} (fs fs' : List ((Fin n → Bool) → Bool)) (x : Fin n → Bool) :
    V (fs ++ fs') x = V fs x ++ fs'.map (fun f => f x) := by
  simp [V]

theorem V_length {n : ℕ} (fs : List ((Fin n → Bool) → Bool)) (x : Fin n → Bool) :
    (V fs x).length = n + fs.length := by simp [V]

theorem V_read {n : ℕ} (fs : List ((Fin n → Bool) → Bool)) (x : Fin n → Bool) (j : ℕ)
    (hj : j < fs.length) : (V fs x).getD (n + j) false = fs.getD j (fun _ => false) x := by
  simp only [V]
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp [List.getD_eq_getElem?_getD, hj]

theorem val_ext {n : ℕ} {fs : List ((Fin n → Bool) → Bool)} {i : ℕ} {F : (Fin n → Bool) → Bool}
    (h : Val fs i F) (fs' : List ((Fin n → Bool) → Bool)) : Val (fs ++ fs') i F := by
  refine ⟨by have := h.1; simp; omega, fun x => ?_⟩
  rw [V_append, List.getD_append _ _ _ _ (by rw [V_length]; exact h.1)]
  exact h.2 x

theorem val_congr {n : ℕ} {fs : List ((Fin n → Bool) → Bool)} {i : ℕ}
    {F F' : (Fin n → Bool) → Bool} (h : Val fs i F) (e : ∀ x, F x = F' x) : Val fs i F' :=
  ⟨h.1, fun x => by rw [h.2 x, e x]⟩

theorem val_in {n : ℕ} (fs : List ((Fin n → Bool) → Bool)) (a : Fin n) :
    Val fs a.val (fun x => x a) := by
  refine ⟨by omega, fun x => ?_⟩
  simp only [V]
  rw [List.getD_append _ _ _ _ (by simp)]
  simp

theorem val_new {n : ℕ} (fs : List ((Fin n → Bool) → Bool)) (f : (Fin n → Bool) → Bool) :
    Val (fs ++ [f]) (n + fs.length) f := by
  refine ⟨by simp, fun x => ?_⟩
  rw [V_read _ _ _ (by simp)]
  rw [List.getD_append_right _ _ _ _ le_rfl]
  simp

theorem sem_snoc {n : ℕ} {gs : List Gate} {fs : List ((Fin n → Bool) → Bool)} (h : Sem gs fs)
    (op : GateOp) (a b : ℕ) (A B : (Fin n → Bool) → Bool) (ha : Val fs a A) (hb : Val fs b B) :
    Sem (gs ++ [⟨op, [a, b]⟩]) (fs ++ [fun x => op.eval [A x, B x]]) := by
  intro x
  rw [wf_snoc, h x, V_append]
  simp only [List.map_cons, List.map_nil, ha.2 x, hb.2 x]

def StarMono (gs : List Gate) : Prop :=
  ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

def St {n : ℕ} (G : SimpleGraph (Fin n)) (P : Fin n → Prop) (gs : List Gate)
    (fs : List ((Fin n → Bool) → Bool)) : Prop :=
  Sem gs fs ∧ fs.length = gs.length ∧ StarMono gs ∧
  (∀ j < gs.length, (gs.getD j ⟨GateOp.or, []⟩).op = GateOp.and →
    ∃ l, P l ∧ ∀ x, fs.getD j (fun _ => false) x = true → x l = true) ∧
  (∀ j < gs.length, (gs.getD j ⟨GateOp.or, []⟩).op = GateOp.and →
    ∃ c v : Fin n, G.Adj c v ∧
      fs.getD j (fun _ => false) (PEqualNP.EdgeOwnership.pairInput c v) = true ∧
      ∀ i < j, (gs.getD i ⟨GateOp.or, []⟩).op = GateOp.and →
        fs.getD i (fun _ => false) (PEqualNP.EdgeOwnership.pairInput c v) = false)

theorem st_nil {n : ℕ} (G : SimpleGraph (Fin n)) (P : Fin n → Prop) : St G P [] [] := by
  refine ⟨fun x => by simp [wf, V], rfl, by simp [StarMono], ?_, ?_⟩ <;> simp

theorem st_weak {n : ℕ} {G : SimpleGraph (Fin n)} {P Q : Fin n → Prop} {gs fs}
    (h : St G P gs fs) (hPQ : ∀ l, P l → Q l) : St G Q gs fs := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, h3, fun j hj hand => ?_, h5⟩
  obtain ⟨l, hl, hl2⟩ := h4 j hj hand
  exact ⟨l, hPQ l hl, hl2⟩

theorem push {n : ℕ} {G : SimpleGraph (Fin n)} {P : Fin n → Prop} {gs : List Gate}
    {fs : List ((Fin n → Bool) → Bool)} (h : St G P gs fs) (op : GateOp)
    (hop : op = GateOp.and ∨ op = GateOp.or) (a b : ℕ) (A B : (Fin n → Bool) → Bool)
    (ha : Val fs a A) (hb : Val fs b B)
    (nA : op = GateOp.and → ∃ l, P l ∧ ∀ x, op.eval [A x, B x] = true → x l = true)
    (nB : op = GateOp.and → ∃ c v : Fin n, G.Adj c v ∧
      op.eval [A (PEqualNP.EdgeOwnership.pairInput c v), B (PEqualNP.EdgeOwnership.pairInput c v)]
        = true ∧
      ∀ i < gs.length, (gs.getD i ⟨GateOp.or, []⟩).op = GateOp.and →
        fs.getD i (fun _ => false) (PEqualNP.EdgeOwnership.pairInput c v) = false) :
    St G P (gs ++ [⟨op, [a, b]⟩]) (fs ++ [fun x => op.eval [A x, B x]]) ∧
      Val (fs ++ [fun x => op.eval [A x, B x]]) (n + fs.length) (fun x => op.eval [A x, B x]) := by
  obtain ⟨hs, hl, hm, hA, hB⟩ := h
  refine ⟨⟨sem_snoc hs op a b A B ha hb, by simp [hl], ?_, ?_, ?_⟩, val_new _ _⟩
  · intro g hg
    rcases List.mem_append.1 hg with hg | hg
    · exact hm g hg
    · simp only [List.mem_singleton] at hg
      subst hg
      rcases hop with e | e <;> simp [e]
  · intro j hj hand
    rw [List.length_append, List.length_singleton] at hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
    · rw [List.getD_append _ _ _ _ hj] at hand
      obtain ⟨l, hl1, hl2⟩ := hA j hj hand
      refine ⟨l, hl1, fun x hx => hl2 x ?_⟩
      rwa [List.getD_append _ _ _ _ (by omega)] at hx
    · subst hj
      rw [List.getD_append_right _ _ _ _ le_rfl] at hand
      simp only [Nat.sub_self, List.getD_cons_zero] at hand
      obtain ⟨l, hl1, hl2⟩ := nA hand
      refine ⟨l, hl1, fun x hx => hl2 x ?_⟩
      rw [← hl, List.getD_append_right _ _ _ _ le_rfl] at hx
      simpa using hx
  · intro j hj hand
    rw [List.length_append, List.length_singleton] at hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
    · rw [List.getD_append _ _ _ _ hj] at hand
      obtain ⟨c, v, hadj, h1, h2⟩ := hB j hj hand
      refine ⟨c, v, hadj, ?_, fun i hi hand' => ?_⟩
      · rw [List.getD_append _ _ _ _ (by omega)]; exact h1
      · rw [List.getD_append _ _ _ _ (by omega)] at hand'
        rw [List.getD_append _ _ _ _ (by omega)]
        exact h2 i hi hand'
    · subst hj
      rw [List.getD_append_right _ _ _ _ le_rfl] at hand
      simp only [Nat.sub_self, List.getD_cons_zero] at hand
      obtain ⟨c, v, hadj, h1, h2⟩ := nB hand
      refine ⟨c, v, hadj, ?_, fun i hi hand' => ?_⟩
      · rw [← hl, List.getD_append_right _ _ _ _ le_rfl]
        simpa using h1
      · rw [List.getD_append _ _ _ _ hi] at hand'
        rw [List.getD_append _ _ _ _ (by omega)]
        exact h2 i hi hand'

theorem star_chain {n : ℕ} {G : SimpleGraph (Fin n)} {P : Fin n → Prop} :
    ∀ (rest : List (Fin n)) (gs : List Gate) (fs : List ((Fin n → Bool) → Bool)) (a : ℕ)
      (A : (Fin n → Bool) → Bool), St G P gs fs → Val fs a A →
      ∃ gs' fs' o, St G P gs' fs' ∧ (∃ fsn, fs' = fs ++ fsn) ∧
        gs'.length = gs.length + rest.length ∧
        Val fs' o (fun x => A x || rest.any (fun w => x w))
  | [], gs, fs, a, A, h, ha => ⟨gs, fs, a, h, ⟨[], by simp⟩, by simp, by simpa using ha⟩
  | w :: rest, gs, fs, a, A, h, ha => by
    obtain ⟨h1, h2⟩ := push h GateOp.or (Or.inr rfl) a w.val A (fun x => x w) ha (val_in fs w)
      (fun e => by simp at e) (fun e => by simp at e)
    obtain ⟨gs', fs', o, h3, ⟨fsn, hfs⟩, hlen, hv⟩ := star_chain rest _ _ _ _ h1 h2
    refine ⟨gs', fs', o, h3,
      ⟨(fun x => GateOp.or.eval [A x, x w]) :: fsn, by rw [hfs]; simp⟩,
    ?_, ?_⟩
    · rw [hlen]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
    refine ⟨hv.1, fun x => ?_⟩
    rw [hv.2 x]
    simp [GateOp.eval, Bool.or_assoc]

def N {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Finset (Fin n)) (c : Fin n) :
    Finset (Fin n) :=
  Finset.univ.filter (fun w => G.Adj c w ∧ ¬ (w ∈ C ∧ w < c))

def gad {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Finset (Fin n)) (c : Fin n)
    (x : Fin n → Bool) : Bool :=
  x c && decide (∃ w ∈ N G C c, x w = true)

theorem gad_empty {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {C : Finset (Fin n)}
    {c : Fin n} (h : N G C c = ∅) (x : Fin n → Bool) : gad G C c x = false := by
  simp [gad, h]

theorem gadget {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {C : Finset (Fin n)}
    {P : Fin n → Prop} (c : Fin n) (hP : ∀ l, P l → l ∈ C ∧ l < c) (hne : (N G C c).Nonempty)
    (gs : List Gate) (fs : List ((Fin n → Bool) → Bool)) (h : St G P gs fs) :
    ∃ gs' fs' o, St G (fun l => P l ∨ l = c) gs' fs' ∧ (∃ fsn, fs' = fs ++ fsn) ∧
      gs'.length = gs.length + (N G C c).card ∧ Val fs' o (gad G C c) := by
  have hL : (N G C c).toList ≠ [] := by
    rw [Ne, Finset.toList_eq_nil]; exact hne.ne_empty
  obtain ⟨w0, rest, hL⟩ := List.exists_cons_of_ne_nil hL
  have hw0 : w0 ∈ N G C c := by
    rw [← Finset.mem_toList, hL]; exact List.mem_cons_self
  have hcard : (N G C c).card = rest.length + 1 := by
    rw [← Finset.length_toList, hL]; simp
  have key : ∀ x : Fin n → Bool,
      (x w0 || rest.any (fun w => x w)) = decide (∃ w ∈ N G C c, x w = true) := by
    intro x
    have : (x w0 || rest.any (fun w => x w)) = (N G C c).toList.any (fun w => x w) := by
      rw [hL]; simp
    rw [this, Bool.eq_iff_iff]
    simp [List.any_eq_true, Finset.mem_toList]
  obtain ⟨gs1, fs1, o1, h1, ⟨fsn, hfs⟩, hlen1, hv1⟩ :=
    star_chain rest gs fs w0.val (fun x => x w0) h (val_in fs w0)
  have hlab := h1.2.2.2.1
  have hl1 := h1.2.1
  obtain ⟨h2, hv2⟩ := push (st_weak (Q := fun l => P l ∨ l = c) h1 (fun l hl => Or.inl hl))
    GateOp.and (Or.inl rfl) c.val o1
    (fun x => x c) _ (val_in fs1 c) hv1
    (fun _ => ⟨c, Or.inr rfl, fun x hx => by simp [GateOp.eval] at hx; exact hx.1⟩)
    (fun _ => ⟨c, w0, by
        simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at hw0; exact hw0.1, by
        simp [GateOp.eval, PEqualNP.EdgeOwnership.pairInput], by
        intro i hi hand
        obtain ⟨l, hl, hl2⟩ := hlab i hi hand
        obtain ⟨hlC, hlc⟩ := hP l hl
        cases hval : fs1.getD i (fun _ => false) (PEqualNP.EdgeOwnership.pairInput c w0) with
        | false => rfl
        | true =>
          exfalso
          have := hl2 _ hval
          simp only [PEqualNP.EdgeOwnership.pairInput, decide_eq_true_eq] at this
          rcases this with rfl | rfl
          · exact lt_irrefl _ hlc
          · simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at hw0
            exact hw0.2 ⟨hlC, hlc⟩⟩)
  refine ⟨_, _, n + fs1.length, h2,
    ⟨fsn ++ [fun x => GateOp.and.eval [x c, x w0 || rest.any fun w => x w]], by rw [hfs]; simp⟩,
    ?_, ?_⟩
  · simp only [List.length_append, List.length_singleton, hlen1, hcard]; omega
  refine val_congr hv2 (fun x => ?_)
  simp only [GateOp.eval, gad, ← key x]
  simp

theorem build {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Finset (Fin n))
    (S : Finset (Fin n)) : S ⊆ C →
    ∃ gs fs, St G (fun l => l ∈ S) gs fs ∧
      ((gs = [] ∧ ∀ c ∈ S, N G C c = ∅) ∨
       ∃ o, Val fs o (fun x => decide (∃ c ∈ S, gad G C c x = true)) ∧
         gs.length + 1 ≤ (∑ c ∈ S, (N G C c).card) + S.card) := by
  induction S using Finset.induction_on_max with
  | empty => intro _; exact ⟨[], [], st_nil G _, Or.inl ⟨rfl, by simp⟩⟩
  | insert c S hlt ih =>
    intro hsub
    have hcS : c ∉ S := fun hc => lt_irrefl _ (hlt c hc)
    obtain ⟨gs, fs, h, hcase⟩ := ih (fun x hx => hsub (Finset.mem_insert_of_mem hx))
    have hP : ∀ l, l ∈ S → l ∈ C ∧ l < c :=
      fun l hl => ⟨hsub (Finset.mem_insert_of_mem hl), hlt l hl⟩
    by_cases hN : N G C c = ∅
    · refine ⟨gs, fs, st_weak h (fun l hl => Finset.mem_insert_of_mem hl), ?_⟩
      rcases hcase with ⟨hg, hall⟩ | ⟨o, hv, hlen⟩
      · left
        refine ⟨hg, ?_⟩
        intro c' hc'
        rcases Finset.mem_insert.1 hc' with rfl | hc'
        · exact hN
        · exact hall c' hc'
      · right
        refine ⟨o, val_congr hv ?_, ?_⟩
        · intro x
          simp [Finset.mem_insert, gad_empty hN]
        · rw [Finset.sum_insert hcS, Finset.card_insert_of_notMem hcS]; omega
    · have hne : (N G C c).Nonempty := Finset.nonempty_iff_ne_empty.2 hN
      obtain ⟨gs1, fs1, o1, h1, ⟨fsn, hfs⟩, hlen1, hv1⟩ := gadget c hP hne gs fs h
      have h1' : St G (fun l => l ∈ insert c S) gs1 fs1 := by
        refine st_weak h1 ?_
        intro l hl
        rcases hl with hl | rfl
        · exact Finset.mem_insert_of_mem hl
        · exact Finset.mem_insert_self _ _
      rcases hcase with ⟨hg, hall⟩ | ⟨o, hv, hlen⟩
      · refine ⟨gs1, fs1, h1', Or.inr ⟨o1, val_congr hv1 ?_, ?_⟩⟩
        · intro x
          have : ¬ ∃ c' ∈ S, gad G C c' x = true := by
            rintro ⟨c', hc', hg'⟩
            rw [gad_empty (hall c' hc')] at hg'
            exact Bool.false_ne_true hg'
          rw [Bool.eq_iff_iff]
          simp only [decide_eq_true_eq, Finset.mem_insert]
          constructor
          · intro hx; exact ⟨c, Or.inl rfl, hx⟩
          · rintro ⟨c', hc' | hc', hx⟩
            · subst hc'; exact hx
            · exact absurd ⟨c', hc', hx⟩ this
        · subst hg
          rw [Finset.sum_insert hcS, Finset.card_insert_of_notMem hcS]
          simp at hlen1
          omega
      · obtain ⟨h2, hv2⟩ := push h1' GateOp.or (Or.inr rfl) o o1 _ _
          (by rw [hfs]; exact val_ext hv fsn) hv1 (fun e => by simp at e) (fun e => by simp at e)
        refine ⟨_, _, h2, Or.inr ⟨_, val_congr hv2 ?_, ?_⟩⟩
        · intro x
          rw [Bool.eq_iff_iff]
          simp only [GateOp.eval, List.any_cons, List.any_nil, Bool.or_false, id,
            Bool.or_eq_true, decide_eq_true_eq, Finset.mem_insert]
          constructor
          · rintro (⟨c', hc', hx⟩ | hx)
            · exact ⟨c', Or.inr hc', hx⟩
            · exact ⟨c, Or.inl rfl, hx⟩
          · rintro ⟨c', hc' | hc', hx⟩
            · subst hc'; exact Or.inr hx
            · exact Or.inl ⟨c', hc', hx⟩
        · rw [Finset.sum_insert hcS, Finset.card_insert_of_notMem hcS]
          simp only [List.length_append, List.length_singleton]
          omega

theorem edge_N {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {C : Finset (Fin n)}
    (hC : ∀ u v, G.Adj u v → u ∈ C ∨ v ∈ C) {u v : Fin n} (h : G.Adj u v) :
    ∃ c ∈ C, ∃ w ∈ N G C c, (c = u ∧ w = v) ∨ (c = v ∧ w = u) := by
  simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases hC u v h with hu | hv
  · by_cases hv' : v ∈ C ∧ v < u
    · refine ⟨v, hv'.1, u, ⟨h.symm, fun hh => lt_asymm hh.2 hv'.2⟩, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨u, hu, v, ⟨h, hv'⟩, Or.inl ⟨rfl, rfl⟩⟩
  · by_cases hu' : u ∈ C ∧ u < v
    · exact ⟨u, hu'.1, v, ⟨h, fun hh => lt_asymm hh.2 hu'.2⟩, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨v, hv, u, ⟨h.symm, hu'⟩, Or.inr ⟨rfl, rfl⟩⟩

theorem any_gad {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {C : Finset (Fin n)}
    (hC : ∀ u v, G.Adj u v → u ∈ C ∨ v ∈ C) (x : Fin n → Bool) :
    decide (∃ c ∈ C, gad G C c x = true) = PEqualNP.MetaComplexity.NestedCover.graphFun G ∅ x := by
  rw [Bool.eq_iff_iff]
  simp only [PEqualNP.MetaComplexity.NestedCover.graphFun, gad, decide_eq_true_eq,
    Bool.and_eq_true, Bool.or_eq_true, Finset.notMem_empty, false_and, exists_false,
    false_or]
  constructor
  · rintro ⟨c, -, hc, w, hw, hxw⟩
    simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    exact ⟨c, w, hw.1, hc, hxw⟩
  · rintro ⟨u, v, h, hu, hv⟩
    obtain ⟨c, hc, w, hw, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := edge_N hC h
    · exact ⟨c, hc, hu, w, hw, hv⟩
    · exact ⟨c, hc, hv, w, hw, hu⟩

theorem sumN_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Finset (Fin n)) :
    ∑ c ∈ C, (N G C c).card ≤ G.edgeSet.ncard := by
  rw [← Finset.card_sigma]
  have : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  rw [this]
  apply Finset.card_le_card_of_injOn (fun p => s(p.1, p.2))
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_sigma, N, Finset.mem_filter, Finset.mem_univ,
      true_and] at hp
    simp only [Finset.mem_coe, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact hp.2.1
  · rintro ⟨c, w⟩ hp ⟨c', w'⟩ hq hpq
    simp only [Finset.mem_coe, Finset.mem_sigma, N, Finset.mem_filter, Finset.mem_univ,
      true_and] at hp hq
    rcases Sym2.eq_iff.1 hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst h1; subst h2; rfl
    · exfalso
      subst h1; subst h2
      have e1 : ¬ w < c := fun hl => hp.2.2 ⟨hq.1, hl⟩
      have e2 : ¬ c < w := fun hl => hq.2.2 ⟨hp.1, hl⟩
      have : c = w := le_antisymm (not_lt.1 e1) (not_lt.1 e2)
      subst this
      exact G.irrefl hp.2.1

abbrev Signal (n : ℕ) := (Fin n → Bool) → Bool

def Budget {n : ℕ} (F : Signal n) (k : ℕ) : Prop :=
  (∀ x, F x = false) ∨ ∃ gs fs o, Sem gs fs ∧ StarMono gs ∧ Val fs o F ∧ gs.length + 1 ≤ k

abbrev graphValue {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Signal n :=
  NestedCover.graphFun G ∅

theorem graph_on {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x : Fin n → Bool) :
    graphValue G x = true ↔ ∃ u v, G.Adj u v ∧ x u = true ∧ x v = true := by
  simp [graphValue,NestedCover.graphFun]

theorem covered_budget {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T : Finset (Fin n))
    (hc : ∀ u v, G.Adj u v → u ∈ T ∨ v ∈ T) :
    Budget (graphValue G) (G.edgeFinset.card + T.card) := by
  obtain ⟨gs,fs,st,h⟩ := build G T T (subset_refl _)
  rcases h with ⟨_,he⟩ | ⟨o,hv,hl⟩
  · left
    intro x
    rw [show graphValue G x = _ from (any_gad hc x).symm]
    simp only [decide_eq_false_iff_not]
    rintro ⟨c,hc',hg⟩
    rw [gad_empty (he c hc')] at hg
    exact Bool.false_ne_true hg
  · right
    have sizeBound := sumN_le G T
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset] at sizeBound
    exact ⟨gs,fs,o,st.1,st.2.2.1,val_congr hv (any_gad hc),by omega⟩

theorem cover_upper {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (T : Finset (Fin n)) (hT : ∀ a b, G.Adj a b → a ∈ T ∨ b ∈ T) :
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ G.edgeFinset.card + T.card - 1 ∧
      (∀ a : Fin n, C.eval (List.ofFn fun i : Fin n => decide (i = a)) = false) ∧
      (∀ a b : Fin n, a ≠ b → C.eval (List.ofFn fun i : Fin n => decide (i = a ∨ i = b)) =
        decide (G.Adj a b)) := by
  obtain ⟨C,hm,hs,he⟩ : ∃ C : Circuit, Monotone2 C ∧ C.size ≤ G.edgeFinset.card + T.card - 1 ∧
      ∀ x, C.eval (List.ofFn x) = graphValue G x := by
    rcases covered_budget G T hT with hz | ⟨gs,fs,o,hsem,hm,hv,hl⟩
    · refine ⟨⟨[],n⟩,by simp [Monotone2],by simp [Circuit.size],fun x => ?_⟩
      rw [hz]
      show (List.ofFn x).getD n false = false
      exact List.getD_eq_default _ _ (by simp)
    · refine ⟨⟨gs,o⟩,hm,?_,fun x => ?_⟩
      · change gs.length ≤ _
        omega
      · show (wf gs (List.ofFn x)).getD o false = _
        rw [hsem,hv.2]
  refine ⟨C,hm,hs,?_,?_⟩
  · intro a
    rw [he]
    simp [graphValue,NestedCover.graphFun]
  · intro a b _
    rw [he,Bool.eq_iff_iff,graph_on]
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨u,v,h,hu,hv⟩
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact (G.irrefl h).elim
      · exact h
      · exact h.symm
      · exact (G.irrefl h).elim
    · intro h
      exact ⟨a,b,h,Or.inl rfl,Or.inr rfl⟩

def rwGraph {n : ℕ} (adj : Fin n → Fin n → Bool) (hs : ∀ a b, adj a b = adj b a)
    (hl : ∀ a, adj a a = false) : SimpleGraph (Fin n) where
  Adj := fun a b => adj a b = true
  symm := ⟨fun a b h => by rw [hs b a]; exact h⟩
  loopless := ⟨fun a h => by rw [hl a] at h; exact Bool.false_ne_true h⟩

theorem rwDecide {n : ℕ} (adj : Fin n → Fin n → Bool) (hs : ∀ a b, adj a b = adj b a)
    (hl : ∀ a, adj a a = false) (a b : Fin n) [d : Decidable ((rwGraph adj hs hl).Adj a b)] :
    decide ((rwGraph adj hs hl).Adj a b) = adj a b := by
  have h : decide ((rwGraph adj hs hl).Adj a b) = decide (adj a b = true) :=
    decide_eq_decide.2 Iff.rfl
  rw [h, Bool.decide_eq_true]

theorem rwCard {n : ℕ} (adj : Fin n → Fin n → Bool) (hs : ∀ a b, adj a b = adj b a)
    (hl : ∀ a, adj a a = false) [d : DecidableRel (rwGraph adj hs hl).Adj]
    [q : DecidablePred (fun e : Fin n × Fin n => e.1 < e.2 ∧ adj e.1 e.2 = true)] :
    (rwGraph adj hs hl).edgeFinset.card =
      (Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2 ∧ adj e.1 e.2 = true)).card := by
  symm
  refine Finset.card_bij (fun e _ => Sym2.mk e.1 e.2) ?_ ?_ ?_
  · rintro ⟨a, b⟩ h
    rw [Finset.mem_filter] at h
    rw [SimpleGraph.mem_edgeFinset]
    exact h.2.2
  · rintro ⟨a, b⟩ h ⟨a', b'⟩ h' e
    rw [Finset.mem_filter] at h h'
    rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd h.2.1 (not_lt_of_gt h'.2.1)
  · intro s
    refine Sym2.inductionOn s ?_
    intro a b h
    rw [SimpleGraph.mem_edgeFinset] at h
    have hab : adj a b = true := h
    rcases lt_trichotomy a b with l | rfl | l
    · exact ⟨(a, b), Finset.mem_filter.2 ⟨Finset.mem_univ _, l, hab⟩, rfl⟩
    · rw [hl] at hab
      exact absurd hab Bool.false_ne_true
    · exact ⟨(b, a), Finset.mem_filter.2 ⟨Finset.mem_univ _, l, by rw [hs]; exact hab⟩, Sym2.eq_swap⟩


theorem tableUpper {n s : ℕ} (A : Fin n → Fin n → Bool)
    (hs : ∀ a b, A a b = A b a) (hl : ∀ a, A a a = false)
    (T : Finset (Fin n)) (hT : ∀ a b, A a b = true → a ∈ T ∨ b ∈ T)
    (hcost : n + ((Finset.univ.filter (fun e : Fin n × Fin n =>
      e.1 < e.2 ∧ A e.1 e.2 = true)).card + T.card - 1) ≤ s) : RepSizeAtMost A s := by
  classical
  let G := rwGraph A hs hl
  obtain ⟨C, hm, hc, h1, h2⟩ := cover_upper G T hT
  apply repMono A (cover n _ A (Equiv.refl _) hs hl ⟨C, hm, hc, h1, ?_⟩) ?_
  · intro a b hab
    rw [h2 a b hab]
    exact rwDecide A hs hl a b
  · simpa only [G, rwCard] using hcost


end

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
    wiresFrom (gs ++ [g]) x = wiresFrom gs x ++
      [g.op.eval (g.inputs.map fun i => (wiresFrom gs x).getD i false)] := by
  rw [wiresFrom_append]; rfl

theorem getD_snoc (V : List Bool) (e : Bool) (i : ℕ) :
    (V ++ [e]).getD i false = if i = V.length then e else V.getD i false := by
  split_ifs with h
  · subst h; simp
  · rcases Nat.lt_or_gt_of_ne h with h | h
    · exact List.getD_append _ _ _ _ h
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem op_mono (g : Gate) (hop : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp))
    (S T : ℕ → Bool) (h : ∀ i, S i = true → T i = true)
    (he : g.op.eval (g.inputs.map S) = true) : g.op.eval (g.inputs.map T) = true := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop <;> rw [hop] at he ⊢
  · simp only [GateOp.eval, List.all_map, List.all_eq_true, Function.comp_apply, id] at he ⊢
    exact fun i hi => h i (he i hi)
  · simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp_apply, id] at he ⊢
    obtain ⟨i, hi, hv⟩ := he
    exact ⟨i, hi, h i hv⟩

theorem mono (gs : List Gate) (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp))
    (x y : List Bool) (hl : x.length = y.length)
    (h : ∀ i, x.getD i false = true → y.getD i false = true) :
    ∀ i, (wiresFrom gs x).getD i false = true → (wiresFrom gs y).getD i false = true := by
  induction gs using List.reverseRecOn with
  | nil => exact h
  | append_singleton gs g ih =>
    have H := ih fun g' h' => hg g' (List.mem_append_left _ h')
    intro i
    rw [wiresFrom_snoc, wiresFrom_snoc, getD_snoc, getD_snoc, length_wiresFrom, length_wiresFrom,
      hl]
    split_ifs with hk
    · exact op_mono g (hg g (by simp)) _ _ H
    · exact H i

def pruneInput (N : ℕ) (P : Finset ℕ) : List Bool := List.ofFn fun i : Fin N => decide ((i : ℕ) ∈ P)

theorem inp_getD (N : ℕ) (P : Finset ℕ) (i : ℕ) :
    (pruneInput N P).getD i false = decide (i < N ∧ i ∈ P) := by
  unfold pruneInput
  by_cases h : i < N <;> simp [List.getD_eq_getElem?_getD, h]

theorem oneEach_eq {n m : ℕ} (u : Fin n) (v : Fin m) :
    oneEach u v = pruneInput (n + m) {(u : ℕ), n + (v : ℕ)} := by
  have hu := u.2
  have hv := v.2
  apply List.ext_getElem
  · simp [oneEach, pruneInput]
  · intro i h1 h2
    simp only [oneEach, pruneInput, List.length_append, List.length_ofFn] at h1 h2 ⊢
    by_cases hi : i < n
    · rw [List.getElem_append_left (by simpa using hi)]
      simp only [List.getElem_ofFn, Fin.ext_iff, Finset.mem_insert, Finset.mem_singleton,
        decide_eq_decide]
      omega
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.getElem_ofFn, List.length_ofFn, Fin.ext_iff, Finset.mem_insert,
        Finset.mem_singleton, decide_eq_decide]
      omega

def forcedL {n m : ℕ} (A : Fin n → Fin m → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun u => ∃ v, A u v = true ∧ ∃ u', A u' v = false

def forcedR {n m : ℕ} (A : Fin n → Fin m → Bool) : Finset (Fin m) :=
  Finset.univ.filter fun v => ∃ u, A u v = true ∧ ∃ w, A u w = false



section kill

local instance (op : GateOp) : Decidable (op = .and) := by
  cases op <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)

variable (N : ℕ) (Z : Finset ℕ) (gs : List Gate)

def gat (j : ℕ) : Gate := gs.getD j ⟨.and, []⟩

def st : ℕ → List Gate × (ℕ → Option ℕ)
  | 0 => ([], fun w => if w < N ∧ w ∉ Z then some w else none)
  | j + 1 =>
    let p := st j
    let g := gat gs j
    if ∃ i ∈ g.inputs, p.2 i = none then
      (p.1, Function.update p.2 (N + j)
        (if g.op = GateOp.and then none else (g.inputs.filterMap p.2).head?))
    else (p.1 ++ [⟨g.op, g.inputs.map fun i => (p.2 i).getD 0⟩],
      Function.update p.2 (N + j) (some (N + p.1.length)))

open scoped Classical

def Dead (j : ℕ) : Prop := ∃ i ∈ (gat gs j).inputs, (st N Z gs j).2 i = none

theorem st_dead {j : ℕ} (h : Dead N Z gs j) : st N Z gs (j + 1) =
    ((st N Z gs j).1, Function.update (st N Z gs j).2 (N + j)
      (if (gat gs j).op = GateOp.and then none
        else ((gat gs j).inputs.filterMap (st N Z gs j).2).head?)) := by
  rw [st]; exact ite_eq_left h

theorem st_keep {j : ℕ} (h : ¬ Dead N Z gs j) : st N Z gs (j + 1) =
    ((st N Z gs j).1 ++ [⟨(gat gs j).op, (gat gs j).inputs.map fun i =>
      ((st N Z gs j).2 i).getD 0⟩],
      Function.update (st N Z gs j).2 (N + j) (some (N + (st N Z gs j).1.length))) := by
  rw [st]; exact ite_eq_right h

theorem st_ne {j w : ℕ} (h : w ≠ N + j) : (st N Z gs (j + 1)).2 w = (st N Z gs j).2 w := by
  by_cases hd : Dead N Z gs j
  · rw [st_dead N Z gs hd]; exact Function.update_of_ne h _ _
  · rw [st_keep N Z gs hd]; exact Function.update_of_ne h _ _

theorem st_late (j : ℕ) : ∀ w, N + j ≤ w → (st N Z gs j).2 w = none := by
  induction j with
  | zero => intro w h; simp [st, show ¬ w < N by omega]
  | succ j ih => intro w h; rw [st_ne N Z gs (by omega)]; exact ih w (by omega)

theorem st_final {j k w : ℕ} (hjk : j ≤ k) (h : w < N + j) :
    (st N Z gs k).2 w = (st N Z gs j).2 w := by
  induction k, hjk using Nat.le_induction with
  | base => rfl
  | succ k hk ih => rw [st_ne N Z gs (by omega)]; exact ih

theorem st_off {j k w : ℕ} (hjk : j ≤ k) (h : (st N Z gs k).2 w = none) :
    (st N Z gs j).2 w = none := by
  by_cases hw : w < N + j
  · rw [← st_final N Z gs hjk hw]; exact h
  · exact st_late N Z gs j w (by omega)

theorem st_len (j : ℕ) : (st N Z gs j).1.length +
    ((Finset.range j).filter fun i => Dead N Z gs i).card = j := by
  induction j with
  | zero => simp [st]
  | succ j ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases hd : Dead N Z gs j
    · rw [ite_eq_left hd, Finset.card_insert_of_notMem (by simp), st_dead N Z gs hd]
      show (st N Z gs j).1.length + _ = _
      omega
    · rw [ite_eq_right hd, st_keep N Z gs hd]
      simp only [List.length_append, List.length_singleton]
      omega

theorem st_lt (j : ℕ) : ∀ w a, (st N Z gs j).2 w = some a → a < N + (st N Z gs j).1.length := by
  induction j with
  | zero =>
    intro w a h
    simp only [st] at h
    split_ifs at h with hw
    · simp only [Option.some.injEq] at h
      simp [st]; omega
  | succ j ih =>
    intro w a h
    by_cases hd : Dead N Z gs j
    · rw [st_dead N Z gs hd] at h ⊢
      by_cases hw : w = N + j
      · subst hw
        simp only [Function.update_self] at h
        split_ifs at h
        have hm := List.mem_of_mem_head? (Option.mem_def.2 h)
        obtain ⟨i, _, hi⟩ := List.mem_filterMap.1 hm
        exact ih i a hi
      · simp only [Function.update_of_ne hw] at h
        exact ih w a h
    · rw [st_keep N Z gs hd] at h ⊢
      simp only [List.length_append, List.length_singleton]
      by_cases hw : w = N + j
      · subst hw
        simp only [Function.update_self, Option.some.injEq] at h
        omega
      · simp only [Function.update_of_ne hw] at h
        have := ih w a h
        omega

variable (hgs : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2)

include hgs in
theorem gat_ok (j : ℕ) : ((gat gs j).op = GateOp.and ∨ (gat gs j).op = GateOp.or) ∧
    (gat gs j).inputs.length ≤ 2 := by
  by_cases h : j < gs.length
  · have := hgs (gat gs j) (by rw [gat, List.getD_eq_getElem _ _ h]; exact List.getElem_mem h)
    simpa using this
  · rw [gat, List.getD_eq_default _ _ (by omega)]; simp

include hgs in
theorem st_ok (j : ℕ) : ∀ g ∈ (st N Z gs j).1,
    g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
  induction j with
  | zero => simp [st]
  | succ j ih =>
    by_cases hd : Dead N Z gs j
    · rw [st_dead N Z gs hd]; exact ih
    · rw [st_keep N Z gs hd]
      intro g hg
      rcases List.mem_append.1 hg with hg | hg
      · exact ih g hg
      · rw [List.mem_singleton.1 hg]
        have := gat_ok gs hgs j
        simpa using this

theorem take_succ (j : ℕ) (hj : j < gs.length) : gs.take (j + 1) = gs.take j ++ [gat gs j] := by
  rw [List.take_succ_eq_append_getElem hj, gat, List.getD_eq_getElem _ _ hj]

include hgs in

theorem st_val (P : Finset ℕ) (j : ℕ) (hj : j ≤ gs.length) : ∀ w,
    ((st N Z gs j).2 w = none → (wiresFrom (gs.take j) (pruneInput N (P \ Z))).getD w false = false) ∧
    ∀ a, (st N Z gs j).2 w = some a → (wiresFrom (st N Z gs j).1 (pruneInput N P)).getD a false =
      (wiresFrom (gs.take j) (pruneInput N (P \ Z))).getD w false := by
  induction j with
  | zero =>
    intro w
    simp only [st, List.take_zero, wiresFrom, List.foldl_nil, inp_getD, Finset.mem_sdiff]
    constructor
    · intro h
      split_ifs at h with hw
      simp only [decide_eq_false_iff_not]; tauto
    · intro a h
      split_ifs at h with hw
      simp only [Option.some.injEq] at h
      subst h
      rw [decide_eq_decide]; tauto
  | succ j ih =>
    have H := ih (by omega)
    have hl1 : (wiresFrom (gs.take j) (pruneInput N (P \ Z))).length = N + j := by
      rw [length_wiresFrom, List.length_take]; simp [pruneInput]; omega
    have hl2 : (wiresFrom (st N Z gs j).1 (pruneInput N P)).length = N + (st N Z gs j).1.length := by
      rw [length_wiresFrom]; simp [pruneInput]
    have hok := gat_ok gs hgs j
    rw [take_succ gs j (by omega), wiresFrom_snoc]
    set V := wiresFrom (gs.take j) (pruneInput N (P \ Z)) with hV
    intro w
    rw [getD_snoc, hl1]
    by_cases hd : Dead N Z gs j
    · rw [st_dead N Z gs hd]
      by_cases hw : w = N + j
      · subst hw
        simp only [Function.update_self, ite_true]
        obtain ⟨i, hi, hoff⟩ := hd
        have hi0 := (H i).1 hoff
        rcases hok.1 with hop | hop
        · simp only [hop, ite_true]
          refine ⟨fun _ => ?_, fun a h => by simp at h⟩
          rw [← Bool.not_eq_true, GateOp.eval, List.all_eq_true]
          intro h
          have := h _ (List.mem_map.2 ⟨i, hi, rfl⟩)
          rw [hi0] at this; simp at this
        · simp only [hop, reduceCtorEq, ite_false]

          have hlen := hok.2
          constructor
          · intro h
            rw [List.head?_eq_none_iff, List.filterMap_eq_nil_iff] at h
            rw [← Bool.not_eq_true, GateOp.eval, List.any_eq_true]
            rintro ⟨b, hb, hb1⟩
            obtain ⟨i', hi', rfl⟩ := List.mem_map.1 hb
            have := (H i').1 (h i' hi')
            rw [this] at hb1; simp at hb1
          · intro a h
            obtain ⟨i', hi', hia⟩ := List.mem_filterMap.1 (List.mem_of_mem_head? (Option.mem_def.2 h))
            rw [(H i').2 a hia, GateOp.eval]
            have hne : i ≠ i' := by rintro rfl; rw [hoff] at hia; simp at hia

            have hall : ∀ b ∈ (gat gs j).inputs, b = i ∨ b = i' := by
              intro b hb
              by_contra hn
              push Not at hn
              have h3 : ({i, i', b} : Finset ℕ) ⊆ (gat gs j).inputs.toFinset := by
                intro c hc
                simp only [Finset.mem_insert, Finset.mem_singleton] at hc
                rcases hc with rfl | rfl | rfl <;> simpa
              have := Finset.card_le_card h3
              rw [Finset.card_eq_three.2 ⟨i, i', b, hne, fun e => hn.1 e.symm, fun e => hn.2 e.symm,
                rfl⟩] at this
              have := List.toFinset_card_le (gat gs j).inputs
              omega
            apply Bool.eq_iff_iff.2
            rw [List.any_eq_true]
            constructor
            · intro hv; exact ⟨_, List.mem_map.2 ⟨i', hi', rfl⟩, hv⟩
            · rintro ⟨b, hb, hb1⟩
              obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
              rcases hall c hc with rfl | rfl
              · rw [hi0] at hb1; simp at hb1
              · exact hb1
      · simp only [Function.update_of_ne hw, ite_eq_right hw]
        exact H w
    · rw [st_keep N Z gs hd]
      by_cases hw : w = N + j
      · subst hw
        simp only [Function.update_self, ite_true]
        refine ⟨fun h => by simp at h, fun a h => ?_⟩
        simp only [Option.some.injEq] at h
        subst h
        rw [wiresFrom_snoc, getD_snoc, hl2, ite_eq_left rfl]
        simp only [List.map_map]
        congr 1
        apply List.map_congr_left
        intro i hi
        obtain ⟨b, hb⟩ : ∃ b, (st N Z gs j).2 i = some b := by
          cases h : (st N Z gs j).2 i with
          | none => exact absurd ⟨i, hi, h⟩ hd
          | some b => exact ⟨b, rfl⟩
        simp only [Function.comp_apply, hb, Option.getD_some]
        exact (H i).2 b hb
      · simp only [Function.update_of_ne hw, ite_eq_right hw]
        refine ⟨(H w).1, fun a h => ?_⟩
        have hlt := st_lt N Z gs j w a h
        rw [wiresFrom_snoc, getD_snoc, hl2, ite_eq_right (by omega)]
        exact (H w).2 a h

def Live (o : ℕ) : ℕ → Prop :=
  Relation.ReflTransGen (fun g w => ∃ j < gs.length, g = N + j ∧ w ∈ (gat gs j).inputs) o

theorem live_dep (o : ℕ) (x y : List Bool) (hx : x.length = N) (hy : y.length = N)
    (h : ∀ i, Live N gs o i → x.getD i false = y.getD i false) (j : ℕ) (hj : j ≤ gs.length) :
    ∀ w, Live N gs o w →
      (wiresFrom (gs.take j) x).getD w false = (wiresFrom (gs.take j) y).getD w false := by
  induction j with
  | zero => intro w hw; simpa [wiresFrom] using h w hw
  | succ j ih =>
    intro w hw
    have H := ih (by omega)
    rw [take_succ gs j (by omega), wiresFrom_snoc, wiresFrom_snoc, getD_snoc, getD_snoc,
      length_wiresFrom, length_wiresFrom, hx, hy, List.length_take, Nat.min_eq_left (by omega)]
    split_ifs with hwj
    · congr 1
      apply List.map_congr_left
      intro a ha
      exact H a (hw.tail ⟨j, by omega, hwj, ha⟩)
    · exact H w hw

include hgs in

theorem kill_count (o : ℕ) (Z0 : Finset ℕ) (hZ0 : ∀ i ∈ Z0, i < N ∧ i ∈ Z ∧ Live N gs o i)
    (ho : (st N Z gs gs.length).2 o ≠ none) :
    Z0.card ≤ ((Finset.range gs.length).filter fun i => Dead N Z gs i).card := by
  set k := gs.length with hk
  let K := (Finset.range k).filter fun j => Dead N Z gs j ∧ Live N gs o (N + j)
  let Y := (Finset.range k).filter fun j => (st N Z gs k).2 (N + j) = none ∧ Live N gs o (N + j)
  let Q : Finset (Σ _ : ℕ, ℕ) := K.sigma fun j =>
    (gat gs j).inputs.toFinset.filter fun i => (st N Z gs j).2 i = none
  let W := Z0 ∪ Y.image fun j => N + j
  have hYK : Y ⊆ K := by
    intro j hj
    obtain ⟨hjk, hz, hl⟩ := Finset.mem_filter.1 hj
    refine Finset.mem_filter.2 ⟨hjk, ?_, hl⟩
    by_contra hd
    have hjk' := Finset.mem_range.1 hjk
    rw [st_final N Z gs (show j + 1 ≤ k by omega) (by omega), st_keep N Z gs hd] at hz
    simp at hz
  have hW : W ⊆ Q.image fun q => q.2 := by
    intro w hw
    have hw2 : (st N Z gs k).2 w = none ∧ Live N gs o w := by
      rcases Finset.mem_union.1 hw with h | h
      · obtain ⟨h1, h2, h3⟩ := hZ0 w h
        refine ⟨?_, h3⟩
        rw [st_final N Z gs (Nat.zero_le k) (by omega)]
        simp [st, h2]
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 h
        exact (Finset.mem_filter.1 hj).2
    have hne : w ≠ o := fun e => ho (e ▸ hw2.1)
    rcases Relation.ReflTransGen.cases_tail hw2.2 with e | ⟨g, hg, j, hj, rfl, hi⟩
    · exact absurd e hne
    · have hoff := st_off N Z gs (show j ≤ k by omega) hw2.1
      refine Finset.mem_image.2 ⟨⟨j, w⟩, Finset.mem_sigma.2 ⟨?_, ?_⟩, rfl⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, ⟨w, hi, hoff⟩, hg⟩
      · exact Finset.mem_filter.2 ⟨List.mem_toFinset.2 hi, hoff⟩
  have hWc : W.card = Z0.card + Y.card := by
    have : Disjoint Z0 (Y.image fun j => N + j) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 h2
      have := (hZ0 _ h1).1
      omega
    show (Z0 ∪ Y.image fun j => N + j).card = _
    rw [Finset.card_union_of_disjoint this,
      Finset.card_image_of_injective _ (fun a b h => by simpa using h)]
  have hQ : Q.card ≤ K.card + Y.card := by
    show (K.sigma _).card ≤ _
    rw [Finset.card_sigma]
    calc ∑ j ∈ K, ((gat gs j).inputs.toFinset.filter fun i => (st N Z gs j).2 i = none).card
        ≤ ∑ j ∈ K, (1 + if j ∈ Y then 1 else 0) := by
          apply Finset.sum_le_sum
          intro j hj
          obtain ⟨hjk, hd, hl⟩ := Finset.mem_filter.1 hj
          have hjk' := Finset.mem_range.1 hjk
          have hok := gat_ok gs hgs j
          have hc := List.toFinset_card_le (gat gs j).inputs
          have hf := Finset.card_filter_le (gat gs j).inputs.toFinset
            fun i => (st N Z gs j).2 i = none
          split_ifs with hY
          · omega
          ·
            have hsome : (st N Z gs k).2 (N + j) ≠ none := fun e =>
              hY (Finset.mem_filter.2 ⟨hjk, e, hl⟩)
            rw [st_final N Z gs (show j + 1 ≤ k by omega) (by omega), st_dead N Z gs hd] at hsome
            simp only [Function.update_self] at hsome
            obtain ⟨i, hi, hia⟩ : ∃ i ∈ (gat gs j).inputs, (st N Z gs j).2 i ≠ none := by
              by_contra hn
              push Not at hn
              apply hsome
              split_ifs
              · rfl
              · rw [List.head?_eq_none_iff, List.filterMap_eq_nil_iff]; exact hn
            have hlt : ((gat gs j).inputs.toFinset.filter fun i => (st N Z gs j).2 i = none).card <
                (gat gs j).inputs.toFinset.card :=
              Finset.card_lt_card (Finset.filter_ssubset.2 ⟨i, List.mem_toFinset.2 hi, hia⟩)
            omega
      _ = K.card + Y.card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_ite_mem,
            Finset.inter_eq_right.2 hYK, Finset.sum_const, smul_eq_mul, mul_one]
  have h1 := Finset.card_le_card hW
  have h2 := Finset.card_image_le (s := Q) (f := fun q => q.2)
  have h3 : K.card ≤ ((Finset.range k).filter fun i => Dead N Z gs i).card :=
    Finset.card_le_card fun j hj => by
      obtain ⟨a, b, _⟩ := Finset.mem_filter.1 hj
      exact Finset.mem_filter.2 ⟨a, b⟩
  omega

include hgs in

theorem kill (o : ℕ) (Z0 : Finset ℕ) (hZ0 : ∀ i ∈ Z0, i < N ∧ i ∈ Z ∧ Live N gs o i)
    (P0 : Finset ℕ) (hP0 : Circuit.eval ⟨gs, o⟩ (pruneInput N (P0 \ Z)) = true) :
    ∃ D : Circuit, Monotone2 D ∧ D.size + Z0.card ≤ gs.length ∧
      ∀ P, D.eval (pruneInput N P) = Circuit.eval ⟨gs, o⟩ (pruneInput N (P \ Z)) := by
  have hv : ∀ P, _ := fun P => st_val N Z gs hgs P gs.length le_rfl o
  simp only [List.take_length] at hv
  have ho : (st N Z gs gs.length).2 o ≠ none := by
    intro e
    have := (hv P0).1 e
    rw [show Circuit.eval ⟨gs, o⟩ (pruneInput N (P0 \ Z)) =
      (wiresFrom gs (pruneInput N (P0 \ Z))).getD o false from rfl, this] at hP0
    exact Bool.noConfusion hP0
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 ho
  refine ⟨⟨(st N Z gs gs.length).1, a⟩, st_ok N Z gs hgs _, ?_, fun P => (hv P).2 a ha⟩
  have h1 := kill_count N Z gs hgs o Z0 hZ0 ho
  have h2 := st_len N Z gs gs.length
  show (st N Z gs gs.length).1.length + Z0.card ≤ gs.length
  omega

end kill

theorem induced : ∀ (n m s : ℕ) (A : Fin n → Fin m → Bool) (R : Finset (Fin n)) (K : Finset (Fin m)), (∀ u ∈ R, ∃ v ∈ K, A u v = false) → (∀ v ∈ K, ∃ u ∈ R, A u v = false) → (∃ u ∈ R, ∃ v ∈ K, A u v = true) → PEqualNP.Represents.RepSizeAtMost A s → ∃ s' : ℕ, PEqualNP.Represents.RepSizeAtMost (fun u v => A u v && decide (u ∈ R) && decide (v ∈ K)) s' ∧ s' + ((Finset.univ.filter (fun a : Fin n => ∃ b : Fin m, A a b = true ∧ ∃ a' : Fin n, A a' b = false)).card + (Finset.univ.filter (fun b : Fin m => ∃ a : Fin n, A a b = true ∧ ∃ b' : Fin m, A a b' = false)).card) ≤ s + ((R.filter (fun a => ∃ b ∈ K, A a b = true)).card + (K.filter (fun b => ∃ a ∈ R, A a b = true)).card) := by
  intro n m s A R K hR hK ⟨u0, hu0, v0, hv0, h0⟩ ⟨⟨gs, o⟩, hC, hs, hrep⟩
  let BL := R.filter fun a => ∃ b ∈ K, A a b = true
  let BR := K.filter fun b => ∃ a ∈ R, A a b = true
  let Z : Finset ℕ := (Finset.univ.filter fun a : Fin n => a ∉ BL).image (fun a : Fin n => (a : ℕ)) ∪
    (Finset.univ.filter fun b : Fin m => b ∉ BR).image (fun b : Fin m => n + (b : ℕ))
  have hgs : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2 := hC
  have hop : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) := fun g hg => (hC g hg).1
  have hZl : ∀ a : Fin n, (a : ℕ) ∈ Z ↔ a ∉ BL := by
    intro a
    simp only [Z, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨x, hx, e⟩ | ⟨x, _, e⟩)
      · rwa [← Fin.ext e]
      · have := a.2; omega
    · exact fun h => Or.inl ⟨a, h, rfl⟩
  have hZr : ∀ b : Fin m, n + (b : ℕ) ∈ Z ↔ b ∉ BR := by
    intro b
    simp only [Z, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨x, _, e⟩ | ⟨x, hx, e⟩)
      · have := x.2; omega
      · rwa [← Fin.ext (show (x : ℕ) = b by omega)]
    · exact fun h => Or.inr ⟨b, h, rfl⟩
  have hmono : ∀ P Q : Finset ℕ, P ⊆ Q → Circuit.eval ⟨gs, o⟩ (pruneInput (n + m) P) = true →
      Circuit.eval ⟨gs, o⟩ (pruneInput (n + m) Q) = true := by
    intro P Q hPQ
    refine mono gs hop _ _ (by simp [pruneInput]) (fun i => ?_) _
    rw [inp_getD, inp_getD, decide_eq_true_eq, decide_eq_true_eq]
    exact fun ⟨a, b⟩ => ⟨a, hPQ b⟩
  have hA : ∀ (u : Fin n) (v : Fin m),
      Circuit.eval ⟨gs, o⟩ (pruneInput (n + m) {(u : ℕ), n + (v : ℕ)}) = A u v := by
    intro u v; rw [← oneEach_eq]; exact hrep u v
  have hoff : ∀ P w, ¬ Live (n + m) gs o w →
      Circuit.eval ⟨gs, o⟩ (pruneInput (n + m) P) = Circuit.eval ⟨gs, o⟩ (pruneInput (n + m) (P.erase w)) := by
    intro P w hw
    have := live_dep (n + m) gs o (pruneInput (n + m) P) (pruneInput (n + m) (P.erase w)) (by simp [pruneInput])
      (by simp [pruneInput]) (fun i hi => by
        rw [inp_getD, inp_getD, decide_eq_decide, Finset.mem_erase]
        have : i ≠ w := fun e => hw (e ▸ hi)
        tauto) gs.length le_rfl o Relation.ReflTransGen.refl
    rw [List.take_length] at this
    exact this
  have hL : ∀ u ∈ forcedL A, Live (n + m) gs o (u : ℕ) := by
    intro u hu
    obtain ⟨v, h1, u', h2⟩ := (Finset.mem_filter.1 hu).2
    by_contra hw
    have e := hoff {(u : ℕ), n + (v : ℕ)} u hw
    rw [hA, h1] at e
    have := hmono _ {(u' : ℕ), n + (v : ℕ)} (fun i hi => by
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
      tauto) e.symm
    rw [hA, h2] at this
    exact Bool.noConfusion this
  have hRr : ∀ v ∈ forcedR A, Live (n + m) gs o (n + (v : ℕ)) := by
    intro v hv
    obtain ⟨u, h1, w, h2⟩ := (Finset.mem_filter.1 hv).2
    by_contra hw
    have e := hoff {(u : ℕ), n + (v : ℕ)} (n + v) hw
    rw [hA, h1] at e
    have := hmono _ {(u : ℕ), n + (w : ℕ)} (fun i hi => by
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
      tauto) e.symm
    rw [hA, h2] at this
    exact Bool.noConfusion this
  have hBL : BL ⊆ forcedL A := by
    intro a ha
    obtain ⟨_, b, hb, hab⟩ := Finset.mem_filter.1 ha
    obtain ⟨a', _, ha'⟩ := hK b hb
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, b, hab, a', ha'⟩
  have hBR : BR ⊆ forcedR A := by
    intro b hb
    obtain ⟨_, a, ha, hab⟩ := Finset.mem_filter.1 hb
    obtain ⟨b', _, hb'⟩ := hR a ha
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, a, hab, b', hb'⟩
  let Z0 : Finset ℕ := (forcedL A \ BL).image (fun a : Fin n => (a : ℕ)) ∪
    (forcedR A \ BR).image (fun b : Fin m => n + (b : ℕ))
  have hZ0 : ∀ i ∈ Z0, i < n + m ∧ i ∈ Z ∧ Live (n + m) gs o i := by
    intro i hi
    rcases Finset.mem_union.1 hi with hi | hi
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hi
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 ha
      exact ⟨by have := a.2; omega, (hZl a).2 h2, hL a h1⟩
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hi
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hb
      exact ⟨by have := b.2; omega, (hZr b).2 h2, hRr b h1⟩
  have hZ0c : Z0.card = (forcedL A \ BL).card + (forcedR A \ BR).card := by
    have hdis : Disjoint ((forcedL A \ BL).image (fun a : Fin n => (a : ℕ)))
        ((forcedR A \ BR).image (fun b : Fin m => n + (b : ℕ))) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 h1
      obtain ⟨v, _, hv⟩ := Finset.mem_image.1 h2
      have := u.2
      omega
    show (_ ∪ _ : Finset ℕ).card = _
    rw [Finset.card_union_of_disjoint hdis,
      Finset.card_image_of_injective _ (fun a b h => Fin.ext h),
      Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa using h))]

  have hval : ∀ (u : Fin n) (v : Fin m),
      Circuit.eval ⟨gs, o⟩ (pruneInput (n + m) (({(u : ℕ), n + (v : ℕ)} : Finset ℕ) \ Z)) =
        (A u v && decide (u ∈ R) && decide (v ∈ K)) := by
    intro u v
    by_cases hu : u ∈ BL
    · by_cases hv : v ∈ BR
      · have hu' := (Finset.mem_filter.1 hu).1
        have hv' := (Finset.mem_filter.1 hv).1
        rw [show ({(u : ℕ), n + (v : ℕ)} : Finset ℕ) \ Z = {(u : ℕ), n + (v : ℕ)} from by
          rw [Finset.sdiff_eq_self_iff_disjoint, Finset.disjoint_left]
          intro i hi
          rcases Finset.mem_insert.1 hi with rfl | hi
          · rw [hZl]; exact fun h => h hu
          · rw [Finset.mem_singleton.1 hi, hZr]; exact fun h => h hv, hA]
        simp [hu', hv']
      ·
        have hu' := (Finset.mem_filter.1 hu).1
        obtain ⟨b, hb, hab⟩ := hR u hu'
        have e1 : (A u v && decide (u ∈ R) && decide (v ∈ K)) = false := by
          by_contra hne
          simp only [Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hne
          exact hv (Finset.mem_filter.2 ⟨hne.2, u, hne.1.2, hne.1.1⟩)
        rw [e1]
        by_contra hne
        rw [Bool.not_eq_false] at hne
        have := hmono _ {(u : ℕ), n + (b : ℕ)} (fun i hi => by
          obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hi
          rcases Finset.mem_insert.1 h1 with rfl | h1
          · simp
          · rw [Finset.mem_singleton.1 h1] at h2; exact absurd ((hZr v).2 hv) h2) hne
        rw [hA, hab] at this
        exact Bool.noConfusion this
    ·
      have e1 : (A u v && decide (u ∈ R) && decide (v ∈ K)) = false := by
        by_contra hne
        simp only [Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hne
        exact hu (Finset.mem_filter.2 ⟨hne.1.2, v, hne.2, hne.1.1⟩)
      rw [e1]
      by_contra hne
      rw [Bool.not_eq_false] at hne
      obtain ⟨b, hb, a, hab⟩ : ∃ b : Fin m, (n + (v : ℕ) ∉ Z → b = v) ∧ ∃ a : Fin n, A a b = false := by
        by_cases hv : v ∈ BR
        · obtain ⟨a, _, ha⟩ := hK v (Finset.mem_filter.1 hv).1
          exact ⟨v, fun _ => rfl, a, ha⟩
        · obtain ⟨a, _, ha⟩ := hK v0 hv0
          exact ⟨v0, fun h => absurd ((hZr v).2 hv) h, a, ha⟩
      have := hmono _ {(a : ℕ), n + (b : ℕ)} (fun i hi => by
        obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hi
        rcases Finset.mem_insert.1 h1 with rfl | h1
        · exact absurd ((hZl u).2 hu) h2
        · rw [Finset.mem_singleton.1 h1] at h2 ⊢
          rw [hb h2]; simp) hne
      rw [hA, hab] at this
      exact Bool.noConfusion this
  obtain ⟨D, hD1, hD2, hD3⟩ := kill (n + m) Z gs hgs o Z0 hZ0 {(u0 : ℕ), n + (v0 : ℕ)}
    (by rw [hval]; simp [h0, hu0, hv0])
  refine ⟨D.size, ⟨D, hD1, le_rfl, fun u v => ?_⟩, ?_⟩
  · rw [oneEach_eq, hD3, hval]
  · have c1 := Finset.card_sdiff_add_card_eq_card hBL
    have c2 := Finset.card_sdiff_add_card_eq_card hBR
    have hs' : gs.length ≤ s := hs
    have e1 : (Finset.univ.filter (fun a : Fin n => ∃ b : Fin m, A a b = true ∧
      ∃ a' : Fin n, A a' b = false)).card = (forcedL A).card := by unfold forcedL; congr
    have e2 : (Finset.univ.filter (fun b : Fin m => ∃ a : Fin n, A a b = true ∧
      ∃ b' : Fin m, A a b' = false)).card = (forcedR A).card := by unfold forcedR; congr
    have e3 : (R.filter (fun a => ∃ b ∈ K, A a b = true)).card = BL.card := by congr
    have e4 : (K.filter (fun b => ∃ a ∈ R, A a b = true)).card = BR.card := by congr
    rw [e1, e2]
    omega


theorem parentEdgeCount {n : ℕ} (A : Fin n → Fin n → Bool) (J : Finset (Fin n))
    (p : Fin n → Fin n)
    (classify : ∀ a b, A a b = true → (a ∈ J ∧ b ∈ J) ∨
      (a ∉ J ∧ p a = b) ∨ (b ∉ J ∧ p b = a)) :
    (Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2 ∧ A e.1 e.2 = true)).card ≤
      (Finset.univ.filter (fun e : Fin n × Fin n =>
        e.1 < e.2 ∧ e.1 ∈ J ∧ e.2 ∈ J ∧ A e.1 e.2 = true)).card + (n - J.card) := by
  classical
  let inside := Finset.univ.filter (fun e : Fin n × Fin n =>
    e.1 < e.2 ∧ e.1 ∈ J ∧ e.2 ∈ J ∧ A e.1 e.2 = true)
  let edge (a : Fin n) := if a < p a then (a, p a) else (p a, a)
  have sub : Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2 ∧ A e.1 e.2 = true) ⊆
      inside ∪ Jᶜ.image edge := by
    rintro ⟨a,b⟩ h
    obtain ⟨_,hab,hA⟩ := Finset.mem_filter.mp h
    rcases classify a b hA with both | ⟨ha,hp⟩ | ⟨hb,hp⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hab,both.1,both.2,hA⟩)
    · apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨a,Finset.mem_compl.mpr ha,by simp [edge,hp,hab]⟩
    · apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨b,Finset.mem_compl.mpr hb,by simp [edge,hp,not_lt_of_gt hab]⟩
  calc
    _ ≤ _ := Finset.card_le_card sub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ inside.card + Jᶜ.card := Nat.add_le_add_left Finset.card_image_le _
    _ = _ := by simp [inside, Finset.card_compl]

theorem pendantTransfer :
    ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (J T0 : Finset (Fin n)) (p : Fin n → Fin n),
      (∀ a b, adj a b = adj b a) → (∀ a, adj a a = false) →
      (∀ a ∈ J, ∃ b ∈ J, adj a b = true) →
      (∀ a, a ∉ J → adj a (p a) = true) →
      (∀ a b, adj a b = true → (a ∈ J ∧ b ∈ J) ∨ (a ∉ J ∧ p a = b) ∨ (b ∉ J ∧ p b = a)) →
      (∀ a b, adj a b = true → a ∈ T0 ∨ b ∈ T0) →
      (∀ T : Finset (Fin n), (∀ a ∈ J, ∀ b ∈ J, adj a b = true → a ∈ T ∨ b ∈ T) → T0.card ≤ T.card) →
      (∀ s' : ℕ, PEqualNP.Represents.RepSizeAtMost
          (fun a b => adj a b && decide (a ∈ J) && decide (b ∈ J)) s' →
        J.card + (Finset.univ.filter (fun e : Fin n × Fin n =>
          e.1 < e.2 ∧ e.1 ∈ J ∧ e.2 ∈ J ∧ adj e.1 e.2 = true)).card + T0.card ≤ s' + 1) →
      ∀ s : ℕ, (PEqualNP.Represents.RepSizeAtMost adj s ↔
        ∃ T : Finset (Fin n), (∀ a b, adj a b = true → a ∈ T ∨ b ∈ T) ∧
          n + (Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2 ∧ adj e.1 e.2 = true)).card
            + T.card ≤ s + 1) := by
  classical
  intro n adj J T0 p hs hd kept parent classify cover0 minimal base s
  have nb (a : Fin n) : ∃ b, adj a b = true := by
    by_cases h : a ∈ J
    · obtain ⟨b,_,hb⟩ := kept a h
      exact ⟨b,hb⟩
    · exact ⟨p a,parent a h⟩
  constructor
  · intro rep
    refine ⟨T0,cover0,?_⟩
    by_cases j : J.Nonempty
    · obtain ⟨x,hx⟩ := j
      obtain ⟨y,hy,hxy⟩ := kept x hx
      obtain ⟨s',masked,bd⟩ := induced n n s adj J J (fun a ha => ⟨a,ha,hd a⟩)
        (fun a ha => ⟨a,ha,hd a⟩) ⟨x,hx,y,hy,hxy⟩ rep
      have rows (a : Fin n) : ∃ b, adj a b = true ∧ ∃ c, adj c b = false := by
        obtain ⟨b,h⟩ := nb a
        exact ⟨b,h,b,hd b⟩
      have cols (b : Fin n) : ∃ a, adj a b = true ∧ ∃ c, adj a c = false := by
        obtain ⟨a,h⟩ := nb b
        exact ⟨a,(hs a b).trans h,a,hd a⟩
      simp [rows,cols] at bd
      have left := Finset.card_le_card (Finset.filter_subset (fun a => ∃ b ∈ J, adj a b = true) J)
      have right := Finset.card_le_card (Finset.filter_subset (fun b => ∃ a ∈ J, adj a b = true) J)
      have core := base s' masked
      have edges := parentEdgeCount adj J p classify
      have jle : J.card ≤ n := by simpa using J.card_le_univ
      omega
    · have empty := Finset.not_nonempty_iff_eq_empty.mp j
      have hmin := minimal ∅ (by simp [empty])
      have t : T0 = ∅ := Finset.card_eq_zero.mp (by simpa using hmin)
      have hn : n = 0 := by
        by_contra hn
        let a : Fin n := ⟨0,by omega⟩
        obtain ⟨b,hb⟩ := nb a
        simpa [t] using cover0 a b hb
      subst n
      simp [t]
  · rintro ⟨T,hT,cost⟩
    apply tableUpper adj hs hd T hT
    by_cases hn : n = 0
    · omega
    · let a : Fin n := ⟨0,by omega⟩
      obtain ⟨b,hb⟩ := nb a
      have pos := Finset.card_pos.mpr (show T.Nonempty from
        (hT a b hb).elim (fun h => ⟨a,h⟩) (fun h => ⟨b,h⟩))
      omega

theorem run (φ : ℕ → ℕ) :
    ∀ (gs : List Gate) (W W' : List Bool),
      (∀ k, k < gs.length → ∀ i, (φ i = W'.length + k ↔ i = W.length + k)) →
      (∀ i, W.getD i false = W'.getD (φ i) false) →
      ∀ i, (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) W).getD i false
        = ((gs.map fun g => ({ op := g.op, inputs := g.inputs.map φ } : Gate)).foldl
            (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) W').getD (φ i) false := by
  intro gs
  induction gs with
  | nil => intro W W' _ h; simpa using h
  | cons g gs ih =>
    intro W W' hφ h
    simp only [List.foldl_cons, List.map_cons]
    apply ih
    · intro k hk i
      have := hφ (k + 1) (by simp; omega) i
      simp only [List.length_append, List.length_singleton]
      constructor
      · intro hi; exact by have := this.1 (by omega); omega
      · intro hi; exact by have := this.2 (by omega); omega
    · intro i
      rw [getD_snoc, getD_snoc]
      have hb : g.op.eval (g.inputs.map fun i => W.getD i false)
          = g.op.eval ((g.inputs.map φ).map fun i => W'.getD i false) := by
        rw [List.map_map]; congr 1; apply List.map_congr_left; intro j _; exact h j
      have h0 := hφ 0 (by simp) i
      simp only [Nat.add_zero] at h0
      by_cases hi : i = W.length
      · rw [ite_eq_left hi, ite_eq_left (h0.2 hi)]; exact hb
      · rw [ite_eq_right hi, ite_eq_right (fun h' => hi (h0.1 h'))]; exact h i

theorem reindexTable (n n' m m' s : ℕ) (A : Fin n → Fin n' → Bool) (e : Fin m → Fin n) (f : Fin m' → Fin n')
    (he : Function.Injective e) (hf : Function.Injective f) (hA : RepSizeAtMost A s) :
    RepSizeAtMost (fun u v => A (e u) (f v)) s := by
  classical
  obtain ⟨C, hmono, hsize, hrep⟩ := hA
  set L := C.gates.length with hL
  set BIG := m + m' + L with hBIG
  let φ : ℕ → ℕ := fun i =>
    if h1 : i < n then
      (if h : ∃ u : Fin m, (e u : ℕ) = i then ((Classical.choose h : Fin m) : ℕ) else BIG)
    else if h2 : i < n + n' then
      (if h : ∃ v : Fin m', (f v : ℕ) = i - n then m + ((Classical.choose h : Fin m') : ℕ) else BIG)
    else m + m' + (i - (n + n'))
  refine ⟨⟨C.gates.map fun g => ({ op := g.op, inputs := g.inputs.map φ } : Gate), φ C.output⟩,
    ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_map] at hg
    obtain ⟨g0, hg0, rfl⟩ := hg
    have := hmono g0 hg0
    simpa using this
  · simpa [Circuit.size] using hsize
  · intro u v
    have key := run φ C.gates (oneEach (e u) (f v)) (oneEach u v) ?_ ?_ C.output
    · have h1 := hrep (e u) (f v)
      simp only [Circuit.eval, Circuit.wires] at h1 ⊢
      rw [← h1, key]
    · intro k hk i
      simp only [oneEach, List.length_append, List.length_ofFn]
      simp only [φ]
      constructor
      · intro hi
        split_ifs at hi with h1 h3 h2 h4
        · have := (Classical.choose h3).isLt; omega
        · omega
        · have := (Classical.choose h4).isLt; omega
        · omega
        · omega
      · intro hi
        rw [dite_eq_right (by omega), dite_eq_right (by omega)]; omega
    · intro i
      simp only [φ]
      by_cases h1 : i < n
      · rw [dite_eq_left h1]
        have hx : (oneEach (e u) (f v)).getD i false = decide (i = (e u : ℕ)) := by
          simp only [oneEach]
          rw [List.getD_append _ _ _ _ (by simpa using h1)]
          simp [List.getD_eq_getElem?_getD, h1, Fin.ext_iff]
        rw [hx]
        split_ifs with h3
        · have hc := Classical.choose_spec h3
          have hlt := (Classical.choose h3).isLt
          have hy : (oneEach u v).getD ((Classical.choose h3 : Fin _) : ℕ) false
              = decide (((Classical.choose h3 : Fin _) : ℕ) = (u : ℕ)) := by
            simp only [oneEach]
            rw [List.getD_append _ _ _ _ (by simp)]
            simp [List.getD_eq_getElem?_getD, hlt, Fin.ext_iff]
          rw [hy]
          apply decide_eq_decide.2
          constructor
          · intro h; exact congrArg Fin.val (he (Fin.ext (hc.trans h)))
          · intro h; rw [← hc, show Classical.choose h3 = u from Fin.ext h]
        · rw [List.getD_eq_default _ _ (by simp [oneEach]; omega)]
          simp only [decide_eq_false_iff_not]
          intro h; exact h3 ⟨u, h.symm⟩
      · rw [dite_eq_right h1]
        by_cases h2 : i < n + n'
        · rw [dite_eq_left h2]
          have hx : (oneEach (e u) (f v)).getD i false = decide (i - n = (f v : ℕ)) := by
            simp only [oneEach]
            rw [List.getD_append_right _ _ _ _ (by simp; omega)]
            simp only [List.length_ofFn]
            simp [List.getD_eq_getElem?_getD, show i - n < n' by omega, Fin.ext_iff]
          rw [hx]
          split_ifs with h3
          · have hc := Classical.choose_spec h3
            have hlt := (Classical.choose h3).isLt
            have hy : (oneEach u v).getD (m + ((Classical.choose h3 : Fin _) : ℕ)) false
                = decide (((Classical.choose h3 : Fin _) : ℕ) = (v : ℕ)) := by
              simp only [oneEach]
              rw [List.getD_append_right _ _ _ _ (by simp)]
              simp only [List.length_ofFn, Nat.add_sub_cancel_left]
              simp [List.getD_eq_getElem?_getD, hlt, Fin.ext_iff]
            rw [hy]
            apply decide_eq_decide.2
            constructor
            · intro h; exact congrArg Fin.val (hf (Fin.ext (hc.trans h)))
            · intro h; rw [← hc, show Classical.choose h3 = v from Fin.ext h]
          · rw [List.getD_eq_default _ _ (by simp [oneEach]; omega)]
            simp only [decide_eq_false_iff_not]
            intro h; exact h3 ⟨v, h.symm⟩
        · rw [dite_eq_right h2]
          rw [List.getD_eq_default _ _ (by simp [oneEach]; omega),
            List.getD_eq_default _ _ (by simp [oneEach])]

abbrev CycBGate := Bool × ℕ × ℕ
abbrev CycBDag := List CycBGate

def CycevalOp (op : Bool) (a b : Bool) : Bool :=
  if op then a && b else a || b

def Cycbstep (w : List Bool) (g : CycBGate) : List Bool :=
  w ++ [CycevalOp g.1 (w.getD g.2.1 false) (w.getD g.2.2 false)]

def CycevalBDag (D : CycBDag) (x : List Bool) : List Bool :=
  D.foldl Cycbstep x

lemma Cycbstep_length (w : List Bool) (g : CycBGate) : (Cycbstep w g).length = w.length + 1 := by
  simp [Cycbstep]

lemma CycevalBDag_length (D : CycBDag) (x : List Bool) :
    (CycevalBDag D x).length = x.length + D.length := by
  induction D generalizing x with
  | nil => simp [CycevalBDag]
  | cons g gs ih =>
    simp only [CycevalBDag, List.foldl_cons] at ih ⊢
    rw [ih, Cycbstep_length, List.length_cons]
    omega

lemma CycevalBDag_getD_lt (D : CycBDag) (x : List Bool) (i : ℕ) (hi : i < x.length) :
    (CycevalBDag D x).getD i false = x.getD i false := by
  induction D generalizing x with
  | nil => rfl
  | cons g gs ih =>
    simp only [CycevalBDag, List.foldl_cons] at ih ⊢
    rw [ih (Cycbstep x g) (by rw [Cycbstep_length]; omega)]
    simp only [Cycbstep, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma CycevalBDag_append (D1 D2 : CycBDag) (x : List Bool) :
    CycevalBDag (D1 ++ D2) x = CycevalBDag D2 (CycevalBDag D1 x) := by
  simp [CycevalBDag, List.foldl_append]

lemma CycevalBDag_gate (D : CycBDag) (x : List Bool) (j : ℕ) (hj : j < D.length) :
    (CycevalBDag D x).getD (x.length + j) false =
      CycevalOp (D[j]).1 ((CycevalBDag D x).getD (D[j]).2.1 false)
        ((CycevalBDag D x).getD (D[j]).2.2 false) → True := fun _ => trivial

def CycWellFormed (m : ℕ) (D : CycBDag) : Prop :=
  ∀ j (hj : j < D.length), (D[j]).2.1 < m + j ∧ (D[j]).2.2 < m + j ∧ (D[j]).2.1 ≠ (D[j]).2.2

lemma CycevalBDag_at_gate {m : ℕ} {D : CycBDag} (hWF : CycWellFormed m D) (x : List Bool)
    (hx : x.length = m) (j : ℕ) (hj : j < D.length) :
    (CycevalBDag D x).getD (m + j) false =
      CycevalOp (D[j]).1 ((CycevalBDag D x).getD (D[j]).2.1 false)
        ((CycevalBDag D x).getD (D[j]).2.2 false) := by
  have hsplit : D = D.take j ++ [D[j]] ++ D.drop (j + 1) := by
    have h2 : D.drop j = D[j] :: D.drop (j + 1) := List.drop_eq_getElem_cons hj
    calc D = D.take j ++ D.drop j := (List.take_append_drop j D).symm
      _ = D.take j ++ (D[j] :: D.drop (j + 1)) := by rw [h2]
      _ = D.take j ++ [D[j]] ++ D.drop (j + 1) := by simp
  have hlen : (CycevalBDag (D.take j) x).length = m + j := by
    rw [CycevalBDag_length, hx, List.length_take, Nat.min_eq_left (Nat.le_of_lt hj)]
  have hpref : ∀ i < m + j, (CycevalBDag D x).getD i false = (CycevalBDag (D.take j) x).getD i false := by
    intro i hi
    conv_lhs => rw [hsplit]
    rw [CycevalBDag_append, CycevalBDag_append,
        CycevalBDag_getD_lt _ _ i (by rw [CycevalBDag_length, hlen]; simp; omega),
        CycevalBDag_getD_lt _ _ i (by rw [hlen]; exact hi)]
  obtain ⟨ha, hb, _⟩ := hWF j hj
  rw [hpref _ ha, hpref _ hb]
  conv_lhs => rw [hsplit]
  rw [CycevalBDag_append, CycevalBDag_append,
      CycevalBDag_getD_lt _ _ (m + j) (by rw [CycevalBDag_length, hlen]; simp)]
  simp only [CycevalBDag, List.foldl_cons, List.foldl_nil, Cycbstep]
  rw [← hlen]
  simp only [CycevalBDag, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl,
    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

lemma CycevalBDag_mono (D : CycBDag) (x y : List Bool) (hlen : x.length = y.length)
    (hle : ∀ i, x.getD i false = true → y.getD i false = true) :
    ∀ i, (CycevalBDag D x).getD i false = true → (CycevalBDag D y).getD i false = true := by
  induction D generalizing x y with
  | nil => exact hle
  | cons g gs ih =>
    simp only [CycevalBDag, List.foldl_cons] at ih ⊢
    apply ih (Cycbstep x g) (Cycbstep y g) (by simp [Cycbstep, hlen])
    intro i hi
    by_cases hlt : i < x.length
    · rw [Cycbstep, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt] at hi
      rw [Cycbstep, List.getD_eq_getElem?_getD, List.getElem?_append_left (hlen ▸ hlt)]
      exact hle i (by simpa [List.getD_eq_getElem?_getD] using hi)
    · by_cases heq : i = x.length
      · subst heq
        simp only [Cycbstep, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl,
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some] at hi
        rw [Cycbstep, hlen, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl,
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        cases h1 : g.1 <;> simp only [CycevalOp, h1, Bool.false_eq_true, ite_true, ite_false] at hi ⊢
        · rw [Bool.or_eq_true] at hi ⊢
          exact hi.imp (hle _) (hle _)
        · rw [Bool.and_eq_true] at hi ⊢
          exact ⟨hle _ hi.1, hle _ hi.2⟩
      · have hge : (Cycbstep x g).length ≤ i := by simp [Cycbstep]; omega
        rw [List.getD_eq_default _ _ hge] at hi
        exact Bool.noConfusion hi

inductive CycWireRef
  | cFalse
  | cTrue
  | wire (idx : ℕ)
  deriving DecidableEq

def CycevalRef (w : List Bool) : CycWireRef → Bool
  | .cFalse => false
  | .cTrue => true
  | .wire i => w.getD i false

def CycrefOk (lim : ℕ) : CycWireRef → Prop
  | .cFalse => True
  | .cTrue => True
  | .wire i => i < lim

def CycfoldBin (m : ℕ) (D : CycBDag) (op : Bool) (r1 r2 : CycWireRef) : CycBDag × CycWireRef :=
  if op then
    match r1, r2 with
    | .cFalse, _ => (D, .cFalse)
    | _, .cFalse => (D, .cFalse)
    | .cTrue, r => (D, r)
    | r, .cTrue => (D, r)
    | .wire a, .wire b =>
      if a = b then (D, .wire a) else (D ++ [(true, a, b)], .wire (m + D.length))
  else
    match r1, r2 with
    | .cTrue, _ => (D, .cTrue)
    | _, .cTrue => (D, .cTrue)
    | .cFalse, r => (D, r)
    | r, .cFalse => (D, r)
    | .wire a, .wire b =>
      if a = b then (D, .wire a) else (D ++ [(false, a, b)], .wire (m + D.length))

lemma CycfoldBin_spec (m : ℕ) (D : CycBDag) (hWF : CycWellFormed m D) (op : Bool) (r1 r2 : CycWireRef)
    (hr1 : CycrefOk (m + D.length) r1) (hr2 : CycrefOk (m + D.length) r2) :
    let res := CycfoldBin m D op r1 r2
    CycWellFormed m res.1 ∧
    (D.length ≤ res.1.length ∧ res.1.length ≤ D.length + 1) ∧
    CycrefOk (m + res.1.length) res.2 ∧
    (∀ (x : List Bool), x.length = m →
      (∀ i < m + D.length, (CycevalBDag res.1 x).getD i false = (CycevalBDag D x).getD i false) ∧
      CycevalRef (CycevalBDag res.1 x) res.2 =
        CycevalOp op (CycevalRef (CycevalBDag D x) r1) (CycevalRef (CycevalBDag D x) r2)) := by
  dsimp only
  unfold CycfoldBin
  cases op
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases r1 <;> cases r2 <;> dsimp only
    · exact ⟨hWF, ⟨le_rfl, by omega⟩, trivial, fun x _ => ⟨fun _ _ => rfl, rfl⟩⟩
    · exact ⟨hWF, ⟨le_rfl, by omega⟩, trivial, fun x _ => ⟨fun _ _ => rfl, rfl⟩⟩
    · exact ⟨hWF, ⟨le_rfl, by omega⟩, hr2, fun x _ => ⟨fun _ _ => rfl, by simp [CycevalRef, CycevalOp]⟩⟩
    · exact ⟨hWF, ⟨le_rfl, by omega⟩, trivial, fun x _ => ⟨fun _ _ => rfl, rfl⟩⟩
    · exact ⟨hWF, ⟨le_rfl, by omega⟩, trivial, fun x _ => ⟨fun _ _ => rfl, rfl⟩⟩
    · exact ⟨hWF, ⟨le_rfl, by omega⟩, trivial, fun x _ => ⟨fun _ _ => rfl, by simp [CycevalRef, CycevalOp]⟩⟩
    · exact ⟨hWF, ⟨le_rfl, by omega⟩, hr1, fun x _ => ⟨fun _ _ => rfl, by simp [CycevalRef, CycevalOp]⟩⟩
    · exact ⟨hWF, ⟨le_rfl, by omega⟩, trivial, fun x _ => ⟨fun _ _ => rfl, by simp [CycevalRef, CycevalOp]⟩⟩
    · rename_i a b
      split_ifs with hab
      · subst hab; dsimp only
        exact ⟨hWF, ⟨le_rfl, by omega⟩, hr1, fun x _ => ⟨fun _ _ => rfl, by simp [CycevalRef, CycevalOp]⟩⟩
      · refine ⟨?_, ⟨by simp, by simp⟩, by simp [CycrefOk], fun x hx => ?_⟩
        · intro j hj
          simp only [List.length_append, List.length_singleton] at hj
          by_cases hlt : j < D.length
          · simpa [List.getElem_append_left hlt] using hWF j hlt
          · have heq : j = D.length := by omega
            subst heq
            simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
            exact ⟨hr1, hr2, hab⟩
        · have hlen : (CycevalBDag D x).length = m + D.length := by rw [CycevalBDag_length, hx]
          refine ⟨fun i hi => ?_, ?_⟩
          · rw [CycevalBDag_append, CycevalBDag_getD_lt _ _ i (by rw [hlen]; exact hi)]
          · rw [CycevalBDag_append]
            simp only [CycevalRef, CycevalBDag, List.foldl_cons, List.foldl_nil, Cycbstep]
            rw [← hlen]
            simp only [CycevalBDag, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl,
              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  · simp only [↓reduceIte]
    cases r1 <;> cases r2 <;> dsimp only
    · exact ⟨hWF, ⟨le_rfl, by omega⟩, trivial, fun x _ => ⟨fun _ _ => rfl, rfl⟩⟩
    · exact ⟨hWF, ⟨le_rfl, by omega⟩, trivial, fun x _ => ⟨fun _ _ => rfl, rfl⟩⟩
    · exact ⟨hWF, ⟨le_rfl, by omega⟩, trivial, fun x _ => ⟨fun _ _ => rfl, by simp [CycevalRef, CycevalOp]⟩⟩
    · exact ⟨hWF, ⟨le_rfl, by omega⟩, trivial, fun x _ => ⟨fun _ _ => rfl, rfl⟩⟩
    · exact ⟨hWF, ⟨le_rfl, by omega⟩, trivial, fun x _ => ⟨fun _ _ => rfl, rfl⟩⟩
    · exact ⟨hWF, ⟨le_rfl, by omega⟩, hr2, fun x _ => ⟨fun _ _ => rfl, by simp [CycevalRef, CycevalOp]⟩⟩
    · exact ⟨hWF, ⟨le_rfl, by omega⟩, trivial, fun x _ => ⟨fun _ _ => rfl, by simp [CycevalRef, CycevalOp]⟩⟩
    · exact ⟨hWF, ⟨le_rfl, by omega⟩, hr1, fun x _ => ⟨fun _ _ => rfl, by simp [CycevalRef, CycevalOp]⟩⟩
    · rename_i a b
      split_ifs with hab
      · subst hab; dsimp only
        exact ⟨hWF, ⟨le_rfl, by omega⟩, hr1, fun x _ => ⟨fun _ _ => rfl, by simp [CycevalRef, CycevalOp]⟩⟩
      · refine ⟨?_, ⟨by simp, by simp⟩, by simp [CycrefOk], fun x hx => ?_⟩
        · intro j hj
          simp only [List.length_append, List.length_singleton] at hj
          by_cases hlt : j < D.length
          · simpa [List.getElem_append_left hlt] using hWF j hlt
          · have heq : j = D.length := by omega
            subst heq
            simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
            exact ⟨hr1, hr2, hab⟩
        · have hlen : (CycevalBDag D x).length = m + D.length := by rw [CycevalBDag_length, hx]
          refine ⟨fun i hi => ?_, ?_⟩
          · rw [CycevalBDag_append, CycevalBDag_getD_lt _ _ i (by rw [hlen]; exact hi)]
          · rw [CycevalBDag_append]
            simp only [CycevalRef, CycevalBDag, List.foldl_cons, List.foldl_nil, Cycbstep]
            rw [← hlen]
            simp only [CycevalBDag, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl,
              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

lemma CycfoldBin_ne_cTrue (m : ℕ) (D : CycBDag) (op : Bool) (r1 r2 : CycWireRef)
    (hr1 : r1 ≠ .cTrue) (hr2 : r2 ≠ .cTrue) : (CycfoldBin m D op r1 r2).2 ≠ .cTrue := by
  unfold CycfoldBin
  cases op
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases r1 with
    | cTrue => exact (hr1 rfl).elim
    | cFalse => cases r2 with | cTrue => exact (hr2 rfl).elim | _ => simp
    | wire a =>
      cases r2 with
      | cTrue => exact (hr2 rfl).elim
      | cFalse => simp
      | wire b => dsimp only; split_ifs <;> simp
  · simp only [↓reduceIte]
    cases r1 with
    | cTrue => exact (hr1 rfl).elim
    | cFalse => cases r2 <;> simp
    | wire a =>
      cases r2 with
      | cTrue => exact (hr2 rfl).elim
      | cFalse => simp
      | wire b => dsimp only; split_ifs <;> simp

lemma CycfoldBin_eq_cFalse_iff (m : ℕ) (D : CycBDag) (op : Bool) (r1 r2 : CycWireRef)
    (hr1 : r1 ≠ .cTrue) (hr2 : r2 ≠ .cTrue) :
    (CycfoldBin m D op r1 r2).2 = .cFalse ↔
      (op = true ∧ (r1 = .cFalse ∨ r2 = .cFalse)) ∨
      (op = false ∧ r1 = .cFalse ∧ r2 = .cFalse) := by
  unfold CycfoldBin
  cases op
  · simp only [Bool.false_eq_true, ↓reduceIte, false_and, true_and, false_or]
    cases r1 with
    | cTrue => exact (hr1 rfl).elim
    | cFalse => cases r2 <;> simp
    | wire a =>
      cases r2 with
      | cTrue => exact (hr2 rfl).elim
      | cFalse => simp
      | wire b => dsimp only; split_ifs <;> simp
  · simp only [↓reduceIte, true_and, Bool.true_eq_false, false_and, or_false]
    cases r1 with
    | cTrue => exact (hr1 rfl).elim
    | cFalse => cases r2 <;> simp
    | wire a =>
      cases r2 with
      | cTrue => exact (hr2 rfl).elim
      | cFalse => simp
      | wire b => dsimp only; split_ifs <;> simp

lemma CycfoldBin_len_of_cFalse (m : ℕ) (D : CycBDag) (op : Bool) (r1 r2 : CycWireRef)
    (h : r1 = .cFalse ∨ r2 = .cFalse) : (CycfoldBin m D op r1 r2).1.length = D.length := by
  unfold CycfoldBin
  cases op <;> rcases h with rfl | rfl
  · simp only [Bool.false_eq_true, ↓reduceIte]; cases r2 <;> rfl
  · simp only [Bool.false_eq_true, ↓reduceIte]; cases r1 <;> rfl
  · simp only [↓reduceIte]
  · simp only [↓reduceIte]; cases r1 <;> rfl

lemma CycrefOk_mono {a b : ℕ} (h : a ≤ b) {r : CycWireRef} (hr : CycrefOk a r) : CycrefOk b r := by
  cases r with
  | cFalse => trivial
  | cTrue => trivial
  | wire i => exact Nat.lt_of_lt_of_le hr h

lemma CycevalRef_congr {w1 w2 : List Bool} {lim : ℕ} (r : CycWireRef) (hr : CycrefOk lim r)
    (heq : ∀ i < lim, w1.getD i false = w2.getD i false) :
    CycevalRef w1 r = CycevalRef w2 r := by
  cases r with
  | cFalse => rfl
  | cTrue => rfl
  | wire i => exact heq i hr

lemma Cyccompile_monotone2 (m : ℕ) (C : Circuit) (hmono : Monotone2 C) :
    ∃ (D : CycBDag) (r : CycWireRef),
      CycWellFormed m D ∧ D.length ≤ C.gates.length ∧ CycrefOk (m + D.length) r ∧
      ∀ x : List Bool, x.length = m → CycevalRef (CycevalBDag D x) r = C.eval x := by
  suffices h : ∀ (gs : List Gate), (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) →
      ∃ (D : CycBDag) (env : List CycWireRef),
        CycWellFormed m D ∧ D.length ≤ gs.length ∧ env.length = m + gs.length ∧
        (∀ r ∈ env, CycrefOk (m + D.length) r) ∧
        ∀ x : List Bool, x.length = m → ∀ i,
          CycevalRef (CycevalBDag D x) (env.getD i .cFalse) =
            (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)]) x).getD i false by
    obtain ⟨D, env, hWF, hlen, _, hok, hev⟩ := h C.gates hmono
    refine ⟨D, env.getD C.output .cFalse, hWF, hlen, ?_, fun x hx => hev x hx C.output⟩
    by_cases ho : C.output < env.length
    · rw [List.getD_eq_getElem _ _ ho]; exact hok _ (List.getElem_mem ho)
    · rw [List.getD_eq_default _ _ (by omega)]; trivial
  intro gs hgs
  induction gs using List.reverseRecOn with
  | nil =>
    refine ⟨[], List.ofFn (fun i : Fin m => CycWireRef.wire i.val), fun j hj => by simp at hj,
      le_rfl, by simp, ?_, ?_⟩
    · intro r hr
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
      simp [CycrefOk]
    · intro x hx i
      by_cases hi : i < m
      · rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_ofFn]; rfl
      · simp only [List.foldl_nil]
        rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by rw [hx]; omega)]; rfl
  | append_singleton gs g ih =>
    obtain ⟨D, env, hWF, hlen, helen, hok, hev⟩ :=
      ih (fun g' hg' => hgs g' (List.mem_append_left _ hg'))
    obtain ⟨hgop, hgin⟩ := hgs g (List.mem_append_right _ (List.mem_singleton_self _))
    have hgetOk : ∀ k, CycrefOk (m + D.length) (env.getD k .cFalse) := by
      intro k
      by_cases hk : k < env.length
      · rw [List.getD_eq_getElem _ _ hk]; exact hok _ (List.getElem_mem hk)
      · rw [List.getD_eq_default _ _ (by omega)]; trivial
    have hfoldlen : ∀ x : List Bool, x.length = m →
        (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)]) x).length = m + gs.length := by
      intro x hx
      have : ∀ (ls : List Gate) (w : List Bool),
          (ls.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)]) w).length = w.length + ls.length := by
        intro ls
        induction ls with
        | nil => intro w; simp
        | cons a as iha =>
          intro w; rw [List.foldl_cons, iha]; simp; omega
      rw [this, hx]
    have hstepRef : ∀ (op : Bool) (r1 r2 : CycWireRef),
        CycrefOk (m + D.length) r1 → CycrefOk (m + D.length) r2 →
        (∀ x : List Bool, x.length = m →
          g.op.eval (g.inputs.map fun k =>
            (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)]) x).getD k false) =
          CycevalOp op (CycevalRef (CycevalBDag D x) r1) (CycevalRef (CycevalBDag D x) r2)) →
        ∃ (D' : CycBDag) (env' : List CycWireRef),
          CycWellFormed m D' ∧ D'.length ≤ (gs ++ [g]).length ∧ env'.length = m + (gs ++ [g]).length ∧
          (∀ r ∈ env', CycrefOk (m + D'.length) r) ∧
          ∀ x : List Bool, x.length = m → ∀ i,
            CycevalRef (CycevalBDag D' x) (env'.getD i .cFalse) =
              ((gs ++ [g]).foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)]) x).getD i false := by
      intro op r1 r2 hr1 hr2 hgeval
      obtain ⟨hWF', ⟨hDle, hDle1⟩, hrOk', hspec⟩ := CycfoldBin_spec m D hWF op r1 r2 hr1 hr2
      set res := CycfoldBin m D op r1 r2
      refine ⟨res.1, env ++ [res.2], hWF', by simp; omega, by simp [helen]; omega, ?_, ?_⟩
      · intro r hr
        rcases List.mem_append.mp hr with hr | hr
        · exact CycrefOk_mono (by omega) (hok r hr)
        · rw [List.mem_singleton.mp hr]; exact hrOk'
      · intro x hx i
        obtain ⟨hpref, hval⟩ := hspec x hx
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        set W := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)]) x
        have hWlen : W.length = m + gs.length := hfoldlen x hx
        by_cases hi : i < m + gs.length
        · rw [List.getD_append _ _ _ _ (by rw [helen]; exact hi),
              List.getD_append _ _ _ _ (by rw [hWlen]; exact hi)]
          rw [CycevalRef_congr _ (hgetOk i) hpref, hev x hx i]
        · by_cases heq : i = m + gs.length
          · subst heq
            rw [List.getD_append_right _ _ _ _ (by rw [helen]), helen, Nat.sub_self,
                List.getD_cons_zero,
                List.getD_append_right _ _ _ _ (by rw [hWlen]), hWlen, Nat.sub_self,
                List.getD_cons_zero]
            rw [hval, hgeval x hx]
          · rw [List.getD_eq_default _ _ (by simp [helen]; omega),
                List.getD_eq_default _ _ (by simp [hWlen]; omega)]
            rfl
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hgop
    rcases hgop with hop | hop
    · cases hli : g.inputs with
      | nil =>
        exact hstepRef true .cTrue .cTrue trivial trivial (fun x hx => by simp [hop, hli, GateOp.eval, CycevalOp, CycevalRef])
      | cons a rest =>
        cases rest with
        | nil =>
          exact hstepRef true (env.getD a .cFalse) .cTrue (hgetOk a) trivial
            (fun x hx => by
              rw [hop, hli, GateOp.eval]
              simp only [List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq,
                Bool.and_true, CycevalOp, CycevalRef, ite_true]
              exact (hev x hx a).symm)
        | cons b rest2 =>
          cases rest2 with
          | nil =>
            exact hstepRef true (env.getD a .cFalse) (env.getD b .cFalse) (hgetOk a) (hgetOk b)
              (fun x hx => by
                rw [hop, hli, GateOp.eval]
                simp only [List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq,
                  Bool.and_true, CycevalOp, ite_true]
                rw [hev x hx a, hev x hx b])
          | cons _ _ => simp [hli] at hgin
    · cases hli : g.inputs with
      | nil =>
        exact hstepRef false .cFalse .cFalse trivial trivial (fun x hx => by simp [hop, hli, GateOp.eval, CycevalOp, CycevalRef])
      | cons a rest =>
        cases rest with
        | nil =>
          exact hstepRef false (env.getD a .cFalse) .cFalse (hgetOk a) trivial
            (fun x hx => by
              rw [hop, hli, GateOp.eval]
              simp only [List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq,
                Bool.or_false, CycevalOp, CycevalRef, Bool.false_eq_true, ite_false]
              exact (hev x hx a).symm)
        | cons b rest2 =>
          cases rest2 with
          | nil =>
            exact hstepRef false (env.getD a .cFalse) (env.getD b .cFalse) (hgetOk a) (hgetOk b)
              (fun x hx => by
                rw [hop, hli, GateOp.eval]
                simp only [List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq,
                  Bool.or_false, CycevalOp, Bool.false_eq_true, ite_false]
                rw [hev x hx a, hev x hx b])
          | cons _ _ => simp [hli] at hgin

def Cycfanout (D : CycBDag) (w : ℕ) : ℕ :=
  ((Finset.range D.length).filter fun j =>
    if hj : j < D.length then (D[j]).2.1 = w ∨ (D[j]).2.2 = w else false).card

lemma Cycsum_card_filter_comm {α β : Type*} (s : Finset α) (t : Finset β)
    (P : α → β → Prop) [∀ a b, Decidable (P a b)] :
    ∑ a ∈ s, (t.filter fun b => P a b).card = ∑ b ∈ t, (s.filter fun a => P a b).card := by
  simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_comm

lemma Cycsum_fanout (m : ℕ) (D : CycBDag) (hWF : CycWellFormed m D) :
    ∑ w ∈ Finset.range (m + D.length), Cycfanout D w = 2 * D.length := by
  unfold Cycfanout
  rw [Cycsum_card_filter_comm]
  have hterm : ∀ j ∈ Finset.range D.length,
      ((Finset.range (m + D.length)).filter fun w =>
        if hj : j < D.length then (D[j]).2.1 = w ∨ (D[j]).2.2 = w else false).card = 2 := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    obtain ⟨ha, hb, hab⟩ := hWF j hj'
    have heq : (Finset.range (m + D.length)).filter (fun w =>
        if hj : j < D.length then (D[j]).2.1 = w ∨ (D[j]).2.2 = w else false) =
        {(D[j]).2.1, (D[j]).2.2} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_range, hj', ↓reduceDIte, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨_, rfl | rfl⟩ <;> simp
      · rintro (rfl | rfl)
        · exact ⟨by omega, Or.inl rfl⟩
        · exact ⟨by omega, Or.inr rfl⟩
    rw [heq, Finset.card_pair hab]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]

def CycshiftW (cut w : ℕ) : ℕ := if cut < w then w - 1 else w

def CyceraseGate (m : ℕ) (D : CycBDag) (idx : ℕ) : CycBDag :=
  D.take idx ++ (D.drop (idx + 1)).map fun g => (g.1, CycshiftW (m + idx) g.2.1, CycshiftW (m + idx) g.2.2)

lemma CyceraseGate_spec (m : ℕ) (D : CycBDag) (hWF : CycWellFormed m D) (idx : ℕ) (hidx : idx < D.length)
    (hdead : Cycfanout D (m + idx) = 0) :
    let D' := CyceraseGate m D idx
    CycWellFormed m D' ∧ D'.length = D.length - 1 ∧
    ∀ (x : List Bool), x.length = m → ∀ w < m + D.length, w ≠ m + idx →
      (CycevalBDag D' x).getD (CycshiftW (m + idx) w) false = (CycevalBDag D x).getD w false := by
  have hnoRead : ∀ j (hj : j < D.length), (D[j]).2.1 ≠ m + idx ∧ (D[j]).2.2 ≠ m + idx := by
    intro j hj
    have h0 : j ∉ (Finset.range D.length).filter (fun j =>
        if hj : j < D.length then (D[j]).2.1 = m + idx ∨ (D[j]).2.2 = m + idx else false) := by
      intro hm
      have := Finset.card_pos.mpr ⟨j, hm⟩
      unfold Cycfanout at hdead; omega
    rw [Finset.mem_filter, Finset.mem_range] at h0
    simp only [hj, ↓reduceDIte, not_and, not_or] at h0
    exact h0 trivial
  set D' := CyceraseGate m D idx
  have hlenD' : D'.length = D.length - 1 := by
    simp only [D', CyceraseGate, List.length_append, List.length_take, List.length_map, List.length_drop]
    omega
  have hWFD' : CycWellFormed m D' := by
    intro j hj
    have hj_len : j < D.length - 1 := hlenD' ▸ hj
    simp only [D', CyceraseGate]
    have htk : (D.take idx).length = idx := List.length_take_of_le (Nat.le_of_lt hidx)
    by_cases hlt : j < idx
    · simp only [List.getElem_append_left (by rw [htk]; exact hlt), List.getElem_take]
      exact hWF j (by omega)
    · have hj1 : j + 1 < D.length := by omega
      have hsub : idx + 1 + (j - idx) = j + 1 := by omega
      rw [List.getElem_append_right (by rw [htk]; omega)]
      simp only [htk, List.getElem_map, List.getElem_drop, hsub]
      obtain ⟨ha, hb, hab⟩ := hWF (j + 1) hj1
      obtain ⟨hna, hnb⟩ := hnoRead (j + 1) hj1
      refine ⟨?_, ?_, ?_⟩
      · simp only [CycshiftW]; split_ifs <;> omega
      · simp only [CycshiftW]; split_ifs <;> omega
      · intro heq; simp only [CycshiftW] at heq; split_ifs at heq <;> omega
  refine ⟨hWFD', hlenD', ?_⟩
  intro x hx w hw hne
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases hlt : w < m + idx
    · have hsh : CycshiftW (m + idx) w = w := by simp [CycshiftW, show ¬ m + idx < w by omega]
      rw [hsh]
      have h1 : D = D.take idx ++ D.drop idx := (List.take_append_drop idx D).symm
      have hlen1 : (CycevalBDag (D.take idx) x).length = m + idx := by
        rw [CycevalBDag_length, hx, List.length_take_of_le (Nat.le_of_lt hidx)]
      conv_lhs => simp only [D', CyceraseGate]
      rw [CycevalBDag_append, CycevalBDag_getD_lt _ (CycevalBDag (D.take idx) x) w (by rw [hlen1]; exact hlt)]
      conv_rhs => rw [h1]
      rw [CycevalBDag_append, CycevalBDag_getD_lt (D.drop idx) (CycevalBDag (D.take idx) x) w (by rw [hlen1]; exact hlt)]
    · have hgt : m + idx < w := by omega
      have hsh : CycshiftW (m + idx) w = w - 1 := by simp [CycshiftW, hgt]
      rw [hsh]
      let j := w - 1 - m
      have hjD' : j < D'.length := by omega
      have hj1 : j + 1 < D.length := by omega
      have hw1 : w - 1 = m + j := by omega
      have hw2 : w = m + (j + 1) := by omega
      rw [hw1, CycevalBDag_at_gate hWFD' x hx j hjD', hw2, CycevalBDag_at_gate hWF x hx (j + 1) hj1]
      have htk : (D.take idx).length = idx := List.length_take_of_le (Nat.le_of_lt hidx)
      have hge : idx ≤ j := by omega
      have hsub : idx + 1 + (j - idx) = j + 1 := by omega
      have hget : D'[j] = ((D[j + 1]).1, CycshiftW (m + idx) (D[j + 1]).2.1, CycshiftW (m + idx) (D[j + 1]).2.2) := by
        simp only [D', CyceraseGate]
        rw [List.getElem_append_right (by rw [htk]; exact hge)]
        simp only [htk, List.getElem_map, List.getElem_drop, hsub]
      rw [hget]
      obtain ⟨ha, hb, _⟩ := hWF (j + 1) hj1
      obtain ⟨hna, hnb⟩ := hnoRead (j + 1) hj1
      rw [ih (D[j + 1]).2.1 (by omega) (by omega) hna,
          ih (D[j + 1]).2.2 (by omega) (by omega) hnb]

theorem Cycxval {n m : ℕ} (u : Fin n) (v : Fin m) (a : ℕ) (ha : a < n) :
    (oneEach u v).getD a false = decide (a = u.val) := by
  unfold oneEach
  rw [List.getD_append _ _ _ _ (by simpa using ha)]
  simp [List.getD_eq_getElem?_getD, ha, Fin.ext_iff]

theorem Cycyval {n m : ℕ} (u : Fin n) (v : Fin m) (b : ℕ) (hb : b < m) :
    (oneEach u v).getD (n + b) false = decide (b = v.val) := by
  unfold oneEach
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp [List.getD_eq_getElem?_getD, hb, Fin.ext_iff]

def Cycvl (D : CycBDag) (x : List Bool) (w : ℕ) : Bool := (CycevalBDag D x).getD w false

theorem Cycvl_in {m : ℕ} (D : CycBDag) (x : List Bool) (hx : x.length = m) (w : ℕ) (hw : w < m) :
    Cycvl D x w = x.getD w false := by
  unfold Cycvl
  exact CycevalBDag_getD_lt D x w (by omega)

theorem Cycvl_gate {m : ℕ} {D : CycBDag} (hWF : CycWellFormed m D) (x : List Bool) (hx : x.length = m)
    (j : ℕ) (hj : j < D.length) :
    Cycvl D x (m + j) = CycevalOp (D[j]).1 (Cycvl D x (D[j]).2.1) (Cycvl D x (D[j]).2.2) := by
  unfold Cycvl
  exact CycevalBDag_at_gate hWF x hx j hj

theorem Cycvl_mono (D : CycBDag) (x y : List Bool) (hlen : x.length = y.length)
    (hle : ∀ i, x.getD i false = true → y.getD i false = true) (w : ℕ)
    (h : Cycvl D x w = true) : Cycvl D y w = true := by
  unfold Cycvl at h ⊢
  exact CycevalBDag_mono D x y hlen hle w h

theorem Cycvl_congr (D : CycBDag) (x y : List Bool) (hlen : x.length = y.length)
    (he : ∀ i, x.getD i false = y.getD i false) (w : ℕ) : Cycvl D x w = Cycvl D y w := by
  rw [Bool.eq_iff_iff]
  constructor
  · exact Cycvl_mono D x y hlen (fun i h => by rw [← he i]; exact h) w
  · exact Cycvl_mono D y x hlen.symm (fun i h => by rw [he i]; exact h) w

inductive CycReach (m : ℕ) (D : CycBDag) : ℕ → ℕ → Prop
  | refl (w : ℕ) : CycReach m D w w
  | step {a w : ℕ} (j : ℕ) (hj : j < D.length) (hor : (D[j]).1 = false)
      (hrd : (D[j]).2.1 = w ∨ (D[j]).2.2 = w) (h : CycReach m D a w) : CycReach m D a (m + j)

theorem Cycreach_inv {m : ℕ} {D : CycBDag} {a x : ℕ} (h : CycReach m D a x) :
    x = a ∨ ∃ j, ∃ hj : j < D.length, x = m + j ∧ (D[j]).1 = false ∧
      (CycReach m D a (D[j]).2.1 ∨ CycReach m D a (D[j]).2.2) := by
  cases h with
  | refl => exact Or.inl rfl
  | step j hj hor hrd h' =>
    refine Or.inr ⟨j, hj, rfl, hor, ?_⟩
    rcases hrd with e | e
    · exact Or.inl (e ▸ h')
    · exact Or.inr (e ▸ h')

theorem Cycreach_le {m : ℕ} {D : CycBDag} (hWF : CycWellFormed m D) {a x : ℕ} (h : CycReach m D a x) :
    a ≤ x := by
  induction h with
  | refl => exact le_rfl
  | step j hj hor hrd h' ih =>
    obtain ⟨h1, h2, _⟩ := hWF j hj
    rcases hrd with e | e <;> omega

theorem Cycreach_true {m : ℕ} {D : CycBDag} (hWF : CycWellFormed m D) (x : List Bool) (hx : x.length = m)
    {a w : ℕ} (h : CycReach m D a w) (ha : Cycvl D x a = true) : Cycvl D x w = true := by
  induction h with
  | refl => exact ha
  | step j hj hor hrd h' ih =>
    rw [Cycvl_gate hWF x hx j hj, hor]
    simp only [CycevalOp, Bool.false_eq_true, ite_false, Bool.or_eq_true]
    rcases hrd with e | e
    · exact Or.inl (e ▸ ih)
    · exact Or.inr (e ▸ ih)

theorem Cycreach_trans1 {m : ℕ} {D : CycBDag} {w x : ℕ} (j : ℕ) (hj : j < D.length)
    (hor : (D[j]).1 = false) (hrd : (D[j]).2.1 = w ∨ (D[j]).2.2 = w)
    (h : CycReach m D (m + j) x) : CycReach m D w x := by
  generalize hg : m + j = g at h
  induction h with
  | refl => subst hg; exact CycReach.step j hj hor hrd (CycReach.refl w)
  | step j' hj' hor' hrd' h' ih => exact CycReach.step j' hj' hor' hrd' ih

theorem Cycreach_first {m : ℕ} {D : CycBDag} {w x : ℕ} (h : CycReach m D w x) :
    x = w ∨ ∃ j, ∃ hj : j < D.length, (D[j]).1 = false ∧
      ((D[j]).2.1 = w ∨ (D[j]).2.2 = w) ∧ CycReach m D (m + j) x := by
  induction h with
  | refl => exact Or.inl rfl
  | step j hj hor hrd h' ih =>
    rcases ih with e | ⟨j', hj', hor', hrd', hr'⟩
    · subst e
      exact Or.inr ⟨j, hj, hor, hrd, CycReach.refl _⟩
    · exact Or.inr ⟨j', hj', hor', hrd', CycReach.step j hj hor hrd hr'⟩

theorem CycdiffP {m : ℕ} {D : CycBDag} (hWF : CycWellFormed m D) (x y : List Bool) (hx : x.length = m)
    (hy : y.length = m) (a : ℕ)
    (hag : ∀ i, i < m → i ≠ a → x.getD i false = y.getD i false) :
    ∀ w, w < m + D.length → Cycvl D x w ≠ Cycvl D y w →
      CycReach m D a w ∨ ∃ j, ∃ hj : j < D.length, (D[j]).1 = true ∧
        Cycvl D x (m + j) ≠ Cycvl D y (m + j) ∧ CycReach m D (m + j) w := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw hne
    by_cases hwm : w < m
    · rw [Cycvl_in D x hx w hwm, Cycvl_in D y hy w hwm] at hne
      by_cases hwa : w = a
      · subst hwa; exact Or.inl (CycReach.refl _)
      · exact absurd (hag w hwm hwa) hne
    · obtain ⟨j, rfl⟩ : ∃ j, w = m + j := ⟨w - m, by omega⟩
      have hj : j < D.length := by omega
      obtain ⟨h1, h2, _⟩ := hWF j hj
      cases hop : (D[j]).1 with
      | true => exact Or.inr ⟨j, hj, hop, hne, CycReach.refl _⟩
      | false =>
        rw [Cycvl_gate hWF x hx j hj, Cycvl_gate hWF y hy j hj, hop] at hne
        simp only [CycevalOp, Bool.false_eq_true, ite_false] at hne
        by_cases hp : Cycvl D x (D[j]).2.1 = Cycvl D y (D[j]).2.1
        · have hq : Cycvl D x (D[j]).2.2 ≠ Cycvl D y (D[j]).2.2 := by
            intro hq; apply hne; rw [hp, hq]
          rcases ih _ (by omega) (by omega) hq with r | ⟨j', hj', hop', hne', r⟩
          · exact Or.inl (CycReach.step j hj hop (Or.inr rfl) r)
          · exact Or.inr ⟨j', hj', hop', hne', CycReach.step j hj hop (Or.inr rfl) r⟩
        · rcases ih _ (by omega) (by omega) hp with r | ⟨j', hj', hop', hne', r⟩
          · exact Or.inl (CycReach.step j hj hop (Or.inl rfl) r)
          · exact Or.inr ⟨j', hj', hop', hne', CycReach.step j hj hop (Or.inl rfl) r⟩

theorem CycdiffOut {m : ℕ} {D : CycBDag} (hWF : CycWellFormed m D) (x y : List Bool) (hx : x.length = m)
    (hy : y.length = m) (a : ℕ)
    (hag : ∀ i, i < m → i ≠ a → x.getD i false = y.getD i false)
    (hle : ∀ i, y.getD i false = true → x.getD i false = true)
    (out : ℕ) (hout : out < m + D.length) (h1 : Cycvl D x out = true) (h0 : Cycvl D y out = false) :
    CycReach m D a out ∨ ∃ j, ∃ hj : j < D.length, (D[j]).1 = true ∧ Cycvl D x (m + j) = true ∧
      ((CycReach m D a (D[j]).2.1 ∧ Cycvl D y (D[j]).2.1 = false ∧
          (Cycvl D y (D[j]).2.2 = true ∨ CycReach m D a (D[j]).2.2)) ∨
        (CycReach m D a (D[j]).2.2 ∧ Cycvl D y (D[j]).2.2 = false ∧
          (Cycvl D y (D[j]).2.1 = true ∨ CycReach m D a (D[j]).2.1))) := by
  classical
  have hne : Cycvl D x out ≠ Cycvl D y out := by rw [h1, h0]; exact Bool.noConfusion
  rcases CycdiffP hWF x y hx hy a hag out hout hne with r | hex
  · exact Or.inl r
  · right
    have hP : ∃ j, ∃ hj : j < D.length, (D[j]).1 = true ∧ Cycvl D x (m + j) ≠ Cycvl D y (m + j) := by
      obtain ⟨j, hj, hop, hd, _⟩ := hex
      exact ⟨j, hj, hop, hd⟩
    obtain ⟨hj, hop, hd⟩ := Nat.find_spec hP
    have hmin : ∀ j', j' < Nat.find hP →
        ¬ ∃ hj : j' < D.length, (D[j']).1 = true ∧ Cycvl D x (m + j') ≠ Cycvl D y (m + j') :=
      fun j' h => Nat.find_min hP h
    generalize Nat.find hP = j0 at hj hop hd hmin
    obtain ⟨hw1, hw2, _⟩ := hWF j0 hj
    have hmo : ∀ w, Cycvl D y w = true → Cycvl D x w = true := fun w => Cycvl_mono D y x (by omega) hle w
    have hxt : Cycvl D x (m + j0) = true := by
      cases hc : Cycvl D x (m + j0) with
      | true => rfl
      | false =>
        cases hc' : Cycvl D y (m + j0) with
        | true => rw [hmo _ hc'] at hc; exact Bool.noConfusion hc
        | false => rw [hc, hc'] at hd; exact absurd rfl hd
    have hyf : Cycvl D y (m + j0) = false := by
      cases hc' : Cycvl D y (m + j0) with
      | false => rfl
      | true => rw [hxt, hc'] at hd; exact absurd rfl hd
    have hop' := hop
    rw [Cycvl_gate hWF x hx j0 hj, hop] at hxt
    rw [Cycvl_gate hWF y hy j0 hj, hop] at hyf
    simp only [CycevalOp, ite_true, Bool.and_eq_true] at hxt
    simp only [CycevalOp, ite_true, Bool.and_eq_false_iff] at hyf
    have key : ∀ r, r < m + j0 → Cycvl D x r = true → Cycvl D y r = false → CycReach m D a r := by
      intro r hr hrx hry
      have hner : Cycvl D x r ≠ Cycvl D y r := by rw [hrx, hry]; exact Bool.noConfusion
      rcases CycdiffP hWF x y hx hy a hag r (by omega) hner with r1 | ⟨j', hj', hopj, hdj, rj⟩
      · exact r1
      · have := Cycreach_le hWF rj
        exact absurd ⟨hj', hopj, hdj⟩ (hmin j' (by omega))
    refine ⟨j0, hj, hop', ?_, ?_⟩
    · rw [Cycvl_gate hWF x hx j0 hj, hop']
      simp only [CycevalOp, ite_true, Bool.and_eq_true]
      exact hxt
    · cases hp : Cycvl D y (D[j0]).2.1 with
      | false =>
        left
        refine ⟨key _ hw1 hxt.1 hp, rfl, ?_⟩
        cases hq : Cycvl D y (D[j0]).2.2 with
        | true => exact Or.inl rfl
        | false => exact Or.inr (key _ hw2 hxt.2 hq)
      | true =>
        right
        have hq : Cycvl D y (D[j0]).2.2 = false := by
          rcases hyf with h | h
          · rw [hp] at h; exact Bool.noConfusion h
          · exact h
        exact ⟨key _ hw2 hxt.2 hq, hq, Or.inl rfl⟩

theorem Cycalone {m : ℕ} {D : CycBDag} (hWF : CycWellFormed m D) (y : List Bool) (hy : y.length = m)
    (a : ℕ) (hya : ∀ i, i < m → y.getD i false = true → i = a)
    (hno : ∀ j, ∀ hj : j < D.length, (D[j]).1 = true →
      ¬ (CycReach m D a (D[j]).2.1 ∧ CycReach m D a (D[j]).2.2)) :
    ∀ w, w < m + D.length → Cycvl D y w = true → CycReach m D a w := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw hv
    by_cases hwm : w < m
    · rw [Cycvl_in D y hy w hwm] at hv
      rw [hya w hwm hv]
      exact CycReach.refl _
    · obtain ⟨j, rfl⟩ : ∃ j, w = m + j := ⟨w - m, by omega⟩
      have hj : j < D.length := by omega
      obtain ⟨h1, h2, _⟩ := hWF j hj
      rw [Cycvl_gate hWF y hy j hj] at hv
      cases hop : (D[j]).1 with
      | true =>
        rw [hop] at hv
        simp only [CycevalOp, ite_true, Bool.and_eq_true] at hv
        exact absurd ⟨ih _ (by omega) (by omega) hv.1, ih _ (by omega) (by omega) hv.2⟩
          (hno j hj hop)
      | false =>
        rw [hop] at hv
        simp only [CycevalOp, Bool.false_eq_true, ite_false, Bool.or_eq_true] at hv
        rcases hv with h | h
        · exact CycReach.step j hj hop (Or.inl rfl) (ih _ (by omega) (by omega) h)
        · exact CycReach.step j hj hop (Or.inr rfl) (ih _ (by omega) (by omega) h)

def Cycrdw (D : CycBDag) (out : ℕ) : Option (ℕ × Bool) → ℕ
  | none => out
  | some (j, b) => if b then (D.getD j (false, 0, 0)).2.2 else (D.getD j (false, 0, 0)).2.1

def Cycokp (D : CycBDag) : Option (ℕ × Bool) → Prop
  | none => True
  | some (j, _) => j < D.length ∧ (D.getD j (false, 0, 0)).1 = true

def CycDm (m : ℕ) (D : CycBDag) (out a : ℕ) (p : Option (ℕ × Bool)) : Prop :=
  Cycokp D p ∧ CycReach m D a (Cycrdw D out p)

theorem CycgetD_get (D : CycBDag) (j : ℕ) (hj : j < D.length) : D.getD j (false, 0, 0) = D[j] := by
  simp [List.getD_eq_getElem?_getD, hj]

theorem Cycrdw_f (D : CycBDag) (out j : ℕ) (hj : j < D.length) :
    Cycrdw D out (some (j, false)) = (D[j]).2.1 := by
  show (D.getD j (false, 0, 0)).2.1 = _
  rw [CycgetD_get D j hj]

theorem Cycrdw_t (D : CycBDag) (out j : ℕ) (hj : j < D.length) :
    Cycrdw D out (some (j, true)) = (D[j]).2.2 := by
  show (D.getD j (false, 0, 0)).2.2 = _
  rw [CycgetD_get D j hj]

theorem CycdiffPos {m : ℕ} {D : CycBDag} (hWF : CycWellFormed m D) (x y : List Bool) (hx : x.length = m)
    (hy : y.length = m) (a : ℕ)
    (hag : ∀ i, i < m → i ≠ a → x.getD i false = y.getD i false)
    (hle : ∀ i, y.getD i false = true → x.getD i false = true)
    (out : ℕ) (hout : out < m + D.length) (h1 : Cycvl D x out = true) (h0 : Cycvl D y out = false) :
    ∃ p, CycDm m D out a p ∧ Cycvl D y (Cycrdw D out p) = false ∧
      (p = none ∨ ∃ j b, p = some (j, b) ∧
        (Cycvl D y (Cycrdw D out (some (j, !b))) = true ∨ CycDm m D out a (some (j, !b)))) := by
  rcases CycdiffOut hWF x y hx hy a hag hle out hout h1 h0 with r | ⟨j, hj, hop, _, hc⟩
  · exact ⟨none, ⟨trivial, r⟩, h0, Or.inl rfl⟩
  · have hk : Cycokp D (some (j, false)) := ⟨hj, by rw [CycgetD_get D j hj]; exact hop⟩
    have hk' : Cycokp D (some (j, true)) := ⟨hj, by rw [CycgetD_get D j hj]; exact hop⟩
    rcases hc with ⟨r, hf, hm⟩ | ⟨r, hf, hm⟩
    · refine ⟨some (j, false), ⟨hk, by rw [Cycrdw_f D out j hj]; exact r⟩,
        by rw [Cycrdw_f D out j hj]; exact hf, Or.inr ⟨j, false, rfl, ?_⟩⟩
      show Cycvl D y (Cycrdw D out (some (j, true))) = true ∨ CycDm m D out a (some (j, true))
      rcases hm with h | h
      · exact Or.inl (by rw [Cycrdw_t D out j hj]; exact h)
      · exact Or.inr ⟨hk', by rw [Cycrdw_t D out j hj]; exact h⟩
    · refine ⟨some (j, true), ⟨hk', by rw [Cycrdw_t D out j hj]; exact r⟩,
        by rw [Cycrdw_t D out j hj]; exact hf, Or.inr ⟨j, true, rfl, ?_⟩⟩
      show Cycvl D y (Cycrdw D out (some (j, false))) = true ∨ CycDm m D out a (some (j, false))
      rcases hm with h | h
      · exact Or.inl (by rw [Cycrdw_f D out j hj]; exact h)
      · exact Or.inr ⟨hk, by rw [Cycrdw_f D out j hj]; exact h⟩

def Cycinp (n : ℕ) (f : ℕ → Bool) : List Bool := (List.range (n + n)).map f

theorem Cycinp_len (n : ℕ) (f : ℕ → Bool) : (Cycinp n f).length = n + n := by simp [Cycinp]

theorem Cycinp_get (n : ℕ) (f : ℕ → Bool) (i : ℕ) :
    (Cycinp n f).getD i false = (decide (i < n + n) && f i) := by
  unfold Cycinp
  by_cases h : i < n + n
  · simp [List.getD_eq_getElem?_getD, h]
  · rw [List.getD_eq_default _ _ (by simp; omega)]
    simp [h]

theorem Cycone_len {n : ℕ} (u v : Fin n) : (oneEach u v).length = n + n := by simp [oneEach]

theorem Cycone_get {n : ℕ} (u v : Fin n) (i : ℕ) :
    (oneEach u v).getD i false = decide (i = u.val ∨ i = n + v.val) := by
  have hu := u.isLt
  have hv := v.isLt
  by_cases h1 : i < n
  · rw [Cycxval u v i h1]
    have : i ≠ n + v.val := by omega
    simp [this]
  · by_cases h2 : i < n + n
    · obtain ⟨b, rfl⟩ : ∃ b, i = n + b := ⟨i - n, by omega⟩
      rw [Cycyval u v b (by omega)]
      have : n + b ≠ u.val := by omega
      simp [this]
    · rw [List.getD_eq_default _ _ (by rw [Cycone_len]; omega)]
      have e1 : i ≠ u.val := by omega
      have e2 : i ≠ n + v.val := by omega
      simp [e1, e2]

def CycRepD {n : ℕ} (A : Fin n → Fin n → Bool) (D : CycBDag) (out : ℕ) : Prop :=
  CycWellFormed (n + n) D ∧ out < n + n + D.length ∧ ∀ u v, Cycvl D (oneEach u v) out = A u v

theorem Cycsubsume {n : ℕ} {D : CycBDag} (hWF : CycWellFormed (n + n) D) (out : ℕ)
    (hout : out < n + n + D.length) (a a' : ℕ) (ha' : a' < n + n)
    (hsub : ∀ p, CycDm (n + n) D out a p → CycDm (n + n) D out a' p)
    (f : ℕ → Bool) (hfa' : f a' = true)
    (h1 : Cycvl D (Cycinp n (fun i => f i || decide (i = a))) out = true) :
    Cycvl D (Cycinp n f) out = true := by
  cases h0 : Cycvl D (Cycinp n f) out with
  | true => rfl
  | false =>
    exfalso
    obtain ⟨p, hp, hpf, _⟩ := CycdiffPos hWF (Cycinp n (fun i => f i || decide (i = a))) (Cycinp n f)
      (Cycinp_len _ _) (Cycinp_len _ _) a
      (by intro i hi hne; rw [Cycinp_get, Cycinp_get]; simp [hne])
      (by intro i h; rw [Cycinp_get] at h ⊢; simp only [Bool.and_eq_true, Bool.or_eq_true] at h ⊢
          exact ⟨h.1, Or.inl h.2⟩)
      out hout h1 h0
    have hr := (hsub p hp).2
    have hv : Cycvl D (Cycinp n f) a' = true := by
      rw [Cycvl_in D _ (Cycinp_len _ _) a' ha', Cycinp_get]
      simp [ha', hfa']
    rw [Cycreach_true hWF (Cycinp n f) (Cycinp_len _ _) hr hv] at hpf
    exact Bool.noConfusion hpf

theorem CycantiRow {n : ℕ} {A : Fin n → Fin n → Bool} {D : CycBDag} {out : ℕ} (hR : CycRepD A D out)
    (u u' : Fin n) (hsub : ∀ p, CycDm (n + n) D out u.val p → CycDm (n + n) D out u'.val p)
    (c : Fin n) (hA : A u c = true) : A u' c = true := by
  obtain ⟨hWF, hout, hrep⟩ := hR
  have h1 : Cycvl D (Cycinp n (fun i => (decide (i = u'.val ∨ i = n + c.val)) || decide (i = u.val))) out
      = true := by
    apply Cycvl_mono D (oneEach u c) _ (by rw [Cycone_len, Cycinp_len]) _ out (by rw [hrep]; exact hA)
    intro i h
    rw [Cycone_get] at h
    rw [Cycinp_get]
    have hu := u.isLt
    have hc := c.isLt
    simp only [decide_eq_true_eq] at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    rcases h with h | h
    · exact ⟨by omega, Or.inr h⟩
    · exact ⟨by omega, Or.inl (Or.inr h)⟩
  have h2 := Cycsubsume hWF out hout u.val u'.val (by have := u'.isLt; omega) hsub
    (fun i => decide (i = u'.val ∨ i = n + c.val)) (by simp) h1
  rw [← hrep u' c]
  rw [Cycvl_congr D (oneEach u' c) (Cycinp n (fun i => decide (i = u'.val ∨ i = n + c.val)))
    (by rw [Cycone_len, Cycinp_len]) _ out]
  · exact h2
  · intro i
    rw [Cycone_get, Cycinp_get]
    have hu := u'.isLt
    have hc := c.isLt
    by_cases hi : i < n + n
    · simp [hi]
    · have e1 : i ≠ u'.val := by omega
      have e2 : i ≠ n + c.val := by omega
      simp [hi, e1, e2]

theorem CycantiCol {n : ℕ} {A : Fin n → Fin n → Bool} {D : CycBDag} {out : ℕ} (hR : CycRepD A D out)
    (v v' : Fin n)
    (hsub : ∀ p, CycDm (n + n) D out (n + v.val) p → CycDm (n + n) D out (n + v'.val) p)
    (r : Fin n) (hA : A r v = true) : A r v' = true := by
  obtain ⟨hWF, hout, hrep⟩ := hR
  have h1 : Cycvl D (Cycinp n (fun i => (decide (i = r.val ∨ i = n + v'.val)) ||
      decide (i = n + v.val))) out = true := by
    apply Cycvl_mono D (oneEach r v) _ (by rw [Cycone_len, Cycinp_len]) _ out (by rw [hrep]; exact hA)
    intro i h
    rw [Cycone_get] at h
    rw [Cycinp_get]
    have hu := r.isLt
    have hc := v.isLt
    simp only [decide_eq_true_eq] at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    rcases h with h | h
    · exact ⟨by omega, Or.inl (Or.inl h)⟩
    · exact ⟨by omega, Or.inr h⟩
  have h2 := Cycsubsume hWF out hout (n + v.val) (n + v'.val) (by have := v'.isLt; omega) hsub
    (fun i => decide (i = r.val ∨ i = n + v'.val)) (by simp) h1
  rw [← hrep r v']
  rw [Cycvl_congr D (oneEach r v') (Cycinp n (fun i => decide (i = r.val ∨ i = n + v'.val)))
    (by rw [Cycone_len, Cycinp_len]) _ out]
  · exact h2
  · intro i
    rw [Cycone_get, Cycinp_get]
    have hu := r.isLt
    have hc := v'.isLt
    by_cases hi : i < n + n
    · simp [hi]
    · have e1 : i ≠ r.val := by omega
      have e2 : i ≠ n + v'.val := by omega
      simp [hi, e1, e2]

theorem Cycone_inp {n : ℕ} (D : CycBDag) (u v : Fin n) (w : ℕ) :
    Cycvl D (oneEach u v) w = Cycvl D (Cycinp n (fun i => decide (i = u.val ∨ i = n + v.val))) w := by
  apply Cycvl_congr D _ _ (by rw [Cycone_len, Cycinp_len])
  intro i
  rw [Cycone_get, Cycinp_get]
  have hu := u.isLt
  have hc := v.isLt
  by_cases hi : i < n + n
  · simp [hi]
  · have e1 : i ≠ u.val := by omega
    have e2 : i ≠ n + v.val := by omega
    simp [hi, e1, e2]

theorem Cycinp_mono (n : ℕ) (D : CycBDag) (f g : ℕ → Bool) (h : ∀ i, f i = true → g i = true) (w : ℕ)
    (hv : Cycvl D (Cycinp n f) w = true) : Cycvl D (Cycinp n g) w = true := by
  apply Cycvl_mono D (Cycinp n f) (Cycinp n g) (by rw [Cycinp_len, Cycinp_len]) _ w hv
  intro i hi
  rw [Cycinp_get] at hi ⊢
  simp only [Bool.and_eq_true] at hi ⊢
  exact ⟨hi.1, h i hi.2⟩

theorem CycnoOutRow {n : ℕ} {A : Fin n → Fin n → Bool} {D : CycBDag} {out : ℕ} (hR : CycRepD A D out)
    (hr : ∀ u u' : Fin n, (∀ c, A u c = true → A u' c = true) → u = u')
    (u u1 : Fin n) (hne : u1 ≠ u) : ¬ CycReach (n + n) D u.val out := by
  intro h
  obtain ⟨hWF, hout, hrep⟩ := hR
  apply hne
  apply hr u1 u
  intro c _
  rw [← hrep u c]
  apply Cycreach_true hWF (oneEach u c) (Cycone_len u c) h
  rw [Cycvl_in D _ (Cycone_len u c) u.val (by have := u.isLt; omega), Cycone_get]
  simp

theorem CycnoOutCol {n : ℕ} {A : Fin n → Fin n → Bool} {D : CycBDag} {out : ℕ} (hR : CycRepD A D out)
    (hc : ∀ v v' : Fin n, (∀ r, A r v = true → A r v' = true) → v = v')
    (v v1 : Fin n) (hne : v1 ≠ v) : ¬ CycReach (n + n) D (n + v.val) out := by
  intro h
  obtain ⟨hWF, hout, hrep⟩ := hR
  apply hne
  apply hc v1 v
  intro r _
  rw [← hrep r v]
  apply Cycreach_true hWF (oneEach r v) (Cycone_len r v) h
  rw [Cycvl_in D _ (Cycone_len r v) (n + v.val) (by have := v.isLt; omega), Cycone_get]
  simp

theorem Cycadj {n : ℕ} {A : Fin n → Fin n → Bool} {D : CycBDag} {out : ℕ} (hR : CycRepD A D out)
    (hr : ∀ u u' : Fin n, (∀ c, A u c = true → A u' c = true) → u = u')
    (hc : ∀ v v' : Fin n, (∀ r, A r v = true → A r v' = true) → v = v')
    (u v v2 u1 : Fin n) (hv : v2 ≠ v) (hu1 : u1 ≠ u) (hA : A u v = true) (hA2 : A u v2 = true)
    (q1 q2 : Option (ℕ × Bool))
    (h1 : ∀ p, CycDm (n + n) D out u.val p → p = q1)
    (h2 : ∀ p, CycDm (n + n) D out (n + v.val) p → p = q2) : False := by
  have hR' := hR
  obtain ⟨hWF, hout, hrep⟩ := hR
  have hul := u.isLt
  have colF : ∀ w w' : Fin n, w' ≠ w →
      Cycvl D (Cycinp n (fun i => decide (i = n + w.val))) out = false := by
    intro w w' hne
    cases hcase : Cycvl D (Cycinp n (fun i => decide (i = n + w.val))) out with
    | false => rfl
    | true =>
      exfalso
      apply hne
      apply hc w' w
      intro r _
      rw [← hrep r w, Cycone_inp]
      apply Cycinp_mono n D _ _ _ out hcase
      intro i hi
      simp only [decide_eq_true_eq] at hi ⊢
      exact Or.inr hi
  have stepU : ∀ w w' : Fin n, w' ≠ w → A u w = true →
      ∃ j b, q1 = some (j, b) ∧ Cycokp D (some (j, b)) ∧
        Cycvl D (Cycinp n (fun i => decide (i = n + w.val))) (Cycrdw D out (some (j, !b))) = true := by
    intro w w' hne hAw
    have hx1 : Cycvl D (Cycinp n (fun i => decide (i = n + w.val) || decide (i = u.val))) out = true := by
      have h := hrep u w
      rw [hAw, Cycone_inp] at h
      apply Cycinp_mono n D _ _ _ out h
      intro i hi
      simp only [decide_eq_true_eq] at hi
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      rcases hi with hi | hi
      · exact Or.inr hi
      · exact Or.inl hi
    obtain ⟨p, hp, _, halt⟩ := CycdiffPos hWF _ (Cycinp n (fun i => decide (i = n + w.val)))
      (Cycinp_len _ _) (Cycinp_len _ _) u.val
      (by intro i hi hne'; rw [Cycinp_get, Cycinp_get]; simp [hne'])
      (by intro i h; rw [Cycinp_get] at h ⊢; simp only [Bool.and_eq_true, Bool.or_eq_true] at h ⊢
          exact ⟨h.1, Or.inl h.2⟩)
      out hout hx1 (colF w w' hne)
    have hpq := h1 p hp
    rcases halt with hn | ⟨j, b, hjb, hm⟩
    · subst hn
      exact absurd hp.2 (CycnoOutRow hR' hr u u1 hu1)
    · refine ⟨j, b, by rw [← hpq, hjb], by rw [← hjb]; exact hp.1, ?_⟩
      rcases hm with h | h
      · exact h
      · exfalso
        have e := h1 _ h
        rw [← hpq, hjb] at e
        cases b <;> simp at e
  obtain ⟨j, b, hq1, hok, hT1⟩ := stepU v2 v (Ne.symm hv) hA2
  obtain ⟨j', b', hq1', _, hT2'⟩ := stepU v v2 hv hA
  have hjj : (j', b') = (j, b) := by
    rw [hq1] at hq1'
    exact (Option.some.inj hq1').symm
  have hT2 : Cycvl D (Cycinp n (fun i => decide (i = n + v.val))) (Cycrdw D out (some (j, !b))) = true := by
    have e1 : j' = j := congrArg Prod.fst hjj
    have e2 : b' = b := congrArg Prod.snd hjj
    rw [e1, e2] at hT2'
    exact hT2'
  have hj : j < D.length := hok.1
  have hand : (D[j]).1 = true := by
    have := hok.2
    rw [CycgetD_get D j hj] at this
    exact this
  obtain ⟨hw1, hw2, _⟩ := hWF j hj
  have htlt : Cycrdw D out (some (j, !b)) < n + n + D.length := by
    cases b
    · show Cycrdw D out (some (j, true)) < _
      rw [Cycrdw_t D out j hj]; omega
    · show Cycrdw D out (some (j, false)) < _
      rw [Cycrdw_f D out j hj]; omega
  have hreach : CycReach (n + n) D (n + v.val) (Cycrdw D out (some (j, !b))) := by
    apply Cycalone hWF (Cycinp n (fun i => decide (i = n + v.val))) (Cycinp_len _ _) (n + v.val) _ _ _ htlt hT2
    · intro i hi hget
      rw [Cycinp_get] at hget
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hget
      exact hget.2
    · intro j0 hj0 hop0 hboth
      have ea := h2 (some (j0, false)) ⟨⟨hj0, by rw [CycgetD_get D j0 hj0]; exact hop0⟩,
        by rw [Cycrdw_f D out j0 hj0]; exact hboth.1⟩
      have eb := h2 (some (j0, true)) ⟨⟨hj0, by rw [CycgetD_get D j0 hj0]; exact hop0⟩,
        by rw [Cycrdw_t D out j0 hj0]; exact hboth.2⟩
      rw [← eb] at ea
      simp at ea
  have hok2 : Cycokp D (some (j, !b)) := ⟨hj, hok.2⟩
  have hq2 : q2 = some (j, !b) := (h2 (some (j, !b)) ⟨hok2, hreach⟩).symm
  apply hv
  apply (hc v v2 _).symm
  intro r hAr
  cases hcase : A r v2 with
  | true => rfl
  | false =>
    exfalso
    have hy0 : Cycvl D (Cycinp n (fun i => decide (i = r.val ∨ i = n + v2.val))) out = false := by
      rw [← Cycone_inp, hrep, hcase]
    have hx1 : Cycvl D (Cycinp n (fun i => decide (i = r.val ∨ i = n + v2.val) ||
        decide (i = n + v.val))) out = true := by
      have h := hrep r v
      rw [hAr, Cycone_inp] at h
      apply Cycinp_mono n D _ _ _ out h
      intro i hi
      simp only [decide_eq_true_eq] at hi
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      rcases hi with hi | hi
      · exact Or.inl (Or.inl hi)
      · exact Or.inr hi
    obtain ⟨p, hp, hpf, _⟩ := CycdiffPos hWF _ (Cycinp n (fun i => decide (i = r.val ∨ i = n + v2.val)))
      (Cycinp_len _ _) (Cycinp_len _ _) (n + v.val)
      (by intro i hi hne'; rw [Cycinp_get, Cycinp_get]; simp [hne'])
      (by intro i h; rw [Cycinp_get] at h ⊢; simp only [Bool.and_eq_true, Bool.or_eq_true] at h ⊢
          exact ⟨h.1, Or.inl h.2⟩)
      out hout hx1 hy0
    rw [h2 p hp, hq2] at hpf
    have ht : Cycvl D (Cycinp n (fun i => decide (i = r.val ∨ i = n + v2.val)))
        (Cycrdw D out (some (j, !b))) = true := by
      apply Cycinp_mono n D _ _ _ _ hT1
      intro i hi
      simp only [decide_eq_true_eq] at hi ⊢
      exact Or.inr hi
    rw [ht] at hpf
    exact Bool.noConfusion hpf

theorem Cycfan_one (D : CycBDag) (w j : ℕ) (hj : j < D.length)
    (h : (D[j]).2.1 = w ∨ (D[j]).2.2 = w) : 1 ≤ Cycfanout D w := by
  unfold Cycfanout
  apply Finset.card_pos.mpr
  refine ⟨j, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_range, hj, ↓reduceDIte, true_and]
  exact h

theorem Cycfan_two (D : CycBDag) (w j1 j2 : ℕ) (hj1 : j1 < D.length) (hj2 : j2 < D.length)
    (hne : j1 ≠ j2) (h1 : (D[j1]).2.1 = w ∨ (D[j1]).2.2 = w)
    (h2 : (D[j2]).2.1 = w ∨ (D[j2]).2.2 = w) : 2 ≤ Cycfanout D w := by
  unfold Cycfanout
  apply Finset.one_lt_card.mpr
  refine ⟨j1, ?_, j2, ?_, hne⟩
  · simp only [Finset.mem_filter, Finset.mem_range, hj1, ↓reduceDIte, true_and]
    exact h1
  · simp only [Finset.mem_filter, Finset.mem_range, hj2, ↓reduceDIte, true_and]
    exact h2

def CycIsMin {n : ℕ} (A : Fin n → Fin n → Bool) (D : CycBDag) (out : ℕ) : Prop :=
  CycRepD A D out ∧ ∀ D' out', CycRepD A D' out' → D.length ≤ D'.length

theorem CycminLast {n : ℕ} {A : Fin n → Fin n → Bool} {D : CycBDag} {out : ℕ} (hM : CycIsMin A D out)
    (hge : n + n ≤ out) : out + 1 = n + n + D.length ∧ Cycfanout D out = 0 := by
  obtain ⟨⟨hWF, hlt, hrep⟩, hmin⟩ := hM
  have hlast : out + 1 = n + n + D.length := by
    by_contra hne_last
    have hklt : out - (n + n) + 1 < D.length := by omega
    have hWF' : CycWellFormed (n + n) (D.take (out - (n + n) + 1)) := fun j hj => by
      have hj' : j < D.length := by simp only [List.length_take] at hj; omega
      have h := hWF j hj'
      simpa [List.getElem_take] using h
    have hR' : CycRepD A (D.take (out - (n + n) + 1)) out := by
      refine ⟨hWF', by simp only [List.length_take]; omega, fun u v => ?_⟩
      have h1 : D = D.take (out - (n + n) + 1) ++ D.drop (out - (n + n) + 1) :=
        (List.take_append_drop _ D).symm
      have hlen : (CycevalBDag (D.take (out - (n + n) + 1)) (oneEach u v)).length =
          n + n + (out - (n + n) + 1) := by
        rw [CycevalBDag_length, Cycone_len, List.length_take_of_le (Nat.le_of_lt hklt)]
      have heq := hrep u v
      unfold Cycvl at heq ⊢
      conv_lhs at heq => rw [h1]
      rw [CycevalBDag_append, CycevalBDag_getD_lt _ _ out (by rw [hlen]; omega)] at heq
      exact heq
    have := hmin _ out hR'
    simp only [List.length_take] at this
    omega
  refine ⟨hlast, ?_⟩
  by_contra hf
  have hpos : 0 < Cycfanout D out := Nat.pos_of_ne_zero hf
  unfold Cycfanout at hpos
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
  simp only [Finset.mem_filter, Finset.mem_range] at hj
  obtain ⟨hjl, hrd⟩ := hj
  simp only [hjl, ↓reduceDIte] at hrd
  obtain ⟨ha, hb, _⟩ := hWF j hjl
  rcases hrd with e | e <;> omega

theorem CycminLive {n : ℕ} {A : Fin n → Fin n → Bool} {D : CycBDag} {out : ℕ} (hM : CycIsMin A D out)
    (j : ℕ) (hj : j < D.length) (hne : n + n + j ≠ out) : 1 ≤ Cycfanout D (n + n + j) := by
  by_contra h0
  have hdead : Cycfanout D (n + n + j) = 0 := by omega
  obtain ⟨⟨hWF, hlt, hrep⟩, hmin⟩ := hM
  obtain ⟨hWF', hlen', hev'⟩ := CyceraseGate_spec (n + n) D hWF j hj hdead
  have hR' : CycRepD A (CyceraseGate (n + n) D j) (CycshiftW (n + n + j) out) := by
    refine ⟨hWF', ?_, fun u v => ?_⟩
    · rw [hlen']; simp only [CycshiftW]; split_ifs <;> omega
    · have := hev' (oneEach u v) (Cycone_len u v) out hlt hne.symm
      unfold Cycvl
      rw [this]
      exact hrep u v
  have := hmin _ _ hR'
  omega

theorem Cycchain {m : ℕ} {D : CycBDag} {out : ℕ} (hWF : CycWellFormed m D)
    (hf0 : Cycfanout D out = 0) :
    ∀ d w, m + D.length - w = d → w < m + D.length →
      (∃ p1 p2, p1 ≠ p2 ∧ CycDm m D out w p1 ∧ CycDm m D out w p2) →
      ∃ w', w' < m + D.length ∧ 2 ≤ Cycfanout D w' ∧ ∀ p, CycDm m D out w' p ↔ CycDm m D out w p := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro w hd hw ⟨p1, p2, hne, hp1, hp2⟩
    by_cases hf : 2 ≤ Cycfanout D w
    · exact ⟨w, hw, hf, fun p => Iff.rfl⟩
    · have noRd : ∀ j, ∀ hj : j < D.length, ¬ ((D[j]).2.1 = out ∨ (D[j]).2.2 = out) := by
        intro j hj h
        have := Cycfan_one D out j hj h
        omega
      have cls : ∀ p, CycDm m D out w p → (p = none ∧ w = out) ∨
          ∃ j, ∃ hj : j < D.length, ((D[j]).2.1 = w ∨ (D[j]).2.2 = w) ∧
            (((D[j]).1 = true ∧ ∃ b, p = some (j, b) ∧ Cycrdw D out p = w) ∨
              ((D[j]).1 = false ∧ CycReach m D (m + j) (Cycrdw D out p))) := by
        intro p hp
        rcases Cycreach_first hp.2 with e | ⟨j, hj, hor, hrd, hr⟩
        · cases p with
          | none => exact Or.inl ⟨rfl, e.symm⟩
          | some jb =>
            obtain ⟨j, b⟩ := jb
            have hj : j < D.length := hp.1.1
            have hand : (D[j]).1 = true := by
              have := hp.1.2
              rw [CycgetD_get D j hj] at this
              exact this
            refine Or.inr ⟨j, hj, ?_, Or.inl ⟨hand, b, rfl, e⟩⟩
            cases b
            · rw [Cycrdw_f D out j hj] at e; exact Or.inl e
            · rw [Cycrdw_t D out j hj] at e; exact Or.inr e
        · exact Or.inr ⟨j, hj, hrd, Or.inr ⟨hor, hr⟩⟩
      have notOut : w ≠ out := by
        intro hwo
        have allNone : ∀ p, CycDm m D out w p → p = none := by
          intro p hp
          rcases cls p hp with ⟨e, _⟩ | ⟨j, hj, hrd, _⟩
          · exact e
          · rw [hwo] at hrd
            exact absurd hrd (noRd j hj)
        exact hne ((allNone p1 hp1).trans (allNone p2 hp2).symm)
      have rd : ∀ p, CycDm m D out w p →
          ∃ j, ∃ hj : j < D.length, ((D[j]).2.1 = w ∨ (D[j]).2.2 = w) ∧
            (((D[j]).1 = true ∧ ∃ b, p = some (j, b) ∧ Cycrdw D out p = w) ∨
              ((D[j]).1 = false ∧ CycReach m D (m + j) (Cycrdw D out p))) := by
        intro p hp
        rcases cls p hp with ⟨_, e⟩ | h
        · exact absurd e notOut
        · exact h
      obtain ⟨j1, hj1, hrd1, hk1⟩ := rd p1 hp1
      have uniq : ∀ j, ∀ hj : j < D.length, ((D[j]).2.1 = w ∨ (D[j]).2.2 = w) → j = j1 := by
        intro j hj hrdj
        by_contra hjne
        exact hf (Cycfan_two D w j j1 hj hj1 hjne hrdj hrd1)
      obtain ⟨hw1, hw2, hdist⟩ := hWF j1 hj1
      cases hop : (D[j1]).1 with
      | true =>
        exfalso
        rcases hk1 with ⟨_, b1, e1, r1⟩ | ⟨hfalse, _⟩
        · obtain ⟨j2, hj2, hrd2, hk2⟩ := rd p2 hp2
          have e := uniq j2 hj2 hrd2
          subst e
          rcases hk2 with ⟨_, b2, e2, r2⟩ | ⟨hfalse, _⟩
          · rw [e1] at r1
            rw [e2] at r2
            have hb : b1 ≠ b2 := by
              intro hb
              apply hne
              rw [e1, e2, hb]
            cases b1 <;> cases b2
            · exact hb rfl
            · rw [Cycrdw_f D out j2 hj1] at r1
              rw [Cycrdw_t D out j2 hj1] at r2
              exact hdist (r1.trans r2.symm)
            · rw [Cycrdw_t D out j2 hj1] at r1
              rw [Cycrdw_f D out j2 hj1] at r2
              exact hdist (r2.trans r1.symm)
            · exact hb rfl
          · rw [hop] at hfalse
            exact Bool.noConfusion hfalse
        · rw [hop] at hfalse
          exact Bool.noConfusion hfalse
      | false =>
        have hiff : ∀ p, CycDm m D out w p ↔ CycDm m D out (m + j1) p := by
          intro p
          constructor
          · intro hp
            obtain ⟨j, hj, hrdj, hk⟩ := rd p hp
            have e := uniq j hj hrdj
            subst e
            rcases hk with ⟨htrue, _⟩ | ⟨_, hr⟩
            · rw [hop] at htrue
              exact Bool.noConfusion htrue
            · exact ⟨hp.1, hr⟩
          · intro hp
            exact ⟨hp.1, Cycreach_trans1 j1 hj1 hop hrd1 hp.2⟩
        have hwlt : w < m + j1 := by rcases hrd1 with e | e <;> omega
        obtain ⟨w', hw', hf', hi'⟩ := ih (m + D.length - (m + j1)) (by omega) (m + j1) rfl
          (by omega) ⟨p1, p2, hne, (hiff p1).1 hp1, (hiff p2).1 hp2⟩
        exact ⟨w', hw', hf', fun p => (hi' p).trans (hiff p).symm⟩

theorem Cycsingle {m : ℕ} {D : CycBDag} {out a : ℕ}
    (h : ¬ ∃ p1 p2, p1 ≠ p2 ∧ CycDm m D out a p1 ∧ CycDm m D out a p2) :
    ∃ q, ∀ p, CycDm m D out a p → p = q := by
  classical
  by_cases he : ∃ q, CycDm m D out a q
  · obtain ⟨q, hq⟩ := he
    refine ⟨q, fun p hp => ?_⟩
    by_contra hne
    exact h ⟨p, q, hne, hp, hq⟩
  · exact ⟨none, fun p hp => absurd ⟨p, hp⟩ he⟩

theorem CycfanBound {m : ℕ} {D : CycBDag} {out : ℕ} (hWF : CycWellFormed m D) (hout : out < m + D.length)
    (hpos : ∀ w, w < m + D.length → w ≠ out → 1 ≤ Cycfanout D w) :
    ((Finset.range (m + D.length)).filter (fun w => 2 ≤ Cycfanout D w)).card + (m + D.length - 1)
      ≤ 2 * D.length := by
  have hsum := Cycsum_fanout m D hWF
  have h1 : ∑ w ∈ Finset.range (m + D.length),
      ((if 2 ≤ Cycfanout D w then 1 else 0) + (if w ≠ out then 1 else 0)) ≤
      ∑ w ∈ Finset.range (m + D.length), Cycfanout D w := by
    apply Finset.sum_le_sum
    intro w hw
    rw [Finset.mem_range] at hw
    by_cases ho : w = out
    · split_ifs <;> omega
    · have := hpos w hw ho
      split_ifs <;> omega
  rw [Finset.sum_add_distrib, ← Finset.card_filter, ← Finset.card_filter, hsum] at h1
  have h2 : ((Finset.range (m + D.length)).filter (fun w => w ≠ out)).card = m + D.length - 1 := by
    rw [Finset.filter_ne' (Finset.range (m + D.length)) out,
      Finset.card_erase_of_mem (Finset.mem_range.mpr hout), Finset.card_range]
  rw [h2] at h1
  exact h1

def CycNS (m : ℕ) (D : CycBDag) (out a : ℕ) : Prop :=
  ∃ p1 p2, p1 ≠ p2 ∧ CycDm m D out a p1 ∧ CycDm m D out a p2

theorem CyccoreCover {n : ℕ} (A : Fin n → Fin n → Bool) (hn2 : 2 ≤ n)
    (hr : ∀ u u' : Fin n, (∀ c, A u c = true → A u' c = true) → u = u')
    (hc : ∀ v v' : Fin n, (∀ r, A r v = true → A r v' = true) → v = v')
    (h2 : ∀ u v, A u v = true → ∃ v2, v2 ≠ v ∧ A u v2 = true)
    (D : CycBDag) (out : ℕ) (hM : CycIsMin A D out) :
    ∃ R C : Finset (Fin n), (∀ u v, A u v = true → u ∈ R ∨ v ∈ C) ∧
      n + n + R.card ≤ D.length + 1 ∧ n + n + C.card ≤ D.length + 1 := by
  classical
  have hR := hM.1
  obtain ⟨hWF, hout, hrep⟩ := hM.1
  have other : ∀ x : Fin n, ∃ x1 : Fin n, x1 ≠ x := by
    intro x
    by_cases hx : x.val = 0
    · refine ⟨⟨1, by omega⟩, ?_⟩
      intro h
      have := congrArg Fin.val h
      simp only at this
      omega
    · refine ⟨⟨0, by omega⟩, ?_⟩
      intro h
      have := congrArg Fin.val h
      simp only at this
      omega
  have hge : n + n ≤ out := by
    by_contra hlt
    by_cases h1 : out < n
    · obtain ⟨u1, hu1⟩ := other ⟨out, h1⟩
      exact CycnoOutRow hR hr ⟨out, h1⟩ u1 hu1 (CycReach.refl _)
    · obtain ⟨v1, hv1⟩ := other ⟨out - n, by omega⟩
      apply CycnoOutCol hR hc ⟨out - n, by omega⟩ v1 hv1
      have e : n + (out - n) = out := by omega
      show CycReach (n + n) D (n + (out - n)) out
      rw [e]
      exact CycReach.refl _
  obtain ⟨hlast, hf0⟩ := CycminLast hM hge
  have dmEmpty : ∀ a, a < n + n → Cycfanout D a = 0 → ∀ p, ¬ CycDm (n + n) D out a p := by
    intro a ha hfa p hp
    have noRd : ∀ j, ∀ hj : j < D.length, ¬ ((D[j]).2.1 = a ∨ (D[j]).2.2 = a) := by
      intro j hj h
      have := Cycfan_one D a j hj h
      omega
    rcases Cycreach_first hp.2 with e | ⟨j, hj, _, hrd, _⟩
    · cases p with
      | none =>
        have e' : out = a := e
        omega
      | some jb =>
        obtain ⟨j, b⟩ := jb
        have hj : j < D.length := hp.1.1
        cases b
        · rw [Cycrdw_f D out j hj] at e; exact noRd j hj (Or.inl e)
        · rw [Cycrdw_t D out j hj] at e; exact noRd j hj (Or.inr e)
    · exact noRd j hj hrd
  have hpos : ∀ w, w < n + n + D.length → w ≠ out → 1 ≤ Cycfanout D w := by
    intro w hw hwo
    by_cases hwi : w < n + n
    · by_contra hz
      have hz' : Cycfanout D w = 0 := by omega
      by_cases h1 : w < n
      · obtain ⟨u1, hu1⟩ := other ⟨w, h1⟩
        exact hu1 (hr ⟨w, h1⟩ u1 (fun c hA => CycantiRow hR ⟨w, h1⟩ u1
          (fun p hp => absurd hp (dmEmpty w hwi hz' p)) c hA)).symm
      · obtain ⟨v1, hv1⟩ := other ⟨w - n, by omega⟩
        have e : n + (w - n) = w := by omega
        exact hv1 (hc ⟨w - n, by omega⟩ v1 (fun r hA => CycantiCol hR ⟨w - n, by omega⟩ v1
          (fun p hp => by
            have hp' : CycDm (n + n) D out (n + (w - n)) p := hp
            rw [e] at hp'
            exact absurd hp' (dmEmpty w hwi hz' p)) r hA)).symm
    · obtain ⟨j, rfl⟩ : ∃ j, w = n + n + j := ⟨w - (n + n), by omega⟩
      exact CycminLive hM j (by omega) hwo
  have hB := CycfanBound hWF hout hpos
  have hchain : ∀ a, a < n + n → CycNS (n + n) D out a →
      ∃ w', (w' < n + n + D.length ∧ 2 ≤ Cycfanout D w') ∧
        ∀ p, CycDm (n + n) D out w' p ↔ CycDm (n + n) D out a p := by
    intro a ha h
    obtain ⟨w', h1, h2', h3⟩ := Cycchain hWF hf0 _ a rfl (by omega) h
    exact ⟨w', ⟨h1, h2'⟩, h3⟩
  have hchR : ∀ u : Fin n, CycNS (n + n) D out u.val →
      ∃ w', (w' < n + n + D.length ∧ 2 ≤ Cycfanout D w') ∧
        ∀ p, CycDm (n + n) D out w' p ↔ CycDm (n + n) D out u.val p :=
    fun u h => hchain u.val (by have := u.isLt; omega) h
  have hchC : ∀ v : Fin n, CycNS (n + n) D out (n + v.val) →
      ∃ w', (w' < n + n + D.length ∧ 2 ≤ Cycfanout D w') ∧
        ∀ p, CycDm (n + n) D out w' p ↔ CycDm (n + n) D out (n + v.val) p :=
    fun v h => hchain (n + v.val) (by have := v.isLt; omega) h
  choose! gR hgR using hchR
  choose! gC hgC using hchC
  have hrows : (Finset.univ.filter (fun u : Fin n => CycNS (n + n) D out u.val)).card ≤
      ((Finset.range (n + n + D.length)).filter (fun w => 2 ≤ Cycfanout D w)).card := by
    apply Finset.card_le_card_of_injOn gR
    · intro u hu
      have hu' : CycNS (n + n) D out u.val := by simpa using hu
      have := (hgR u hu').1
      simpa using this
    · intro u hu u' hu' he
      have h1 : CycNS (n + n) D out u.val := by simpa using hu
      have h1' : CycNS (n + n) D out u'.val := by simpa using hu'
      have s1 := (hgR u h1).2
      have s2 := (hgR u' h1').2
      rw [he] at s1
      exact hr u u' (fun c hA => CycantiRow hR u u' (fun p hp => (s2 p).1 ((s1 p).2 hp)) c hA)
  have hcols : (Finset.univ.filter (fun v : Fin n => CycNS (n + n) D out (n + v.val))).card ≤
      ((Finset.range (n + n + D.length)).filter (fun w => 2 ≤ Cycfanout D w)).card := by
    apply Finset.card_le_card_of_injOn gC
    · intro v hv
      have hv' : CycNS (n + n) D out (n + v.val) := by simpa using hv
      have := (hgC v hv').1
      simpa using this
    · intro v hv v' hv' he
      have h1 : CycNS (n + n) D out (n + v.val) := by simpa using hv
      have h1' : CycNS (n + n) D out (n + v'.val) := by simpa using hv'
      have s1 := (hgC v h1).2
      have s2 := (hgC v' h1').2
      rw [he] at s1
      exact hc v v' (fun r hA => CycantiCol hR v v' (fun p hp => (s2 p).1 ((s1 p).2 hp)) r hA)
  have hdich : ∀ u v : Fin n, A u v = true →
      CycNS (n + n) D out u.val ∨ CycNS (n + n) D out (n + v.val) := by
    intro u v hA
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨q1, hq1⟩ := Cycsingle hcon.1
    obtain ⟨q2, hq2⟩ := Cycsingle hcon.2
    obtain ⟨v2, hv2, hA2⟩ := h2 u v hA
    obtain ⟨u1, hu1⟩ := other u
    exact Cycadj hR hr hc u v v2 u1 hv2 hu1 hA hA2 q1 q2 hq1 hq2
  refine ⟨Finset.univ.filter (fun u : Fin n => CycNS (n + n) D out u.val),
    Finset.univ.filter (fun v : Fin n => CycNS (n + n) D out (n + v.val)), ?_, by omega, by omega⟩
  intro u v hA
  rw [Finset.mem_filter, Finset.mem_filter]
  rcases hdich u v hA with h | h
  · exact Or.inl ⟨Finset.mem_univ _, h⟩
  · exact Or.inr ⟨Finset.mem_univ _, h⟩

theorem CyccoverG {n : ℕ} (A : Fin n → Fin n → Bool) (hn2 : 2 ≤ n)
    (hr : ∀ u u' : Fin n, (∀ c, A u c = true → A u' c = true) → u = u')
    (hc : ∀ v v' : Fin n, (∀ r, A r v = true → A r v' = true) → v = v')
    (h2 : ∀ u v, A u v = true → ∃ v2, v2 ≠ v ∧ A u v2 = true)
    (s : ℕ) (h : RepSizeAtMost A s) :
    ∃ R C : Finset (Fin n), (∀ u v, A u v = true → u ∈ R ∨ v ∈ C) ∧
      n + n + R.card ≤ s + 1 ∧ n + n + C.card ≤ s + 1 := by
  classical
  obtain ⟨C, hmono, hsz, hrepC⟩ := h
  obtain ⟨D, r, hWF, hDle, hrok, hev⟩ := Cyccompile_monotone2 (n + n) C hmono
  have hval : ∀ u v, CycevalRef (CycevalBDag D (oneEach u v)) r = A u v := by
    intro u v
    rw [hev _ (Cycone_len u v)]
    exact hrepC u v
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
    intro h
    have := congrArg Fin.val h
    simp only at this
    omega
  cases hr' : r with
  | cFalse =>
    exfalso
    apply h01
    apply hr
    intro c hA
    have := hval ⟨0, by omega⟩ c
    rw [hr', hA] at this
    simp [CycevalRef] at this
  | cTrue =>
    exfalso
    apply h01
    apply hc
    intro r' _
    have := hval r' ⟨1, by omega⟩
    rw [hr'] at this
    simpa [CycevalRef] using this.symm
  | wire out =>
    rw [hr'] at hrok
    have hR : CycRepD A D out := by
      refine ⟨hWF, hrok, fun u v => ?_⟩
      have := hval u v
      rw [hr'] at this
      exact this
    have hex : ∃ k, ∃ D' out', CycRepD A D' out' ∧ D'.length = k := ⟨D.length, D, out, hR, rfl⟩
    obtain ⟨D0, out0, hR0, hlen0⟩ := Nat.find_spec hex
    have hmin : ∀ D' out', CycRepD A D' out' → D0.length ≤ D'.length := by
      intro D' out' hR'
      rw [hlen0]
      exact Nat.find_min' hex ⟨D', out', hR', rfl⟩
    obtain ⟨R, C', hcov, hRc, hCc⟩ := CyccoreCover A hn2 hr hc h2 D0 out0 ⟨hR0, hmin⟩
    have h6 : D0.length ≤ D.length := hmin D out hR
    have h7 : C.gates.length ≤ s := hsz
    exact ⟨R, C', hcov, by omega, by omega⟩

theorem CycfloorG {n : ℕ} (A : Fin n → Fin n → Bool)
    (hr : ∀ u u' : Fin n, (∀ c, A u c = true → A u' c = true) → u = u')
    (hc : ∀ v v' : Fin n, (∀ r, A r v = true → A r v' = true) → v = v')
    (h2 : ∀ u v, A u v = true → ∃ v2, v2 ≠ v ∧ A u v2 = true)
    (μ : Fin n → Fin n) (hμi : Function.Injective μ) (hμ : ∀ u, A u (μ u) = true)
    (s : ℕ) (h : RepSizeAtMost A s) : 5 * n ≤ 2 * s + 2 := by
  classical
  by_cases hn0 : n = 0
  · omega
  obtain ⟨v0', hv0', _⟩ := h2 ⟨0, by omega⟩ (μ ⟨0, by omega⟩) (hμ ⟨0, by omega⟩)
  have hn2 : 2 ≤ n := by
    by_contra hlt
    apply hv0'
    apply Fin.ext
    have h1 := v0'.isLt
    have h2' := (μ ⟨0, by omega⟩).isLt
    omega
  obtain ⟨R, C, hcov, hRc, hCc⟩ := CyccoverG A hn2 hr hc h2 s h
  have hpre : (Finset.univ.filter (fun u : Fin n => μ u ∈ C)).card ≤ C.card := by
    apply Finset.card_le_card_of_injOn μ
    · intro u hu
      have hu' : μ u ∈ C := by simpa using hu
      simpa using hu'
    · intro u _ u' _ he
      exact hμi he
  have hsub : (Finset.univ : Finset (Fin n)) ⊆ R ∪ Finset.univ.filter (fun u : Fin n => μ u ∈ C) := by
    intro u _
    rw [Finset.mem_union, Finset.mem_filter]
    rcases hcov u (μ u) (hμ u) with h | h
    · exact Or.inl h
    · exact Or.inr ⟨Finset.mem_univ _, h⟩
  have h1 := Finset.card_le_card hsub
  have h2' := Finset.card_union_le R (Finset.univ.filter (fun u : Fin n => μ u ∈ C))
  rw [Finset.card_univ, Fintype.card_fin] at h1
  omega

theorem CycmdS (n x : ℕ) (hx : x < n) : (x + 1) % n = if x + 1 < n then x + 1 else 0 := by
  split_ifs with hc
  · exact Nat.mod_eq_of_lt hc
  · have e : x + 1 = n := by omega
    rw [e, Nat.mod_self]

theorem CyccycFloor2 (n s : ℕ) (h3 : 3 ≤ n) (h4 : n ≠ 4)
    (h : RepSizeAtMost
      (fun u v : Fin n => decide (v.val = (u.val + 1) % n ∨ u.val = (v.val + 1) % n)) s) :
    5 * n ≤ 2 * s + 2 := by
  have sx : ∀ x : Fin n, ∃ c : Fin n, c.val = if x.val + 1 < n then x.val + 1 else 0 := by
    intro x
    refine ⟨⟨if x.val + 1 < n then x.val + 1 else 0, ?_⟩, rfl⟩
    split_ifs <;> omega
  have px : ∀ x : Fin n, ∃ c : Fin n, c.val = if x.val = 0 then n - 1 else x.val - 1 := by
    intro x
    have := x.isLt
    refine ⟨⟨if x.val = 0 then n - 1 else x.val - 1, ?_⟩, rfl⟩
    split_ifs <;> omega
  obtain ⟨μ, hμ⟩ : ∃ μ : Fin n → Fin n,
      ∀ x, (μ x).val = if x.val + 1 < n then x.val + 1 else 0 := by
    choose μ hμ using sx
    exact ⟨μ, hμ⟩
  refine CycfloorG _ ?_ ?_ ?_ μ ?_ ?_ s h
  · intro u u' hsub
    obtain ⟨c1, hc1⟩ := sx u
    obtain ⟨c2, hc2⟩ := px u
    have eu := CycmdS n u.val u.isLt
    have eu' := CycmdS n u'.val u'.isLt
    have e1 := CycmdS n c1.val c1.isLt
    have e2 := CycmdS n c2.val c2.isLt
    have hu := u.isLt
    have hu' := u'.isLt
    have a1 := hsub c1 (by
      simp only [decide_eq_true_eq]
      rw [eu]
      exact Or.inl hc1)
    have a2 := hsub c2 (by
      simp only [decide_eq_true_eq]
      rw [e2]
      right
      split_ifs at hc2 ⊢ <;> omega)
    simp only [decide_eq_true_eq] at a1 a2
    rw [eu', e1] at a1
    rw [eu', e2] at a2
    apply Fin.ext
    split_ifs at hc1 hc2 a1 a2 <;> omega
  · intro v v' hsub
    obtain ⟨r1, hr1⟩ := sx v
    obtain ⟨r2, hr2⟩ := px v
    have ev := CycmdS n v.val v.isLt
    have ev' := CycmdS n v'.val v'.isLt
    have e1 := CycmdS n r1.val r1.isLt
    have e2 := CycmdS n r2.val r2.isLt
    have hv := v.isLt
    have hv' := v'.isLt
    have a1 := hsub r1 (by
      simp only [decide_eq_true_eq]
      rw [ev]
      exact Or.inr hr1)
    have a2 := hsub r2 (by
      simp only [decide_eq_true_eq]
      rw [e2]
      left
      split_ifs at hr2 ⊢ <;> omega)
    simp only [decide_eq_true_eq] at a1 a2
    rw [ev', e1] at a1
    rw [ev', e2] at a2
    apply Fin.ext
    split_ifs at hr1 hr2 a1 a2 <;> omega
  · intro u v hA
    simp only [decide_eq_true_eq] at hA
    obtain ⟨c1, hc1⟩ := sx u
    obtain ⟨c2, hc2⟩ := px u
    have eu := CycmdS n u.val u.isLt
    have ev := CycmdS n v.val v.isLt
    have e2 := CycmdS n c2.val c2.isLt
    have hu := u.isLt
    have hv := v.isLt
    by_cases hvc : v.val = c1.val
    · refine ⟨c2, ?_, ?_⟩
      · intro h
        have := congrArg Fin.val h
        split_ifs at hc1 hc2 <;> omega
      · simp only [decide_eq_true_eq]
        rw [e2]
        right
        split_ifs at hc2 ⊢ <;> omega
    · refine ⟨c1, ?_, ?_⟩
      · intro h
        exact hvc (congrArg Fin.val h).symm
      · simp only [decide_eq_true_eq]
        rw [eu]
        exact Or.inl hc1
  · intro a b hab
    have h1 := hμ a
    have h2 := hμ b
    have ha := a.isLt
    have hb := b.isLt
    have := congrArg Fin.val hab
    apply Fin.ext
    split_ifs at h1 h2 <;> omega
  · intro u
    simp only [decide_eq_true_eq]
    rw [CycmdS n u.val u.isLt]
    exact Or.inl (hμ u)

def PairednextPos {m : ℕ} (hm : 0 < m) (j : Fin m) : Fin m :=
  ⟨if j.val + 1 < m then j.val + 1 else 0, by split <;> omega⟩

def PairedprevPos {m : ℕ} (hm : 0 < m) (j : Fin m) : Fin m :=
  ⟨if j.val = 0 then m - 1 else j.val - 1, by split <;> omega⟩

theorem Pairednext_cases {m : ℕ} (hm : 0 < m) (j : Fin m) :
    (PairednextPos hm j).val = j.val + 1 ∨
      (PairednextPos hm j).val = 0 ∧ j.val + 1 = m := by
  simp only [PairednextPos]
  split <;> omega

def PairedposPerm {m : ℕ} (hm : 0 < m) : Equiv.Perm (Fin m) where
  toFun := PairednextPos hm
  invFun := PairedprevPos hm
  left_inv j := by
    apply Fin.ext
    simp only [PairednextPos, PairedprevPos]
    by_cases h : j.val + 1 < m
    · simp [h]
    · simp [h]
      omega
  right_inv j := by
    apply Fin.ext
    simp only [PairednextPos, PairedprevPos]
    split_ifs <;> omega

theorem Pairednext_mod {m : ℕ} (hm : 0 < m) (j : Fin m) :
    (PairednextPos hm j).val = (j.val + 1) % m := by
  rcases Pairednext_cases hm j with h | ⟨h, e⟩
  · rw [Nat.mod_eq_of_lt (by have := (PairednextPos hm j).isLt; omega)]
    exact h
  · rw [h, e, Nat.mod_self]

theorem pos_periods {m : ℕ} (hm : 3 ≤ m) (hne : m ≠ 4) (j : Fin m) :
    let f := PairednextPos (show 0 < m by omega)
    f j ≠ j ∧ f (f j) ≠ j ∧ f (f (f (f j))) ≠ j := by
  dsimp only
  let f := PairednextPos (show 0 < m by omega)
  have step (x : Fin m) : (f x).val = x.val + 1 ∨
      (f x).val = 0 ∧ x.val + 1 = m := Pairednext_cases _ x
  change f j ≠ j ∧ f (f j) ≠ j ∧ f (f (f (f j))) ≠ j
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> have he := congrArg Fin.val h
  · rcases step j with u | u <;> omega
  · rcases step j with u | u <;> rcases step (f j) with v | v <;> omega
  · rcases step j with u | u <;> rcases step (f j) with v | v <;>
      rcases step (f (f j)) with w | w <;> rcases step (f (f (f j))) with z | z <;> omega

theorem pos_cover_lower {m : ℕ} (hm : 0 < m) (A : Finset (Fin m))
    (h : ∀ i, i ∈ A ∨ PairednextPos hm i ∈ A) : (m + 1) / 2 ≤ A.card := by
  let σ := PairedposPerm hm
  let B := A.map σ.symm.toEmbedding
  have hu : A ∪ B = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    apply Finset.mem_union.mpr
    exact (h i).imp_right (fun hi => Finset.mem_map.mpr ⟨σ i, hi, σ.symm_apply_apply i⟩)
  have hc := Finset.card_union_le A B
  rw [hu, Finset.card_fin] at hc
  have he : B.card = A.card := Finset.card_map _
  omega


theorem directedEdgeCard {n : ℕ} (f : Fin n → Fin n) (S : Finset (Fin n))
    (closed : ∀ a ∈ S, f a ∈ S) (period : ∀ a, f (f a) ≠ a)
    (A : Fin n → Fin n → Bool) (arc : ∀ a b, A a b = true ↔ f a = b ∨ f b = a) :
    (Finset.univ.filter (fun e : Fin n × Fin n =>
      e.1 < e.2 ∧ e.1 ∈ S ∧ e.2 ∈ S ∧ A e.1 e.2 = true)).card = S.card := by
  classical
  let edge (a : Fin n) := if a < f a then (a, f a) else (f a, a)
  have ne (a : Fin n) : f a ≠ a := fun h => period a (by rw [h,h])
  symm
  apply Finset.card_bij (fun a _ => edge a)
  · intro a ha
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    by_cases h : a < f a
    · simpa only [edge,ite_eq_left h] using
        And.intro h ⟨ha,closed a ha,(arc a (f a)).mpr (Or.inl rfl)⟩
    · have lt : f a < a := lt_of_le_of_ne (le_of_not_gt h) (ne a)
      simpa only [edge,ite_eq_right h] using
        And.intro lt ⟨closed a ha,ha,(arc (f a) a).mpr (Or.inr rfl)⟩
  · intro a _ b _ eq
    have h := period a
    by_cases ha : a < f a <;> by_cases hb : b < f b <;>
      simp only [edge,ha,hb,ite_true,ite_false,Prod.mk.injEq] at eq <;> grind
  · rintro ⟨a,b⟩ h
    obtain ⟨_,lt,ha,hb,ab⟩ := Finset.mem_filter.mp h
    rcases (arc a b).mp ab with h | h
    · exact ⟨a,ha,by simp [edge,h,lt]⟩
    · exact ⟨b,hb,by simp [edge,h,not_lt_of_gt lt]⟩

def leafNext {m l : ℕ} (hm : 0 < m) (att : Fin l → Fin m) : Fin (m + l) → Fin (m + l) :=
  Fin.addCases (fun i => (PairednextPos hm i).castAdd l) (fun x => (att x).castAdd l)

theorem leafNextEq {m l : ℕ} (hm : 0 < m) (att : Fin l → Fin m) (u v : Fin (m + l)) :
    leafNext hm att u = v ↔
      (u.val < m ∧ v.val < m ∧ v.val = (u.val + 1) % m) ∨
      ∃ x : Fin l, u.val = m + x.val ∧ v.val = (att x).val := by
  induction u using Fin.addCases with
  | left i =>
    simp only [leafNext,Fin.addCases_left,Fin.val_castAdd]
    have hi := i.isLt
    have htip : ¬ ∃ x : Fin l, i.val = m + x.val ∧ v.val = (att x).val := by
      rintro ⟨x,h,_⟩
      omega
    rw [or_iff_left htip]
    constructor
    · rintro rfl
      exact ⟨hi,(PairednextPos hm i).isLt,Pairednext_mod hm i⟩
    · intro h
      exact Fin.ext ((Pairednext_mod hm i).trans h.2.2.symm)
  | right x =>
    simp only [leafNext,Fin.addCases_right,Fin.val_natAdd]
    have hcore : ¬(m + x.val < m ∧ v.val < m ∧ v.val = (m + x.val + 1) % m) := by omega
    rw [or_iff_right hcore]
    constructor
    · rintro rfl
      exact ⟨x,rfl,rfl⟩
    · rintro ⟨y,h,hy⟩
      have e : x = y := Fin.ext (by omega)
      subst y
      exact Fin.ext hy.symm

theorem leafyFormula {m l : ℕ} (hm : 0 < m) (att : Fin l → Fin m) (u v : Fin (m + l)) :
    decide ((u.val < m ∧ v.val < m ∧ (v.val = (u.val + 1) % m ∨ u.val = (v.val + 1) % m)) ∨
      (∃ x : Fin l, u.val = m + x.val ∧ v.val = (att x).val) ∨
      (∃ x : Fin l, v.val = m + x.val ∧ u.val = (att x).val)) =
      decide (leafNext hm att u = v ∨ leafNext hm att v = u) := by
  apply decide_eq_decide.mpr
  rw [leafNextEq,leafNextEq]
  grind

theorem leafyCycle :
    ∀ (m l : ℕ) (att : Fin l → Fin m) (T0 : Finset (Fin m)), 3 ≤ m → m ≠ 4 →
      (∀ i : Fin m, i ∈ T0 ∨ ∃ j ∈ T0, j.val = (i.val + 1) % m) → 2 * T0.card ≤ m + 1 →
      (∀ x, att x ∈ T0) →
      ∀ s : ℕ, (PEqualNP.Represents.RepSizeAtMost (fun u v : Fin (m + l) => decide (
          (u.val < m ∧ v.val < m ∧ (v.val = (u.val + 1) % m ∨ u.val = (v.val + 1) % m)) ∨
          (∃ x : Fin l, u.val = m + x.val ∧ v.val = (att x).val) ∨
          (∃ x : Fin l, v.val = m + x.val ∧ u.val = (att x).val))) s ↔
        2 * m + 2 * l + T0.card ≤ s + 1) := by
  classical
  intro m l att T0 hm h4 cov small attached s
  let pos : 0 < m := by omega
  let inc : Fin m ↪ Fin (m + l) := Fin.castAddEmb l
  let next := PairednextPos pos
  let f := leafNext pos att
  let A (a b : Fin (m + l)) := decide (f a = b ∨ f b = a)
  let J := Finset.univ.map inc
  let T := T0.map inc
  have fc (i : Fin m) : f (inc i) = inc (next i) := Fin.addCases_left i
  have fl (x : Fin l) : f (x.natAdd m) = inc (att x) := Fin.addCases_right x
  have inside (i : Fin m) : inc i ∈ J := Finset.mem_map_of_mem _ (Finset.mem_univ i)
  have coreSize : J.card = m := by simp [J]
  have coverSize : T.card = T0.card := Finset.card_map _
  have lands (a : Fin (m + l)) : f a ∈ J := by
    induction a using Fin.addCases with
    | left i => exact fc i ▸ inside (next i)
    | right x => exact fl x ▸ inside (att x)
  have period (a : Fin (m + l)) : f (f a) ≠ a := by
    induction a using Fin.addCases with
    | left i =>
      change f (f (inc i)) ≠ inc i
      rw [fc,fc]
      exact fun e => (pos_periods hm h4 i).2.1 (inc.injective e)
    | right x =>
      rw [fl,fc]
      intro e
      have h : (next (att x)).val = m + x.val := congrArg Fin.val e
      have lt := (next (att x)).isLt
      omega
  have arc (a b) : A a b = true ↔ f a = b ∨ f b = a := by simp [A]
  have outward (a) : A a (f a) = true := (arc _ _).2 (Or.inl rfl)
  have sym (a b) : A a b = A b a := decide_eq_decide.2 ⟨Or.symm,Or.symm⟩
  have diag (a) : A a a = false := by
    have hn : f a ≠ a := fun h => period a (by rw [h,h])
    simp [A,hn]
  have edgeClass (a b) (h : A a b = true) :
      (a ∈ J ∧ b ∈ J) ∨ (a ∉ J ∧ f a = b) ∨ (b ∉ J ∧ f b = a) := by
    rcases (arc a b).mp h with rfl | e
    · by_cases ha : a ∈ J
      · exact Or.inl ⟨ha,lands a⟩
      · exact Or.inr (Or.inl ⟨ha,rfl⟩)
    · subst a
      by_cases hb : b ∈ J
      · exact Or.inl ⟨lands b,hb⟩
      · exact Or.inr (Or.inr ⟨hb,rfl⟩)
  have covNext (i : Fin m) : i ∈ T0 ∨ next i ∈ T0 := by
    refine (cov i).imp_right ?_
    rintro ⟨j,hj,eq⟩
    have e : j = next i := Fin.ext (eq.trans (Pairednext_mod pos i).symm)
    exact e ▸ hj
  have covOut (a : Fin (m + l)) : a ∈ T ∨ f a ∈ T := by
    induction a using Fin.addCases with
    | left i =>
      change inc i ∈ T ∨ f (inc i) ∈ T
      rw [fc]
      exact (covNext i).imp (Finset.mem_map_of_mem _) (Finset.mem_map_of_mem _)
    | right x =>
      rw [fl]
      exact Or.inr (Finset.mem_map_of_mem _ (attached x))
  have covers (a b) (h : A a b = true) : a ∈ T ∨ b ∈ T := by
    rcases (arc a b).mp h with rfl | e
    · exact covOut a
    · subst a
      exact (covOut b).symm
  have minimal (U : Finset (Fin (m+l)))
      (hU : ∀ a ∈ J, ∀ b ∈ J, A a b = true → a ∈ U ∨ b ∈ U) : T.card ≤ U.card := by
    let V := Finset.univ.filter (fun i : Fin m => inc i ∈ U)
    have hV (i : Fin m) : i ∈ V ∨ next i ∈ V := by
      have cut := hU _ (inside i) _ (inside (next i)) ((arc _ _).2 (Or.inl (fc i)))
      simpa only [V,Finset.mem_filter,Finset.mem_univ,true_and] using cut
    have lo := pos_cover_lower pos V hV
    have sub : V.map inc ⊆ U := by
      intro a ha
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp ha
      exact (Finset.mem_filter.mp hi).2
    have boundV := Finset.card_le_card sub
    rw [Finset.card_map] at boundV
    omega
  have coreEdges := directedEdgeCard f J (fun a _ => lands a) period A arc
  have totalEdges : (Finset.univ.filter (fun e : Fin (m+l) × Fin (m+l) =>
      e.1 < e.2 ∧ A e.1 e.2 = true)).card = m+l := by
    simpa only [Finset.mem_univ,true_and,Finset.card_fin] using
      directedEdgeCard f Finset.univ (fun _ _ => Finset.mem_univ _) period A arc
  have entry (i j : Fin m) : A (inc i) (inc j) =
      decide (j.val = (i.val+1)%m ∨ i.val = (j.val+1)%m) := by
    simp only [A,fc,inc.injective.eq_iff]
    apply decide_eq_decide.2
    simp only [Fin.ext_iff,next,Pairednext_mod]
    exact ⟨fun h => h.imp Eq.symm Eq.symm,fun h => h.imp Eq.symm Eq.symm⟩
  have transfer := pendantTransfer (m+l) A J T f sym diag
    (fun a _ => ⟨f a,lands a,outward a⟩) (fun a _ => outward a) edgeClass covers minimal (by
      intro k masked
      have restr := reindexTable (m+l) (m+l) m m k _ inc inc inc.injective inc.injective masked
      have cycleRep : PEqualNP.Represents.RepSizeAtMost
          (fun i j : Fin m => decide (j.val = (i.val+1)%m ∨ i.val = (j.val+1)%m)) k := by
        simpa only [inside,decide_true,Bool.and_true,entry] using restr
      have lower := CyccycFloor2 m k hm h4 cycleRep
      rw [coreEdges,coreSize,coverSize]
      omega) s
  simp only [leafyFormula pos att]
  change PEqualNP.Represents.RepSizeAtMost A s ↔ _
  rw [transfer]
  constructor
  · rintro ⟨U,hU,cost⟩
    have lo := minimal U (fun a _ b _ => hU a b)
    rw [totalEdges] at cost
    omega
  · intro cost
    exact ⟨T,covers,by rw [totalEdges,coverSize]; omega⟩

theorem core :
    ∀ (m l : ℕ) (att : Fin l → Fin m) (T0 : Finset (Fin m)), 3 ≤ m → m ≠ 4 →
      (∀ i : Fin m, i ∈ T0 ∨ ∃ j ∈ T0, j.val = (i.val + 1) % m) → 2 * T0.card ≤ m + 1 →
      (∀ x, att x ∈ T0) →
      ∀ s : ℕ, (PEqualNP.Represents.RepSizeAtMost (fun u v : Fin (m + l) => decide (
          (u.val < m ∧ v.val < m ∧ (v.val = (u.val + 1) % m ∨ u.val = (v.val + 1) % m)) ∨
          (∃ x : Fin l, u.val = m + x.val ∧ v.val = (att x).val) ∨
          (∃ x : Fin l, v.val = m + x.val ∧ u.val = (att x).val))) s ↔
        2 * m + 2 * l + T0.card ≤ s + 1) :=
  leafyCycle

end Table

namespace Test

section

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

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

open Classical

def wf (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wf_snoc (gs : List Gate) (g : Gate) (w : List Bool) :
    wf (gs ++ [g]) w = wf gs w ++ [g.op.eval (g.inputs.map fun i => (wf gs w).getD i false)] := by
  simp [wf, List.foldl_append]

def V {n : ℕ} (fs : List ((Fin n → Bool) → Bool)) (x : Fin n → Bool) : List Bool :=
  List.ofFn x ++ fs.map (fun f => f x)

def Sem {n : ℕ} (gs : List Gate) (fs : List ((Fin n → Bool) → Bool)) : Prop :=
  ∀ x : Fin n → Bool, wf gs (List.ofFn x) = V fs x

def Val {n : ℕ} (fs : List ((Fin n → Bool) → Bool)) (i : ℕ) (F : (Fin n → Bool) → Bool) : Prop :=
  i < n + fs.length ∧ ∀ x, (V fs x).getD i false = F x

theorem V_append {n : ℕ} (fs fs' : List ((Fin n → Bool) → Bool)) (x : Fin n → Bool) :
    V (fs ++ fs') x = V fs x ++ fs'.map (fun f => f x) := by
  simp [V]

theorem V_length {n : ℕ} (fs : List ((Fin n → Bool) → Bool)) (x : Fin n → Bool) :
    (V fs x).length = n + fs.length := by simp [V]

theorem V_read {n : ℕ} (fs : List ((Fin n → Bool) → Bool)) (x : Fin n → Bool) (j : ℕ)
    (hj : j < fs.length) : (V fs x).getD (n + j) false = fs.getD j (fun _ => false) x := by
  simp only [V]
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp [List.getD_eq_getElem?_getD, hj]

theorem val_ext {n : ℕ} {fs : List ((Fin n → Bool) → Bool)} {i : ℕ} {F : (Fin n → Bool) → Bool}
    (h : Val fs i F) (fs' : List ((Fin n → Bool) → Bool)) : Val (fs ++ fs') i F := by
  refine ⟨by have := h.1; simp; omega, fun x => ?_⟩
  rw [V_append, List.getD_append _ _ _ _ (by rw [V_length]; exact h.1)]
  exact h.2 x

theorem val_congr {n : ℕ} {fs : List ((Fin n → Bool) → Bool)} {i : ℕ}
    {F F' : (Fin n → Bool) → Bool} (h : Val fs i F) (e : ∀ x, F x = F' x) : Val fs i F' :=
  ⟨h.1, fun x => by rw [h.2 x, e x]⟩

theorem val_in {n : ℕ} (fs : List ((Fin n → Bool) → Bool)) (a : Fin n) :
    Val fs a.val (fun x => x a) := by
  refine ⟨by omega, fun x => ?_⟩
  simp only [V]
  rw [List.getD_append _ _ _ _ (by simp)]
  simp

theorem val_new {n : ℕ} (fs : List ((Fin n → Bool) → Bool)) (f : (Fin n → Bool) → Bool) :
    Val (fs ++ [f]) (n + fs.length) f := by
  refine ⟨by simp, fun x => ?_⟩
  rw [V_read _ _ _ (by simp)]
  rw [List.getD_append_right _ _ _ _ le_rfl]
  simp

theorem sem_snoc {n : ℕ} {gs : List Gate} {fs : List ((Fin n → Bool) → Bool)} (h : Sem gs fs)
    (op : GateOp) (a b : ℕ) (A B : (Fin n → Bool) → Bool) (ha : Val fs a A) (hb : Val fs b B) :
    Sem (gs ++ [⟨op, [a, b]⟩]) (fs ++ [fun x => op.eval [A x, B x]]) := by
  intro x
  rw [wf_snoc, h x, V_append]
  simp only [List.map_cons, List.map_nil, ha.2 x, hb.2 x]

def StarMono (gs : List Gate) : Prop :=
  ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

def St {n : ℕ} (G : SimpleGraph (Fin n)) (P : Fin n → Prop) (gs : List Gate)
    (fs : List ((Fin n → Bool) → Bool)) : Prop :=
  Sem gs fs ∧ fs.length = gs.length ∧ StarMono gs ∧
  (∀ j < gs.length, (gs.getD j ⟨GateOp.or, []⟩).op = GateOp.and →
    ∃ l, P l ∧ ∀ x, fs.getD j (fun _ => false) x = true → x l = true) ∧
  (∀ j < gs.length, (gs.getD j ⟨GateOp.or, []⟩).op = GateOp.and →
    ∃ c v : Fin n, G.Adj c v ∧
      fs.getD j (fun _ => false) (PEqualNP.EdgeOwnership.pairInput c v) = true ∧
      ∀ i < j, (gs.getD i ⟨GateOp.or, []⟩).op = GateOp.and →
        fs.getD i (fun _ => false) (PEqualNP.EdgeOwnership.pairInput c v) = false)

theorem st_nil {n : ℕ} (G : SimpleGraph (Fin n)) (P : Fin n → Prop) : St G P [] [] := by
  refine ⟨fun x => by simp [wf, V], rfl, by simp [StarMono], ?_, ?_⟩ <;> simp

theorem st_weak {n : ℕ} {G : SimpleGraph (Fin n)} {P Q : Fin n → Prop} {gs fs}
    (h : St G P gs fs) (hPQ : ∀ l, P l → Q l) : St G Q gs fs := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, h3, fun j hj hand => ?_, h5⟩
  obtain ⟨l, hl, hl2⟩ := h4 j hj hand
  exact ⟨l, hPQ l hl, hl2⟩

theorem push {n : ℕ} {G : SimpleGraph (Fin n)} {P : Fin n → Prop} {gs : List Gate}
    {fs : List ((Fin n → Bool) → Bool)} (h : St G P gs fs) (op : GateOp)
    (hop : op = GateOp.and ∨ op = GateOp.or) (a b : ℕ) (A B : (Fin n → Bool) → Bool)
    (ha : Val fs a A) (hb : Val fs b B)
    (nA : op = GateOp.and → ∃ l, P l ∧ ∀ x, op.eval [A x, B x] = true → x l = true)
    (nB : op = GateOp.and → ∃ c v : Fin n, G.Adj c v ∧
      op.eval [A (PEqualNP.EdgeOwnership.pairInput c v), B (PEqualNP.EdgeOwnership.pairInput c v)]
        = true ∧
      ∀ i < gs.length, (gs.getD i ⟨GateOp.or, []⟩).op = GateOp.and →
        fs.getD i (fun _ => false) (PEqualNP.EdgeOwnership.pairInput c v) = false) :
    St G P (gs ++ [⟨op, [a, b]⟩]) (fs ++ [fun x => op.eval [A x, B x]]) ∧
      Val (fs ++ [fun x => op.eval [A x, B x]]) (n + fs.length) (fun x => op.eval [A x, B x]) := by
  obtain ⟨hs, hl, hm, hA, hB⟩ := h
  refine ⟨⟨sem_snoc hs op a b A B ha hb, by simp [hl], ?_, ?_, ?_⟩, val_new _ _⟩
  · intro g hg
    rcases List.mem_append.1 hg with hg | hg
    · exact hm g hg
    · simp only [List.mem_singleton] at hg
      subst hg
      rcases hop with e | e <;> simp [e]
  · intro j hj hand
    rw [List.length_append, List.length_singleton] at hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
    · rw [List.getD_append _ _ _ _ hj] at hand
      obtain ⟨l, hl1, hl2⟩ := hA j hj hand
      refine ⟨l, hl1, fun x hx => hl2 x ?_⟩
      rwa [List.getD_append _ _ _ _ (by omega)] at hx
    · subst hj
      rw [List.getD_append_right _ _ _ _ le_rfl] at hand
      simp only [Nat.sub_self, List.getD_cons_zero] at hand
      obtain ⟨l, hl1, hl2⟩ := nA hand
      refine ⟨l, hl1, fun x hx => hl2 x ?_⟩
      rw [← hl, List.getD_append_right _ _ _ _ le_rfl] at hx
      simpa using hx
  · intro j hj hand
    rw [List.length_append, List.length_singleton] at hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
    · rw [List.getD_append _ _ _ _ hj] at hand
      obtain ⟨c, v, hadj, h1, h2⟩ := hB j hj hand
      refine ⟨c, v, hadj, ?_, fun i hi hand' => ?_⟩
      · rw [List.getD_append _ _ _ _ (by omega)]; exact h1
      · rw [List.getD_append _ _ _ _ (by omega)] at hand'
        rw [List.getD_append _ _ _ _ (by omega)]
        exact h2 i hi hand'
    · subst hj
      rw [List.getD_append_right _ _ _ _ le_rfl] at hand
      simp only [Nat.sub_self, List.getD_cons_zero] at hand
      obtain ⟨c, v, hadj, h1, h2⟩ := nB hand
      refine ⟨c, v, hadj, ?_, fun i hi hand' => ?_⟩
      · rw [← hl, List.getD_append_right _ _ _ _ le_rfl]
        simpa using h1
      · rw [List.getD_append _ _ _ _ hi] at hand'
        rw [List.getD_append _ _ _ _ (by omega)]
        exact h2 i hi hand'

theorem star_chain {n : ℕ} {G : SimpleGraph (Fin n)} {P : Fin n → Prop} :
    ∀ (rest : List (Fin n)) (gs : List Gate) (fs : List ((Fin n → Bool) → Bool)) (a : ℕ)
      (A : (Fin n → Bool) → Bool), St G P gs fs → Val fs a A →
      ∃ gs' fs' o, St G P gs' fs' ∧ (∃ fsn, fs' = fs ++ fsn) ∧
        gs'.length = gs.length + rest.length ∧
        Val fs' o (fun x => A x || rest.any (fun w => x w))
  | [], gs, fs, a, A, h, ha => ⟨gs, fs, a, h, ⟨[], by simp⟩, by simp, by simpa using ha⟩
  | w :: rest, gs, fs, a, A, h, ha => by
    obtain ⟨h1, h2⟩ := push h GateOp.or (Or.inr rfl) a w.val A (fun x => x w) ha (val_in fs w)
      (fun e => by simp at e) (fun e => by simp at e)
    obtain ⟨gs', fs', o, h3, ⟨fsn, hfs⟩, hlen, hv⟩ := star_chain rest _ _ _ _ h1 h2
    refine ⟨gs', fs', o, h3,
      ⟨(fun x => GateOp.or.eval [A x, x w]) :: fsn, by rw [hfs]; simp⟩,
    ?_, ?_⟩
    · rw [hlen]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
    refine ⟨hv.1, fun x => ?_⟩
    rw [hv.2 x]
    simp [GateOp.eval, Bool.or_assoc]

def N {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Finset (Fin n)) (c : Fin n) :
    Finset (Fin n) :=
  Finset.univ.filter (fun w => G.Adj c w ∧ ¬ (w ∈ C ∧ w < c))

def gad {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Finset (Fin n)) (c : Fin n)
    (x : Fin n → Bool) : Bool :=
  x c && decide (∃ w ∈ N G C c, x w = true)

theorem gad_empty {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {C : Finset (Fin n)}
    {c : Fin n} (h : N G C c = ∅) (x : Fin n → Bool) : gad G C c x = false := by
  simp [gad, h]

theorem gadget {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {C : Finset (Fin n)}
    {P : Fin n → Prop} (c : Fin n) (hP : ∀ l, P l → l ∈ C ∧ l < c) (hne : (N G C c).Nonempty)
    (gs : List Gate) (fs : List ((Fin n → Bool) → Bool)) (h : St G P gs fs) :
    ∃ gs' fs' o, St G (fun l => P l ∨ l = c) gs' fs' ∧ (∃ fsn, fs' = fs ++ fsn) ∧
      gs'.length = gs.length + (N G C c).card ∧ Val fs' o (gad G C c) := by
  have hL : (N G C c).toList ≠ [] := by
    rw [Ne, Finset.toList_eq_nil]; exact hne.ne_empty
  obtain ⟨w0, rest, hL⟩ := List.exists_cons_of_ne_nil hL
  have hw0 : w0 ∈ N G C c := by
    rw [← Finset.mem_toList, hL]; exact List.mem_cons_self
  have hcard : (N G C c).card = rest.length + 1 := by
    rw [← Finset.length_toList, hL]; simp
  have key : ∀ x : Fin n → Bool,
      (x w0 || rest.any (fun w => x w)) = decide (∃ w ∈ N G C c, x w = true) := by
    intro x
    have : (x w0 || rest.any (fun w => x w)) = (N G C c).toList.any (fun w => x w) := by
      rw [hL]; simp
    rw [this, Bool.eq_iff_iff]
    simp [List.any_eq_true, Finset.mem_toList]
  obtain ⟨gs1, fs1, o1, h1, ⟨fsn, hfs⟩, hlen1, hv1⟩ :=
    star_chain rest gs fs w0.val (fun x => x w0) h (val_in fs w0)
  have hlab := h1.2.2.2.1
  have hl1 := h1.2.1
  obtain ⟨h2, hv2⟩ := push (st_weak (Q := fun l => P l ∨ l = c) h1 (fun l hl => Or.inl hl))
    GateOp.and (Or.inl rfl) c.val o1
    (fun x => x c) _ (val_in fs1 c) hv1
    (fun _ => ⟨c, Or.inr rfl, fun x hx => by simp [GateOp.eval] at hx; exact hx.1⟩)
    (fun _ => ⟨c, w0, by
        simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at hw0; exact hw0.1, by
        simp [GateOp.eval, PEqualNP.EdgeOwnership.pairInput], by
        intro i hi hand
        obtain ⟨l, hl, hl2⟩ := hlab i hi hand
        obtain ⟨hlC, hlc⟩ := hP l hl
        cases hval : fs1.getD i (fun _ => false) (PEqualNP.EdgeOwnership.pairInput c w0) with
        | false => rfl
        | true =>
          exfalso
          have := hl2 _ hval
          simp only [PEqualNP.EdgeOwnership.pairInput, decide_eq_true_eq] at this
          rcases this with rfl | rfl
          · exact lt_irrefl _ hlc
          · simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at hw0
            exact hw0.2 ⟨hlC, hlc⟩⟩)
  refine ⟨_, _, n + fs1.length, h2,
    ⟨fsn ++ [fun x => GateOp.and.eval [x c, x w0 || rest.any fun w => x w]], by rw [hfs]; simp⟩,
    ?_, ?_⟩
  · simp only [List.length_append, List.length_singleton, hlen1, hcard]; omega
  refine val_congr hv2 (fun x => ?_)
  simp only [GateOp.eval, gad, ← key x]
  simp

theorem build {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Finset (Fin n))
    (S : Finset (Fin n)) : S ⊆ C →
    ∃ gs fs, St G (fun l => l ∈ S) gs fs ∧
      ((gs = [] ∧ ∀ c ∈ S, N G C c = ∅) ∨
       ∃ o, Val fs o (fun x => decide (∃ c ∈ S, gad G C c x = true)) ∧
         gs.length + 1 ≤ (∑ c ∈ S, (N G C c).card) + S.card) := by
  induction S using Finset.induction_on_max with
  | empty => intro _; exact ⟨[], [], st_nil G _, Or.inl ⟨rfl, by simp⟩⟩
  | insert c S hlt ih =>
    intro hsub
    have hcS : c ∉ S := fun hc => lt_irrefl _ (hlt c hc)
    obtain ⟨gs, fs, h, hcase⟩ := ih (fun x hx => hsub (Finset.mem_insert_of_mem hx))
    have hP : ∀ l, l ∈ S → l ∈ C ∧ l < c :=
      fun l hl => ⟨hsub (Finset.mem_insert_of_mem hl), hlt l hl⟩
    by_cases hN : N G C c = ∅
    · refine ⟨gs, fs, st_weak h (fun l hl => Finset.mem_insert_of_mem hl), ?_⟩
      rcases hcase with ⟨hg, hall⟩ | ⟨o, hv, hlen⟩
      · left
        refine ⟨hg, ?_⟩
        intro c' hc'
        rcases Finset.mem_insert.1 hc' with rfl | hc'
        · exact hN
        · exact hall c' hc'
      · right
        refine ⟨o, val_congr hv ?_, ?_⟩
        · intro x
          simp [Finset.mem_insert, gad_empty hN]
        · rw [Finset.sum_insert hcS, Finset.card_insert_of_notMem hcS]; omega
    · have hne : (N G C c).Nonempty := Finset.nonempty_iff_ne_empty.2 hN
      obtain ⟨gs1, fs1, o1, h1, ⟨fsn, hfs⟩, hlen1, hv1⟩ := gadget c hP hne gs fs h
      have h1' : St G (fun l => l ∈ insert c S) gs1 fs1 := by
        refine st_weak h1 ?_
        intro l hl
        rcases hl with hl | rfl
        · exact Finset.mem_insert_of_mem hl
        · exact Finset.mem_insert_self _ _
      rcases hcase with ⟨hg, hall⟩ | ⟨o, hv, hlen⟩
      · refine ⟨gs1, fs1, h1', Or.inr ⟨o1, val_congr hv1 ?_, ?_⟩⟩
        · intro x
          have : ¬ ∃ c' ∈ S, gad G C c' x = true := by
            rintro ⟨c', hc', hg'⟩
            rw [gad_empty (hall c' hc')] at hg'
            exact Bool.false_ne_true hg'
          rw [Bool.eq_iff_iff]
          simp only [decide_eq_true_eq, Finset.mem_insert]
          constructor
          · intro hx; exact ⟨c, Or.inl rfl, hx⟩
          · rintro ⟨c', hc' | hc', hx⟩
            · subst hc'; exact hx
            · exact absurd ⟨c', hc', hx⟩ this
        · subst hg
          rw [Finset.sum_insert hcS, Finset.card_insert_of_notMem hcS]
          simp at hlen1
          omega
      · obtain ⟨h2, hv2⟩ := push h1' GateOp.or (Or.inr rfl) o o1 _ _
          (by rw [hfs]; exact val_ext hv fsn) hv1 (fun e => by simp at e) (fun e => by simp at e)
        refine ⟨_, _, h2, Or.inr ⟨_, val_congr hv2 ?_, ?_⟩⟩
        · intro x
          rw [Bool.eq_iff_iff]
          simp only [GateOp.eval, List.any_cons, List.any_nil, Bool.or_false, id,
            Bool.or_eq_true, decide_eq_true_eq, Finset.mem_insert]
          constructor
          · rintro (⟨c', hc', hx⟩ | hx)
            · exact ⟨c', Or.inr hc', hx⟩
            · exact ⟨c, Or.inl rfl, hx⟩
          · rintro ⟨c', hc' | hc', hx⟩
            · subst hc'; exact Or.inr hx
            · exact Or.inl ⟨c', hc', hx⟩
        · rw [Finset.sum_insert hcS, Finset.card_insert_of_notMem hcS]
          simp only [List.length_append, List.length_singleton]
          omega

theorem edge_N {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {C : Finset (Fin n)}
    (hC : ∀ u v, G.Adj u v → u ∈ C ∨ v ∈ C) {u v : Fin n} (h : G.Adj u v) :
    ∃ c ∈ C, ∃ w ∈ N G C c, (c = u ∧ w = v) ∨ (c = v ∧ w = u) := by
  simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases hC u v h with hu | hv
  · by_cases hv' : v ∈ C ∧ v < u
    · refine ⟨v, hv'.1, u, ⟨h.symm, fun hh => lt_asymm hh.2 hv'.2⟩, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨u, hu, v, ⟨h, hv'⟩, Or.inl ⟨rfl, rfl⟩⟩
  · by_cases hu' : u ∈ C ∧ u < v
    · exact ⟨u, hu'.1, v, ⟨h, fun hh => lt_asymm hh.2 hu'.2⟩, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨v, hv, u, ⟨h.symm, hu'⟩, Or.inr ⟨rfl, rfl⟩⟩

theorem any_gad {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {C : Finset (Fin n)}
    (hC : ∀ u v, G.Adj u v → u ∈ C ∨ v ∈ C) (x : Fin n → Bool) :
    decide (∃ c ∈ C, gad G C c x = true) = PEqualNP.MetaComplexity.NestedCover.graphFun G ∅ x := by
  rw [Bool.eq_iff_iff]
  simp only [PEqualNP.MetaComplexity.NestedCover.graphFun, gad, decide_eq_true_eq,
    Bool.and_eq_true, Bool.or_eq_true, Finset.notMem_empty, false_and, exists_false,
    false_or]
  constructor
  · rintro ⟨c, -, hc, w, hw, hxw⟩
    simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    exact ⟨c, w, hw.1, hc, hxw⟩
  · rintro ⟨u, v, h, hu, hv⟩
    obtain ⟨c, hc, w, hw, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := edge_N hC h
    · exact ⟨c, hc, hu, w, hw, hv⟩
    · exact ⟨c, hc, hv, w, hw, hu⟩

theorem sumN_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Finset (Fin n)) :
    ∑ c ∈ C, (N G C c).card ≤ G.edgeSet.ncard := by
  rw [← Finset.card_sigma]
  have : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  rw [this]
  apply Finset.card_le_card_of_injOn (fun p => s(p.1, p.2))
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_sigma, N, Finset.mem_filter, Finset.mem_univ,
      true_and] at hp
    simp only [Finset.mem_coe, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact hp.2.1
  · rintro ⟨c, w⟩ hp ⟨c', w'⟩ hq hpq
    simp only [Finset.mem_coe, Finset.mem_sigma, N, Finset.mem_filter, Finset.mem_univ,
      true_and] at hp hq
    rcases Sym2.eq_iff.1 hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst h1; subst h2; rfl
    · exfalso
      subst h1; subst h2
      have e1 : ¬ w < c := fun hl => hp.2.2 ⟨hq.1, hl⟩
      have e2 : ¬ c < w := fun hl => hq.2.2 ⟨hp.1, hl⟩
      have : c = w := le_antisymm (not_lt.1 e1) (not_lt.1 e2)
      subst this
      exact G.irrefl hp.2.1

abbrev Signal (n : ℕ) := (Fin n → Bool) → Bool

def Budget {n : ℕ} (F : Signal n) (k : ℕ) : Prop :=
  (∀ x, F x = false) ∨ ∃ gs fs o, Sem gs fs ∧ StarMono gs ∧ Val fs o F ∧ gs.length + 1 ≤ k

abbrev graphValue {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Signal n :=
  NestedCover.graphFun G ∅

theorem graph_on {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x : Fin n → Bool) :
    graphValue G x = true ↔ ∃ u v, G.Adj u v ∧ x u = true ∧ x v = true := by
  simp [graphValue,NestedCover.graphFun]

theorem covered_budget {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T : Finset (Fin n))
    (hc : ∀ u v, G.Adj u v → u ∈ T ∨ v ∈ T) :
    Budget (graphValue G) (G.edgeFinset.card + T.card) := by
  obtain ⟨gs,fs,st,h⟩ := build G T T (subset_refl _)
  rcases h with ⟨_,he⟩ | ⟨o,hv,hl⟩
  · left
    intro x
    rw [show graphValue G x = _ from (any_gad hc x).symm]
    simp only [decide_eq_false_iff_not]
    rintro ⟨c,hc',hg⟩
    rw [gad_empty (he c hc')] at hg
    exact Bool.false_ne_true hg
  · right
    have sizeBound := sumN_le G T
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset] at sizeBound
    exact ⟨gs,fs,o,st.1,st.2.2.1,val_congr hv (any_gad hc),by omega⟩

theorem cover_upper {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (T : Finset (Fin n)) (hT : ∀ a b, G.Adj a b → a ∈ T ∨ b ∈ T) :
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ G.edgeFinset.card + T.card - 1 ∧
      (∀ a : Fin n, C.eval (List.ofFn fun i : Fin n => decide (i = a)) = false) ∧
      (∀ a b : Fin n, a ≠ b → C.eval (List.ofFn fun i : Fin n => decide (i = a ∨ i = b)) =
        decide (G.Adj a b)) := by
  obtain ⟨C,hm,hs,he⟩ : ∃ C : Circuit, Monotone2 C ∧ C.size ≤ G.edgeFinset.card + T.card - 1 ∧
      ∀ x, C.eval (List.ofFn x) = graphValue G x := by
    rcases covered_budget G T hT with hz | ⟨gs,fs,o,hsem,hm,hv,hl⟩
    · refine ⟨⟨[],n⟩,by simp [Monotone2],by simp [Circuit.size],fun x => ?_⟩
      rw [hz]
      show (List.ofFn x).getD n false = false
      exact List.getD_eq_default _ _ (by simp)
    · refine ⟨⟨gs,o⟩,hm,?_,fun x => ?_⟩
      · change gs.length ≤ _
        omega
      · show (wf gs (List.ofFn x)).getD o false = _
        rw [hsem,hv.2]
  refine ⟨C,hm,hs,?_,?_⟩
  · intro a
    rw [he]
    simp [graphValue,NestedCover.graphFun]
  · intro a b _
    rw [he,Bool.eq_iff_iff,graph_on]
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨u,v,h,hu,hv⟩
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact (G.irrefl h).elim
      · exact h
      · exact h.symm
      · exact (G.irrefl h).elim
    · intro h
      exact ⟨a,b,h,Or.inl rfl,Or.inr rfl⟩

def rwGraph {n : ℕ} (adj : Fin n → Fin n → Bool) (hs : ∀ a b, adj a b = adj b a)
    (hl : ∀ a, adj a a = false) : SimpleGraph (Fin n) where
  Adj := fun a b => adj a b = true
  symm := ⟨fun a b h => by rw [hs b a]; exact h⟩
  loopless := ⟨fun a h => by rw [hl a] at h; exact Bool.false_ne_true h⟩

theorem rwDecide {n : ℕ} (adj : Fin n → Fin n → Bool) (hs : ∀ a b, adj a b = adj b a)
    (hl : ∀ a, adj a a = false) (a b : Fin n) [d : Decidable ((rwGraph adj hs hl).Adj a b)] :
    decide ((rwGraph adj hs hl).Adj a b) = adj a b := by
  have h : decide ((rwGraph adj hs hl).Adj a b) = decide (adj a b = true) :=
    decide_eq_decide.2 Iff.rfl
  rw [h, Bool.decide_eq_true]

theorem rwCard {n : ℕ} (adj : Fin n → Fin n → Bool) (hs : ∀ a b, adj a b = adj b a)
    (hl : ∀ a, adj a a = false) [d : DecidableRel (rwGraph adj hs hl).Adj]
    [q : DecidablePred (fun e : Fin n × Fin n => e.1 < e.2 ∧ adj e.1 e.2 = true)] :
    (rwGraph adj hs hl).edgeFinset.card =
      (Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2 ∧ adj e.1 e.2 = true)).card := by
  symm
  refine Finset.card_bij (fun e _ => Sym2.mk e.1 e.2) ?_ ?_ ?_
  · rintro ⟨a, b⟩ h
    rw [Finset.mem_filter] at h
    rw [SimpleGraph.mem_edgeFinset]
    exact h.2.2
  · rintro ⟨a, b⟩ h ⟨a', b'⟩ h' e
    rw [Finset.mem_filter] at h h'
    rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd h.2.1 (not_lt_of_gt h'.2.1)
  · intro s
    refine Sym2.inductionOn s ?_
    intro a b h
    rw [SimpleGraph.mem_edgeFinset] at h
    have hab : adj a b = true := h
    rcases lt_trichotomy a b with l | rfl | l
    · exact ⟨(a, b), Finset.mem_filter.2 ⟨Finset.mem_univ _, l, hab⟩, rfl⟩
    · rw [hl] at hab
      exact absurd hab Bool.false_ne_true
    · exact ⟨(b, a), Finset.mem_filter.2 ⟨Finset.mem_univ _, l, by rw [hs]; exact hab⟩, Sym2.eq_swap⟩


end

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
    wiresFrom (gs ++ [g]) x = wiresFrom gs x ++
      [g.op.eval (g.inputs.map fun i => (wiresFrom gs x).getD i false)] := by
  rw [wiresFrom_append]; rfl

theorem getD_snoc (V : List Bool) (e : Bool) (i : ℕ) :
    (V ++ [e]).getD i false = if i = V.length then e else V.getD i false := by
  split_ifs with h
  · subst h; simp
  · rcases Nat.lt_or_gt_of_ne h with h | h
    · exact List.getD_append _ _ _ _ h
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem op_mono (g : Gate) (hop : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp))
    (S T : ℕ → Bool) (h : ∀ i, S i = true → T i = true)
    (he : g.op.eval (g.inputs.map S) = true) : g.op.eval (g.inputs.map T) = true := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop <;> rw [hop] at he ⊢
  · simp only [GateOp.eval, List.all_map, List.all_eq_true, Function.comp_apply, id] at he ⊢
    exact fun i hi => h i (he i hi)
  · simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp_apply, id] at he ⊢
    obtain ⟨i, hi, hv⟩ := he
    exact ⟨i, hi, h i hv⟩

theorem mono (gs : List Gate) (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp))
    (x y : List Bool) (hl : x.length = y.length)
    (h : ∀ i, x.getD i false = true → y.getD i false = true) :
    ∀ i, (wiresFrom gs x).getD i false = true → (wiresFrom gs y).getD i false = true := by
  induction gs using List.reverseRecOn with
  | nil => exact h
  | append_singleton gs g ih =>
    have H := ih fun g' h' => hg g' (List.mem_append_left _ h')
    intro i
    rw [wiresFrom_snoc, wiresFrom_snoc, getD_snoc, getD_snoc, length_wiresFrom, length_wiresFrom,
      hl]
    split_ifs with hk
    · exact op_mono g (hg g (by simp)) _ _ H
    · exact H i

def pruneInput (N : ℕ) (P : Finset ℕ) : List Bool := List.ofFn fun i : Fin N => decide ((i : ℕ) ∈ P)

theorem inp_getD (N : ℕ) (P : Finset ℕ) (i : ℕ) :
    (pruneInput N P).getD i false = decide (i < N ∧ i ∈ P) := by
  unfold pruneInput
  by_cases h : i < N <;> simp [List.getD_eq_getElem?_getD, h]

section kill

local instance (op : GateOp) : Decidable (op = .and) := by
  cases op <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)

variable (N : ℕ) (Z : Finset ℕ) (gs : List Gate)

def gat (j : ℕ) : Gate := gs.getD j ⟨.and, []⟩

def st : ℕ → List Gate × (ℕ → Option ℕ)
  | 0 => ([], fun w => if w < N ∧ w ∉ Z then some w else none)
  | j + 1 =>
    let p := st j
    let g := gat gs j
    if ∃ i ∈ g.inputs, p.2 i = none then
      (p.1, Function.update p.2 (N + j)
        (if g.op = GateOp.and then none else (g.inputs.filterMap p.2).head?))
    else (p.1 ++ [⟨g.op, g.inputs.map fun i => (p.2 i).getD 0⟩],
      Function.update p.2 (N + j) (some (N + p.1.length)))

open scoped Classical

def Dead (j : ℕ) : Prop := ∃ i ∈ (gat gs j).inputs, (st N Z gs j).2 i = none

theorem st_dead {j : ℕ} (h : Dead N Z gs j) : st N Z gs (j + 1) =
    ((st N Z gs j).1, Function.update (st N Z gs j).2 (N + j)
      (if (gat gs j).op = GateOp.and then none
        else ((gat gs j).inputs.filterMap (st N Z gs j).2).head?)) := by
  rw [st]; exact ite_eq_left h

theorem st_keep {j : ℕ} (h : ¬ Dead N Z gs j) : st N Z gs (j + 1) =
    ((st N Z gs j).1 ++ [⟨(gat gs j).op, (gat gs j).inputs.map fun i =>
      ((st N Z gs j).2 i).getD 0⟩],
      Function.update (st N Z gs j).2 (N + j) (some (N + (st N Z gs j).1.length))) := by
  rw [st]; exact ite_eq_right h

theorem st_ne {j w : ℕ} (h : w ≠ N + j) : (st N Z gs (j + 1)).2 w = (st N Z gs j).2 w := by
  by_cases hd : Dead N Z gs j
  · rw [st_dead N Z gs hd]; exact Function.update_of_ne h _ _
  · rw [st_keep N Z gs hd]; exact Function.update_of_ne h _ _

theorem st_late (j : ℕ) : ∀ w, N + j ≤ w → (st N Z gs j).2 w = none := by
  induction j with
  | zero => intro w h; simp [st, show ¬ w < N by omega]
  | succ j ih => intro w h; rw [st_ne N Z gs (by omega)]; exact ih w (by omega)

theorem st_final {j k w : ℕ} (hjk : j ≤ k) (h : w < N + j) :
    (st N Z gs k).2 w = (st N Z gs j).2 w := by
  induction k, hjk using Nat.le_induction with
  | base => rfl
  | succ k hk ih => rw [st_ne N Z gs (by omega)]; exact ih

theorem st_off {j k w : ℕ} (hjk : j ≤ k) (h : (st N Z gs k).2 w = none) :
    (st N Z gs j).2 w = none := by
  by_cases hw : w < N + j
  · rw [← st_final N Z gs hjk hw]; exact h
  · exact st_late N Z gs j w (by omega)

theorem st_len (j : ℕ) : (st N Z gs j).1.length +
    ((Finset.range j).filter fun i => Dead N Z gs i).card = j := by
  induction j with
  | zero => simp [st]
  | succ j ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases hd : Dead N Z gs j
    · rw [ite_eq_left hd, Finset.card_insert_of_notMem (by simp), st_dead N Z gs hd]
      show (st N Z gs j).1.length + _ = _
      omega
    · rw [ite_eq_right hd, st_keep N Z gs hd]
      simp only [List.length_append, List.length_singleton]
      omega

theorem st_lt (j : ℕ) : ∀ w a, (st N Z gs j).2 w = some a → a < N + (st N Z gs j).1.length := by
  induction j with
  | zero =>
    intro w a h
    simp only [st] at h
    split_ifs at h with hw
    · simp only [Option.some.injEq] at h
      simp [st]; omega
  | succ j ih =>
    intro w a h
    by_cases hd : Dead N Z gs j
    · rw [st_dead N Z gs hd] at h ⊢
      by_cases hw : w = N + j
      · subst hw
        simp only [Function.update_self] at h
        split_ifs at h
        have hm := List.mem_of_mem_head? (Option.mem_def.2 h)
        obtain ⟨i, _, hi⟩ := List.mem_filterMap.1 hm
        exact ih i a hi
      · simp only [Function.update_of_ne hw] at h
        exact ih w a h
    · rw [st_keep N Z gs hd] at h ⊢
      simp only [List.length_append, List.length_singleton]
      by_cases hw : w = N + j
      · subst hw
        simp only [Function.update_self, Option.some.injEq] at h
        omega
      · simp only [Function.update_of_ne hw] at h
        have := ih w a h
        omega

variable (hgs : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2)

include hgs in
theorem gat_ok (j : ℕ) : ((gat gs j).op = GateOp.and ∨ (gat gs j).op = GateOp.or) ∧
    (gat gs j).inputs.length ≤ 2 := by
  by_cases h : j < gs.length
  · have := hgs (gat gs j) (by rw [gat, List.getD_eq_getElem _ _ h]; exact List.getElem_mem h)
    simpa using this
  · rw [gat, List.getD_eq_default _ _ (by omega)]; simp

include hgs in
theorem st_ok (j : ℕ) : ∀ g ∈ (st N Z gs j).1,
    g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
  induction j with
  | zero => simp [st]
  | succ j ih =>
    by_cases hd : Dead N Z gs j
    · rw [st_dead N Z gs hd]; exact ih
    · rw [st_keep N Z gs hd]
      intro g hg
      rcases List.mem_append.1 hg with hg | hg
      · exact ih g hg
      · rw [List.mem_singleton.1 hg]
        have := gat_ok gs hgs j
        simpa using this

theorem take_succ (j : ℕ) (hj : j < gs.length) : gs.take (j + 1) = gs.take j ++ [gat gs j] := by
  rw [List.take_succ_eq_append_getElem hj, gat, List.getD_eq_getElem _ _ hj]

include hgs in

theorem st_val (P : Finset ℕ) (j : ℕ) (hj : j ≤ gs.length) : ∀ w,
    ((st N Z gs j).2 w = none → (wiresFrom (gs.take j) (pruneInput N (P \ Z))).getD w false = false) ∧
    ∀ a, (st N Z gs j).2 w = some a → (wiresFrom (st N Z gs j).1 (pruneInput N P)).getD a false =
      (wiresFrom (gs.take j) (pruneInput N (P \ Z))).getD w false := by
  induction j with
  | zero =>
    intro w
    simp only [st, List.take_zero, wiresFrom, List.foldl_nil, inp_getD, Finset.mem_sdiff]
    constructor
    · intro h
      split_ifs at h with hw
      simp only [decide_eq_false_iff_not]; tauto
    · intro a h
      split_ifs at h with hw
      simp only [Option.some.injEq] at h
      subst h
      rw [decide_eq_decide]; tauto
  | succ j ih =>
    have H := ih (by omega)
    have hl1 : (wiresFrom (gs.take j) (pruneInput N (P \ Z))).length = N + j := by
      rw [length_wiresFrom, List.length_take]; simp [pruneInput]; omega
    have hl2 : (wiresFrom (st N Z gs j).1 (pruneInput N P)).length = N + (st N Z gs j).1.length := by
      rw [length_wiresFrom]; simp [pruneInput]
    have hok := gat_ok gs hgs j
    rw [take_succ gs j (by omega), wiresFrom_snoc]
    set V := wiresFrom (gs.take j) (pruneInput N (P \ Z)) with hV
    intro w
    rw [getD_snoc, hl1]
    by_cases hd : Dead N Z gs j
    · rw [st_dead N Z gs hd]
      by_cases hw : w = N + j
      · subst hw
        simp only [Function.update_self, ite_true]
        obtain ⟨i, hi, hoff⟩ := hd
        have hi0 := (H i).1 hoff
        rcases hok.1 with hop | hop
        · simp only [hop, ite_true]
          refine ⟨fun _ => ?_, fun a h => by simp at h⟩
          rw [← Bool.not_eq_true, GateOp.eval, List.all_eq_true]
          intro h
          have := h _ (List.mem_map.2 ⟨i, hi, rfl⟩)
          rw [hi0] at this; simp at this
        · simp only [hop, reduceCtorEq, ite_false]

          have hlen := hok.2
          constructor
          · intro h
            rw [List.head?_eq_none_iff, List.filterMap_eq_nil_iff] at h
            rw [← Bool.not_eq_true, GateOp.eval, List.any_eq_true]
            rintro ⟨b, hb, hb1⟩
            obtain ⟨i', hi', rfl⟩ := List.mem_map.1 hb
            have := (H i').1 (h i' hi')
            rw [this] at hb1; simp at hb1
          · intro a h
            obtain ⟨i', hi', hia⟩ := List.mem_filterMap.1 (List.mem_of_mem_head? (Option.mem_def.2 h))
            rw [(H i').2 a hia, GateOp.eval]
            have hne : i ≠ i' := by rintro rfl; rw [hoff] at hia; simp at hia

            have hall : ∀ b ∈ (gat gs j).inputs, b = i ∨ b = i' := by
              intro b hb
              by_contra hn
              push Not at hn
              have h3 : ({i, i', b} : Finset ℕ) ⊆ (gat gs j).inputs.toFinset := by
                intro c hc
                simp only [Finset.mem_insert, Finset.mem_singleton] at hc
                rcases hc with rfl | rfl | rfl <;> simpa
              have := Finset.card_le_card h3
              rw [Finset.card_eq_three.2 ⟨i, i', b, hne, fun e => hn.1 e.symm, fun e => hn.2 e.symm,
                rfl⟩] at this
              have := List.toFinset_card_le (gat gs j).inputs
              omega
            apply Bool.eq_iff_iff.2
            rw [List.any_eq_true]
            constructor
            · intro hv; exact ⟨_, List.mem_map.2 ⟨i', hi', rfl⟩, hv⟩
            · rintro ⟨b, hb, hb1⟩
              obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
              rcases hall c hc with rfl | rfl
              · rw [hi0] at hb1; simp at hb1
              · exact hb1
      · simp only [Function.update_of_ne hw, ite_eq_right hw]
        exact H w
    · rw [st_keep N Z gs hd]
      by_cases hw : w = N + j
      · subst hw
        simp only [Function.update_self, ite_true]
        refine ⟨fun h => by simp at h, fun a h => ?_⟩
        simp only [Option.some.injEq] at h
        subst h
        rw [wiresFrom_snoc, getD_snoc, hl2, ite_eq_left rfl]
        simp only [List.map_map]
        congr 1
        apply List.map_congr_left
        intro i hi
        obtain ⟨b, hb⟩ : ∃ b, (st N Z gs j).2 i = some b := by
          cases h : (st N Z gs j).2 i with
          | none => exact absurd ⟨i, hi, h⟩ hd
          | some b => exact ⟨b, rfl⟩
        simp only [Function.comp_apply, hb, Option.getD_some]
        exact (H i).2 b hb
      · simp only [Function.update_of_ne hw, ite_eq_right hw]
        refine ⟨(H w).1, fun a h => ?_⟩
        have hlt := st_lt N Z gs j w a h
        rw [wiresFrom_snoc, getD_snoc, hl2, ite_eq_right (by omega)]
        exact (H w).2 a h

def Live (o : ℕ) : ℕ → Prop :=
  Relation.ReflTransGen (fun g w => ∃ j < gs.length, g = N + j ∧ w ∈ (gat gs j).inputs) o

theorem live_dep (o : ℕ) (x y : List Bool) (hx : x.length = N) (hy : y.length = N)
    (h : ∀ i, Live N gs o i → x.getD i false = y.getD i false) (j : ℕ) (hj : j ≤ gs.length) :
    ∀ w, Live N gs o w →
      (wiresFrom (gs.take j) x).getD w false = (wiresFrom (gs.take j) y).getD w false := by
  induction j with
  | zero => intro w hw; simpa [wiresFrom] using h w hw
  | succ j ih =>
    intro w hw
    have H := ih (by omega)
    rw [take_succ gs j (by omega), wiresFrom_snoc, wiresFrom_snoc, getD_snoc, getD_snoc,
      length_wiresFrom, length_wiresFrom, hx, hy, List.length_take, Nat.min_eq_left (by omega)]
    split_ifs with hwj
    · congr 1
      apply List.map_congr_left
      intro a ha
      exact H a (hw.tail ⟨j, by omega, hwj, ha⟩)
    · exact H w hw

include hgs in

theorem kill_count (o : ℕ) (Z0 : Finset ℕ) (hZ0 : ∀ i ∈ Z0, i < N ∧ i ∈ Z ∧ Live N gs o i)
    (ho : (st N Z gs gs.length).2 o ≠ none) :
    Z0.card ≤ ((Finset.range gs.length).filter fun i => Dead N Z gs i).card := by
  set k := gs.length with hk
  let K := (Finset.range k).filter fun j => Dead N Z gs j ∧ Live N gs o (N + j)
  let Y := (Finset.range k).filter fun j => (st N Z gs k).2 (N + j) = none ∧ Live N gs o (N + j)
  let Q : Finset (Σ _ : ℕ, ℕ) := K.sigma fun j =>
    (gat gs j).inputs.toFinset.filter fun i => (st N Z gs j).2 i = none
  let W := Z0 ∪ Y.image fun j => N + j
  have hYK : Y ⊆ K := by
    intro j hj
    obtain ⟨hjk, hz, hl⟩ := Finset.mem_filter.1 hj
    refine Finset.mem_filter.2 ⟨hjk, ?_, hl⟩
    by_contra hd
    have hjk' := Finset.mem_range.1 hjk
    rw [st_final N Z gs (show j + 1 ≤ k by omega) (by omega), st_keep N Z gs hd] at hz
    simp at hz
  have hW : W ⊆ Q.image fun q => q.2 := by
    intro w hw
    have hw2 : (st N Z gs k).2 w = none ∧ Live N gs o w := by
      rcases Finset.mem_union.1 hw with h | h
      · obtain ⟨h1, h2, h3⟩ := hZ0 w h
        refine ⟨?_, h3⟩
        rw [st_final N Z gs (Nat.zero_le k) (by omega)]
        simp [st, h2]
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 h
        exact (Finset.mem_filter.1 hj).2
    have hne : w ≠ o := fun e => ho (e ▸ hw2.1)
    rcases Relation.ReflTransGen.cases_tail hw2.2 with e | ⟨g, hg, j, hj, rfl, hi⟩
    · exact absurd e hne
    · have hoff := st_off N Z gs (show j ≤ k by omega) hw2.1
      refine Finset.mem_image.2 ⟨⟨j, w⟩, Finset.mem_sigma.2 ⟨?_, ?_⟩, rfl⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, ⟨w, hi, hoff⟩, hg⟩
      · exact Finset.mem_filter.2 ⟨List.mem_toFinset.2 hi, hoff⟩
  have hWc : W.card = Z0.card + Y.card := by
    have : Disjoint Z0 (Y.image fun j => N + j) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 h2
      have := (hZ0 _ h1).1
      omega
    show (Z0 ∪ Y.image fun j => N + j).card = _
    rw [Finset.card_union_of_disjoint this,
      Finset.card_image_of_injective _ (fun a b h => by simpa using h)]
  have hQ : Q.card ≤ K.card + Y.card := by
    show (K.sigma _).card ≤ _
    rw [Finset.card_sigma]
    calc ∑ j ∈ K, ((gat gs j).inputs.toFinset.filter fun i => (st N Z gs j).2 i = none).card
        ≤ ∑ j ∈ K, (1 + if j ∈ Y then 1 else 0) := by
          apply Finset.sum_le_sum
          intro j hj
          obtain ⟨hjk, hd, hl⟩ := Finset.mem_filter.1 hj
          have hjk' := Finset.mem_range.1 hjk
          have hok := gat_ok gs hgs j
          have hc := List.toFinset_card_le (gat gs j).inputs
          have hf := Finset.card_filter_le (gat gs j).inputs.toFinset
            fun i => (st N Z gs j).2 i = none
          split_ifs with hY
          · omega
          ·
            have hsome : (st N Z gs k).2 (N + j) ≠ none := fun e =>
              hY (Finset.mem_filter.2 ⟨hjk, e, hl⟩)
            rw [st_final N Z gs (show j + 1 ≤ k by omega) (by omega), st_dead N Z gs hd] at hsome
            simp only [Function.update_self] at hsome
            obtain ⟨i, hi, hia⟩ : ∃ i ∈ (gat gs j).inputs, (st N Z gs j).2 i ≠ none := by
              by_contra hn
              push Not at hn
              apply hsome
              split_ifs
              · rfl
              · rw [List.head?_eq_none_iff, List.filterMap_eq_nil_iff]; exact hn
            have hlt : ((gat gs j).inputs.toFinset.filter fun i => (st N Z gs j).2 i = none).card <
                (gat gs j).inputs.toFinset.card :=
              Finset.card_lt_card (Finset.filter_ssubset.2 ⟨i, List.mem_toFinset.2 hi, hia⟩)
            omega
      _ = K.card + Y.card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_ite_mem,
            Finset.inter_eq_right.2 hYK, Finset.sum_const, smul_eq_mul, mul_one]
  have h1 := Finset.card_le_card hW
  have h2 := Finset.card_image_le (s := Q) (f := fun q => q.2)
  have h3 : K.card ≤ ((Finset.range k).filter fun i => Dead N Z gs i).card :=
    Finset.card_le_card fun j hj => by
      obtain ⟨a, b, _⟩ := Finset.mem_filter.1 hj
      exact Finset.mem_filter.2 ⟨a, b⟩
  omega

include hgs in

theorem kill (o : ℕ) (Z0 : Finset ℕ) (hZ0 : ∀ i ∈ Z0, i < N ∧ i ∈ Z ∧ Live N gs o i)
    (P0 : Finset ℕ) (hP0 : Circuit.eval ⟨gs, o⟩ (pruneInput N (P0 \ Z)) = true) :
    ∃ D : Circuit, Monotone2 D ∧ D.size + Z0.card ≤ gs.length ∧
      ∀ P, D.eval (pruneInput N P) = Circuit.eval ⟨gs, o⟩ (pruneInput N (P \ Z)) := by
  have hv : ∀ P, _ := fun P => st_val N Z gs hgs P gs.length le_rfl o
  simp only [List.take_length] at hv
  have ho : (st N Z gs gs.length).2 o ≠ none := by
    intro e
    have := (hv P0).1 e
    rw [show Circuit.eval ⟨gs, o⟩ (pruneInput N (P0 \ Z)) =
      (wiresFrom gs (pruneInput N (P0 \ Z))).getD o false from rfl, this] at hP0
    exact Bool.noConfusion hP0
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 ho
  refine ⟨⟨(st N Z gs gs.length).1, a⟩, st_ok N Z gs hgs _, ?_, fun P => (hv P).2 a ha⟩
  have h1 := kill_count N Z gs hgs o Z0 hZ0 ho
  have h2 := st_len N Z gs gs.length
  show (st N Z gs gs.length).1.length + Z0.card ≤ gs.length
  omega

end kill

theorem parentEdgeCount {n : ℕ} (A : Fin n → Fin n → Bool) (J : Finset (Fin n))
    (p : Fin n → Fin n)
    (classify : ∀ a b, A a b = true → (a ∈ J ∧ b ∈ J) ∨
      (a ∉ J ∧ p a = b) ∨ (b ∉ J ∧ p b = a)) :
    (Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2 ∧ A e.1 e.2 = true)).card ≤
      (Finset.univ.filter (fun e : Fin n × Fin n =>
        e.1 < e.2 ∧ e.1 ∈ J ∧ e.2 ∈ J ∧ A e.1 e.2 = true)).card + (n - J.card) := by
  classical
  let inside := Finset.univ.filter (fun e : Fin n × Fin n =>
    e.1 < e.2 ∧ e.1 ∈ J ∧ e.2 ∈ J ∧ A e.1 e.2 = true)
  let edge (a : Fin n) := if a < p a then (a, p a) else (p a, a)
  have sub : Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2 ∧ A e.1 e.2 = true) ⊆
      inside ∪ Jᶜ.image edge := by
    rintro ⟨a,b⟩ h
    obtain ⟨_,hab,hA⟩ := Finset.mem_filter.mp h
    rcases classify a b hA with both | ⟨ha,hp⟩ | ⟨hb,hp⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hab,both.1,both.2,hA⟩)
    · apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨a,Finset.mem_compl.mpr ha,by simp [edge,hp,hab]⟩
    · apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨b,Finset.mem_compl.mpr hb,by simp [edge,hp,not_lt_of_gt hab]⟩
  calc
    _ ≤ _ := Finset.card_le_card sub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ inside.card + Jᶜ.card := Nat.add_le_add_left Finset.card_image_le _
    _ = _ := by simp [inside, Finset.card_compl]

theorem pruneSingle {n : ℕ} (a : Fin n) : pruneInput n {a.val} =
    List.ofFn (fun i : Fin n => decide (i = a)) := by
  simp [pruneInput, Fin.ext_iff]

theorem prunePair {n : ℕ} (a b : Fin n) : pruneInput n {a.val,b.val} =
    List.ofFn (fun i : Fin n => decide (i = a ∨ i = b)) := by
  simp [pruneInput, Fin.ext_iff]

theorem maskTest {n : ℕ} (A : Fin n → Fin n → Bool) (J : Finset (Fin n))
    (hd : ∀ a, A a a = false)
    (nb : ∀ a : Fin n, a ∉ J → ∃ b, A a b = true)
    (on : ∃ a ∈ J, ∃ b ∈ J, A a b = true) (C : Circuit) (hm : Monotone2 C)
    (one : ∀ a : Fin n, C.eval (List.ofFn fun i : Fin n => decide (i = a)) = false)
    (two : ∀ a b : Fin n, a ≠ b → C.eval (List.ofFn fun i : Fin n => decide (i = a ∨ i = b)) = A a b) :
    ∃ D : Circuit, Monotone2 D ∧ D.size + (n - J.card) ≤ C.size ∧
      (∀ a : Fin n, D.eval (List.ofFn fun i : Fin n => decide (i = a)) = false) ∧
      (∀ a b : Fin n, a ≠ b → D.eval (List.ofFn fun i : Fin n => decide (i = a ∨ i = b)) =
        (A a b && decide (a ∈ J) && decide (b ∈ J))) := by
  classical
  let Z := Jᶜ.image Fin.val
  have mem (a : Fin n) : a.val ∈ Z ↔ a ∉ J := by
    simp [Z, Fin.val_injective.eq_iff]
  have card : Z.card = n - J.card := by
    simp [Z, Finset.card_image_of_injective _ Fin.val_injective, Finset.card_compl]
  obtain ⟨u,hu,v,hv,huv⟩ := on
  have ne {a b} (h : A a b = true) : a ≠ b := by
    rintro rfl
    rw [hd] at h
    contradiction
  have empty : C.eval (pruneInput n ∅) = false := by
    by_contra h
    have onEmpty : C.eval (pruneInput n ∅) = true := by grind
    have hp := mono C.gates (fun g hg => (hm g hg).1) (pruneInput n ∅)
      (pruneInput n {u.val}) (by simp [pruneInput]) (fun i => by rw [inp_getD,inp_getD]; simp) C.output onEmpty
    change C.eval (pruneInput n {u.val}) = true at hp
    rw [pruneSingle,one] at hp
    contradiction
  have live (a : Fin n) (ha : a ∉ J) : Live n C.gates C.output a.val := by
    obtain ⟨b,hab⟩ := nb a ha
    by_contra h
    have eq := live_dep n C.gates C.output (pruneInput n {a.val,b.val}) (pruneInput n {b.val})
      (by simp [pruneInput]) (by simp [pruneInput]) (fun i hi => by
        have hia : i ≠ a.val := fun e => h (e ▸ hi)
        rw [inp_getD,inp_getD]; simp [hia]) C.gates.length le_rfl C.output Relation.ReflTransGen.refl
    rw [List.take_length] at eq
    change C.eval (pruneInput n {a.val,b.val}) = C.eval (pruneInput n {b.val}) at eq
    rw [prunePair,pruneSingle,two a b (ne hab),hab,one] at eq
    contradiction
  have insidePair {a b : Fin n} (ha : a ∈ J) (hb : b ∈ J) :
      ({a.val,b.val} : Finset ℕ) \ Z = {a.val,b.val} := by
    ext i
    simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]
    grind
  obtain ⟨D,hD,sz,ev⟩ := kill n Z C.gates hm C.output Z (by
    intro i hi
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi
    exact ⟨a.isLt,hi,live a (Finset.mem_compl.mp ha)⟩) {u.val,v.val} (by
      change C.eval (pruneInput n (_ \ Z)) = true
      rw [insidePair hu hv,prunePair,two u v (ne huv),huv])
  rw [card] at sz
  refine ⟨D,hD,sz,?_,?_⟩
  · intro a
    rw [← pruneSingle,ev]
    by_cases ha : a ∈ J
    · have eq : ({a.val} : Finset ℕ) \ Z = {a.val} := by
        ext i
        simp only [Finset.mem_sdiff,Finset.mem_singleton]
        grind
      rw [eq,pruneSingle]
      exact one a
    · have eq : ({a.val} : Finset ℕ) \ Z = ∅ := by
        ext i
        simp only [Finset.mem_sdiff,Finset.mem_singleton,Finset.notMem_empty,iff_false]
        grind
      rw [eq]
      exact empty
  · intro a b hab
    rw [← prunePair,ev]
    by_cases ha : a ∈ J <;> by_cases hb : b ∈ J
    · rw [insidePair ha hb,prunePair]
      simpa [ha,hb] using two a b hab
    · have eq : ({a.val,b.val} : Finset ℕ) \ Z = {a.val} := by
        ext i
        simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]
        grind
      simpa [eq,pruneSingle,ha,hb] using one a
    · have eq : ({a.val,b.val} : Finset ℕ) \ Z = {b.val} := by
        ext i
        simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]
        grind
      simpa [eq,pruneSingle,ha,hb] using one b
    · have eq : ({a.val,b.val} : Finset ℕ) \ Z = ∅ := by
        ext i
        simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty,iff_false]
        grind
      simpa [eq,ha,hb] using empty

theorem pendantTransfer :
    ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (J T0 : Finset (Fin n)) (p : Fin n → Fin n),
      (∀ a b, adj a b = adj b a) → (∀ a, adj a a = false) →
      (∀ a ∈ J, ∃ b ∈ J, adj a b = true) →
      (∀ a, a ∉ J → adj a (p a) = true) →
      (∀ a b, adj a b = true → (a ∈ J ∧ b ∈ J) ∨ (a ∉ J ∧ p a = b) ∨ (b ∉ J ∧ p b = a)) →
      (∀ a b, adj a b = true → a ∈ T0 ∨ b ∈ T0) →
      (∀ T : Finset (Fin n), (∀ a ∈ J, ∀ b ∈ J, adj a b = true → a ∈ T ∨ b ∈ T) → T0.card ≤ T.card) →
      (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C →
        (∀ a : Fin n, C.eval (List.ofFn fun i : Fin n => decide (i = a)) = false) →
        (∀ a b : Fin n, a ≠ b → C.eval (List.ofFn fun i : Fin n => decide (i = a ∨ i = b)) =
          (adj a b && decide (a ∈ J) && decide (b ∈ J))) →
        (Finset.univ.filter (fun e : Fin n × Fin n =>
          e.1 < e.2 ∧ e.1 ∈ J ∧ e.2 ∈ J ∧ adj e.1 e.2 = true)).card + T0.card ≤ C.size + 1) →
      ∀ c : ℕ, ((∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ c ∧
          (∀ a : Fin n, C.eval (List.ofFn fun i : Fin n => decide (i = a)) = false) ∧
          (∀ a b : Fin n, a ≠ b → C.eval (List.ofFn fun i : Fin n => decide (i = a ∨ i = b)) = adj a b)) ↔
        ∃ T : Finset (Fin n), (∀ a b, adj a b = true → a ∈ T ∨ b ∈ T) ∧
          (Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2 ∧ adj e.1 e.2 = true)).card
            + T.card ≤ c + 1) := by
  classical
  intro n adj J T0 p hs hd kept parent classify cover0 minimal base c
  constructor
  · rintro ⟨C,hm,sz,one,two⟩
    refine ⟨T0,cover0,?_⟩
    by_cases j : J.Nonempty
    · obtain ⟨x,hx⟩ := j
      obtain ⟨y,hy,hxy⟩ := kept x hx
      obtain ⟨D,hD,cut,single,pair⟩ := maskTest adj J hd (fun a ha => ⟨p a,parent a ha⟩)
        ⟨x,hx,y,hy,hxy⟩ C hm one two
      have core := base D hD single pair
      have edges := parentEdgeCount adj J p classify
      omega
    · have emp := Finset.not_nonempty_iff_eq_empty.mp j
      have hmin := minimal ∅ (by simp [emp])
      have t : T0 = ∅ := Finset.card_eq_zero.mp (by simpa using hmin)
      have hn : n = 0 := by
        by_contra hn
        let a : Fin n := ⟨0,by omega⟩
        have h := parent a (by simp [emp])
        simpa [t] using cover0 a (p a) h
      subst n
      simp [t]
  · rintro ⟨T,hT,cost⟩
    let G := rwGraph adj hs hd
    obtain ⟨C,hm,sz,one,two⟩ := cover_upper G T hT
    rw [show G.edgeFinset.card = _ from rwCard adj hs hd] at sz
    refine ⟨C,hm,by omega,one,?_⟩
    intro a b hab
    rw [two a b hab]
    exact rwDecide adj hs hd a b

section

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Classical

abbrev Fn := (ℕ → Bool) → Bool

abbrev Ent := Fn × Fn × Fn × Bool

def bop (a p q : Bool) : Bool := if a then p && q else p || q

def Triv (f : Fn) : Prop := (∃ c : Bool, f = fun _ => c) ∨ ∃ i : ℕ, f = fun y => y i

def Src (L : List Ent) (u : Fn) : Prop := Triv u ∨ ∃ d ∈ L, d.1 = u

def Valid : List Ent → Prop
  | [] => True
  | e :: L => Valid L ∧ e.1 = (fun y => bop e.2.2.2 (e.2.1 y) (e.2.2.1 y)) ∧
      Src L e.2.1 ∧ Src L e.2.2.1

def Red (L : List Ent) : Prop :=
  Valid L ∧ (∀ e ∈ L, ¬ Triv e.1) ∧ (L.map Prod.fst).Nodup

theorem bop_idem : ∀ a q : Bool, bop a q q = q := by decide

theorem valid_append : ∀ (A B : List Ent), Valid (A ++ B) → Valid B := by
  intro A
  induction A with
  | nil => intro B h; exact h
  | cons e A ih => intro B h; exact ih B h.1

theorem valid_mid (A : List Ent) (e : Ent) (B : List Ent) (h : Valid (A ++ e :: B)) :
    e.1 = (fun y => bop e.2.2.2 (e.2.1 y) (e.2.2.1 y)) ∧ Src B e.2.1 ∧ Src B e.2.2.1 :=
  (valid_append A (e :: B) h).2

theorem mem_split {α : Type} {e : α} : ∀ {L : List α}, e ∈ L → ∃ A B, L = A ++ e :: B := by
  intro L h
  exact List.append_of_mem h

theorem chain (Pr : Fn → Prop)
    (hb : ∀ (a : Bool) (u v : Fn), Pr u → Pr v → Pr (fun y => bop a (u y) (v y))) :
    ∀ L : List Ent, Valid L →
      (∀ e ∈ L, Pr e.1 ∨ ((Triv e.2.1 → Pr e.2.1) ∧ (Triv e.2.2.1 → Pr e.2.2.1))) →
      ∀ e ∈ L, Pr e.1 := by
  intro L
  induction L with
  | nil => intro _ _ e he; simp at he
  | cons e0 L ih =>
    intro hV hyp e he
    have ihL := ih hV.1 (fun e he => hyp e (List.mem_cons_of_mem _ he))
    rcases List.mem_cons.mp he with rfl | he
    · rcases hyp e (List.mem_cons_self) with h | ⟨h1, h2⟩
      · exact h
      · obtain ⟨-, hf, hu, hv⟩ := hV
        have pu : Pr e.2.1 := by
          rcases hu with ht | ⟨d, hd, hdu⟩
          · exact h1 ht
          · rw [← hdu]; exact ihL d hd
        have pv : Pr e.2.2.1 := by
          rcases hv with ht | ⟨d, hd, hdv⟩
          · exact h2 ht
          · rw [← hdv]; exact ihL d hd
        rw [hf]; exact hb _ _ _ pu pv
    · exact ihL e he

theorem pruneE : ∀ M : List Ent, Valid M → ∃ L' : List Ent, Red L' ∧ L'.length ≤ M.length ∧
    (∀ e ∈ M, Triv e.1 ∨ ∃ d ∈ L', d.1 = e.1) ∧ (∀ d ∈ L', d ∈ M) := by
  intro M
  induction M with
  | nil => intro _; exact ⟨[], ⟨trivial, by simp, by simp⟩, le_refl _, by simp, by simp⟩
  | cons e M ih =>
    intro hV
    obtain ⟨L', hR, hlen, hcov, hsub⟩ := ih hV.1
    by_cases hx : Triv e.1 ∨ ∃ d ∈ L', d.1 = e.1
    · refine ⟨L', hR, by simp; omega, ?_, fun d hd => List.mem_cons_of_mem _ (hsub d hd)⟩
      intro e' he'
      rcases List.mem_cons.mp he' with rfl | he'
      · exact hx
      · exact hcov e' he'
    · have hsrc : ∀ u : Fn, Src M u → Src L' u := by
        intro u hu
        rcases hu with ht | ⟨d, hd, hdu⟩
        · exact Or.inl ht
        · rcases hcov d hd with ht | ⟨d', hd', hdd⟩
          · exact Or.inl (hdu ▸ ht)
          · exact Or.inr ⟨d', hd', hdd.trans hdu⟩
      refine ⟨e :: L', ⟨⟨hR.1, hV.2.1, hsrc _ hV.2.2.1, hsrc _ hV.2.2.2⟩, ?_, ?_⟩, by simp; omega, ?_, ?_⟩
      · intro e' he'
        rcases List.mem_cons.mp he' with rfl | he'
        · exact fun ht => hx (Or.inl ht)
        · exact hR.2.1 e' he'
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, hR.2.2⟩
        intro hmem
        obtain ⟨d, hd, hde⟩ := List.mem_map.mp hmem
        exact hx (Or.inr ⟨d, hd, hde⟩)
      · intro e' he'
        rcases List.mem_cons.mp he' with rfl | he'
        · exact Or.inr ⟨e', List.mem_cons_self, rfl⟩
        · rcases hcov e' he' with ht | ⟨d, hd, hdd⟩
          · exact Or.inl ht
          · exact Or.inr ⟨d, List.mem_cons_of_mem _ hd, hdd⟩
      · intro d hd
        rcases List.mem_cons.mp hd with rfl | hd
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hsub d hd)


abbrev Proj (x : ℕ) : Fn := fun y => y x

def Mono (f : Fn) : Prop :=
  ∀ y y' : ℕ → Bool, (∀ k, y k = true → y' k = true) → f y = true → f y' = true

theorem bop_mono : ∀ a p q p' q' : Bool, (p = true → p' = true) → (q = true → q' = true) →
    bop a p q = true → bop a p' q' = true := by decide

theorem triv_mono {f : Fn} (h : Triv f) : Mono f := by
  rcases h with ⟨c, rfl⟩ | ⟨k, rfl⟩
  · intro y y' _ h; exact h
  · intro y y' hy h; exact hy k h


def Reads (e : Ent) (f : Fn) : Prop := e.2.1 = f ∨ e.2.2.1 = f

theorem valid_erase (B : List Ent) (w : Ent) : ∀ A : List Ent, Valid (A ++ w :: B) →
    (∀ e ∈ A, ¬ Reads e w.1) → Valid (A ++ B) := by
  intro A
  induction A with
  | nil => intro h _; exact h.1
  | cons e A ih =>
    intro h hn
    have src (u : Fn) (hu : Src (A ++ w :: B) u) (hne : u ≠ w.1) : Src (A ++ B) u := by
      rcases hu with ht | ⟨d, hd, eq⟩
      · exact Or.inl ht
      · simp only [List.mem_append, List.mem_cons] at hd
        rcases hd with hd | rfl | hd
        · exact Or.inr ⟨d, List.mem_append_left _ hd, eq⟩
        · exact False.elim (hne eq.symm)
        · exact Or.inr ⟨d, List.mem_append_right _ hd, eq⟩
    exact ⟨ih h.1 (fun d hd => hn d (List.mem_cons_of_mem _ hd)), h.2.1,
      src _ h.2.2.1 (fun he => hn e List.mem_cons_self (Or.inl he)),
      src _ h.2.2.2 (fun he => hn e List.mem_cons_self (Or.inr he))⟩

theorem mono_ent {L : List Ent} (hv : Valid L) {e : Ent} (he : e ∈ L) : Mono e.1 :=
  chain Mono (fun a _ _ hu hw y z h => bop_mono a _ _ _ _ (hu y z h) (hw y z h))
    L hv (fun _ _ => Or.inr ⟨triv_mono, triv_mono⟩) e he

def pt (a i : ℕ) := decide (i = a)
def pr (a b i : ℕ) := decide (i = a ∨ i = b)

def Away (x : ℕ) (y z : ℕ → Bool) : Prop := ∀ i, i ≠ x → y i = z i

theorem pair_away (x p : ℕ) : Away x (pt p) (pr x p) := by
  intro i hi
  simp [pt, pr, hi]

theorem agree_triv {x : ℕ} {y z : ℕ → Bool} (ha : Away x y z) {f : Fn}
    (ht : Triv f) (hne : f ≠ Proj x) : f y = f z := by
  rcases ht with ⟨b, rfl⟩ | ⟨i, rfl⟩
  · rfl
  · exact ha i (by rintro rfl; exact hne rfl)

theorem agree_chain {L : List Ent} (hv : Valid L) {x : ℕ} {y z : ℕ → Bool}
    (ha : Away x y z) (h : ∀ e ∈ L, Reads e (Proj x) → e.1 y = e.1 z) :
    ∀ e ∈ L, e.1 y = e.1 z := by
  apply chain (fun f => f y = f z) (fun a u v hu hv => congrArg₂ (bop a) hu hv) L hv
  intro e he
  by_cases hr : Reads e (Proj x)
  · exact Or.inl (h e he hr)
  · exact Or.inr ⟨fun ht => agree_triv ha ht (fun h => hr (Or.inl h)),
      fun ht => agree_triv ha ht (fun h => hr (Or.inr h))⟩

theorem oldest {α : Type} (P : α → Prop) : ∀ L : List α, (∃ e ∈ L, P e) →
    ∃ A w B, L = A ++ w :: B ∧ P w ∧ ∀ d ∈ B, ¬ P d := by
  intro L
  induction L with
  | nil => simp
  | cons e L ih =>
    intro h
    by_cases hL : ∃ d ∈ L, P d
    · obtain ⟨A,w,B,he,hw,hB⟩ := ih hL
      exact ⟨e :: A,w,B,by rw [he]; rfl,hw,hB⟩
    · obtain ⟨w,hw,hp⟩ := h
      rcases List.mem_cons.mp hw with rfl | hm
      · exact ⟨[],w,L,rfl,hp,fun d hd hh => hL ⟨d,hd,hh⟩⟩
      · exact False.elim (hL ⟨w,hm,hp⟩)

theorem bop_comm : ∀ a p q : Bool, bop a p q = bop a q p := by decide

theorem proj_inj : Function.Injective Proj := by
  intro a b h
  have eq := congrFun h (pt a)
  simpa [pt,eq_comm] using eq

def PT {n : ℕ} (E : Fin n → Fin n → Prop) (f : Fn) : Prop :=
  Mono f ∧ (∀ a : Fin n, f (pt a) = false) ∧
    ∀ a b : Fin n, a ≠ b → (f (pr a b) = true ↔ E a b)

theorem essential {n} {E : Fin n → Fin n → Prop} {f : Fn} (hf : PT E f)
    (hi : ∀ a, ¬ E a a)
    {a : Fin n} (h4 : ∀ r, a ≠ r → ¬ E a r → ∃ p, E a p ∧ p ≠ r ∧ ¬ E r p)
    {r : Fin n} (hne : a ≠ r) :
    ∃ y z, Away a y z ∧ y r = true ∧ z r = true ∧ f y = false ∧ f z = true := by
  by_cases h : E a r
  · exact ⟨pt r, pr a r, pair_away _ _, by simp [pt], by simp [pr], hf.2.1 r,
      (hf.2.2 a r hne).2 h⟩
  · obtain ⟨p,hp,hpr,hrp⟩ := h4 r hne h
    have hap : a ≠ p := by
      rintro rfl
      exact hi a hp
    let z (i : ℕ) := decide (i = a.val ∨ i = r.val ∨ i = p.val)
    refine ⟨pr r p,z,?_,by simp [pr],by simp [z],?_,hf.1 (pr a p) z ?_ ((hf.2.2 a p hap).2 hp)⟩
    · intro i hi
      simp [pr,z,hi]
    · cases hval : f (pr r p)
      · rfl
      · exact False.elim (hrp ((hf.2.2 r p hpr.symm).1 hval))
    · intro i hi
      rcases of_decide_eq_true hi with h | h <;> simp [z,h]

theorem agree_outside {D : Finset Fn} {y z : ℕ → Bool}
    (ht : ∀ f, Triv f → f ∉ D → f y = f z) :
    ∀ L : List Ent, Valid L →
    (∀ e ∈ L, e.1 ∉ D → e.1 y = e.1 z ∨
      ((e.2.1 ∈ D → e.2.1 y = e.2.1 z) ∧
       (e.2.2.1 ∈ D → e.2.2.1 y = e.2.2.1 z))) →
    ∀ f, Src L f → f ∉ D → f y = f z := by
  intro L
  induction L with
  | nil =>
    intro _ _ f hs h
    rcases hs with htr | ⟨d,hd,-⟩
    · exact ht f htr h
    · simp at hd
  | cons w B ih =>
    intro hv he f hs hf
    have tail := ih hv.1 (fun d hd => he d (List.mem_cons_of_mem _ hd))
    rcases hs with htr | ⟨d,hd,rfl⟩
    · exact ht f htr hf
    rcases List.mem_cons.mp hd with rfl | hd
    · rcases he d List.mem_cons_self hf with h | ⟨hu,hv'⟩
      · exact h
      have operand (v : Fn) (hs : Src B v) (h : v ∈ D → v y = v z) : v y = v z := by
        by_cases hm : v ∈ D
        · exact h hm
        · exact tail v hs hm
      have eq := congrArg₂ (bop d.2.2.2) (operand _ hv.2.2.1 hu) (operand _ hv.2.2.2 hv')
      simpa only [hv.2.1] using eq
    · exact tail _ (Or.inr ⟨d,hd,rfl⟩) hf

theorem cut_agree {D : Finset Fn} {x : ℕ} {y z : ℕ → Bool} {L : List Ent}
    (hv : Valid L) (hx : Proj x ∈ D) (ha : Away x y z)
    (h : ∀ e ∈ L, e.1 ∉ D → ∀ d ∈ D, Reads e d → e.1 y = e.1 z) :
    ∀ f, Src L f → f ∉ D → f y = f z := by
  apply agree_outside (fun f ht hn => agree_triv ha ht (by rintro rfl; exact hn hx)) L hv
  intro e he hn
  by_cases hu : e.2.1 ∈ D
  · exact Or.inl (h e he hn _ hu (Or.inl rfl))
  by_cases hw : e.2.2.1 ∈ D
  · exact Or.inl (h e he hn _ hw (Or.inr rfl))
  exact Or.inr ⟨fun hm => (hu hm).elim, fun hm => (hw hm).elim⟩

def Sol (f : Fn) (L : List Ent) : Prop := Valid L ∧ Src L f

def Tight (f : Fn) (L : List Ent) : Prop := ∀ M, Sol f M → L.length ≤ M.length

theorem used {L : List Ent} {c d : Ent} (ht : Tight c.1 L)
    (hv : Valid L) (hc : c ∈ L) (hd : d ∈ L) (hn : d ≠ c) :
    ∃ e ∈ L, Reads e d.1 := by
  obtain ⟨A,B,rfl⟩ := mem_split hd
  by_contra h
  have hV := valid_erase B d A hv (fun e he hr => h ⟨e,List.mem_append_left _ he,hr⟩)
  have hm : c ∈ A ++ B := by
    simpa only [List.mem_append,List.mem_cons,hn.symm, false_or] using hc
  have := ht (A ++ B) ⟨hV,Or.inr ⟨c,hm,rfl⟩⟩
  simp at this

theorem minimum_red {f : Fn} (hnt : ¬ Triv f) {M : List Ent} (hM : Sol f M) :
    ∃ L : List Ent, Red L ∧ L.length ≤ M.length ∧ Tight f L ∧ ∃ c ∈ L, c.1 = f := by
  classical
  let P (n : ℕ) := ∃ L : List Ent, Sol f L ∧ L.length = n
  have hex : ∃ n, P n := ⟨M.length,M,hM,rfl⟩
  obtain ⟨A,hA,hlen⟩ := Nat.find_spec hex
  have least : Tight f A := fun B hB => hlen ▸ Nat.find_min' hex ⟨B,hB,rfl⟩
  obtain ⟨L,hR,hl,hcov,_⟩ := pruneE A hA.1
  rcases hA.2 with hx | ⟨e,he,rfl⟩
  · exact False.elim (hnt hx)
  rcases hcov e he with hx | ⟨d,hd,eq⟩
  · exact False.elim (hnt hx)
  exact ⟨L,hR,hl.trans (least M hM),fun B hB => hl.trans (least B hB),d,hd,eq⟩

def Single {n : ℕ} (a : Fin n) (u : Fn) : Prop :=
  u (pt a) = true ∧ ∀ r : Fin n, r ≠ a → u (pt r) = false

def Multi (L : List Ent) (u : Fn) : Prop :=
  ∃ d ∈ L, ∃ e ∈ L, d ≠ e ∧ Reads d u ∧ Reads e u

def Marked {n} (L : List Ent) (a : Fin n) : Prop :=
  ∃ u, (u = Proj a ∨ ∃ e ∈ L, e.1 = u) ∧ Single a u ∧ Multi L u

def Stopped {n} (E : Fin n → Fin n → Prop) (L : List Ent) (a : Fin n) : Prop :=
  (∃ g, Src L g ∧ g (fun _ => false) = false ∧ ∀ p, E a p → g (pt p) = true) ∧
  ∀ v, Src L v → v (fun _ => false) = false → v (pt a) = true → Single a v

theorem walk {n} {E : Fin n → Fin n → Prop} {L : List Ent} {c : Ent} {a : Fin n}
    (hr : Red L) (hc : c ∈ L) (hf : PT E c.1)
    (hi : ∀ b, ¬ E b b) (hn : ∃ p, E a p)
    (h4 : ∀ r, a ≠ r → ¬ E a r → ∃ p, E a p ∧ p ≠ r ∧ ¬ E r p) :
    Marked L a ∨ Stopped E L a := by
  classical
  let leftOver (D : Finset Fn) := L.toFinset.filter fun e => e.1 ∉ D
  have go (k : ℕ) (D : Finset Fn) (u : Fn) (hk : (leftOver D).card = k)
      (ha : Proj a ∈ D) (hu : u ∈ D) (hs : ∀ f ∈ D, Single a f)
      (hw : u = Proj a ∨ ∃ e ∈ L, e.1 = u)
      (hfront : ∀ e ∈ L, e.1 ∉ D → ∀ v ∈ D, Reads e v → v = u) :
      Marked L a ∨ Stopped E L a := by
    induction k using Nat.strong_induction_on generalizing D u with
    | ind k ih =>
      by_cases hm : Multi L u
      · exact Or.inl ⟨u,hw,hs u hu,hm⟩
      have hcout : c.1 ∉ D := by
        intro h
        have hh := (hs _ h).1
        rw [hf.2.1] at hh
        contradiction
      let P (e : Ent) := e.1 ∉ D ∧ Reads e u
      have hex : ∃ e ∈ L, P e := by
        by_contra hh
        obtain ⟨p,hp⟩ := hn
        have hap : a ≠ p := by rintro rfl; exact hi a hp
        have he := cut_agree hr.1 ha (pair_away a p) (by
          intro e he ho v hv hv'
          exact False.elim (hh ⟨e,he,ho,hfront e he ho v hv hv' ▸ hv'⟩))
          c.1 (Or.inr ⟨c,hc,rfl⟩) hcout
        rw [hf.2.1, (hf.2.2 a p hap).2 hp] at he
        contradiction
      obtain ⟨A,w,B,hL,⟨hout,hread⟩,hold⟩ := oldest P L hex
      have hwL : w ∈ L := by rw [hL]; simp
      have sub (d : Ent) (hd : d ∈ B) : d ∈ L := by
        rw [hL]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hd)
      have unique (e : Ent) (he : e ∈ L) (h : Reads e u) : e = w := by
        by_contra hd
        exact hm ⟨e,he,w,hwL,hd,h,hread⟩
      have onlyW (e : Ent) (he : e ∈ L) (ho : e.1 ∉ D) (v : Fn) (hv : v ∈ D)
          (h : Reads e v) : e = w := unique e he (hfront e he ho v hv h ▸ h)
      have blocked {y z} (haway : Away a y z) (heq : w.1 y = w.1 z) :
          ∀ v, Src L v → v ∉ D → v y = v z :=
        cut_agree hr.1 ha haway (fun e he ho v hv h => onlyW e he ho v hv h ▸ heq)
      have valid : Valid (A ++ w :: B) := hL ▸ hr.1
      obtain ⟨hval,hleft,hright⟩ := valid_mid A w B valid
      obtain ⟨g,hg,hrg,eq⟩ : ∃ g, Src B g ∧ Reads w g ∧
          w.1 = fun y => bop w.2.2.2 (u y) (g y) := by
        rcases hread with h | h
        · exact ⟨_,hright,Or.inr rfl,by rw [hval,h]⟩
        · exact ⟨_,hleft,Or.inl rfl,by rw [hval,h]; funext y; exact bop_comm _ _ _⟩
      have hgOut : g ∉ D := by
        intro h
        have hgu := hfront w hwL hout g h hrg
        have he : w.1 = u := by rw [eq,hgu]; funext y; exact bop_idem _ _
        exact hout (he ▸ hu)
      have independent {y z} (haway : Away a y z) : g y = g z := by
        apply cut_agree (valid_append A (w :: B) valid).1 ha haway _ g hg hgOut
        intro e he ho v hv h
        exact False.elim (hold e he ⟨ho,hfront e (sub e he) ho v hv h ▸ h⟩)
      have hgL : Src L g := by
        rcases hg with ht | ⟨e,he,rfl⟩
        · exact Or.inl ht
        · exact Or.inr ⟨e,sub e he,rfl⟩
      have mg : Mono g := by
        rcases hgL with ht | ⟨e,he,rfl⟩
        · exact triv_mono ht
        · exact mono_ent hr.1 he
      cases hop : w.2.2.2
      · have eqOr : w.1 = fun y => u y || g y := by rw [eq,hop]; rfl
        have sw : Single a w.1 := by
          refine ⟨by simp [eqOr,(hs u hu).1],?_⟩
          intro r hra
          cases hgpt : g (pt r)
          · simp [eqOr,hgpt,(hs u hu).2 r hra]
          · obtain ⟨y,z,haway,hy,hz,hfy,hfz⟩ := essential hf hi h4 hra.symm
            have on (t : ℕ → Bool) (ht : t r = true) : g t = true :=
              mg (pt r) t (fun i hi => of_decide_eq_true hi ▸ ht) hgpt
            have hh := blocked haway (by simp [eqOr,on y hy,on z hz]) c.1
              (Or.inr ⟨c,hc,rfl⟩) hcout
            rw [hfy,hfz] at hh
            contradiction
        let D' := insert w.1 D
        have hlt : (leftOver D').card < k := by
          rw [← hk]
          apply Finset.card_lt_card
          refine (Finset.ssubset_iff_of_subset ?_).2 ?_
          · intro e he
            obtain ⟨hm,ho⟩ := Finset.mem_filter.mp he
            exact Finset.mem_filter.mpr ⟨hm,fun h => ho (Finset.mem_insert_of_mem h)⟩
          · exact ⟨w,by simp [leftOver,hwL,hout],by simp [leftOver,D']⟩
        apply ih _ hlt D' w.1 rfl (Finset.mem_insert_of_mem ha) (Finset.mem_insert_self _ _)
        · intro f h
          rcases Finset.mem_insert.mp h with rfl | h
          · exact sw
          · exact hs _ h
        · exact Or.inr ⟨w,hwL,rfl⟩
        · intro e he ho v hv h
          rcases Finset.mem_insert.mp hv with h' | h'
          · exact h'
          · have hh := onlyW e he (fun hm => ho (Finset.mem_insert_of_mem hm)) v h' h
            exact False.elim (ho (hh ▸ Finset.mem_insert_self _ _))
      · have eqAnd : w.1 = fun y => u y && g y := by rw [eq,hop]; rfl
        have gz : g (fun _ => false) = false := by
          cases h : g (fun _ => false)
          · rfl
          · have on (y : ℕ → Bool) : g y = true := mg _ y (by simp) h
            have hh : w.1 = u := by funext y; simp [eqAnd,on]
            exact False.elim (hout (hh ▸ hu))
        have away0 : Away a (pt a) (fun _ => false) := by intro i hi; simp [pt,hi]
        have ga := (independent away0).trans gz
        refine Or.inr ⟨⟨g,hgL,gz,?_⟩,?_⟩
        · intro p hp
          have hap : a ≠ p := by rintro rfl; exact hi a hp
          cases h : g (pt p)
          · have hpair := (independent (pair_away a p)).symm.trans h
            have hh := blocked (pair_away a p) (by simp [eqAnd,h,hpair]) c.1
              (Or.inr ⟨c,hc,rfl⟩) hcout
            rw [hf.2.1,(hf.2.2 a p hap).2 hp] at hh
            contradiction
          · rfl
        · intro v hv hz hvpt
          by_cases h : v ∈ D
          · exact hs v h
          · have hh := blocked away0 (by simp [eqAnd,ga,gz]) v hv h
            rw [hvpt,hz] at hh
            contradiction
  apply go _ {Proj a} (Proj a) rfl (by simp) (by simp)
  · intro f h
    obtain rfl := Finset.mem_singleton.mp h
    exact ⟨by simp [pt],fun r h => by simp [pt,show a.val ≠ r.val from fun e => h (Fin.ext e.symm)]⟩
  · exact Or.inl rfl
  · intro e he ho v hv _
    exact Finset.mem_singleton.mp hv

theorem marked_cover {n} {E : Fin n → Fin n → Prop} {S : Fin n → Prop} {L : List Ent} {c : Ent}
    (hr : Red L) (hc : c ∈ L) (hf : PT E c.1)
    (hi : ∀ a, ¬ E a a) (h2 : ∀ a, S a → ∃ p q, p ≠ q ∧ E a p ∧ E a q)
    (h4 : ∀ a, S a → ∀ r, a ≠ r → ¬ E a r → ∃ p, E a p ∧ p ≠ r ∧ ¬ E r p) :
    ∀ a b, S a → S b → E a b → Marked L a ∨ Marked L b := by
  have dichotomy (a : Fin n) (ha : S a) : Marked L a ∨ Stopped E L a := by
    obtain ⟨p,q,_,hp,_⟩ := h2 a ha
    exact walk hr hc hf hi ⟨p,hp⟩ (h4 a ha)
  intro a b ha hb hab
  rcases dichotomy a ha with h | ⟨⟨g,hg,hz,hon⟩,_⟩
  · exact Or.inl h
  rcases dichotomy b hb with h | ⟨_,hs⟩
  · exact Or.inr h
  have single := hs g hg hz (hon b hab)
  obtain ⟨p,q,hpq,hp,hq⟩ := h2 a ha
  have eqb (r : Fin n) (h : E a r) : r = b := by
    by_contra hn
    exact Bool.false_ne_true ((single.2 r hn).symm.trans (hon r h))
  exact False.elim (hpq ((eqb p hp).trans (eqb q hq).symm))

theorem slot_bound {n} {E : Fin n → Fin n → Prop} {L : List Ent} {c : Ent}
    (hr : Red L) (hc : c ∈ L) (hf : PT E c.1) (ht : Tight c.1 L)
    (hi : ∀ a, ¬ E a a) (hn : ∀ a, ∃ p, E a p) (M : Finset (Fin n))
    (hM : ∀ a ∈ M, Marked L a) : n + M.card ≤ L.length + 1 := by
  classical
  let D := L.toFinset
  let I := (Finset.univ : Finset (Fin n)).image fun a => Proj a.val
  let F := (L.map Prod.fst).toFinset.erase c.1
  let R := I ∪ F
  let count (f : Fn) := (D.filter fun e => Reads e f).card
  have memF {f : Fn} (h : f ∈ F) : ∃ e ∈ L, e.1 = f :=
    List.mem_map.mp (List.mem_toFinset.mp (Finset.mem_erase.mp h).2)
  have disj : Disjoint I F := by
    apply Finset.disjoint_left.mpr
    intro f hI hF
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hI
    obtain ⟨e,he,eq⟩ := memF hF
    exact hr.2.1 e he (Or.inr ⟨a.val,eq⟩)
  have ci : I.card = n := by
    rw [Finset.card_image_of_injective _ (fun a b h => Fin.ext (proj_inj h))]
    simp
  have cf : F.card + 1 = L.length := by
    have hmem := List.mem_toFinset.mpr (List.mem_map_of_mem (f := Prod.fst) hc)
    change ((L.map Prod.fst).toFinset.erase c.1).card + 1 = _
    rw [Finset.card_erase_add_one hmem,List.toFinset_card_of_nodup hr.2.2,List.length_map]
  have cr : R.card = I.card + F.card := Finset.card_union_of_disjoint disj
  have reader (f : Fn) (h : f ∈ R) : ∃ e ∈ L, Reads e f := by
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨p,hp⟩ := hn a
      have hap : a ≠ p := by rintro rfl; exact hi a hp
      by_contra hno
      have eq := agree_chain hr.1 (pair_away a p) (fun e he h => (hno ⟨e,he,h⟩).elim) c hc
      rw [hf.2.1,(hf.2.2 a p hap).2 hp] at eq
      contradiction
    · obtain ⟨e,he,rfl⟩ := memF h
      exact used ht hr.1 hc he (fun eq => (Finset.mem_erase.mp h).1 (congrArg Prod.fst eq))
  let U := R.filter (Multi L)
  let charge (a : Fin n) : Fn := if h : Marked L a then Classical.choose h else Proj a
  have spec (a : Fin n) (ha : a ∈ M) :
      (charge a = Proj a ∨ ∃ e ∈ L, e.1 = charge a) ∧ Single a (charge a) ∧ Multi L (charge a) := by
    simpa [charge,hM a ha] using Classical.choose_spec (hM a ha)
  have cm : M.card ≤ U.card := by
    apply Finset.card_le_card_of_injOn charge
    · intro a ha
      obtain ⟨hw,hs,hm⟩ := spec a ha
      refine Finset.mem_filter.mpr ⟨?_,hm⟩
      rcases hw with h | ⟨e,he,eq⟩
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a,Finset.mem_univ _,h.symm⟩)
      · apply Finset.mem_union_right
        apply Finset.mem_erase.mpr
        refine ⟨?_,List.mem_toFinset.mpr (List.mem_map.mpr ⟨e,he,eq⟩)⟩
        intro h
        exact Bool.false_ne_true ((hf.2.1 a).symm.trans (h ▸ hs.1))
    · intro a ha b hb eq
      by_contra h
      have hb' := (spec b hb).2.1.2 a h
      rw [← eq,(spec a ha).2.1.1] at hb'
      contradiction
  have lower : R.card + U.card ≤ ∑ f ∈ R, count f := by
    calc
      R.card + U.card = ∑ f ∈ R, (1 + if Multi L f then 1 else 0) := by
        rw [Finset.sum_add_distrib]
        simp only [U,Finset.card_filter,Finset.sum_const,smul_eq_mul,mul_one]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro f h
        by_cases hm : Multi L f
        · obtain ⟨d,hd,e,he,hne,h1,h2⟩ := hm
          have htwo : 2 ≤ count f := Finset.one_lt_card.mpr
            ⟨d,by simp [D,hd,h1],e,by simp [D,he,h2],hne⟩
          split_ifs <;> omega
        · obtain ⟨e,he,hh⟩ := reader f h
          have hpos : 0 < count f := Finset.card_pos.mpr ⟨e,by simp [D,he,hh]⟩
          simp [hm]; omega
  have swap : (∑ f ∈ R, count f) = ∑ e ∈ D, (R.filter (Reads e)).card := by
    simp only [count,Finset.card_filter]
    exact Finset.sum_comm
  have upper : (∑ e ∈ D, (R.filter (Reads e)).card) ≤ ∑ _e ∈ D, 2 := by
    apply Finset.sum_le_sum
    intro e _
    have sub : R.filter (Reads e) ⊆ {e.2.1,e.2.2.1} := by
      intro f h
      simpa [Reads,eq_comm] using (Finset.mem_filter.mp h).2
    exact (Finset.card_le_card sub).trans Finset.card_le_two
  have hD : D.card ≤ L.length := List.toFinset_card_le L
  rw [swap] at lower
  simp only [Finset.sum_const,smul_eq_mul] at upper
  omega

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
  · simp only [h, ↓reduceIte]
    change w.getD a false = (wiresFrom post
           (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])).getD a false
    rw [getD_wiresFrom post (w ++ [_]) a (by simp [wl]; omega)]
    rw [List.getD_append _ _ _ _ (by simpa [wl] using h)]
  · simp only [h, ↓reduceIte]
    rw [List.getD_eq_default _ _ (by omega)]

def W (C : Circuit) (d : ℕ) (p : ℕ) : Fn :=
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

theorem gate_ent (C : Circuit) (hm : Monotone2 C) (d p : ℕ) (g : Gate)
    (hp : C.gates[p]? = some g) :
    ∃ (u v : Fn) (a : Bool), W C d (d + p) = (fun y => bop a (u y) (v y)) ∧
      (Triv u ∨ ∃ q < p, u = W C d (d + q)) ∧ (Triv v ∨ ∃ q < p, v = W C d (d + q)) := by
  have gv : ∀ y : ℕ → Bool, W C d (d + p) y =
      g.op.eval (g.inputs.map fun a => if a < d + p then W C d a y else false) :=
    fun y => gate_value C (fun i : Fin d => y i) p g hp
  have src : ∀ a : ℕ, Triv (fun y => if a < d + p then W C d a y else false) ∨
      ∃ q < p, (fun y => if a < d + p then W C d a y else false) = W C d (d + q) := by
    intro a
    by_cases h1 : a < d
    · left; right
      refine ⟨a, ?_⟩
      funext y
      have h2 : a < d + p := by omega
      simp only [h2, ↓reduceIte]
      rw [W_input C d a h1]
    · by_cases h2 : a < d + p
      · right
        refine ⟨a - d, by omega, ?_⟩
        funext y
        have e : d + (a - d) = a := by omega
        simp only [h2, ↓reduceIte, e]
      · left; left
        exact ⟨false, by funext y; simp only [h2, ↓reduceIte]⟩
  obtain ⟨hop, hlen⟩ := hm g (List.mem_of_getElem? hp)
  have hop' : g.op = GateOp.and ∨ g.op = GateOp.or := by simpa using hop
  rcases hi : g.inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · rcases hop' with ho | ho
    · exact ⟨fun _ => true, fun _ => true, true, by funext y; rw [gv y, hi, ho]; rfl,
        Or.inl (Or.inl ⟨true, rfl⟩), Or.inl (Or.inl ⟨true, rfl⟩)⟩
    · exact ⟨fun _ => false, fun _ => false, false, by funext y; rw [gv y, hi, ho]; rfl,
        Or.inl (Or.inl ⟨false, rfl⟩), Or.inl (Or.inl ⟨false, rfl⟩)⟩
  · refine ⟨_, _, true, ?_, src a, src a⟩
    funext y
    rw [gv y, hi]
    rcases hop' with ho | ho <;> rw [ho] <;> simp [GateOp.eval, bop]
  · rcases hop' with ho | ho
    · refine ⟨_, _, true, ?_, src a, src b⟩
      funext y
      rw [gv y, hi, ho]; simp [GateOp.eval, bop]
    · refine ⟨_, _, false, ?_, src a, src b⟩
      funext y
      rw [gv y, hi, ho]; simp [GateOp.eval, bop]
  · rw [hi] at hlen; simp at hlen

theorem prog (C : Circuit) (hm : Monotone2 C) (d : ℕ) : ∀ m : ℕ, m ≤ C.gates.length →
    ∃ L : List Ent, Valid L ∧ L.length = m ∧ ∀ q < m, ∃ e ∈ L, e.1 = W C d (d + q) := by
  intro m
  induction m with
  | zero => intro _; exact ⟨[], trivial, rfl, by intro q hq; omega⟩
  | succ m ih =>
    intro hle
    obtain ⟨L, hV, hlen, hall⟩ := ih (by omega)
    have hlt : m < C.gates.length := by omega
    obtain ⟨u, v, a, hf, hu, hv⟩ := gate_ent C hm d m (C.gates[m]) (List.getElem?_eq_getElem hlt)
    have hsrc : ∀ w : Fn, (Triv w ∨ ∃ q < m, w = W C d (d + q)) → Src L w := by
      intro w hw
      rcases hw with ht | ⟨q, hq, rfl⟩
      · exact Or.inl ht
      · exact Or.inr (hall q hq)
    refine ⟨(W C d (d + m), u, v, a) :: L, ⟨hV, hf, hsrc u hu, hsrc v hv⟩, by simp [hlen], ?_⟩
    intro q hq
    by_cases hqm : q = m
    · subst hqm; exact ⟨_, List.mem_cons_self, rfl⟩
    · obtain ⟨e, he, hee⟩ := hall q (by omega)
      exact ⟨e, List.mem_cons_of_mem _ he, hee⟩

theorem wire_mono (C : Circuit) (hm : Monotone2 C) (d p : ℕ) : Mono (W C d p) := by
  by_cases h1 : p < d
  · rw [W_input C d p h1]; exact triv_mono (Or.inr ⟨p, rfl⟩)
  by_cases h2 : d + C.gates.length ≤ p
  · rw [W_big C d p h2]; exact triv_mono (Or.inl ⟨false, rfl⟩)
  obtain ⟨L, hV, -, hall⟩ := prog C hm d C.gates.length (le_refl _)
  obtain ⟨e, he, hee⟩ := hall (p - d) (by omega)
  have e' : d + (p - d) = p := by omega
  rw [e'] at hee
  rw [← hee]
  exact chain Mono (fun a u v hu hv y y' hy h => bop_mono a _ _ _ _ (hu y y' hy) (hv y y' hy) h)
    L hV (fun e _ => Or.inr ⟨triv_mono, triv_mono⟩) e he

theorem graph_lower_local (n : ℕ) (E : Fin n → Fin n → Prop) (L : Fin n → Prop)
    (hs : ∀ a b, E a b → E b a) (hi : ∀ a, ¬ E a a)
    (h0 : ∀ a, ∃ p, E a p)
    (h2 : ∀ a, L a → ∃ p q, p ≠ q ∧ E a p ∧ E a q)
    (h4 : ∀ a, L a → ∀ r, a ≠ r → ¬ E a r → ∃ p, E a p ∧ p ≠ r ∧ ¬ E r p)
    (hL : ∀ a b, L a → E a b → L b)
    (C : Circuit) (hm : Monotone2 C)
    (h1 : ∀ a : Fin n, C.eval (List.ofFn fun i : Fin n => decide (i = a)) = false)
    (hp : ∀ a b : Fin n, a ≠ b → (C.eval (List.ofFn fun i : Fin n => decide (i = a ∨ i = b)) = true ↔ E a b)) :
    ∃ T : Finset (Fin n), (∀ a b, L a → E a b → a ∈ T ∨ b ∈ T) ∧ n + T.card ≤ C.size + 1 := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact ⟨∅,fun a => Fin.elim0 a,by simp⟩
  let f := W C n C.output
  have test : PT E f := by
    refine ⟨wire_mono C hm _ _,?_,?_⟩
    · intro a
      simpa [f,W,pt,Circuit.eval,Fin.ext_iff] using h1 a
    · intro a b h
      simpa [f,W,pr,Circuit.eval,Fin.ext_iff] using hp a b h
  have hnt : ¬ Triv f := by
    let a : Fin n := ⟨0,hpos⟩
    obtain ⟨p,hp⟩ := h0 a
    have hap : a ≠ p := by rintro rfl; exact hi a hp
    have on := (test.2.2 a p hap).2 hp
    rintro (⟨b,hb⟩ | ⟨i,he⟩)
    · have off := test.2.1 a
      rw [hb] at on off
      exact Bool.false_ne_true (off.symm.trans on)
    · rw [he] at on
      rcases of_decide_eq_true on with h | h
      · have off := test.2.1 a
        simp [he,pt,h] at off
      · have off := test.2.1 p
        simp [he,pt,h] at off
  obtain ⟨B,hV,hlen,hAll⟩ := prog C hm n C.gates.length le_rfl
  have src : Src B f := by
    change Src B (W C n C.output)
    by_cases h : C.output < n
    · exact Or.inl (Or.inr ⟨_,W_input _ _ _ h⟩)
    by_cases h' : n + C.gates.length ≤ C.output
    · exact Or.inl (Or.inl ⟨_,W_big _ _ _ h'⟩)
    have eq : n + (C.output - n) = C.output := by omega
    exact Or.inr (eq ▸ hAll (C.output - n) (by omega))
  obtain ⟨D,hr,hsize,ht,c,hc,he⟩ := minimum_red hnt (M := B) ⟨hV,src⟩
  let T := Finset.univ.filter fun a => L a ∧ Marked D a
  have mem (a : Fin n) : a ∈ T ↔ L a ∧ Marked D a := by simp [T]
  have hf : PT E c.1 := he ▸ test
  refine ⟨T,?_,?_⟩
  · intro a b ha hab
    have hb := hL a b ha hab
    have cover := marked_cover hr hc hf hi h2 h4 b a hb ha (hs a b hab)
    exact cover.symm.imp (fun h => (mem a).2 ⟨ha,h⟩) (fun h => (mem b).2 ⟨hb,h⟩)
  · have lb := slot_bound hr hc hf (he ▸ ht) hi h0 T (fun a ha => ((mem a).1 ha).2)
    change n + T.card ≤ C.gates.length + 1
    omega


theorem permLower (n : ℕ) (σ : Equiv.Perm (Fin n)) (h1 : ∀ a, σ a ≠ a)
    (C : Circuit) (hm : Monotone2 C)
    (hsg : ∀ a : Fin n, C.eval (List.ofFn fun i : Fin n => decide (i = a)) = false)
    (hpair : ∀ a b : Fin n, a ≠ b → C.eval (List.ofFn fun i : Fin n => decide (i = a ∨ i = b)) =
      decide (σ a = b ∨ σ b = a)) :
    ∃ T : Finset (Fin n), (∀ a, σ (σ (σ (σ a))) ≠ a → a ∈ T ∨ σ a ∈ T) ∧
      n + T.card ≤ C.size + 1 := by
  let E (a b : Fin n) := σ a = b ∨ σ b = a
  let L (a : Fin n) := σ (σ (σ (σ a))) ≠ a
  have hi (a : Fin n) : ¬ E a a := fun h => h1 a (h.elim id id)
  have h0 (a : Fin n) : ∃ p, E a p := ⟨σ a,Or.inl rfl⟩
  have neighbors (a : Fin n) (ha : L a) : ∃ p q, p ≠ q ∧ E a p ∧ E a q := by
    refine ⟨σ a,σ.symm a,?_,Or.inl rfl,Or.inr (σ.apply_symm_apply a)⟩
    intro h
    have h2 : σ (σ a) = a := (congrArg σ h).trans (σ.apply_symm_apply a)
    exact ha (by rw [h2,h2])
  have separate (a : Fin n) (ha : L a) (r : Fin n) (har : a ≠ r) (hn : ¬ E a r) :
      ∃ p, E a p ∧ p ≠ r ∧ ¬ E r p := by
    by_cases hf : E r (σ a)
    · refine ⟨σ.symm a,Or.inr (σ.apply_symm_apply a),?_,?_⟩
      · intro h
        exact hn (Or.inr (h ▸ σ.apply_symm_apply a))
      · have hrr : σ (σ a) = r := hf.resolve_left (fun h => har (σ.injective h).symm)
        intro hb
        rcases hb with h | h
        · apply ha
          rw [hrr,h,σ.apply_symm_apply]
        · exact har ((σ.apply_symm_apply a).symm.trans h)
    · exact ⟨σ a,Or.inl rfl,fun h => hn (Or.inl h),hf⟩
  have closed (a b : Fin n) (ha : L a) (hab : E a b) : L b := by
    intro hb
    rcases hab with h | h
    · subst h
      exact ha (σ.injective hb)
    · subst h
      exact ha (congrArg σ hb)
  obtain ⟨T,hcov,hb⟩ := graph_lower_local n E L
    (fun _ _ h => h.symm) hi h0 neighbors separate closed C hm hsg (by
      intro a b h
      rw [hpair a b h,decide_eq_true_eq])
  exact ⟨T,fun a ha => hcov a (σ a) ha (Or.inl rfl),hb⟩

end

theorem run (φ : ℕ → ℕ) :
    ∀ (gs : List Gate) (W W' : List Bool),
      (∀ k, k < gs.length → ∀ i, (φ i = W'.length + k ↔ i = W.length + k)) →
      (∀ i, W.getD i false = W'.getD (φ i) false) →
      ∀ i, (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) W).getD i false
        = ((gs.map fun g => ({ op := g.op, inputs := g.inputs.map φ } : Gate)).foldl
            (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) W').getD (φ i) false := by
  intro gs
  induction gs with
  | nil => intro W W' _ h; simpa using h
  | cons g gs ih =>
    intro W W' hφ h
    simp only [List.foldl_cons, List.map_cons]
    apply ih
    · intro k hk i
      have := hφ (k + 1) (by simp; omega) i
      simp only [List.length_append, List.length_singleton]
      constructor
      · intro hi; exact by have := this.1 (by omega); omega
      · intro hi; exact by have := this.2 (by omega); omega
    · intro i
      rw [getD_snoc, getD_snoc]
      have hb : g.op.eval (g.inputs.map fun i => W.getD i false)
          = g.op.eval ((g.inputs.map φ).map fun i => W'.getD i false) := by
        rw [List.map_map]; congr 1; apply List.map_congr_left; intro j _; exact h j
      have h0 := hφ 0 (by simp) i
      simp only [Nat.add_zero] at h0
      by_cases hi : i = W.length
      · rw [ite_eq_left hi, ite_eq_left (h0.2 hi)]; exact hb
      · rw [ite_eq_right hi, ite_eq_right (fun h' => hi (h0.1 h'))]; exact h i

theorem restrictInputs (m l : ℕ) (C : Circuit) (hm : Monotone2 C) :
    ∃ D : Circuit, Monotone2 D ∧ D.size = C.size ∧
      ∀ P : Finset ℕ, (∀ i ∈ P, i < m) →
        D.eval (pruneInput m P) = C.eval (pruneInput (m+l) P) := by
  let φ (i : ℕ) := if i < m then i else if i < m+l then m+C.gates.length else m+(i-(m+l))
  refine ⟨⟨C.gates.map fun g => ⟨g.op,g.inputs.map φ⟩,φ C.output⟩,?_,?_,?_⟩
  · intro g hg
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hg
    simpa using hm q hq
  · simp [Circuit.size]
  · intro P hP
    symm
    apply run φ C.gates (pruneInput (m+l) P) (pruneInput m P) _ _ C.output
    · intro k hk i
      simp only [pruneInput,List.length_ofFn,φ]
      split_ifs <;> omega
    · intro i
      rw [inp_getD,inp_getD,decide_eq_decide]
      by_cases h : i < m
      · simp [φ,h,show i < m+l by omega]
      · have out : i ∉ P := fun hi => h (hP i hi)
        simp only [out,and_false,false_iff,not_and,φ,ite_eq_right h]
        split <;> omega

def PairednextPos {m : ℕ} (hm : 0 < m) (j : Fin m) : Fin m :=
  ⟨if j.val + 1 < m then j.val + 1 else 0, by split <;> omega⟩

def PairedprevPos {m : ℕ} (hm : 0 < m) (j : Fin m) : Fin m :=
  ⟨if j.val = 0 then m - 1 else j.val - 1, by split <;> omega⟩

theorem Pairednext_cases {m : ℕ} (hm : 0 < m) (j : Fin m) :
    (PairednextPos hm j).val = j.val + 1 ∨
      (PairednextPos hm j).val = 0 ∧ j.val + 1 = m := by
  simp only [PairednextPos]
  split <;> omega

def PairedposPerm {m : ℕ} (hm : 0 < m) : Equiv.Perm (Fin m) where
  toFun := PairednextPos hm
  invFun := PairedprevPos hm
  left_inv j := by
    apply Fin.ext
    simp only [PairednextPos, PairedprevPos]
    by_cases h : j.val + 1 < m
    · simp [h]
    · simp [h]
      omega
  right_inv j := by
    apply Fin.ext
    simp only [PairednextPos, PairedprevPos]
    split_ifs <;> omega

theorem Pairednext_mod {m : ℕ} (hm : 0 < m) (j : Fin m) :
    (PairednextPos hm j).val = (j.val + 1) % m := by
  rcases Pairednext_cases hm j with h | ⟨h, e⟩
  · rw [Nat.mod_eq_of_lt (by have := (PairednextPos hm j).isLt; omega)]
    exact h
  · rw [h, e, Nat.mod_self]

theorem pos_periods {m : ℕ} (hm : 3 ≤ m) (hne : m ≠ 4) (j : Fin m) :
    let f := PairednextPos (show 0 < m by omega)
    f j ≠ j ∧ f (f j) ≠ j ∧ f (f (f (f j))) ≠ j := by
  dsimp only
  let f := PairednextPos (show 0 < m by omega)
  have step (x : Fin m) : (f x).val = x.val + 1 ∨
      (f x).val = 0 ∧ x.val + 1 = m := Pairednext_cases _ x
  change f j ≠ j ∧ f (f j) ≠ j ∧ f (f (f (f j))) ≠ j
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> have he := congrArg Fin.val h
  · rcases step j with u | u <;> omega
  · rcases step j with u | u <;> rcases step (f j) with v | v <;> omega
  · rcases step j with u | u <;> rcases step (f j) with v | v <;>
      rcases step (f (f j)) with w | w <;> rcases step (f (f (f j))) with z | z <;> omega

theorem pos_cover_lower {m : ℕ} (hm : 0 < m) (A : Finset (Fin m))
    (h : ∀ i, i ∈ A ∨ PairednextPos hm i ∈ A) : (m + 1) / 2 ≤ A.card := by
  let σ := PairedposPerm hm
  let B := A.map σ.symm.toEmbedding
  have hu : A ∪ B = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    apply Finset.mem_union.mpr
    exact (h i).imp_right (fun hi => Finset.mem_map.mpr ⟨σ i, hi, σ.symm_apply_apply i⟩)
  have hc := Finset.card_union_le A B
  rw [hu, Finset.card_fin] at hc
  have he : B.card = A.card := Finset.card_map _
  omega


theorem directedEdgeCard {n : ℕ} (f : Fin n → Fin n) (S : Finset (Fin n))
    (closed : ∀ a ∈ S, f a ∈ S) (period : ∀ a, f (f a) ≠ a)
    (A : Fin n → Fin n → Bool) (arc : ∀ a b, A a b = true ↔ f a = b ∨ f b = a) :
    (Finset.univ.filter (fun e : Fin n × Fin n =>
      e.1 < e.2 ∧ e.1 ∈ S ∧ e.2 ∈ S ∧ A e.1 e.2 = true)).card = S.card := by
  classical
  let edge (a : Fin n) := if a < f a then (a, f a) else (f a, a)
  have ne (a : Fin n) : f a ≠ a := fun h => period a (by rw [h,h])
  symm
  apply Finset.card_bij (fun a _ => edge a)
  · intro a ha
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    by_cases h : a < f a
    · simpa only [edge,ite_eq_left h] using
        And.intro h ⟨ha,closed a ha,(arc a (f a)).mpr (Or.inl rfl)⟩
    · have lt : f a < a := lt_of_le_of_ne (le_of_not_gt h) (ne a)
      simpa only [edge,ite_eq_right h] using
        And.intro lt ⟨closed a ha,ha,(arc (f a) a).mpr (Or.inr rfl)⟩
  · intro a _ b _ eq
    have h := period a
    by_cases ha : a < f a <;> by_cases hb : b < f b <;>
      simp only [edge,ha,hb,ite_true,ite_false,Prod.mk.injEq] at eq <;> grind
  · rintro ⟨a,b⟩ h
    obtain ⟨_,lt,ha,hb,ab⟩ := Finset.mem_filter.mp h
    rcases (arc a b).mp ab with h | h
    · exact ⟨a,ha,by simp [edge,h,lt]⟩
    · exact ⟨b,hb,by simp [edge,h,not_lt_of_gt lt]⟩

def leafNext {m l : ℕ} (hm : 0 < m) (att : Fin l → Fin m) : Fin (m + l) → Fin (m + l) :=
  Fin.addCases (fun i => (PairednextPos hm i).castAdd l) (fun x => (att x).castAdd l)

theorem leafNextEq {m l : ℕ} (hm : 0 < m) (att : Fin l → Fin m) (u v : Fin (m + l)) :
    leafNext hm att u = v ↔
      (u.val < m ∧ v.val < m ∧ v.val = (u.val + 1) % m) ∨
      ∃ x : Fin l, u.val = m + x.val ∧ v.val = (att x).val := by
  induction u using Fin.addCases with
  | left i =>
    simp only [leafNext,Fin.addCases_left,Fin.val_castAdd]
    have hi := i.isLt
    have htip : ¬ ∃ x : Fin l, i.val = m + x.val ∧ v.val = (att x).val := by
      rintro ⟨x,h,_⟩
      omega
    rw [or_iff_left htip]
    constructor
    · rintro rfl
      exact ⟨hi,(PairednextPos hm i).isLt,Pairednext_mod hm i⟩
    · intro h
      exact Fin.ext ((Pairednext_mod hm i).trans h.2.2.symm)
  | right x =>
    simp only [leafNext,Fin.addCases_right,Fin.val_natAdd]
    have hcore : ¬(m + x.val < m ∧ v.val < m ∧ v.val = (m + x.val + 1) % m) := by omega
    rw [or_iff_right hcore]
    constructor
    · rintro rfl
      exact ⟨x,rfl,rfl⟩
    · rintro ⟨y,h,hy⟩
      have e : x = y := Fin.ext (by omega)
      subst y
      exact Fin.ext hy.symm

theorem leafyFormula {m l : ℕ} (hm : 0 < m) (att : Fin l → Fin m) (u v : Fin (m + l)) :
    decide ((u.val < m ∧ v.val < m ∧ (v.val = (u.val + 1) % m ∨ u.val = (v.val + 1) % m)) ∨
      (∃ x : Fin l, u.val = m + x.val ∧ v.val = (att x).val) ∨
      (∃ x : Fin l, v.val = m + x.val ∧ u.val = (att x).val)) =
      decide (leafNext hm att u = v ∨ leafNext hm att v = u) := by
  apply decide_eq_decide.mpr
  rw [leafNextEq,leafNextEq]
  grind

theorem leafyCycle :
    ∀ (m l : ℕ) (att : Fin l → Fin m) (T0 : Finset (Fin m)), 3 ≤ m → m ≠ 4 →
      (∀ i : Fin m, i ∈ T0 ∨ ∃ j ∈ T0, j.val = (i.val + 1) % m) → 2 * T0.card ≤ m + 1 →
      (∀ x, att x ∈ T0) →
      ∀ c : ℕ, ((∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ c ∧
          (∀ a : Fin (m + l), C.eval (List.ofFn fun i : Fin (m + l) => decide (i = a)) = false) ∧
          (∀ a b : Fin (m + l), a ≠ b → C.eval (List.ofFn fun i : Fin (m + l) => decide (i = a ∨ i = b)) =
            decide ((a.val < m ∧ b.val < m ∧ (b.val = (a.val + 1) % m ∨ a.val = (b.val + 1) % m)) ∨
              (∃ x : Fin l, a.val = m + x.val ∧ b.val = (att x).val) ∨
              (∃ x : Fin l, b.val = m + x.val ∧ a.val = (att x).val)))) ↔
        m + l + T0.card ≤ c + 1) := by
  classical
  intro m l att T0 hm h4 cov small attached s
  let pos : 0 < m := by omega
  let inc : Fin m ↪ Fin (m + l) := Fin.castAddEmb l
  let next := PairednextPos pos
  let f := leafNext pos att
  let A (a b : Fin (m + l)) := decide (f a = b ∨ f b = a)
  let J := Finset.univ.map inc
  let T := T0.map inc
  have fc (i : Fin m) : f (inc i) = inc (next i) := Fin.addCases_left i
  have fl (x : Fin l) : f (x.natAdd m) = inc (att x) := Fin.addCases_right x
  have inside (i : Fin m) : inc i ∈ J := Finset.mem_map_of_mem _ (Finset.mem_univ i)
  have coreSize : J.card = m := by simp [J]
  have coverSize : T.card = T0.card := Finset.card_map _
  have lands (a : Fin (m + l)) : f a ∈ J := by
    induction a using Fin.addCases with
    | left i => exact fc i ▸ inside (next i)
    | right x => exact fl x ▸ inside (att x)
  have period (a : Fin (m + l)) : f (f a) ≠ a := by
    induction a using Fin.addCases with
    | left i =>
      change f (f (inc i)) ≠ inc i
      rw [fc,fc]
      exact fun e => (pos_periods hm h4 i).2.1 (inc.injective e)
    | right x =>
      rw [fl,fc]
      intro e
      have h : (next (att x)).val = m + x.val := congrArg Fin.val e
      have lt := (next (att x)).isLt
      omega
  have arc (a b) : A a b = true ↔ f a = b ∨ f b = a := by simp [A]
  have outward (a) : A a (f a) = true := (arc _ _).2 (Or.inl rfl)
  have sym (a b) : A a b = A b a := decide_eq_decide.2 ⟨Or.symm,Or.symm⟩
  have diag (a) : A a a = false := by
    have hn : f a ≠ a := fun h => period a (by rw [h,h])
    simp [A,hn]
  have edgeClass (a b) (h : A a b = true) :
      (a ∈ J ∧ b ∈ J) ∨ (a ∉ J ∧ f a = b) ∨ (b ∉ J ∧ f b = a) := by
    rcases (arc a b).mp h with rfl | e
    · by_cases ha : a ∈ J
      · exact Or.inl ⟨ha,lands a⟩
      · exact Or.inr (Or.inl ⟨ha,rfl⟩)
    · subst a
      by_cases hb : b ∈ J
      · exact Or.inl ⟨lands b,hb⟩
      · exact Or.inr (Or.inr ⟨hb,rfl⟩)
  have covNext (i : Fin m) : i ∈ T0 ∨ next i ∈ T0 := by
    refine (cov i).imp_right ?_
    rintro ⟨j,hj,eq⟩
    have e : j = next i := Fin.ext (eq.trans (Pairednext_mod pos i).symm)
    exact e ▸ hj
  have covOut (a : Fin (m + l)) : a ∈ T ∨ f a ∈ T := by
    induction a using Fin.addCases with
    | left i =>
      change inc i ∈ T ∨ f (inc i) ∈ T
      rw [fc]
      exact (covNext i).imp (Finset.mem_map_of_mem _) (Finset.mem_map_of_mem _)
    | right x =>
      rw [fl]
      exact Or.inr (Finset.mem_map_of_mem _ (attached x))
  have covers (a b) (h : A a b = true) : a ∈ T ∨ b ∈ T := by
    rcases (arc a b).mp h with rfl | e
    · exact covOut a
    · subst a
      exact (covOut b).symm
  have minimal (U : Finset (Fin (m+l)))
      (hU : ∀ a ∈ J, ∀ b ∈ J, A a b = true → a ∈ U ∨ b ∈ U) : T.card ≤ U.card := by
    let V := Finset.univ.filter (fun i : Fin m => inc i ∈ U)
    have hV (i : Fin m) : i ∈ V ∨ next i ∈ V := by
      have cut := hU _ (inside i) _ (inside (next i)) ((arc _ _).2 (Or.inl (fc i)))
      simpa only [V,Finset.mem_filter,Finset.mem_univ,true_and] using cut
    have lo := pos_cover_lower pos V hV
    have sub : V.map inc ⊆ U := by
      intro a ha
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp ha
      exact (Finset.mem_filter.mp hi).2
    have boundV := Finset.card_le_card sub
    rw [Finset.card_map] at boundV
    omega
  have coreEdges := directedEdgeCard f J (fun a _ => lands a) period A arc
  have totalEdges : (Finset.univ.filter (fun e : Fin (m+l) × Fin (m+l) =>
      e.1 < e.2 ∧ A e.1 e.2 = true)).card = m+l := by
    simpa only [Finset.mem_univ,true_and,Finset.card_fin] using
      directedEdgeCard f Finset.univ (fun _ _ => Finset.mem_univ _) period A arc
  have entry (i j : Fin m) : A (inc i) (inc j) =
      decide (PairedposPerm pos i = j ∨ PairedposPerm pos j = i) := by
    simp only [A,fc,inc.injective.eq_iff]
    rfl
  have transfer := pendantTransfer (m+l) A J T f sym diag
    (fun a _ => ⟨f a,lands a,outward a⟩) (fun a _ => outward a) edgeClass covers minimal (by
      intro C hC one two
      obtain ⟨D,hD,sz,ev⟩ := restrictInputs m l C hC
      have h1 (i : Fin m) : D.eval (List.ofFn fun a : Fin m => decide (a = i)) = false := by
        have eq := ev {i.val} (by simp)
        change D.eval (pruneInput m {i.val}) = C.eval (pruneInput (m+l) {(inc i).val}) at eq
        rw [pruneSingle,pruneSingle,one] at eq
        exact eq
      have h2 (i j : Fin m) (hij : i ≠ j) :
          D.eval (List.ofFn fun a : Fin m => decide (a = i ∨ a = j)) =
            decide (PairedposPerm pos i = j ∨ PairedposPerm pos j = i) := by
        have eq := ev {i.val,j.val} (by simp [i.isLt,j.isLt])
        change D.eval (pruneInput m {i.val,j.val}) = C.eval (pruneInput (m+l) {(inc i).val,(inc j).val}) at eq
        rw [prunePair,prunePair,two _ _ (fun h => hij (inc.injective h))] at eq
        simpa only [inside,decide_true,Bool.and_true,entry] using eq
      obtain ⟨U,hU,hbound⟩ := permLower m (PairedposPerm pos) (fun i => (pos_periods hm h4 i).1) D hD h1 h2
      have lo := pos_cover_lower pos U (fun i => hU i (pos_periods hm h4 i).2.2)
      rw [coreEdges,coreSize,coverSize]
      omega) s
  simp only [leafyFormula pos att]
  rw [transfer]
  constructor
  · rintro ⟨U,hU,cost⟩
    have lo := minimal U (fun a _ b _ => hU a b)
    rw [totalEdges] at cost
    omega
  · intro cost
    exact ⟨T,covers,by rw [totalEdges,coverSize]; omega⟩

theorem core :
    ∀ (m l : ℕ) (att : Fin l → Fin m) (T0 : Finset (Fin m)), 3 ≤ m → m ≠ 4 →
      (∀ i : Fin m, i ∈ T0 ∨ ∃ j ∈ T0, j.val = (i.val + 1) % m) → 2 * T0.card ≤ m + 1 →
      (∀ x, att x ∈ T0) →
      ∀ c : ℕ, ((∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ c ∧
          (∀ a : Fin (m + l), C.eval (List.ofFn fun i : Fin (m + l) => decide (i = a)) = false) ∧
          (∀ a b : Fin (m + l), a ≠ b → C.eval (List.ofFn fun i : Fin (m + l) => decide (i = a ∨ i = b)) =
            decide ((a.val < m ∧ b.val < m ∧ (b.val = (a.val + 1) % m ∨ a.val = (b.val + 1) % m)) ∨
              (∃ x : Fin l, a.val = m + x.val ∧ b.val = (att x).val) ∨
              (∃ x : Fin l, b.val = m + x.val ∧ a.val = (att x).val)))) ↔
        m + l + T0.card ≤ c + 1) :=
  leafyCycle

end Test

theorem evenCard (k : ℕ) :
    (Finset.univ.filter (fun i : Fin k => i.val % 2 = 0)).card = (k + 1) / 2 := by
  have h1 : ((Finset.univ.filter (fun i : Fin k => i.val % 2 = 0)).map Fin.valEmbedding) =
      (Finset.range k).filter (fun i => i % 2 = 0) := by
    ext i
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range,
      Fin.valEmbedding_apply]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a.isLt, ha⟩
    · rintro ⟨hi, he⟩
      exact ⟨⟨i, hi⟩, he, rfl⟩
  have h2 : ∀ m : ℕ, ((Finset.range m).filter (fun i => i % 2 = 0)).card = (m + 1) / 2 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Finset.range_add_one, Finset.filter_insert]
      by_cases hm : m % 2 = 0
      · simp only [hm, ↓reduceIte]
        rw [Finset.card_insert_of_notMem (by simp), ih]
        omega
      · simp only [hm, ↓reduceIte]
        rw [ih]
        omega
  rw [← Finset.card_map Fin.valEmbedding, h1, h2]

theorem bridge (k l : ℕ) (p : Fin (k + l) → ℕ) (adj : Fin (k + l) → Fin (k + l) → Bool)
    (hk : 3 ≤ k) (hk4 : k ≠ 4)
    (hp : ∀ a : Fin (k + l), k ≤ a.val → p a < k ∧ p a % 2 = 0)
    (hadj : ∀ u v : Fin (k + l), adj u v = decide ((u.val < k ∧ v.val < k ∧ (v.val = (u.val + 1) % k ∨ u.val = (v.val + 1) % k)) ∨
      (k ≤ u.val ∧ v.val = p u) ∨ (k ≤ v.val ∧ u.val = p v))) :
    (∀ c : ℕ,
      (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ c ∧
        (∀ a : Fin (k + l), C.eval (List.ofFn fun i : Fin (k + l) => decide (i = a)) = false) ∧
        (∀ a b : Fin (k + l), a ≠ b → C.eval (List.ofFn fun i : Fin (k + l) => decide (i = a ∨ i = b)) = adj a b)) ↔
      k + l + (k + 1) / 2 ≤ c + 1) ∧
    (∀ s : ℕ, PEqualNP.Represents.RepSizeAtMost (fun u v : Fin (k + l) => adj u v) s ↔ 2 * (k + l) + (k + 1) / 2 ≤ s + 1) := by
  have hlt : ∀ x : Fin l, k + x.val < k + l := fun x => by have := x.isLt; omega
  let att : Fin l → Fin k := fun x => ⟨p ⟨k + x.val, hlt x⟩, (hp ⟨k + x.val, hlt x⟩ (Nat.le_add_right k x.val)).1⟩
  let T0 : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => i.val % 2 = 0)
  have hcard : T0.card = (k + 1) / 2 := evenCard k
  have hcov : ∀ i : Fin k, i ∈ T0 ∨ ∃ j ∈ T0, j.val = (i.val + 1) % k := by
    intro i
    by_cases hi : i.val % 2 = 0
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
    · right
      have hpos : 0 < k := by omega
      refine ⟨⟨(i.val + 1) % k, Nat.mod_lt _ hpos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      show (i.val + 1) % k % 2 = 0
      rcases Nat.lt_or_ge (i.val + 1) k with h | h
      · rw [Nat.mod_eq_of_lt h]
        omega
      · have hik : i.val + 1 = k := by have := i.isLt; omega
        rw [hik, Nat.mod_self]
  have hsmall : 2 * T0.card ≤ k + 1 := by rw [hcard]; omega
  have hatt : ∀ x, att x ∈ T0 := fun x =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hp ⟨k + x.val, hlt x⟩ (Nat.le_add_right k x.val)).2⟩
  have hleaf : ∀ u v : Fin (k + l), (k ≤ u.val ∧ v.val = p u) ↔
      ∃ x : Fin l, u.val = k + x.val ∧ v.val = (att x).val := by
    intro u v
    constructor
    · rintro ⟨hu, hv⟩
      have hx : u.val - k < l := by have := u.isLt; omega
      have hu2 : u.val = k + (u.val - k) := by omega
      have he : (⟨k + (u.val - k), hlt ⟨u.val - k, hx⟩⟩ : Fin (k + l)) = u := Fin.ext hu2.symm
      refine ⟨⟨u.val - k, hx⟩, hu2, ?_⟩
      show v.val = p ⟨k + (u.val - k), hlt ⟨u.val - k, hx⟩⟩
      rw [he]
      exact hv
    · rintro ⟨x, hu, hv⟩
      have he : (⟨k + x.val, hlt x⟩ : Fin (k + l)) = u := Fin.ext hu.symm
      refine ⟨by omega, ?_⟩
      have hv2 : v.val = p ⟨k + x.val, hlt x⟩ := hv
      rw [he] at hv2
      exact hv2
  have hA : adj = fun u v : Fin (k + l) => decide (
      (u.val < k ∧ v.val < k ∧ (v.val = (u.val + 1) % k ∨ u.val = (v.val + 1) % k)) ∨
      (∃ x : Fin l, u.val = k + x.val ∧ v.val = (att x).val) ∨
      (∃ x : Fin l, v.val = k + x.val ∧ u.val = (att x).val)) := by
    funext u v
    rw [hadj u v]
    exact decide_eq_decide.mpr (or_congr Iff.rfl (or_congr (hleaf u v) (hleaf v u)))
  subst hA
  refine ⟨fun c => ?_, fun s => ?_⟩
  · have h := Test.core k l att T0 hk hk4 hcov hsmall hatt c
    rw [hcard] at h
    exact h
  · have h := Table.core k l att T0 hk hk4 hcov hsmall hatt s
    rw [hcard] at h
    exact h.trans (by omega)

end PEqualNP.Outside.L_meta_171404

theorem PEqualNP.Outside.L_meta_171404 :
    ∀ (k n : ℕ) (p : Fin n → ℕ) (adj : Fin n → Fin n → Bool), 3 ≤ k → k ≠ 4 → k ≤ n →
  (∀ a : Fin n, k ≤ a.val → p a < k ∧ p a % 2 = 0) →
  (∀ u v : Fin n, adj u v = decide ((u.val < k ∧ v.val < k ∧ (v.val = (u.val + 1) % k ∨ u.val = (v.val + 1) % k)) ∨
      (k ≤ u.val ∧ v.val = p u) ∨ (k ≤ v.val ∧ u.val = p v))) →
  (∀ c : ℕ,
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ c ∧
      (∀ a : Fin n, C.eval (List.ofFn fun i : Fin n => decide (i = a)) = false) ∧
      (∀ a b : Fin n, a ≠ b → C.eval (List.ofFn fun i : Fin n => decide (i = a ∨ i = b)) = adj a b)) ↔
    n + (k + 1) / 2 ≤ c + 1) ∧
  (∀ s : ℕ, PEqualNP.Represents.RepSizeAtMost (fun u v : Fin n => adj u v) s ↔ 2 * n + (k + 1) / 2 ≤ s + 1) := by
  intro k n p adj hk hk4 hkn hp hadj
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hkn
  exact PEqualNP.Outside.L_meta_171404.bridge k l p adj hk hk4 hp hadj
