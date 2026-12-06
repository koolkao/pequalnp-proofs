import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171421
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def step (w : List Bool) (g : Gate) :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

variable {X : Type} {n : ℕ} (v : X → Fin n → Bool)
private def vals (gs : List Gate) (x : X) := gs.foldl step (List.ofFn (v x))
private lemma val_len (gs : List Gate) (x : X) : (vals v gs x).length = n + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [vals]
  | append_singleton gs g ih => simpa [vals, List.foldl_append, step, ← Nat.add_assoc] using (congrArg (fun k : ℕ => k + 1) ih)

private def Has (gs : List Gate) (f : X → Bool) :=
  ∃ i < n + gs.length, ∀ x, (vals v gs x).getD i false = f x

private lemma keep {gs : List Gate} {f} (hf : Has v gs f) (more : List Gate) :
    Has v (gs ++ more) f := by
  obtain ⟨i, hi, he⟩ := hf
  refine ⟨i, by simp; omega, fun x => ?_⟩
  induction more using List.reverseRecOn with
  | nil => simpa using he x
  | append_singleton more g ih =>
    have hh : i < (vals v (gs ++ more) x).length := by rw [val_len]; simp; omega
    rw [← List.append_assoc]
    simp only [vals, List.foldl_append, List.foldl_cons, List.foldl_nil, step] at ⊢
    simp only [vals, List.foldl_append] at hh ih
    simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left hh] using ih

private def invs (gs : List Gate) := (gs.filter fun g => g.op.eval [true] = false).length
private def good (gs : List Gate) := FanInTwo ⟨gs, 0⟩
private def Build (gs : List Gate) (a b : ℕ) (P : List Gate → Prop) :=
  ∃ ds : List Gate, ds.length ≤ a ∧ invs ds ≤ b ∧ good ds ∧ P (gs ++ ds)

private lemma pureB {gs : List Gate} {P : List Gate → Prop} {a b} (hp : P gs) : Build gs a b P :=
  ⟨[], by simp, by simp [invs], by simp [good, FanInTwo], by simpa using hp⟩

private lemma bindB {gs a b c d A B} {P Q : List Gate → Prop} (h : Build gs a b P)
    (k : ∀ ds, P (gs ++ ds) → Build (gs ++ ds) c d Q)
    (ha : a + c ≤ A) (hb : b + d ≤ B) : Build gs A B Q := by
  obtain ⟨ds, h1,h2,h3,h4⟩ := h
  obtain ⟨es, j1,j2,j3,j4⟩ := k ds h4
  refine ⟨ds ++ es, by simp; omega, ?_, ?_, by simpa [List.append_assoc] using j4⟩
  · simp only [invs, List.filter_append, List.length_append] at *
    omega
  · intro g hg
    rcases List.mem_append.mp hg with h | h
    · exact h3 g h
    · exact j3 g h

private lemma one {gs : List Gate} (op : GateOp) (l : List ℕ)
    (hop : op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) (hl : l.length ≤ 2)
    (b : ℕ) (hb : invs [⟨op,l⟩] ≤ b) :
    Build gs 1 b (fun ts => Has v ts (fun x => op.eval (l.map fun i => (vals v gs x).getD i false))) := by
  refine ⟨[⟨op,l⟩], by simp, hb, ?_, n + gs.length, by simp, fun x => ?_⟩
  · intro g hg
    have : g = ⟨op,l⟩ := by simpa using hg
    subst g
    exact ⟨hop, hl⟩
  · rw [← val_len v gs x]
    simp [vals, List.foldl_append, step, List.getD_eq_getElem?_getD]

private lemma adjust {gs a b c d} {P Q : List Gate → Prop} (h : Build gs a b P)
    (k : ∀ ds, P (gs ++ ds) → Q (gs ++ ds)) (ha : a ≤ c := by omega)
    (hb : b ≤ d := by omega) : Build gs c d Q := by
  obtain ⟨ds,h1,h2,h3,h4⟩ := h
  exact ⟨ds, by omega, by omega, h3, k ds h4⟩

private lemma binary {gs f g} (hf : Has v gs f) (hg : Has v gs g) (o : Bool) :
    Build gs 1 0 (fun ts => Has v ts (fun x => if o then f x || g x else f x && g x)) := by
  obtain ⟨i,_,hi⟩ := hf
  obtain ⟨j,_,hj⟩ := hg
  cases o
  · apply adjust (one v (gs := gs) .and [i,j] (by simp) (by simp) 0 (by rfl))
    intro ds h
    simp only [List.map_cons, List.map_nil, hi, hj] at h
    simpa [GateOp.eval] using h
  · apply adjust (one v (gs := gs) .or [i,j] (by simp) (by simp) 0 (by rfl))
    intro ds h
    simp only [List.map_cons, List.map_nil, hi, hj] at h
    simpa [GateOp.eval] using h

private lemma neg {gs f} (hf : Has v gs f) :
    Build gs 1 1 (fun ts => Has v ts (fun x => !f x)) := by
  obtain ⟨i,_,hi⟩ := hf
  apply adjust (one v (gs := gs) .not [i] (by simp) (by simp) 1 (by rfl))
  intro ds h
  simp only [List.map_cons, List.map_nil, hi] at h
  simpa [GateOp.eval] using h

private lemma batch {gs : List Gate} (l : List Y) (F : Y → X → Bool) {a b}
    (make : ∀ ds i, i ∈ l → Build (gs ++ ds) a b (fun ts => Has v ts (F i))) :
    Build gs (l.length * a) (l.length * b) (fun ts => ∀ i ∈ l, Has v ts (F i)) := by
  induction l with
  | nil => exact pureB (by simp)
  | cons i l ih =>
    apply bindB (c := a) (d := b) (ih (fun ds j hj => make ds j (by simp [hj]))) _ (by simp [Nat.succ_mul]) (by simp [Nat.succ_mul])
    intro ds h
    apply adjust (make ds i (by simp))
    intro es j k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact j
    · exact keep v (h k hk) es

private lemma allFin {gs : List Gate} (m : ℕ) (F : Fin m → X → Bool) {a b}
    (make : ∀ ds i, Build (gs ++ ds) a b (fun ts => Has v ts (F i))) :
    Build gs (m*a) (m*b) (fun ts => ∀ i, Has v ts (F i)) := by
  simpa using batch v (List.finRange m) F (fun ds i _ => make ds i)

private lemma twoStep {gs f g h} (hf : Has v gs f) (hg : Has v gs g) (hh : Has v gs h) :
    Build gs 2 0 (fun ts => Has v ts (fun x => (f x && g x) || h x)) := by
  apply bindB (c := 1) (d := 0) (binary v hf hg false) _ (by decide) (by decide)
  intro ds hfg
  exact binary v hfg (keep v hh ds) true

private lemma inputH (gs : List Gate) (i : Fin n) : Has v gs (fun x => v x i) := by
  have h : Has v [] (fun x => v x i) := by
    refine ⟨i, by simp, fun x => ?_⟩
    simp [vals, List.getD_eq_getElem?_getD, i.isLt]
  simpa using keep v h gs


private def weight (l : List (X → Bool)) (x : X) := (l.map (fun f => f x)).count true
private def table (gs : List Gate) (l : List (X → Bool)) (d : ℕ) := ∀ j : ℕ, 1 ≤ j → j ≤ d →
  Has v gs (fun x => decide (j ≤ weight l x))

private theorem bump {gs : List Gate} (f : X → Bool) (hf : Has v gs f) (l : List (X → Bool)) (d : ℕ)
    (ht : table v gs l (d+1)) :
    Build gs (2*d+1) 0 (fun ts => table v ts (f::l) (d+1)) := by
  let F (j : Fin d) (x : X) := decide (j.val+2 ≤ weight (f::l) x)
  have h1 := allFin v d F (gs := gs) (a := 2) (b := 0) (by
    intro ds i
    apply adjust (twoStep v (keep v hf ds) (keep v (ht (i.val+1) (by omega) (by have := i.isLt; omega)) ds)
      (keep v (ht (i.val+2) (by omega) (by have := i.isLt; omega)) ds))
    intro es h
    convert h using 2 with x
    change decide (i.val+2 ≤ weight (f::l) x) = _
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    cases hx : f x <;> simp [weight,hx]; omega)
  apply bindB (c := 1) (d := 0) h1 _ (by omega) (by omega)
  intro ds h
  apply adjust (binary v (keep v hf ds) (keep v (ht 1 (by decide) (by omega)) ds) true)
  intro es hj j hlow hhigh
  by_cases he : j = 1
  · subst j
    convert hj using 2 with x
    cases hx : f x <;> simp [weight,hx]
  · let i : Fin d := ⟨j-2,by omega⟩
    have hi : i.val+2=j := by dsimp [i]; omega
    simpa [F,hi] using keep v (h i) es

private theorem sortAll {gs : List Gate} (l : List (X → Bool)) (hL : ∀ f ∈ l, Has v gs f) :
    Build gs (l.length*(l.length-1)) 0 (fun ts => table v ts l l.length) := by
  induction l with
  | nil => exact pureB (by intro j h h'; simp at h'; omega)
  | cons f l ih =>
    cases l with
    | nil =>
      apply pureB
      intro j h h'
      have he : j=1 := by simp at h'; omega
      subst j
      convert hL f (by simp) using 2 with x
      cases hx : f x <;> simp [weight,hx]
    | cons g l =>
      let L := g::l
      have hf := hL f (by simp)
      apply bindB (c := 2*l.length+2) (d := 0) (ih (fun h hh => hL h (List.mem_cons_of_mem _ hh))) _
        (by simp [Nat.add_mul,Nat.mul_add]; omega) (by decide)
      intro ds ht
      apply bindB (c := 1) (d := 0) (bump v f (keep v hf ds) L l.length ht) _ (by omega) (by decide)
      intro es ht'
      apply adjust (binary v (keep v (keep v hf ds) es) (keep v (ht L.length (by simp [L]) (by rfl)) es) false)
      intro rs h j hlo hhi
      by_cases hj : j ≤ L.length
      · exact keep v (ht' j hlo hj) rs
      · have he : j = L.length+1 := by change j ≤ L.length+1 at hhi; omega
        subst j
        convert h using 2 with x
        have hlen : weight L x ≤ L.length := by simpa [weight] using (List.count_le_length (a := true) (l := L.map (fun f => f x)))
        change decide (L.length+1 ≤ weight (f::L) x) = _
        apply Bool.eq_iff_iff.mpr
        cases hx : f x <;> simp [L,weight,hx] at hlen ⊢; omega

private theorem sortMore {gs : List Gate} (l r : List (X → Bool)) (d : ℕ)
    (ht : table v gs l (d+1)) (hr : ∀ f ∈ r, Has v gs f) :
    Build gs (r.length*(2*d+1)) 0 (fun ts => table v ts (r++l) (d+1)) := by
  induction r with
  | nil => exact pureB (by simpa using ht)
  | cons f r ih =>
    apply bindB (c := 2*d+1) (d := 0) (ih (fun g hg => hr g (by simp [hg]))) _
      (by simp [Nat.add_mul]) (by decide)
    intro ds h
    exact bump v f (keep v (hr f (by simp)) ds) _ _ h

private theorem capped {gs : List Gate} (l : List (X → Bool)) (d : ℕ) (hd : d+1 ≤ l.length)
    (hL : ∀ f ∈ l, Has v gs f) :
    Build gs ((d+1)*d + (l.length-(d+1))*(2*d+1)) 0 (fun ts => table v ts l (d+1)) := by
  let r := l.take (l.length-(d+1))
  let s := l.drop (l.length-(d+1))
  have he : r++s=l := List.take_append_drop ..
  have hs : s.length=d+1 := by simp [s]; omega
  have hr : r.length=l.length-(d+1) := by simp [r]
  have h' := sortAll v s (gs := gs) (fun f hf => hL f (he ▸ List.mem_append_right r hf))
  apply bindB (c := r.length*(2*d+1)) (d := 0) h' _ (by rw [hs,hr]; simp) (by decide)
  intro ds h
  rw [hs] at h
  simpa only [he] using sortMore v s r d h (fun f hf => keep v (hL f (he ▸ List.mem_append_left s hf)) ds)

private theorem monoZero {gs : List Gate} (hg : good gs) (hn : invs gs = 0) : Monotone2 ⟨gs,0⟩ := by
  intro g h
  obtain ⟨hop,hl⟩ := hg g h
  refine ⟨?_,hl⟩
  rcases hop with h'|h'|h'
  · exact Or.inl h'
  · exact Or.inr h'
  · change g.op = .not at h'
    have hm : g ∈ gs.filter (fun q => q.op.eval [true] = false) := List.mem_filter.mpr ⟨h,by simp [h',GateOp.eval]⟩
    have he : gs.filter (fun q => q.op.eval [true] = false) = [] := List.length_eq_zero_iff.mp hn
    rw [he] at hm
    contradiction

private def run (gs : List Gate) (w : List Bool) :=
  gs.foldl (fun s g => s ++ [g.op.eval (g.inputs.map (fun j => s.getD j false))]) w

private def ok (gs : List Gate) :=
  ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set _) ∧ g.inputs.length ≤ 2

private theorem okAppend {gs hs : List Gate} (hg : ok gs) (hh : ok hs) : ok (gs ++ hs) := by
  intro g h
  rcases List.mem_append.mp h with h | h
  · exact hg g h
  · exact hh g h

private theorem runAppend (gs hs : List Gate) (w : List Bool) :
    run (gs ++ hs) w = run hs (run gs w) := by simp [run]

private theorem runLength (gs : List Gate) (w : List Bool) :
    (run gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [run]
  | cons g gs ih =>
    change (run gs (w ++ [_])).length = _
    rw [ih]
    simp
    omega

private theorem runOld (gs : List Gate) (w : List Bool) {j : ℕ} (hj : j < w.length) :
    (run gs w).getD j false = w.getD j false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (run gs (w ++ [_])).getD j false = _
    rw [ih (w ++ [_]) (by simp; omega)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]

private def oldIndex (a j : ℕ) := if j < a then j else a + 1

private theorem readKeep (w : List Bool) (b : Bool) (j : ℕ) :
    (w ++ [b]).getD (oldIndex w.length j) false = w.getD j false := by
  by_cases h : j < w.length
  · simp [oldIndex, h, List.getD_eq_getElem?_getD, List.getElem?_append_left]
  · rw [List.getD_eq_default w _ (by omega)]
    apply List.getD_eq_default
    simp [oldIndex, h]

private theorem readNew (w : List Bool) (b : Bool) :
    (w ++ [b]).getD w.length false = b := by
  simp [List.getD_eq_getElem?_getD]

private theorem readOther (w : List Bool) (b : Bool) (j : ℕ) (hj : j ≠ w.length) :
    (w ++ [b]).getD j false = w.getD j false := by
  by_cases h : j < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left, h]
  · rw [List.getD_eq_default w _ (by omega), List.getD_eq_default]
    simp
    omega

private theorem simulate {α : Type} (gs : List Gate) (hg : ok gs)
    (a b out : ℕ) (f : ℕ → ℕ) (x y : α → List Bool)
    (hx : ∀ z, (x z).length = a) (hy : ∀ z, (y z).length = b)
    (hf : ∀ z j, (y z).getD (f j) false = (x z).getD j false) :
    ∃ hs : List Gate, ∃ k : ℕ, ok hs ∧ hs.length = gs.length ∧
      ∀ z, (run hs (y z)).getD k false = (run gs (x z)).getD out false := by
  induction gs generalizing a b f x y with
  | nil => exact ⟨[], f out, by simp [ok], rfl, fun z => hf z out⟩
  | cons g gs ih =>
    let q : Gate := ⟨g.op, g.inputs.map f⟩
    let val (z : α) := g.op.eval (g.inputs.map (fun j => (x z).getD j false))
    have hval (z : α) : q.op.eval (q.inputs.map (fun j => (y z).getD j false)) = val z := by
      simp only [q, val, List.map_map, Function.comp_def, hf]
    let f' (j : ℕ) := if j = a then b else oldIndex b (f j)
    have hf' (z : α) (j : ℕ) :
        (y z ++ [val z]).getD (f' j) false = (x z ++ [val z]).getD j false := by
      by_cases hj : j = a
      · simp only [f', hj, ↓reduceIte, ← hx z, ← hy z, readNew]
      · rw [show f' j = oldIndex b (f j) by simp [f', hj], ← hy z, readKeep,
          readOther _ _ _ (by simpa [hx] using hj), hf]
    obtain ⟨hs, k, hm, hl, he⟩ := ih (fun p hp => hg p (by simp [hp])) (a+1) (b+1) f'
      (fun z => x z ++ [val z]) (fun z => y z ++ [val z]) (by simp [hx]) (by simp [hy]) hf'
    refine ⟨q :: hs, k, ?_, by simp [hl], ?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · simpa [q] using hg g (by simp)
      · exact hm p hp
    · intro z
      change (run hs (y z ++ [q.op.eval _])).getD k false = (run gs (x z ++ [val z])).getD out false
      rw [hval, he]

private abbrev Vec (m : ℕ) := Fin m → Bool
private def cnt {m : ℕ} (x : Vec m) := (List.ofFn x).count true
private def hint {m : ℕ} (x : Vec m) (j : Fin m) := decide (cnt x ≤ j.val)
private def hin {m : ℕ} (x : Vec m) := Fin.append x (hint x)
private def HOk {m : ℕ} (F : Vec m → Bool) (C : Circuit) :=
  Monotone2 C ∧ ∀ x, C.eval (List.ofFn x ++ List.ofFn (hint x)) = F x
private def GOk {m : ℕ} (F : Vec m → Bool) (C : Circuit) :=
  FanInTwo C ∧ ∀ x, C.eval (List.ofFn x) = F x
private def LOk {m : ℕ} (p : ℕ) (F : Vec m → Bool) (C : Circuit) :=
  Monotone2 C ∧ ∀ x (y : Vec p), (List.ofFn x ++ List.ofFn y).count true = m →
    C.eval (List.ofFn x ++ List.ofFn y) = F x
private def TOk (m p : ℕ) (D : Circuit) :=
  Monotone2 D ∧ ∃ w : Fin m → ℕ, ∀ (y : Vec p) (j : Fin m),
    (D.wires (List.ofFn y)).getD (w j) false = decide (j.val+1 ≤ cnt y)

private theorem of_append {m p : ℕ} (x : Vec m) (y : Vec p) :
    List.ofFn (Fin.append x y) = List.ofFn x ++ List.ofFn y := by
  simp

private theorem monoFit {gs : List Gate} (h : ok gs) : good gs := by
  intro g hg
  obtain ⟨hop,hl⟩ := h g hg
  refine ⟨?_,hl⟩
  rcases hop with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

private def Reads (y : X → List Bool) (f : X → Bool) := ∃ i : ℕ, ∀ x, (y x).getD i false = f x

private theorem reads_idx {m : ℕ} (a : X → Vec m) (y : X → List Bool) (s : ℕ) (hy : ∀ x, (y x).length = s)
    (h : ∀ i, Reads y (fun x => a x i)) (j : ℕ) : Reads y (fun x => (List.ofFn (a x)).getD j false) := by
  by_cases hj : j < m
  · simpa [List.getD_eq_getElem?_getD,hj] using h ⟨j,hj⟩
  · refine ⟨s,fun x => ?_⟩
    change (y x).getD s false = (List.ofFn (a x)).getD j false
    rw [List.getD_eq_default _ _ (by rw [hy]),List.getD_eq_default _ _ (by simp; omega)]

private theorem reads_append {m p : ℕ} (a : X → Vec m) (b : X → Vec p) (y : X → List Bool) (s : ℕ)
    (hy : ∀ x, (y x).length = s) (h : ∀ i, Reads y (fun x => a x i)) (h' : ∀ i, Reads y (fun x => b x i)) (j : ℕ) :
    Reads y (fun x => (List.ofFn (a x) ++ List.ofFn (b x)).getD j false) := by
  by_cases hj : j < m
  · simpa [List.getD_eq_getElem?_getD,List.getElem?_append,hj] using h ⟨j,hj⟩
  · simpa [List.getD_eq_getElem?_getD,List.getElem?_append,hj] using reads_idx b y s hy h' (j-m)

private theorem fromHint {m : ℕ} {F : Vec m → Bool} (A : Circuit) (hA : HOk F A) :
    ∃ G, GOk F G ∧ G.size ≤ A.size + m^2 := by
  let l := (List.finRange m).map (fun i => fun x : Vec m => x i)
  have hl : l.length = m := by simp [l]
  have hw (x : Vec m) : weight l x = cnt x := by simp [weight,l,cnt,Function.comp_def,List.map_map,List.ofFn_eq_map]
  obtain ⟨ds,hd,_,hg,ht⟩ := sortAll id l (gs := []) (by
    intro f hf
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hf
    exact inputH id [] i)
  simp only [List.nil_append,hl] at hd ht
  obtain ⟨es,he,_,hg',hh⟩ := allFin id m (fun i x => hint x i) (gs := ds) (a := 1) (b := 1) (by
    intro rs i
    apply adjust (neg id (keep id (ht (i.val+1) (by omega) i.isLt) rs))
    intro ts ht'
    convert ht' using 2 with x
    change decide (cnt x ≤ i.val) = !decide (i.val+1 ≤ weight l x)
    apply Bool.eq_iff_iff.mpr
    simp [hw])
  let y := vals (id : Vec m → Vec m) (ds++es)
  have hy (x : Vec m) : (y x).length = m+(ds++es).length := val_len .. 
  have hr (j : ℕ) := reads_append (id : Vec m → Vec m) hint y _ hy
    (fun i => by obtain ⟨o,_,h⟩ := inputH (id : Vec m → Vec m) (ds++es) i; exact ⟨o,h⟩)
    (fun i => by obtain ⟨o,_,h⟩ := hh i; exact ⟨o,h⟩) j
  choose f hf using hr
  obtain ⟨rs,o,hg'',hs,hval⟩ := simulate A.gates hA.1 (m+m) _ A.output f _ y (by simp) hy (fun x j => hf j x)
  refine ⟨⟨(ds++es)++rs,o⟩,⟨?_,?_⟩,?_⟩
  · intro g h
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · exact hg g h
      · exact hg' g h
    · exact monoFit hg'' g h
  · intro x
    change (run ((ds++es)++rs) (List.ofFn x)).getD o false = _
    rw [runAppend]
    exact (hval x).trans (hA.2 x)
  · simp only [Circuit.size,List.length_append,hs]
    simp only [Nat.mul_one] at he
    cases m with
    | zero => simp_all
    | succ m => simp [Nat.add_mul,Nat.mul_add,pow_two] at *; omega

private theorem hint_weight {m : ℕ} (x : Vec m) : cnt (hint x) = m-cnt x := by
  rw [cnt,List.count_ofFn]
  by_cases h : cnt x < m
  · have he : (Finset.univ.filter (fun i : Fin m => hint x i = true)) = Finset.Ici (⟨cnt x,h⟩ : Fin m) := by
      ext i
      simp [hint,Fin.le_def]
    rw [he,Fin.card_Ici]
  · have he (i : Fin m) : ¬cnt x ≤ i.val := by have := i.isLt; omega
    simp [hint,he,Nat.sub_eq_zero_of_le (by omega : m ≤ cnt x)]

private theorem toHint {m p : ℕ} (hp : m ≤ p) {F : Vec m → Bool} (C : Circuit) (hC : LOk p F C) :
    ∃ A, HOk F A ∧ A.size ≤ C.size := by
  let b (x : Vec m) (i : Fin p) := if h : i.val < m then hint x ⟨i.val,h⟩ else false
  let y (x : Vec m) := List.ofFn x ++ List.ofFn (hint x)
  have hy x : (y x).length=m+m := by simp [y]
  have hr (j : ℕ) := reads_append (id : Vec m → Vec m) b y _ hy (fun i => ⟨i.val,by
    intro x; simp [y,List.getD_eq_getElem?_getD,List.getElem?_append,i.isLt]⟩) (fun i => by
      by_cases hi : i.val < m
      · exact ⟨m+i.val,by intro x; simp [y,b,hi,List.getD_eq_getElem?_getD]⟩
      · exact ⟨m+m,by intro x; rw [List.getD_eq_default _ _ (by rw [hy])]; simp [b,hi]⟩) j
  choose f hf using hr
  obtain ⟨gs,o,hg,hs,hval⟩ := simulate C.gates hC.1 (m+p) _ C.output f _ y (by simp) hy (fun x j => hf j x)
  refine ⟨⟨gs,o⟩,⟨hg,?_⟩,hs.le⟩
  intro x
  apply (hval x).trans
  apply hC.2
  have he : List.ofFn (b x) = List.ofFn (hint x) ++ List.replicate (p-m) false := by
    apply List.ext_getElem
    · simp; omega
    · intro i hi _
      simp only [List.getElem_ofFn,List.getElem_append,List.length_ofFn,b]
      split <;> simp
  rw [he,List.count_append,List.count_append]
  have hh := hint_weight x
  have hc : cnt x ≤ m := by simpa [cnt] using (List.count_le_length (a := true) (l := List.ofFn x))
  change cnt x + (cnt (hint x) + _) = m
  rw [hh]
  simp [List.count_replicate]; omega


private def shiftGate (m : ℕ) (g : Gate) : Gate := ⟨g.op,g.inputs.map (m+·)⟩

private theorem shiftRun (a b : List Bool) (gs : List Gate) :
    run (gs.map (shiftGate a.length)) (a++b) = a++run gs b := by
  induction gs generalizing b with
  | nil => rfl
  | cons g gs ih =>
    have he : (g.inputs.map (a.length+·)).map (fun j => (a++b).getD j false) = g.inputs.map (fun j => b.getD j false) := by
      simp [List.map_map,Function.comp_def,List.getD_eq_getElem?_getD,List.getElem?_append]
    change run (gs.map _) ((a++b)++[g.op.eval _]) = _
    simp only [shiftGate] at ⊢
    rw [he,List.append_assoc,ih]
    rfl

private theorem toLevel {m p : ℕ} {F : Vec m → Bool} (A D : Circuit) (hA : HOk F A) (hD : TOk m p D) :
    ∃ C, LOk p F C ∧ C.size ≤ A.size+D.size := by
  obtain ⟨hd,w,hw⟩ := hD
  let X' := {z : Vec m × Vec p // cnt z.1 + cnt z.2 = m}
  let a (z : X') := z.val.1
  let b (z : X') := z.val.2
  let y (z : X') := List.ofFn (a z) ++ D.wires (List.ofFn (b z))
  have hy z : (y z).length = m+(p+D.size) := by change (List.ofFn (a z) ++ run D.gates (List.ofFn (b z))).length = _; simp [runLength,Circuit.size]
  have hr (j : ℕ) := reads_append a (fun z => hint (a z)) y _ hy (fun i => ⟨i.val,by
    intro z; simp [y,List.getD_eq_getElem?_getD,List.getElem?_append,i.isLt]⟩) (fun i => by
      let u : Fin m := ⟨m-(i.val+1),by have := i.isLt; omega⟩
      refine ⟨m+w u,fun z => ?_⟩
      have he : (y z).getD (m+w u) false = (D.wires (List.ofFn (b z))).getD (w u) false := by
        simp [y,List.getD_eq_getElem?_getD,List.getElem?_append]
      rw [he,hw]
      apply Bool.eq_iff_iff.mpr
      simp only [hint,decide_eq_true_eq]
      have hh : cnt (a z) + cnt (b z) = m := z.property
      dsimp [u]; have := i.isLt; omega) j
  choose f hf using hr
  obtain ⟨rs,o,hr',hs,hval⟩ := simulate A.gates hA.1 (m+m) _ A.output f _ y (by simp) hy (fun z j => hf j z)
  refine ⟨⟨D.gates.map (shiftGate m) ++ rs,o⟩,⟨?_,?_⟩,?_⟩
  · intro g hg
    rcases List.mem_append.mp hg with h | h
    · obtain ⟨g,hg0,rfl⟩ := List.mem_map.mp h
      simpa [shiftGate] using hd g hg0
    · exact hr' g h
  · intro x y' hc
    let z : X' := ⟨(x,y'),by simpa only [cnt,List.count_append] using hc⟩
    change (run (_++rs) (List.ofFn x ++ List.ofFn y')).getD o false = _
    have he := shiftRun (List.ofFn x) (List.ofFn y') D.gates
    rw [List.length_ofFn] at he
    rw [runAppend,he]
    exact (hval z).trans (hA.2 x)
  · simp [Circuit.size,hs,Nat.add_comm]

private theorem makeThr {m p : ℕ} (hm : 1 ≤ m) (hp : m ≤ p) :
    ∃ D, TOk m p D ∧ D.size ≤ m*(m-1)+(p-m)*(2*m-1) := by
  let l := (List.finRange p).map (fun i => fun x : Vec p => x i)
  have hl : l.length = p := by simp [l]
  have hw (x : Vec p) : weight l x = cnt x := by simp [weight,l,cnt,List.map_map,Function.comp_def,List.ofFn_eq_map]
  obtain ⟨gs,hs,hn,hg,ht⟩ := capped id l (m-1) (gs := []) (by omega) (by
    intro f hf
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hf
    exact inputH id [] i)
  simp only [List.nil_append] at ht
  have he : m-1+1=m := by omega
  rw [he,hl,show 2*(m-1)+1=2*m-1 by omega] at hs
  rw [he] at ht
  have hh (j : Fin m) := ht (j.val+1) (by omega) j.isLt
  choose w _ h using hh
  exact ⟨⟨gs,0⟩,⟨monoZero hg (by omega),w,fun y j => (h j y).trans (by simp only [hw])⟩,hs⟩


private def soft (gs : List Gate) (f : X → Bool) := Has v gs f ∨ ∃ b, ∀ x, f x = b
private def rails (gs : List Gate) (f : X → Bool) := soft v gs f ∧ soft v gs (fun x => !f x)

private lemma softKeep {gs f} (h : soft v gs f) (ds : List Gate) : soft v (gs++ds) f :=
  h.imp (fun he => keep v he ds) id

private lemma softBin {gs f g} (hf : soft v gs f) (hg : soft v gs g) (o : Bool) :
    Build gs 1 0 (fun ts => soft v ts (fun x => if o then f x || g x else f x && g x)) := by
  rcases hf with h | ⟨b,h⟩
  · rcases hg with h' | ⟨b,h'⟩
    · exact adjust (binary v h h' o) (fun _ hh => Or.inl hh)
    · apply pureB
      cases o <;> cases b <;> simp [h'] <;> first | exact Or.inl h | exact Or.inr ⟨_,fun _ => rfl⟩
  · apply pureB
    cases o <;> cases b <;> simp [h] <;> first | exact hg | exact Or.inr ⟨_,fun _ => rfl⟩

private lemma railsBin {gs f g} (hf : rails v gs f) (hg : rails v gs g) (o : Bool) :
    Build gs 2 0 (fun ts => rails v ts (fun x => if o then f x || g x else f x && g x)) := by
  apply bindB (c := 1) (d := 0) (softBin v hf.1 hg.1 o) _ (by decide) (by decide)
  intro ds h
  apply adjust (softBin v (softKeep v hf.2 ds) (softKeep v hg.2 ds) (!o))
  intro es h'
  exact ⟨softKeep v h es,by cases o <;> simpa [Bool.not_and,Bool.not_or] using h'⟩

private def cost (g : Gate) := if g.op.eval [true] = false then 0 else 2
private theorem gateRail {gs : List Gate} (g : Gate) (hg : g.op ∈ ({GateOp.and,.or,.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (read : ℕ → X → Bool) (hr : ∀ i, rails v gs (read i)) :
    Build gs (cost g) 0 (fun ts => rails v ts (fun x => g.op.eval (g.inputs.map fun i => read i x))) := by
  have cn (b : Bool) : rails v gs (fun _ => b) := ⟨Or.inr ⟨b,fun _ => rfl⟩,Or.inr ⟨!b,fun _ => rfl⟩⟩
  rcases g with ⟨op,l⟩
  obtain ⟨hop,hl⟩ := hg
  change op ∈ _ at hop
  change l.length ≤ 2 at hl
  rcases hop with h|h|h <;> change op = _ at h <;> subst op
  · cases l with
    | nil => exact pureB (cn true)
    | cons i l =>
      cases l with
      | nil => simpa [GateOp.eval,cost] using (pureB (a := 2) (b := 0) (P := fun ts => rails v ts (read i)) (hr i))
      | cons j l =>
        have he : l = [] := by simpa using hl
        subst l
        simpa [GateOp.eval,cost] using railsBin v (hr i) (hr j) false
  · cases l with
    | nil => exact pureB (cn false)
    | cons i l =>
      cases l with
      | nil => simpa [GateOp.eval,cost] using (pureB (a := 2) (b := 0) (P := fun ts => rails v ts (read i)) (hr i))
      | cons j l =>
        have he : l = [] := by simpa using hl
        subst l
        simpa [GateOp.eval,cost] using railsBin v (hr i) (hr j) true
  · apply pureB
    cases l with
    | nil => exact cn true
    | cons i l => exact ⟨(hr i).2,by simpa [GateOp.eval] using (hr i).1⟩

private lemma runRails {m : ℕ} (u : X → Vec m) (gs D : List Gate) (hd : good D)
    (hbit : ∀ i, rails v gs (fun x => u x i)) :
    Build gs (2*(D.length-invs D)) 0 (fun ts => ∀ i : ℕ, rails v ts (fun x => (vals u D x).getD i false)) := by
  induction D using List.reverseRecOn with
  | nil =>
    apply pureB
    intro i
    by_cases hi : i < m
    · simpa [vals,List.getD_eq_getElem?_getD,hi] using hbit ⟨i,hi⟩
    · simp [vals,List.getD_eq_getElem?_getD,hi,rails,soft]
  | append_singleton D g ih =>
    have hD : good D := fun j hj => hd j (List.mem_append_left _ hj)
    have hg := hd g (by simp)
    apply bindB (c := cost g) (d := 0) (ih hD) _ ?_ (by decide)
    · intro ds h
      apply adjust (gateRail v g hg _ h)
      intro es hnew i
      have eqn (x : X) : vals u (D ++ [g]) x = step (vals u D x) g := by simp [vals,List.foldl_append]
      by_cases he : i = m+D.length
      · subst i
        have hh (x : X) : (vals u (D ++ [g]) x).getD (m+D.length) false =
            g.op.eval (g.inputs.map fun i => (vals u D x).getD i false) := by
          rw [eqn, ← val_len u D x]
          simp [step,List.getD_eq_getElem?_getD]
        simpa only [hh] using hnew
      · have hh (x : X) : (vals u (D++[g]) x).getD i false = (vals u D x).getD i false := by
          rw [eqn,step,readOther _ _ _ (by simpa only [val_len] using he)]
        simp only [hh]
        exact ⟨softKeep v (h i).1 es,softKeep v (h i).2 es⟩
    · have hle : invs D ≤ D.length := List.length_filter_le .. 
      unfold invs at *
      by_cases h : g.op.eval [true] = false <;> simp [cost,h,List.filter_append] at hle ⊢; omega

private def other {m : ℕ} (i : Fin m) := ((List.finRange m).erase i).map (fun j => fun x : Vec m => x j)

private lemma other_length {m : ℕ} (i : Fin m) : (other i).length = m-1 := by
  simp [other,List.length_erase_of_mem (show i ∈ List.finRange m by simp)]

private lemma other_count {m : ℕ} (i : Fin m) (x : Vec m) :
    cnt x = weight (other i) x + (if x i then 1 else 0) := by
  have h := ((List.perm_cons_erase (show i ∈ List.finRange m by simp)).map x).count_eq true
  cases hx : x i <;> simpa [cnt,weight,other,List.map_map,Function.comp_def,List.ofFn_eq_map,hx] using h

private theorem disjTerms {gs : List Gate} (q : ℕ) (a b : ℕ → X → Bool) (h0 : Has v gs (b 0))
    (ha : ∀ j, 1 ≤ j → j ≤ q → Has v gs (a j)) (hb : ∀ j, 1 ≤ j → j ≤ q → Has v gs (b j)) :
    Build gs (2*q) 0 (fun ts => Has v ts (fun x => decide (b 0 x = true ∨
      ∃ j ≤ q, 1 ≤ j ∧ a j x = true ∧ b j x = true))) := by
  induction q with
  | zero => apply pureB; simpa using h0
  | succ q ih =>
    apply bindB (c := 2) (d := 0) (ih (fun j hj hj' => ha j hj (by omega)) (fun j hj hj' => hb j hj (by omega))) _
      (by omega) (by decide)
    intro ds h
    apply adjust (twoStep v (keep v (ha (q+1) (by omega) (by omega)) ds) (keep v (hb (q+1) (by omega) (by omega)) ds) h)
    intro es h'
    convert h' using 2 with x
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,Bool.or_eq_true,Bool.and_eq_true]
    constructor
    · rintro (h | ⟨j,hj,hlo,ha',hb'⟩)
      · exact Or.inr (Or.inl h)
      · by_cases he : j=q+1
        · exact Or.inl (he ▸ And.intro ha' hb')
        · exact Or.inr (Or.inr ⟨j,by omega,hlo,ha',hb'⟩)
    · rintro (h | h | ⟨j,hj,hlo,haj,hbj⟩)
      · exact Or.inr ⟨q+1,by omega,by omega,h⟩
      · exact Or.inl h
      · exact Or.inr ⟨j,by omega,hlo,haj,hbj⟩

private lemma negBits {m : ℕ} (hm : 1 ≤ m) :
    Build [] (m^2*(m-1)) 0 (fun ts => ∀ i : Fin m, Has hin ts (fun x => !x i)) := by
  apply adjust (allFin (hin (m := m)) m _ (a := m*(m-1)) (b := 0) ?_) (fun _ h => h)
    (by simp [pow_two,Nat.mul_assoc]) (by simp)
  intro ds i
  let l := other i
  have hl : l.length=m-1 := other_length i
  have hbit (gs : List Gate) (j : Fin m) : Has hin gs (fun x : Vec m => x j) := by
    simpa [hin] using inputH (hin (m := m)) gs (j.castAdd m)
  have hhint (gs : List Gate) (j : Fin m) : Has hin gs (fun x : Vec m => hint x j) := by
    simpa only [hin,Fin.append_right] using inputH (hin (m := m)) gs (Fin.natAdd m j)
  apply bindB (c := 2*(m-1)) (d := 0) (sortAll hin l (gs := []++ds) (by
    intro f hf
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hf
    exact hbit _ j)) _ (by
      rw [hl]; cases m with
      | zero => omega
      | succ m => cases m <;> simp [Nat.mul_add,Nat.add_mul]; omega) (by decide)
  intro rs ht
  rw [hl] at ht
  let a (j : ℕ) (x : Vec m) := decide (j ≤ weight l x)
  let b (j : ℕ) (x : Vec m) := decide (cnt x ≤ j)
  have hh (j : ℕ) (hj : j ≤ m-1) : Has hin ([]++ds++rs) (b j) := hhint _ ⟨j,by omega⟩
  apply adjust (disjTerms hin (m-1) a b (hh 0 (by omega)) ht (fun j _ hj => hh j hj))
  intro es h
  convert h using 2 with x
  apply Bool.eq_iff_iff.mpr
  have hw := other_count i x
  change cnt x = weight l x + _ at hw
  have hlen : weight l x ≤ m-1 := by simpa [weight,← hl] using (List.count_le_length (a := true) (l := l.map (fun f => f x)))
  simp only [a,b,decide_eq_true_eq,Bool.not_eq_true']
  cases hx : x i <;> simp [hx] at hw ⊢
  · by_cases hz : weight l x = 0
    · exact Or.inl (by omega)
    · exact Or.inr ⟨weight l x,hlen,by omega,by omega,by omega⟩
  · constructor
    · omega
    · intro j _ _ _; omega


private theorem fromGeneral {m : ℕ} (hm : 1 ≤ m) {F : Vec m → Bool} (hzero : F (fun _ => false) = false)
    (G : Circuit) (hG : GOk F G) :
    ∃ A, HOk F A ∧ A.size ≤ 2*(G.size-invs G.gates)+m^2*(m-1) := by
  obtain ⟨ds,hs,hn,hg,h⟩ := negBits hm
  simp only [List.nil_append] at h
  obtain ⟨es,he,hn',hg',hR⟩ := runRails (hin (m := m)) id ds G.gates hG.1 (by
    intro i
    refine ⟨Or.inl ?_,Or.inl (h i)⟩
    simpa [hin] using inputH (hin (m := m)) ds (i.castAdd m))
  have heq (x : Vec m) : (vals id G.gates x).getD G.output false = F x := hG.2 x
  have hh := (hR G.output).1
  simp only [heq] at hh
  rcases hh with ⟨o,_,ho⟩ | ⟨b,hb⟩
  · refine ⟨⟨ds++es,o⟩,⟨okAppend (monoZero hg (by omega)) (monoZero hg' (by omega)),?_⟩,?_⟩
    · intro x
      have hv := ho x
      change ((ds++es).foldl step (List.ofFn x ++ List.ofFn (hint x))).getD o false = _
      simpa only [vals,hin,of_append] using hv
    · change (ds++es).length ≤ 2*(G.gates.length-invs G.gates)+_
      rw [List.length_append]; omega
  · have hb' := hb (fun _ => false)
    change F (fun _ => false) = b at hb'
    rw [hzero] at hb'
    refine ⟨⟨[],m+m⟩,⟨by intro g hg; contradiction,?_⟩,Nat.zero_le _⟩
    intro x
    rw [show F x = b from hb x,← hb']
    exact List.getD_eq_default _ _ (by simp [Circuit.wires])

private theorem noClique {m k : ℕ} (hk : 2 ≤ k) (n : ℕ) (K : Finset (Fin m)) (hK : K.card=k)
    (hx : ∀ i ∈ K, ∀ j ∈ K, i.val < j.val →
      (List.ofFn (fun _ : Fin n => false)).getD (j.val*(j.val-1)/2+i.val) false = true) : False := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < K.card by omega)
  obtain ⟨j,hj,hne⟩ := Finset.exists_mem_ne (s := K) (a := i) (by omega : 1 < K.card)
  have hf (a : ℕ) : (List.ofFn (fun _ : Fin n => false)).getD a false = false := by
    simp [List.getD_eq_getElem?_getD]
  rcases lt_or_gt_of_ne hne with hl | hl
  · exact Bool.false_ne_true (by simpa only [hf] using hx j hj i hi hl)
  · exact Bool.false_ne_true (by simpa only [hf] using hx i hi j hj hl)

end PEqualNP.Outside.L_meta_171421

theorem PEqualNP.Outside.L_meta_171421 : ∀ (m k P : ℕ),
  let M := m * (m - 1) / 2
  let clq : List Bool → Bool := fun l =>
    decide (∃ K : Finset (Fin m), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) →
      l.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)
  let nots : PEqualNP.CircuitLowerBounds.Circuit → ℕ := fun C =>
    (C.gates.filter (fun g => g.op.eval [true] = false)).length
  let hint : (Fin M → Bool) → Fin M → Bool := fun x j =>
    decide ((List.ofFn x).count true ≤ (j : ℕ))
  let hintOK : PEqualNP.CircuitLowerBounds.Circuit → Prop := fun A =>
    PEqualNP.MetaComplexity.Monotone2 A ∧
      ∀ x : Fin M → Bool, A.eval (List.ofFn x ++ List.ofFn (hint x)) = clq (List.ofFn x)
  let levelOK : PEqualNP.CircuitLowerBounds.Circuit → Prop := fun C =>
    PEqualNP.MetaComplexity.Monotone2 C ∧
      ∀ (x : Fin M → Bool) (y : Fin P → Bool), (List.ofFn x ++ List.ofFn y).count true = M →
        C.eval (List.ofFn x ++ List.ofFn y) = clq (List.ofFn x)
  let thrOK : PEqualNP.CircuitLowerBounds.Circuit → Prop := fun D =>
    PEqualNP.MetaComplexity.Monotone2 D ∧
      ∃ w : Fin M → ℕ, ∀ (y : Fin P → Bool) (j : Fin M),
        (D.wires (List.ofFn y)).getD (w j) false = decide ((j : ℕ) + 1 ≤ (List.ofFn y).count true)
  let general : PEqualNP.CircuitLowerBounds.Circuit → Prop := fun G =>
    PEqualNP.MetaComplexity.FanInTwo G ∧ ∀ x : Fin M → Bool, G.eval (List.ofFn x) = clq (List.ofFn x)
  2 ≤ k → k ≤ m → M ≤ P →
  (∀ A, hintOK A → ∃ G, general G ∧ G.size ≤ A.size + M ^ 2) ∧
  (∀ C, levelOK C → ∃ A, hintOK A ∧ A.size ≤ C.size) ∧
  (∀ A D, hintOK A → thrOK D → ∃ C, levelOK C ∧ C.size ≤ A.size + D.size) ∧
  (∀ G, general G → ∃ A, hintOK A ∧ A.size ≤ 2 * (G.size - nots G) + M ^ 2 * (M - 1)) ∧
  (∀ G, general G → ∃ C, levelOK C ∧
    C.size ≤ 2 * (G.size - nots G) + (P - M) * (2 * M - 1) + M ^ 3 - M) := by
  classical
  intro m k P M clq nots hint hintOK levelOK thrOK general hk hkm hp
  have hM : 1 ≤ M := by
    have hh := Nat.choose_le_choose 2 (show 2 ≤ m by omega)
    simpa only [Nat.choose_self,Nat.choose_two_right] using hh
  let F (x : L_meta_171421.Vec M) := clq (List.ofFn x)
  have hz : F (fun _ => false) = false := by
    simp only [F,clq,decide_eq_false_iff_not]
    rintro ⟨K,hK,hx⟩
    exact L_meta_171421.noClique hk M K hK hx
  refine ⟨fun A h => L_meta_171421.fromHint (F := F) A h,
    fun C h => L_meta_171421.toHint (F := F) hp C h,
    fun A D ha hd => L_meta_171421.toLevel (F := F) (p := P) A D ha hd,
    fun G h => L_meta_171421.fromGeneral hM hz G h,?_⟩
  intro G hG
  obtain ⟨A,hA,hs⟩ := L_meta_171421.fromGeneral hM hz G hG
  obtain ⟨D,hD,hd⟩ := L_meta_171421.makeThr hM hp
  obtain ⟨C,hC,hc⟩ := L_meta_171421.toLevel A D hA hD
  refine ⟨C,hC,?_⟩
  change A.size ≤ 2*(G.size-nots G)+M^2*(M-1) at hs
  have heq : M^2*(M-1)+M*(M-1)+M = M^3 := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show M ≠ 0 by omega)
    rw [hj]
    simp only [Nat.succ_sub_one,Nat.succ_eq_add_one]; ring
  omega
