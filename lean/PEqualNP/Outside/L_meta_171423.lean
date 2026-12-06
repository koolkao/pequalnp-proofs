import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171423

open CircuitLowerBounds MetaComplexity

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
private def good (gs : List Gate) := Monotone2 ⟨gs, 0⟩
private def Build (gs : List Gate) (a b : ℕ) (P : List Gate → Prop) :=
  ∃ ds : List Gate, ds.length ≤ a ∧ invs ds ≤ b ∧ good ds ∧ P (gs ++ ds)

private lemma pureB {gs : List Gate} {P : List Gate → Prop} {a b} (hp : P gs) : Build gs a b P :=
  ⟨[], by simp, by simp [invs], by simp [good, Monotone2], by simpa using hp⟩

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
    (hop : op ∈ ({GateOp.and, GateOp.or} : Set GateOp)) (hl : l.length ≤ 2)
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

private lemma consts (gs : List Gate) :
    Build gs 2 0 (fun ts => ∀ b : Bool, Has v ts (fun _ => b)) := by
  apply bindB (c := 1) (d := 0) (one v (gs := gs) .and [] (by simp) (by simp) 0 (by rfl)) _ (by decide) (by decide)
  intro ds h
  apply adjust (one v (gs := gs ++ ds) .or [] (by simp) (by simp) 0 (by rfl))
  intro es j b
  cases b
  · exact j
  · exact keep v h es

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

private lemma thresh {gs : List Gate} (l : List (X → Bool)) (d : ℕ)
    (hc : ∀ b : Bool, Has v gs (fun _ => b)) (hl : ∀ f ∈ l, Has v gs f) :
    Build gs (l.length * (d*2)) 0 (fun ts => ∀ j ≤ d,
      Has v ts (fun x => decide (j ≤ (l.map (fun f => f x)).count true))) := by
  induction l with
  | nil =>
    apply pureB
    intro j _
    simpa using hc (decide (j ≤ 0))
  | cons f l ih =>
    apply bindB (c := d*2) (d := 0) (ih (fun g hg => hl g (by simp [hg]))) _
      (by simp [Nat.succ_mul]) (by decide)
    intro ds h
    let F := fun (j : Fin d) x => decide (j.val+1 ≤ ((f::l).map (fun g => g x)).count true)
    apply adjust (allFin v d F (a := 2) (b := 0) ?_)
    · intro es hh j hj
      cases j with
      | zero => simpa using keep v (keep v (hc true) ds) es
      | succ j => exact hh ⟨j, by omega⟩
    intro es j
    have h₁ := keep v (keep v (hl f (by simp)) ds) es
    have h₂ := keep v (h j (by omega)) es
    have h₃ := keep v (h (j.val+1) (by omega)) es
    apply adjust (twoStep v h₁ h₂ h₃)
    intro rs h'
    convert h' using 2 with x
    cases hx : f x <;> simp [F,hx]; omega

private def Below (u w : List Bool) : Prop :=
  u.length = w.length ∧ ∀ i, u.getD i false = true → w.getD i false = true

private lemma belowSnoc {u w : List Bool} (h : Below u w) {a b : Bool}
    (hab : a = true → b = true) : Below (u ++ [a]) (w ++ [b]) := by
  refine ⟨by simp [h.1], fun i => ?_⟩
  by_cases hi : i < u.length
  · have hj : i < w.length := h.1 ▸ hi
    simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left hi,
      List.getElem?_append_left hj] using h.2 i
  by_cases he : i = u.length
  · subst i
    simpa [List.getD_eq_getElem?_getD, h.1] using hab
  · have hu : (u ++ [a]).length ≤ i := by simp; omega
    rw [List.getD_eq_default _ _ hu]
    simp

private lemma foldBelow (gs : List Gate) (hg : good gs) {u w : List Bool}
    (h : Below u w) : Below (gs.foldl step u) (gs.foldl step w) := by
  induction gs generalizing u w with
  | nil => exact h
  | cons g gs ih =>
    apply ih (fun z hz => hg z (List.mem_cons_of_mem _ hz))
    apply belowSnoc h
    have hop := (hg g (by simp)).1
    rcases (show g.op = .and ∨ g.op = .or by simpa using hop) with ha | ha
    · simp [ha, GateOp.eval, List.all_eq_true]
      exact fun p i hi => h.2 i (p i hi)
    · simp [ha, GateOp.eval, List.any_eq_true]
      intro i hi ht
      exact ⟨i,hi,h.2 i ht⟩

private lemma goodZero {gs : List Gate} (hf : FanInTwo ⟨gs,0⟩) (hz : invs gs = 0) :
    good gs := by
  intro g hg
  obtain ⟨ho,hl⟩ := hf g hg
  refine ⟨?_,hl⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ho ⊢
  rcases ho with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · have hm : g ∈ gs.filter (fun z => z.op.eval [true] = false) := by
      simp [hg,h,GateOp.eval]
    have he := List.eq_nil_of_length_eq_zero hz
    rw [he] at hm
    contradiction

private lemma splitNot (n : ℕ) (D : Circuit) (hf : FanInTwo D) (hn : invs D.gates ≤ 1) :
    ∃ a c b : Circuit, Monotone2 a ∧ Monotone2 c ∧ Monotone2 b ∧
      a.size ≤ D.size ∧ c.size ≤ D.size ∧ b.size ≤ D.size ∧
      (∀ x : Fin n → Bool, c.eval (List.ofFn x) = true → b.eval (List.ofFn x) = true) ∧
      ∀ x : Fin n → Bool, D.eval (List.ofFn x) =
        (c.eval (List.ofFn x) || (b.eval (List.ofFn x) && !a.eval (List.ofFn x))) := by
  by_cases hz : invs D.gates = 0
  · have hm := goodZero (gs := D.gates) hf hz
    refine ⟨D,D,D,hm,hm,hm,le_rfl,le_rfl,le_rfl,fun _ h => h,fun x => ?_⟩
    cases D.eval (List.ofFn x) <;> rfl
  have hex : (D.gates.filter (fun g => g.op.eval [true] = false)) ≠ [] := by
    intro he
    exact hz (by simp only [invs,he,List.length_nil])
  obtain ⟨g,hg⟩ := List.exists_mem_of_ne_nil _ hex
  obtain ⟨hg,hneg⟩ := List.mem_filter.mp hg
  have hop := (hf g hg).1
  have hnot : g.op = .not := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
    rcases hop with h | h | h
    · simp [h, GateOp.eval] at hneg
    · simp [h, GateOp.eval] at hneg
    · exact h
  obtain ⟨p,s,hs⟩ := List.append_of_mem hg
  have hparts : invs p + 1 + invs s ≤ 1 := by
    simpa [invs,hs,List.filter_append,hnot,GateOp.eval,Nat.add_assoc,Nat.add_comm,
      Nat.add_left_comm] using hn
  have hp : good p := goodZero (fun z hz => hf z (by simp [hs,hz])) (by omega)
  have hq : good s := goodZero (fun z hz => hf z (by simp [hs,hz])) (by omega)
  let idx := g.inputs.headD (n + p.length)
  let a : Circuit := ⟨p,idx⟩
  let C := fun (op : GateOp) => (⟨p ++ ⟨op,[]⟩ :: s,D.output⟩ : Circuit)
  have hm (op : GateOp) (ho : op ∈ ({GateOp.and,GateOp.or} : Set GateOp)) : Monotone2 (C op) := by
    intro z hz
    change z ∈ p ++ _ :: s at hz
    rcases List.mem_append.mp hz with h | h
    · exact hp z h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨ho,by simp⟩
    · exact hq z h
  refine ⟨a,C .or,C .and,hp,hm _ (by simp),hm _ (by simp),by simp [a,Circuit.size,hs],
    by simp [C,Circuit.size,hs],by simp [C,Circuit.size,hs],?_,?_⟩
  · intro x
    let w := vals id p x
    simp only [Circuit.eval,Circuit.wires,C,List.foldl_append,List.foldl_cons]
    change (s.foldl step (w ++ [false])).getD D.output false = true →
      (s.foldl step (w ++ [true])).getD D.output false = true
    exact (foldBelow s hq (belowSnoc (u := w) (w := w) ⟨rfl,fun _ h => h⟩ (by simp))).2 _
  · intro x
    let w := vals id p x
    have hin : (g.inputs.map (fun i => w.getD i false)).headD false = w.getD idx false := by
      cases he : g.inputs with
      | nil =>
        have hw : w.length = n + p.length := val_len id p x
        simpa only [idx,he,List.map_nil,List.headD_nil] using (List.getD_eq_default w false hw.le).symm
      | cons i l => simp [idx,he]
    simp only [Circuit.eval,Circuit.wires,hs,C,a,List.foldl_append,List.foldl_cons]
    change (s.foldl step (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])).getD D.output false =
      ((s.foldl step (w ++ [false])).getD D.output false ||
        ((s.foldl step (w ++ [true])).getD D.output false && !w.getD idx false))
    rw [hnot]
    simp only [GateOp.eval,hin]
    have hle := (foldBelow s hq (belowSnoc (u := w) (w := w) ⟨rfl,fun _ h => h⟩
      (a := false) (b := true) (by simp))).2 D.output
    cases w.getD idx false <;> simp only [Bool.not_false,Bool.not_true,Bool.and_true,Bool.and_false,Bool.or_false]
    cases he : (s.foldl step (w ++ [false])).getD D.output false
    · simp
    · rw [hle he]
      rfl

private lemma cut {m : ℕ} (l : List (Fin m)) (S : Finset (Fin m → Bool))
    (sep : ∀ x ∈ S, ∀ y ∈ S, (∀ i ∈ l, x i = y i) → x = y)
    (t : ℕ) (ht : t ≤ S.card) (gs : List Gate)
    (hc : ∀ b : Bool, Has (id : (Fin m → Bool) → _) gs (fun _ => b)) :
    Build gs l.length 0 (fun ts => ∃ f : (Fin m → Bool) → Bool,
      Has id ts f ∧ (S.filter (fun x => f x = true)).card = t) := by
  classical
  induction l generalizing S t gs with
  | nil =>
    have h1 : S.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy =>
      sep x hx y hy (by simp)
    apply pureB
    by_cases h : t = 0
    · exact ⟨_,hc false,by simp [h]⟩
    · exact ⟨_,hc true,by simp; omega⟩
  | cons i l ih =>
    let A := S.filter (fun x => x i = true)
    let B := S.filter (fun x => ¬ x i = true)
    have hab : A.card + B.card = S.card := Finset.card_filter_add_card_filter_not _
    have ha : ∀ x ∈ A, ∀ y ∈ A, (∀ j ∈ l, x j = y j) → x = y := by
      intro x hx y hy h
      obtain ⟨hxs,hxi⟩ := Finset.mem_filter.mp hx
      obtain ⟨hys,hyi⟩ := Finset.mem_filter.mp hy
      apply sep x hxs y hys
      simpa [hxi,hyi] using h
    have hb : ∀ x ∈ B, ∀ y ∈ B, (∀ j ∈ l, x j = y j) → x = y := by
      intro x hx y hy h
      obtain ⟨hxs,hxi⟩ := Finset.mem_filter.mp hx
      obtain ⟨hys,hyi⟩ := Finset.mem_filter.mp hy
      apply sep x hxs y hys
      simpa [Bool.eq_false_of_not_eq_true hxi,Bool.eq_false_of_not_eq_true hyi] using h
    by_cases h : t ≤ A.card
    · apply bindB (c := 1) (d := 0) (ih A ha t h gs hc) _ (by simp) (by decide)
      intro ds ⟨f,hf,hcnt⟩
      apply adjust (binary id (inputH id _ i) hf false)
      intro es hh
      refine ⟨_,hh,?_⟩
      simpa [A,Finset.filter_filter] using hcnt
    · apply bindB (c := 1) (d := 0) (ih B hb (t-A.card) (by omega) gs hc) _ (by simp) (by decide)
      intro ds ⟨f,hf,hcnt⟩
      apply adjust (binary id (inputH id _ i) hf true)
      intro es hh
      refine ⟨_,hh,?_⟩
      change (S.filter (fun x => (x i || f x) = true)).card = t
      have eqs : S.filter (fun x => (x i || f x) = true) = A ∪ B.filter (fun x => f x = true) := by
        ext x
        cases e : x i <;> simp [A,B,e]
      have hd : Disjoint A (B.filter (fun x => f x = true)) := by
        rw [Finset.disjoint_left]
        intro x hx hy
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2 (Finset.mem_filter.mp hx).2
      rw [eqs,Finset.card_union_of_disjoint hd,hcnt]
      omega

private def layer (m k : ℕ) :=
  Finset.univ.filter (fun y : Fin m → Bool => (List.ofFn y).count true = k)

private lemma layerCard (m k : ℕ) : (layer m k).card = m.choose k := by
  classical
  calc
    _ = (Finset.univ.powersetCard k : Finset (Finset (Fin m))).card := by
      refine Finset.card_bij' (fun x _ => Finset.univ.filter (fun i => x i = true))
        (fun s _ i => decide (i ∈ s)) ?_ ?_ ?_ ?_
      · intro x hx
        simpa [layer,List.count_ofFn] using hx
      · intro s hs
        simpa [layer,List.count_ofFn] using hs
      · intro x hx
        funext i
        simp
      · intro s hs
        ext i
        simp
    _ = _ := by simp

private lemma enough (n : ℕ) (hn : 4 ≤ n) :
    2^n ≤ (layer (n + 2 * Nat.clog 2 n) (n/2 + Nat.clog 2 n)).card := by
  let L := Nat.clog 2 n
  let m := n + 2*L
  have hk : n/2+L = m/2 := by dsimp [m]; omega
  change 2^n ≤ (layer m (n/2+L)).card
  rw [layerCard,hk]
  have hsum : 2^m ≤ (m+1)*m.choose (m/2) := by
    rw [← Nat.sum_range_choose]
    simpa using (Finset.sum_le_sum (s := Finset.range (m+1)) (g := fun _ => m.choose (m/2))
      (fun j _ => Nat.choose_le_middle j m))
  have hp : n ≤ 2^L := Nat.le_pow_clog (by decide) n
  have hl : L ≤ 2^L := by exact Nat.le_of_lt (Nat.lt_two_pow_self)
  have hfactor : m+1 ≤ 2^(2*L) := by
    rw [two_mul,pow_add]
    dsimp [m]
    nlinarith [Nat.mul_le_mul (show 4 ≤ 2^L by omega) (show 1 ≤ 2^L by omega),
      Nat.mul_le_mul_right (2^L) (show 4 ≤ 2^L by omega)]
  have hpos : 0 < m+1 := by omega
  apply Nat.le_of_mul_le_mul_left _ hpos
  calc
    (m+1)*2^n ≤ 2^(2*L)*2^n := Nat.mul_le_mul_right _ hfactor
    _ = 2^m := by rw [← pow_add]; simp [m,Nat.add_comm]
    _ ≤ _ := hsum

private lemma layerCircuits (m k t : ℕ) (ht : t ≤ (layer m k).card) (hm : 4 ≤ m) (hk : k ≤ m) :
    ∃ a b : Circuit, Monotone2 a ∧ Monotone2 b ∧ a.size + b.size ≤ 4*m^3 ∧
      (Finset.univ.filter (fun y : Fin m → Bool =>
        b.eval (List.ofFn y) = true ∧ a.eval (List.ofFn y) = false)).card = t ∧
      ∀ y : Fin m → Bool, b.eval (List.ofFn y) = true → a.eval (List.ofFn y) = false →
        (List.ofFn y).count true = k := by
  let v := (id : (Fin m → Bool) → (Fin m → Bool))
  let bits := (List.finRange m).map (fun i (x : Fin m → Bool) => x i)
  let w := fun x : Fin m → Bool => (List.ofFn x).count true
  let ge := fun j x => decide (j ≤ w x)
  let cost := 2 + m*((k+1)*2) + m + 1
  have build : Build [] cost 0 (fun ts => ∃ f : (Fin m → Bool) → Bool,
      ((layer m k).filter (fun x => f x = true)).card = t ∧
      Has v ts (ge (k+1)) ∧ Has v ts (fun x => ge k x && f x)) := by
    apply bindB (c := m*((k+1)*2) + m + 1) (d := 0) (consts v []) _ (by dsimp [cost]; omega) (by decide)
    intro ds hc
    have hh := thresh v bits (k+1) hc (by
      intro f hf
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hf
      exact inputH v _ i)
    have hth : Build ([] ++ ds) (m*((k+1)*2)) 0 (fun ts => ∀ j ≤ k+1, Has v ts (ge j)) := by
      simpa [ge,w,bits,List.map_map,Function.comp_def,List.ofFn_eq_map] using hh
    apply bindB (c := m+1) (d := 0) hth _ (by omega) (by decide)
    intro es hge
    have cutB := cut (List.finRange m) (layer m k) (fun x _ y _ h =>
      funext fun i => h i (List.mem_finRange i)) t ht (([] ++ ds) ++ es)
      (fun b => keep v (hc b) es)
    apply bindB (c := 1) (d := 0) cutB _ (by simp) (by decide)
    intro rs ⟨f,hf,hcard⟩
    apply adjust (binary v (keep v (hge k (by omega)) rs) hf false)
    intro ss hh'
    exact ⟨f,hcard,keep v (keep v (hge (k+1) le_rfl) rs) ss,hh'⟩
  obtain ⟨gs,hcost,_,hgood,f,hcard,⟨ia,_,ha⟩,ib,_,hb⟩ := build
  let a : Circuit := ⟨gs,ia⟩
  let b : Circuit := ⟨gs,ib⟩
  have heqa (x) : a.eval (List.ofFn x) = ge (k+1) x := ha x
  have heqb (x) : b.eval (List.ofFn x) = (ge k x && f x) := hb x
  have spec (x) : (b.eval (List.ofFn x) = true ∧ a.eval (List.ofFn x) = false) ↔
      (List.ofFn x).count true = k ∧ f x = true := by
    rw [heqa,heqb]
    simp only [ge,w,Bool.and_eq_true,decide_eq_true_eq,decide_eq_false_iff_not]
    grind
  refine ⟨a,b,hgood,hgood,?_,?_,fun x h₁ h₂ => ((spec x).mp ⟨h₁,h₂⟩).1⟩
  · change gs.length + gs.length ≤ _
    have h1 : cost ≤ 2 + m*((m+1)*2) + m + 1 := by
      dsimp [cost]
      gcongr
    obtain ⟨q,hq⟩ : ∃ q, m = q+4 := ⟨m-4,by omega⟩
    rw [hq] at h1 ⊢
    nlinarith [sq_nonneg (q : ℤ), Nat.zero_le (q^3)]
  · rw [← hcard]
    congr 1
    ext x
    simpa [layer] using spec x

end PEqualNP.Outside.L_meta_171423

theorem PEqualNP.Outside.L_meta_171423 : ∀ (n : ℕ) (D : PEqualNP.CircuitLowerBounds.Circuit),
  let L := Nat.clog 2 n
  let m := n + 2 * L
  let k := n / 2 + L
  (2 ∣ n → 4 ≤ n → PEqualNP.MetaComplexity.FanInTwo D →
    ∃ a b : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 a ∧ PEqualNP.MetaComplexity.Monotone2 b ∧
      a.size + b.size ≤ 2 * D.size + 4 * m ^ 3 ∧
      (Finset.univ.filter (fun y : Fin m → Bool =>
          b.eval (List.ofFn y) = true ∧ a.eval (List.ofFn y) = false)).card =
        (Finset.univ.filter (fun x : Fin n → Bool => D.eval (List.ofFn x) = true)).card ∧
      ∀ y : Fin m → Bool, b.eval (List.ofFn y) = true → a.eval (List.ofFn y) = false →
        (List.ofFn y).count true = k) ∧
  (PEqualNP.MetaComplexity.FanInTwo D → (D.gates.filter (fun g => g.op.eval [true] = false)).length ≤ 1 →
    ∃ a c₀ b : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 a ∧ PEqualNP.MetaComplexity.Monotone2 c₀ ∧ PEqualNP.MetaComplexity.Monotone2 b ∧
      a.size ≤ D.size ∧ c₀.size ≤ D.size ∧ b.size ≤ D.size ∧
      (∀ x : Fin n → Bool, c₀.eval (List.ofFn x) = true → b.eval (List.ofFn x) = true) ∧
      ∀ x : Fin n → Bool,
        D.eval (List.ofFn x) = (c₀.eval (List.ofFn x) || (b.eval (List.ofFn x) && !a.eval (List.ofFn x)))) := by
  intro n D
  dsimp only
  constructor
  · intro _ hn _
    let t := (Finset.univ.filter (fun x : Fin n → Bool => D.eval (List.ofFn x) = true)).card
    have ht : t ≤ 2^n := by
      simpa [t] using (Finset.card_le_card (Finset.filter_subset
        (fun x : Fin n → Bool => D.eval (List.ofFn x) = true) Finset.univ))
    obtain ⟨a,b,ha,hb,hs,hcount,hw⟩ := PEqualNP.Outside.L_meta_171423.layerCircuits
      (n + 2 * Nat.clog 2 n) (n/2 + Nat.clog 2 n) t
      (ht.trans (PEqualNP.Outside.L_meta_171423.enough n hn)) (by omega) (by omega)
    exact ⟨a,b,ha,hb,by omega,hcount,hw⟩
  · exact PEqualNP.Outside.L_meta_171423.splitNot n D
