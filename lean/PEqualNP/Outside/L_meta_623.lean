import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_623_aux

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

abbrev Fn (α : Type) := α → Bool

def bin (p : Bool) {α : Type} (a b : Fn α) : Fn α :=
  fun x => if p then a x && b x else a x || b x

def Op {α : Type} (S : Set (Fn α)) (v : Fn α) : Prop :=
  (∃ a ∈ S, v = fun x => !(a x)) ∨ ∃ p a, a ∈ S ∧ ∃ b ∈ S, v = bin p a b

def Run {α : Type} (O : Set (Fn α)) : ℕ → Set (Fn α) → Prop
  | 0, S => O ⊆ S
  | k+1, S => ∃ v, Op S v ∧ Run O k (insert v S)

def src {n : ℕ} (I : Finset (Fin n)) : Set (Fn (Fin n → Bool)) :=
  {v | (∃ b : Bool, v = fun _ => b) ∨ ∃ i ∈ I, v = fun x => x i}

theorem op_mono {α : Type} {S T : Set (Fn α)} (h : S ⊆ T) {v} (hv : Op S v) : Op T v := by
  rcases hv with ⟨a,ha,rfl⟩ | ⟨p,a,ha,b,hb,rfl⟩
  · exact Or.inl ⟨a,h ha,rfl⟩
  · exact Or.inr ⟨p,a,h ha,b,h hb,rfl⟩

theorem run_mono {α : Type} {O : Set (Fn α)} {k S T} (h : S ⊆ T) (hr : Run O k S) : Run O k T := by
  induction k generalizing S T with
  | zero => exact fun _ hx => h (hr hx)
  | succ k ih =>
    obtain ⟨v,hv,ht⟩ := hr
    exact ⟨v,op_mono h hv,ih (Set.insert_subset_insert h) ht⟩

def atWire {α : Type} (w : α → List Bool) (i : ℕ) : Fn α :=
  fun x => (w x).getD i false

theorem gate_step {α : Type} (w : α → List Bool) (S : Set (Fn α))
    (hc : ∀ b : Bool, (fun _ => b) ∈ S) (hw : ∀ i, atWire w i ∈ S) (g : Gate)
    (hop : g.op ∈ ({GateOp.and, .or, .not} : Set GateOp)) (hlen : g.inputs.length ≤ 2) :
    Op S (fun x => g.op.eval (g.inputs.map (fun i => (w x).getD i false))) := by
  obtain ⟨op,ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  change op = _ ∨ op = _ ∨ op = _ at hop
  change ins.length ≤ 2 at hlen
  have same (a : Fn α) (ha : a ∈ S) : Op S a :=
    Or.inr ⟨true,a,ha,a,ha,by funext x; simp [bin]⟩
  rcases ins with _ | ⟨i,_ | ⟨j,_ | ⟨t,l⟩⟩⟩
  · rcases hop with rfl | rfl | rfl <;> apply same <;> exact hc _
  · rcases hop with rfl | rfl | rfl
    · apply same; convert hw i using 1; funext x; simp [GateOp.eval, atWire]
    · apply same; convert hw i using 1; funext x; simp [GateOp.eval, atWire]
    · exact Or.inl ⟨_,hw i,rfl⟩
  · rcases hop with rfl | rfl | rfl
    · exact Or.inr ⟨true,_,hw i,_,hw j,by funext x; simp [bin, GateOp.eval, atWire]⟩
    · exact Or.inr ⟨false,_,hw i,_,hw j,by funext x; simp [bin, GateOp.eval, atWire]⟩
    · exact Or.inl ⟨_,hw i,rfl⟩
  · simp at hlen

def execute (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun v g => v ++ [g.op.eval (g.inputs.map fun i => v.getD i false)]) w

theorem simulate {α : Type} (gs : List Gate) (hgs : FanInTwo ⟨gs,0⟩)
    (w : α → List Bool) (d : ℕ) (hl : ∀ x, (w x).length = d)
    (S O : Set (Fn α)) (hc : ∀ b : Bool, (fun _ => b) ∈ S)
    (hw : ∀ i, atWire w i ∈ S)
    (ho : O ⊆ Set.range (atWire (fun x => execute gs (w x)))) :
    Run O gs.length S := by
  induction gs generalizing w d S with
  | nil =>
    rintro _ hf
    obtain ⟨i,rfl⟩ := ho hf
    exact hw i
  | cons g gs ih =>
    let v : Fn α := fun x => g.op.eval (g.inputs.map fun i => (w x).getD i false)
    let w' := fun x => w x ++ [v x]
    have h := hgs g (by simp)
    refine ⟨v,gate_step w S hc hw g h.1 h.2,ih (fun t ht => hgs t (List.mem_cons_of_mem _ ht))
      w' (d+1) (fun x => by simp [w',hl]) _ (fun b => Set.mem_insert_of_mem _ (hc b)) ?_ ho⟩
    intro i
    by_cases he : i = d
    · subst i
      left
      funext x
      simp [atWire,w',List.getD_eq_getElem?_getD,hl]
    · right
      convert hw i using 1
      funext x
      by_cases hi : i < d
      · simp [atWire,w',List.getD_eq_getElem?_getD,List.getElem?_append,hl,hi]
      · have hi' : d < i := by omega
        simp [atWire,w',List.getD_eq_getElem?_getD,List.getElem?_eq_none (by simp [w',hl]; omega : (w' x).length ≤ i),hl,hi]

def varF {n : ℕ} (i : Fin n) : Fn (Fin n → Bool) := fun x => x i
def anyF {n : ℕ} (L : Finset (Fin n)) : Fn (Fin n → Bool) := fun x => decide (∃ i ∈ L, x i = true)

def Build {α : Type} (k : ℕ) (S T : Set (Fn α)) : Prop :=
  ∀ (O : Set (Fn α)) t, Run O t T → Run O (k+t) S

theorem build_ext {α : Type} {S T : Set (Fn α)} (h : T ⊆ S) : Build 0 S T := by
  intro O t ht; simpa using run_mono h ht

theorem build_then {α : Type} {S T U : Set (Fn α)} {k l} (h : Build k S T) (g : Build l T U) :
    Build (k+l) S U := by
  intro O t ht; simpa [Nat.add_assoc] using h O _ (g O _ ht)

theorem build_op {α : Type} {S : Set (Fn α)} {v} (h : Op S v) : Build 1 S (insert v S) := by
  intro O t ht; rw [Nat.add_comm]; exact ⟨v,h,ht⟩

def W (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = W C.gates x := rfl

theorem W_concat (gs : List Gate) (g : Gate) (x : List Bool) :
    W (gs ++ [g]) x = W gs x ++ [g.op.eval (g.inputs.map fun i => (W gs x).getD i false)] := by
  simp [W, List.foldl_append]

theorem W_length (gs : List Gate) (x : List Bool) : (W gs x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [W]
  | append_singleton gs g ih => rw [W_concat]; simp [ih]; omega

theorem W_prefix (A B : List Gate) (x : List Bool) : ∃ T, W (A ++ B) x = W A x ++ T := by
  induction B using List.reverseRecOn with
  | nil => exact ⟨[], by simp⟩
  | append_singleton B g ih =>
    obtain ⟨T, hT⟩ := ih
    refine ⟨T ++ [g.op.eval (g.inputs.map fun i => (W (A ++ B) x).getD i false)], ?_⟩
    rw [← List.append_assoc, W_concat, hT, List.append_assoc]

theorem W_getD_prefix (A B : List Gate) (x : List Bool) (i : Nat) (hi : i < x.length + A.length) :
    (W (A ++ B) x).getD i false = (W A x).getD i false := by
  obtain ⟨T, hT⟩ := W_prefix A B x
  have h : i < (W A x).length := by rw [W_length]; exact hi
  rw [hT, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem W_last (A : List Gate) (g : Gate) (x : List Bool) :
    (W (A ++ [g]) x).getD (x.length + A.length) false =
      g.op.eval (g.inputs.map fun i => (W A x).getD i false) := by
  rw [W_concat, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [W_length]), W_length]
  simp

def available {n : ℕ} (A : List Gate) : Set (Fn (Fin n → Bool)) :=
  {f | ∃ i, i < n + A.length ∧ ∀ x, (W A (List.ofFn x)).getD i false = f x}

theorem realize {n k} {O S : Set (Fn (Fin n → Bool))} (h : Run O k S)
    (A : List Gate) (hA : FanInTwo ⟨A,0⟩) (hs : S ⊆ available A) :
    ∃ B : List Gate, FanInTwo ⟨B,0⟩ ∧ B.length = A.length+k ∧ O ⊆ available B := by
  induction k generalizing S A with
  | zero => exact ⟨A,hA,by simp,Set.Subset.trans h hs⟩
  | succ k ih =>
    obtain ⟨v,hv,ht⟩ := h
    have append_gate (g : Gate) (hg : g.op ∈ ({GateOp.and,.or,.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
        (ev : ∀ x, g.op.eval (g.inputs.map (fun i => (W A (List.ofFn x)).getD i false)) = v x) :
        ∃ B : List Gate, FanInTwo ⟨B,0⟩ ∧ B.length = A.length+(k+1) ∧ O ⊆ available B := by
      have hv' : insert v S ⊆ available (A++[g]) := by
        rintro f (rfl | hf)
        · refine ⟨n+A.length,by simp,fun x => ?_⟩
          have eqn := W_last A g (List.ofFn x)
          simpa only [List.length_ofFn] using eqn.trans (ev x)
        · obtain ⟨i,hi,hw⟩ := hs hf
          exact ⟨i,by simp; omega,fun x => (W_getD_prefix _ _ _ _ (by simpa only [List.length_ofFn] using hi)).trans (hw x)⟩
      have hfan : FanInTwo ⟨A++[g],0⟩ := by
        intro q hq
        rcases List.mem_append.mp hq with ha | hx
        · exact hA q ha
        · simpa only [List.mem_singleton.mp hx] using hg
      obtain ⟨B,hb,he,hout⟩ := ih ht _ hfan hv'
      exact ⟨B,hb,by simp at he; omega,hout⟩
    rcases hv with ⟨a,ha,rfl⟩ | ⟨p,a,ha,b,hb,rfl⟩
    · obtain ⟨i,_,hi⟩ := hs ha
      apply append_gate ⟨.not,[i]⟩ (by simp)
      intro x; simp [GateOp.eval,-List.getD_eq_getElem?_getD,hi]
    · obtain ⟨i,_,hi⟩ := hs ha
      obtain ⟨j,_,hj⟩ := hs hb
      cases p with
      | false =>
        apply append_gate ⟨.or,[i,j]⟩ (by simp)
        intro x; simp [GateOp.eval,-List.getD_eq_getElem?_getD,hi,hj,bin]
      | true =>
        apply append_gate ⟨.and,[i,j]⟩ (by simp)
        intro x; simp [GateOp.eval,-List.getD_eq_getElem?_getD,hi,hj,bin]

abbrev X (n : Nat) := Fin n → Bool
abbrev F (n : Nat) := Fn (X n)
def dep {n} (i : Fin n) (v : F n) := ∃ x y : X n, (∀ j, j ≠ i → x j = y j) ∧ v x ≠ v y
def det {n} (T : Finset (F n)) (f g : F n) := ∀ x y, (∀ w ∈ T, w x = w y) → (f x,g x) = (f y,g y)
noncomputable def readers {n} (i : Fin n) (T : Finset (F n)) := by
  classical
  exact T.filter (dep i)
noncomputable def lone {n} (I : Finset (Fin n)) (T : Finset (F n)) := by
  classical
  exact I.filter (fun i => (readers i T).card = 1)

theorem readMem {n} (i : Fin n) (T : Finset (F n)) (w : F n) :
    w ∈ readers i T ↔ w ∈ T ∧ dep i w := by classical simp [readers]

theorem depHit {n} {i : Fin n} {T : Finset (F n)} {f g} (dt : det T f g) (h : dep i f ∨ dep i g) :
    (readers i T).Nonempty := by
  classical
  by_contra no
  have agree (x y : X n) (e : ∀ j, j ≠ i → x j = y j) : (f x,g x) = (f y,g y) := by
    apply dt
    intro w hw
    by_contra hd
    exact no ⟨w,(readMem ..).2 ⟨hw,x,y,e,hd⟩⟩
  rcases h with ⟨x,y,xy,h⟩ | ⟨x,y,xy,h⟩
  exact h (congrArg Prod.fst (agree x y xy))
  exact h (congrArg Prod.snd (agree x y xy))

def Face {n} (i j : Fin n) (f g : F n) := ∃ a b c : X n,
    (∀ k, k ≠ i → k ≠ j → a k = b k ∧ a k = c k) ∧
    (f a,g a) ≠ (f b,g b) ∧ (f a,g a) ≠ (f c,g c) ∧ (f b,g b) ≠ (f c,g c)

theorem noCommon {n} {i j : Fin n} {T : Finset (F n)} {f g} (dt : det T f g) (fc : Face i j f g)
    {w} (ui : readers i T = {w}) (uj : readers j T = {w}) : False := by
  classical
  obtain ⟨a,b,c,abc,ab,ac,bc⟩ := fc
  have key (x y : X n) (xy : ∀ k, k ≠ i → k ≠ j → x k = y k) (e : w x = w y) : (f x,g x) = (f y,g y) := by
    apply dt
    intro v hv
    by_cases h : v = w
    · simpa only [h] using e
    · have ni : ¬ dep i v := fun d => h (by have h' := (readMem ..).2 ⟨hv,d⟩; simpa only [ui,Finset.mem_singleton] using h')
      have nj : ¬ dep j v := fun d => h (by have h' := (readMem ..).2 ⟨hv,d⟩; simpa only [uj,Finset.mem_singleton] using h')
      let z := Function.update x i (y i)
      have a' : v x = v z := by
        by_contra d
        exact ni ⟨x,z,fun k hk => by simp [z,hk],d⟩
      apply a'.trans
      by_contra d
      refine nj ⟨z,y,?_,d⟩
      intro k hk
      by_cases ki : k = i
      · simp [z,ki]
      · simp [z,ki,xy k ki hk]
  have na : w a ≠ w b := fun e => ab (key a b (fun k h h' => (abc k h h').1) e)
  have nb : w a ≠ w c := fun e => ac (key a c (fun k h h' => (abc k h h').2) e)
  have nc : w b ≠ w c := fun e => bc (key b c (fun k h h' => ((abc k h h').1).symm.trans (abc k h h').2) e)
  exact (by decide : ∀ a b c : Bool, a ≠ b → a ≠ c → b ≠ c → False) _ _ _ na nb nc

theorem operands {n} {S : Set (F n)} {v} (op : Op S v) :
    ∃ U : Finset (F n), (∀ w ∈ U, w ∈ S) ∧ U.card ≤ 2 ∧
      ∀ x y, (∀ w ∈ U, w x = w y) → v x = v y := by
  classical
  rcases op with ⟨a,ha,rfl⟩ | ⟨p,a,ha,b,hb,rfl⟩
  · exact ⟨{a},by simpa,by simp,fun x y h => congrArg Bool.not (h a (by simp))⟩
  · refine ⟨{a,b},by simp [ha,hb],Finset.card_le_two,?_⟩
    intro x y h
    simp only [bin,h a (by simp),h b (by simp)]

theorem countRun {n} (f g : F n) (I : Finset (Fin n))
    (both : ∀ i ∈ I, dep i f ∧ dep i g)
    (faces : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Face i j f g)
    (fg : f ≠ g) {k S} (hr : Run {f,g} k S) :
    ∃ T : Finset (F n), (∀ w ∈ T, w ∈ S) ∧ det T f g ∧ T.card + (lone I T).card ≤ k+2 := by
  classical
  induction k generalizing S with
  | zero =>
    refine ⟨{f,g},?_,fun x y h => Prod.ext (h _ (by simp)) (h _ (by simp)),?_⟩
    · intro w hw
      exact hr (by simpa using hw)
    · have e : lone I {f,g} = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        obtain ⟨hi,hc⟩ := Finset.mem_filter.mp hi
        obtain ⟨df,dg⟩ := both i hi
        have gt : 1 < (readers i {f,g}).card := Finset.one_lt_card.mpr ⟨f,(readMem ..).2 ⟨by simp,df⟩,g,(readMem ..).2 ⟨by simp,dg⟩,fg⟩
        omega
      simp [e,fg]
  | succ k ih =>
    obtain ⟨v,op,ht⟩ := hr
    obtain ⟨T,sub,dt,bd⟩ := ih ht
    by_cases hv : v ∈ T
    · obtain ⟨U,us,cu,du⟩ := operands op
      let A := T.erase v
      let B := A ∪ U
      have ad (w) (hw : w ∈ A) := (Finset.mem_erase.mp hw).2
      have subB (w) (hw : w ∈ B) : w ∈ S := by
        rcases Finset.mem_union.mp hw with hw | hw
        · exact (sub w (ad w hw)).resolve_left (Finset.mem_erase.mp hw).1
        · exact us w hw
      have db : det B f g := by
        intro x y h
        apply dt x y
        intro w hw
        by_cases wv : w = v
        · subst w
          exact du x y (fun w hw => h _ (Finset.mem_union_right _ hw))
        · exact h w (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨wv,hw⟩))
      let K := lone I B \ lone I T
      have pick (i : Fin n) (hi : i ∈ K) :
          ∃ w ∈ A ∩ U, readers i B = {w} := by
        obtain ⟨hb,hn⟩ := Finset.mem_sdiff.mp hi
        obtain ⟨hiI,hb'⟩ := Finset.mem_filter.mp hb
        obtain ⟨w,eqw⟩ := Finset.card_eq_one.mp hb'
        have old2 : 1 < (readers i T).card := by
          have pos := (depHit dt (Or.inl (both i hiI).1)).card_pos
          have ne : (readers i T).card ≠ 1 := fun h => hn (Finset.mem_filter.mpr ⟨hiI,h⟩)
          omega
        have uniq (u) (hu : u ∈ B) (d : dep i u) : u = w := by
          have hit := (readMem i B u).2 ⟨hu,d⟩
          simpa only [eqw,Finset.mem_singleton] using hit
        have inA (u) (hu : u ∈ readers i T) (uv : u ≠ v) : u ∈ A ∧ u = w := by
          obtain ⟨hu,hd⟩ := (readMem ..).1 hu
          have ha : u ∈ A := Finset.mem_erase.mpr ⟨uv,hu⟩
          exact ⟨ha,uniq u (Finset.mem_union_left _ ha) hd⟩
        obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp old2
        have info : w ∈ A ∧ dep i v := by
          by_cases av : a = v
          · subst a
            obtain ⟨ha',e⟩ := inA b hb ab.symm
            exact ⟨e ▸ ha',(readMem ..).1 ha |>.2⟩
          · obtain ⟨aa,aw⟩ := inA a ha av
            have bv : b = v := by
              by_contra bv
              exact ab (aw.trans (inA b hb bv).2.symm)
            exact ⟨aw ▸ aa,bv ▸ ((readMem ..).1 hb).2⟩
        obtain ⟨x,y,xy,d⟩ := info.2
        have hit : ∃ u ∈ U, u x ≠ u y := by
          by_contra! h
          exact d (du x y h)
        obtain ⟨u,hu,hd⟩ := hit
        have uw := uniq u (Finset.mem_union_right _ hu) ⟨x,y,xy,hd⟩
        exact ⟨w,Finset.mem_inter.mpr ⟨info.1,uw ▸ hu⟩,eqw⟩
      have boundK : K.card ≤ (A ∩ U).card := by
        apply Finset.card_le_card_of_injOn (fun i => if h : i ∈ K then (pick i h).choose else v)
        · intro i hi
          change i ∈ K at hi
          change (if h : i ∈ K then (pick i h).choose else v) ∈ A ∩ U
          simpa only [hi,dite_true] using (pick i hi).choose_spec.1
        · intro i hi j hj eq
          change i ∈ K at hi
          change j ∈ K at hj
          simp only [hi,hj,dite_true] at eq
          by_contra ij
          have iI := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).1
          have jI := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).1
          exact noCommon db (faces i iI j jI ij) ((pick i hi).choose_spec.2.trans (congrArg _ eq)) (pick j hj).choose_spec.2
      have diff := Finset.card_sdiff_add_card_inter (lone I B) (lone I T)
      have it := Finset.card_le_card (Finset.inter_subset_right (s₁ := lone I B) (s₂ := lone I T))
      have au := Finset.card_union_add_card_inter A U
      have av := Finset.card_erase_add_one hv
      exact ⟨B,subB,db,by dsimp [K] at boundK; change A.card+1 = T.card at av; dsimp [B] at *; omega⟩
    · refine ⟨T,fun w hw => (sub w hw).resolve_left (fun e => hv (e ▸ hw)),dt,by omega⟩

def edge {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : F n := fun x =>
  decide (∃ a b, G.Adj a b ∧ x a = true ∧ x b = true)
def mask {n} (A : Finset (Fin n)) : X n := fun i => decide (i ∈ A)

theorem edgesOn {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A : Finset (Fin n)) :
    edge G (mask A) = true ↔ ∃ a ∈ A, ∃ b ∈ A, G.Adj a b := by
  simp only [edge,mask,decide_eq_true_eq]
  grind

theorem edgeSingle {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (a : Fin n) : edge G (mask {a}) = false := by
  apply Bool.eq_false_iff.mpr
  simp [edgesOn]

theorem edgePair {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (a b : Fin n) :
    edge G (mask {a,b}) = decide (G.Adj a b) := by
  apply Bool.eq_iff_iff.mpr
  simp [edgesOn,G.adj_comm]

theorem triple {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (a b c : Fin n) :
    edge G (mask {a,b,c}) = true ↔ G.Adj a b ∨ G.Adj b c ∨ G.Adj a c := by
  simp [edgesOn,G.adj_comm]
  grind [G.adj_comm]

def active {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Finset (Fin n) :=
  Finset.univ.filter fun i => ∃ j, G.Adj i j

theorem activeHit {n} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {i} (h : i ∈ active G) : dep i (edge G) := by
  obtain ⟨j,hj⟩ := (Finset.mem_filter.mp h).2
  refine ⟨mask {j},mask {i,j},?_,?_⟩
  · intro a ha
    simp [mask,ha]
  · simp [edgeSingle,edgePair,hj]

theorem endsDiff {n} {G H : SimpleGraph (Fin n)} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (apart : ∀ a b, G.Adj a b → ¬ H.Adj a b) (has : ∃ a b, G.Adj a b) : edge G ≠ edge H := by
  obtain ⟨a,b,ab⟩ := has
  intro e
  have h := congrFun e (mask {a,b})
  simp [edgePair,ab,apart a b ab] at h

def matching {n} (G : SimpleGraph (Fin n)) := ∀ a b c, G.Adj a b → G.Adj a c → b = c

theorem adjFace {n} {G H : SimpleGraph (Fin n)} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (apart : ∀ a b, G.Adj a b → ¬ H.Adj a b) {i j : Fin n}
    (ij : G.Adj i j) (activeI : i ∈ active H) : Face i j (edge G) (edge H) := by
  obtain ⟨a,ia⟩ := (Finset.mem_filter.mp activeI).2
  have no : ¬ G.Adj i a := fun e => apart _ _ e ia
  have gt : edge G (mask {i,j,a}) = true := (triple ..).2 (Or.inl ij)
  have ht : edge H (mask {i,j,a}) = true := (triple ..).2 (Or.inr (Or.inr ia))
  refine ⟨mask {a},mask {i,a},mask {i,j,a},?_,?_,?_,?_⟩
  · intro k ki kj
    simp [mask,ki,kj]
  all_goals simp [edgeSingle,edgePair,ia,no,gt,ht]

theorem swapFace {n} {i j : Fin n} {f g} (fc : Face i j f g) : Face i j g f := by
  obtain ⟨a,b,c,d,ab,ac,bc⟩ := fc
  exact ⟨a,b,c,d,fun e => ab (congrArg Prod.swap e),fun e => ac (congrArg Prod.swap e),fun e => bc (congrArg Prod.swap e)⟩

theorem mFace {n} {G H : SimpleGraph (Fin n)} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (mg : matching G) (mh : matching H) (apart : ∀ a b, G.Adj a b → ¬ H.Adj a b)
    {i j} (hi : i ∈ active G ∩ active H) (hj : j ∈ active G ∩ active H) (ij : i ≠ j) :
    Face i j (edge G) (edge H) := by
  obtain ⟨ig,ih⟩ := Finset.mem_inter.mp hi
  obtain ⟨jg,jh⟩ := Finset.mem_inter.mp hj
  by_cases e : G.Adj i j
  · exact adjFace apart e ih
  by_cases d : H.Adj i j
  · exact swapFace (adjFace (fun a b h g => apart a b g h) d ig)
  obtain ⟨a,ia⟩ := (Finset.mem_filter.mp ig).2
  obtain ⟨b,jb⟩ := (Finset.mem_filter.mp jh).2
  have bi : b ≠ i := by rintro rfl; exact d jb.symm
  have aj : a ≠ j := by rintro rfl; exact e ia
  have gab : ¬ G.Adj a b := fun ab => bi (mg a b i ab ia.symm)
  have hab : ¬ H.Adj a b := fun ab => aj (mh b a j ab.symm jb.symm)
  have hib : ¬ H.Adj i b := fun ib => ij (mh b i j ib.symm jb.symm)
  have gja : ¬ G.Adj j a := fun ja => ij (mg a i j ia.symm ja.symm)
  have fa : edge G (mask {i,a,b}) = true := (triple ..).2 (Or.inl ia)
  have ga : edge H (mask {i,a,b}) = false := Bool.eq_false_iff.mpr (by simp [triple,apart _ _ ia,hab,hib])
  have fb : edge G (mask {j,a,b}) = false := Bool.eq_false_iff.mpr (by
    have h : ¬ G.Adj j b := fun h => apart _ _ h jb
    simp [triple,gja,gab,h])
  have gb : edge H (mask {j,a,b}) = true := (triple ..).2 (Or.inr (Or.inr jb))
  refine ⟨mask {a,b},mask {i,a,b},mask {j,a,b},?_,?_,?_,?_⟩
  · intro k ki kj
    simp [mask,ki,kj]
  all_goals simp [edgePair,gab,hab,fa,ga,fb,gb]

theorem raw_dep {n} (i j : Fin n) : dep i (varF j) ↔ i = j := by
  constructor
  · rintro ⟨x,y,h,d⟩
    by_contra e
    exact d (h j (Ne.symm e))
  · rintro rfl
    exact ⟨fun _ => false,mask {i},fun k hk => by simp [mask,hk],by simp [varF,mask]⟩

theorem rawCount {n} {G H : SimpleGraph (Fin n)} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (mg : matching G) (mh : matching H) (apart : ∀ a b, G.Adj a b → ¬ H.Adj a b)
    (has : ∃ a b, G.Adj a b) {k} (hr : Run {edge G,edge H} k (src Finset.univ)) :
    (active G).card + (active H).card ≤ k+2 := by
  classical
  let I := active G ∩ active H
  obtain ⟨T,sub,dt,bd⟩ := countRun (edge G) (edge H) I (fun i hi =>
    ⟨activeHit (Finset.mem_inter.mp hi).1,activeHit (Finset.mem_inter.mp hi).2⟩)
    (fun _ hi _ hj ij => mFace mg mh apart hi hj ij) (endsDiff apart has) hr
  have read {i : Fin n} {w} (hw : w ∈ readers i T) : w = varF i := by
    obtain ⟨hw,d⟩ := (readMem ..).1 hw
    rcases sub w hw with ⟨b,rfl⟩ | ⟨j,hj,rfl⟩
    · obtain ⟨x,y,_,h⟩ := d
      exact (h rfl).elim
    · rw [(raw_dep i j).mp d]
      rfl
  have hit {i} (hi : i ∈ active G ∪ active H) : (readers i T).Nonempty := by
    apply depHit dt
    exact (Finset.mem_union.mp hi).imp activeHit activeHit
  have l : I ⊆ lone I T := by
    intro i hi
    obtain ⟨w,hw⟩ := hit (Finset.mem_union_left _ (Finset.mem_inter.mp hi).1)
    apply Finset.mem_filter.mpr
    refine ⟨hi,Finset.card_eq_one.mpr ⟨w,?_⟩⟩
    ext v
    simp only [Finset.mem_singleton]
    exact ⟨fun e => (read e).trans (read hw).symm,fun e => e ▸ hw⟩
  have bound : (active G ∪ active H).card ≤ T.card := by
    apply Finset.card_le_card_of_injOn varF
    · intro i hi
      obtain ⟨w,hw⟩ := hit hi
      exact read hw ▸ ((readMem ..).1 hw).1
    · intro i _ j _ e
      exact (raw_dep i j).mp (e ▸ (raw_dep i i).2 rfl)
  have lc := Finset.card_le_card l
  have eq := Finset.card_union_add_card_inter (active G) (active H)
  change _ + I.card = _ at eq
  omega

def ends {n} (E : Finset (Sym2 (Fin n))) : Finset (Fin n) :=
  Finset.univ.filter fun i => ∃ j, s(i,j) ∈ E

theorem endsCount {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (mg : matching G)
    (E : Finset (Sym2 (Fin n))) (sub : E ⊆ G.edgeFinset) : (ends E).card = 2*E.card := by
  classical
  induction E using Finset.induction_on with
  | empty => simp [ends]
  | @insert e E he ih =>
    induction e using Sym2.inductionOn with
    | _ a b =>
      have ab : G.Adj a b := by simpa using sub (Finset.mem_insert_self s(a,b) E)
      have sub' := Finset.Subset.trans (Finset.subset_insert _ _) sub
      have val := ih sub'
      have na : a ∉ ends E := by
        intro h
        obtain ⟨j,hj⟩ := (Finset.mem_filter.mp h).2
        have aj : G.Adj a j := by simpa using sub' hj
        exact he (mg a j b aj ab ▸ hj)
      have nb : b ∉ ends E := by
        intro h
        obtain ⟨j,hj⟩ := (Finset.mem_filter.mp h).2
        have bj : G.Adj b j := by simpa using sub' hj
        rw [mg b j a bj ab.symm,Sym2.eq_swap] at hj
        exact he hj
      have eq : ends (insert s(a,b) E) = insert a (insert b (ends E)) := by
        ext i
        simp [ends,exists_or]
        tauto
      rw [eq,Finset.card_insert_of_notMem (by simpa [ab.ne] using na),Finset.card_insert_of_notMem nb,
        Finset.card_insert_of_notMem he]
      omega

theorem activeCard {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (mg : matching G) :
    (active G).card = 2*G.edgeFinset.card := by
  have eq : active G = ends G.edgeFinset := by
    ext i
    simp [active,ends]
  rw [eq]
  exact endsCount G mg _ (fun _ h => h)

def sumEdges {n} (E : Finset (Sym2 (Fin n))) : F n := fun x =>
  decide (∃ a b, s(a,b) ∈ E ∧ x a = true ∧ x b = true)

theorem sumEq {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    sumEdges G.edgeFinset = edge G := by
  funext x
  simp [sumEdges,edge]

theorem sumInsert {n} (a b : Fin n) (E : Finset (Sym2 (Fin n))) :
    sumEdges (insert s(a,b) E) = bin false (bin true (varF a) (varF b)) (sumEdges E) := by
  funext x
  apply Bool.eq_iff_iff.mpr
  simp [sumEdges,bin,varF]
  constructor
  · rintro ⟨i,j,((⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) | he),hi,hj⟩
    · exact Or.inl ⟨hi,hj⟩
    · exact Or.inl ⟨hj,hi⟩
    · exact Or.inr ⟨i,j,he,hi,hj⟩
  · rintro (⟨ha,hb⟩ | ⟨i,j,he,hi,hj⟩)
    · exact ⟨a,b,Or.inl (Or.inl ⟨rfl,rfl⟩),ha,hb⟩
    · exact ⟨i,j,Or.inr he,hi,hj⟩

theorem buildEdges {n} (E : Finset (Sym2 (Fin n))) (hn : E.Nonempty) (S : Set (F n))
    (hs : ∀ i, varF i ∈ S) : Build (2*E.card-1) S (insert (sumEdges E) S) := by
  classical
  induction E using Finset.induction_on with
  | empty => simp at hn
  | @insert e E he ih =>
    induction e using Sym2.inductionOn with
    | _ a b =>
      let w := bin true (varF a) (varF b)
      have hop : Op S w := Or.inr ⟨true,_,hs a,_,hs b,rfl⟩
      by_cases ne : E.Nonempty
      · let T := insert (sumEdges E) S
        have wop : Op T w := op_mono (Set.subset_insert ..) hop
        have uop : Op (insert w T) (sumEdges (insert s(a,b) E)) :=
          Or.inr ⟨false,w,Set.mem_insert ..,_,Set.mem_insert_of_mem _ (Set.mem_insert ..),sumInsert a b E⟩
        have builder := build_then (build_then (ih ne) (build_op wop)) (build_op uop)
        have pos := ne.card_pos
        have count : 2*(insert s(a,b) E).card-1 = 2*E.card-1+1+1 := by
          rw [Finset.card_insert_of_notMem he]; omega
        rw [count]
        apply build_then builder (l := 0)
        apply build_ext
        apply Set.insert_subset_insert
        exact fun _ h => Or.inr (Or.inr h)
      · have emp := Finset.not_nonempty_iff_eq_empty.mp ne
        subst E
        have eq : sumEdges (insert s(a,b) ∅) = w := by
          rw [sumInsert]
          funext x
          simp [sumEdges,bin,w]
        rw [eq]
        simpa using build_op hop

theorem buildPair {n s} (G H : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (eg : ∃ a b, G.Adj a b) (eh : ∃ a b, H.Adj a b)
    (hs : 2*G.edgeFinset.card+2*H.edgeFinset.card ≤ s+2) :
    ∃ C : Circuit, FanInTwo C ∧ C.size ≤ s ∧ ∃ o p : Nat, ∀ x : X n,
      (C.wires (List.ofFn x)).getD o false = edge G x ∧ (C.wires (List.ofFn x)).getD p false = edge H x := by
  have nonempty (A : SimpleGraph (Fin n)) [DecidableRel A.Adj] (ha : ∃ a b, A.Adj a b) : A.edgeFinset.Nonempty := by
    obtain ⟨a,b,h⟩ := ha
    exact ⟨s(a,b),by simpa using h⟩
  let S := Set.range (@varF n)
  have g := buildEdges G.edgeFinset (nonempty G eg) S (fun i => ⟨i,rfl⟩)
  have h := buildEdges H.edgeFinset (nonempty H eh) (insert (edge G) S) (fun i => Or.inr ⟨i,rfl⟩)
  rw [sumEq] at g h
  let O := ({edge G,edge H} : Set (F n))
  have stop : Run O 0 (insert (edge H) (insert (edge G) S)) := by
    rintro w (rfl | hw)
    exact Or.inr (Or.inl rfl)
    exact Or.inl (Set.mem_singleton_iff.mp hw)
  have run := g O _ (h O _ stop)
  obtain ⟨A,hf,ha,out⟩ := realize run [] (by intro z hz; simp at hz) (by
    rintro _ ⟨i,rfl⟩
    exact ⟨i.val,by simp,fun x => by simp [W,varF,List.getD_eq_getElem?_getD]⟩)
  obtain ⟨i,_,hi⟩ := out (by simp [O] : edge G ∈ O)
  obtain ⟨j,_,hj⟩ := out (by simp [O] : edge H ∈ O)
  have cg := (nonempty G eg).card_pos
  have ch := (nonempty H eh).card_pos
  exact ⟨⟨A,0⟩,hf,by change A.length ≤ s; simp at ha; omega,i,j,fun x => ⟨hi x,hj x⟩⟩

theorem necessary {n s} (G H : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (mg : matching G) (mh : matching H) (apart : ∀ a b, G.Adj a b → ¬ H.Adj a b)
    (eg : ∃ a b, G.Adj a b) (C : Circuit) (hf : FanInTwo C) (hs : C.size ≤ s) (i j : Nat)
    (ev : ∀ x : X n, (C.wires (List.ofFn x)).getD i false = edge G x ∧
      (C.wires (List.ofFn x)).getD j false = edge H x) :
    2*G.edgeFinset.card+2*H.edgeFinset.card ≤ s+2 := by
  let O := ({edge G,edge H} : Set (F n))
  have hrun : Run O C.gates.length (src Finset.univ) := by
    apply simulate C.gates hf (fun x : X n => List.ofFn x) n (by simp)
    · exact fun b => Or.inl ⟨b,rfl⟩
    · intro w
      by_cases hw : w < n
      · exact Or.inr ⟨⟨w,hw⟩,Finset.mem_univ _,by funext x; simp [atWire,hw,List.getD_eq_getElem?_getD]⟩
      · exact Or.inl ⟨false,by funext x; simp [atWire,hw,List.getD_eq_getElem?_getD]⟩
    · rintro w (rfl | hw)
      · exact ⟨i,funext (fun x => (ev x).1)⟩
      · rw [Set.mem_singleton_iff.mp hw]
        exact ⟨j,funext (fun x => (ev x).2)⟩
  have bound := rawCount mg mh apart eg hrun
  rw [activeCard G mg,activeCard H mh] at bound
  exact bound.trans (Nat.add_le_add_right hs 2)

end PEqualNP.Outside.L_meta_623_aux

theorem PEqualNP.Outside.L_meta_623 :
∀ (n s : ℕ) (G1 G2 : SimpleGraph (Fin n)) [DecidableRel G1.Adj] [DecidableRel G2.Adj], (∀ a b c : Fin n, G1.Adj a b → G1.Adj a c → b = c) → (∀ a b c : Fin n, G2.Adj a b → G2.Adj a c → b = c) → (∀ a b : Fin n, G1.Adj a b → ¬ G2.Adj a b) → (∃ a b : Fin n, G1.Adj a b) → (∃ a b : Fin n, G2.Adj a b) → ((∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ s ∧ ∃ o1 o2 : ℕ, ∀ x : Fin n → Bool, (C.wires (List.ofFn x)).getD o1 false = decide (∃ a b : Fin n, G1.Adj a b ∧ x a = true ∧ x b = true) ∧ (C.wires (List.ofFn x)).getD o2 false = decide (∃ a b : Fin n, G2.Adj a b ∧ x a = true ∧ x b = true)) ↔ 2 * G1.edgeFinset.card + 2 * G2.edgeFinset.card ≤ s + 2) := by
  intro n s G H _ _ mg mh apart eg eh
  constructor
  · rintro ⟨C,hf,hs,i,j,ev⟩
    exact PEqualNP.Outside.L_meta_623_aux.necessary G H mg mh apart eg C hf hs i j ev
  · exact PEqualNP.Outside.L_meta_623_aux.buildPair G H eg eh
