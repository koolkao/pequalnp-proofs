import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148373

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity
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

theorem W_input (A : List Gate) (x : List Bool) (i : Nat) (hi : i < x.length) :
    (W A x).getD i false = x.getD i false := by
  have := W_getD_prefix [] A x i (by simpa using hi)
  simpa [W] using this

theorem W_last (A : List Gate) (g : Gate) (x : List Bool) :
    (W (A ++ [g]) x).getD (x.length + A.length) false =
      g.op.eval (g.inputs.map fun i => (W A x).getD i false) := by
  rw [W_concat, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [W_length]), W_length]
  simp

theorem W_beyond (A : List Gate) (x : List Bool) (i : Nat) (hi : x.length + A.length ≤ i) :
    (W A x).getD i false = false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [W_length]; exact hi)]
  rfl

theorem ofFn_getD {n : Nat} (x : Fin n → Bool) (j : Nat) :
    (List.ofFn x).getD j false = if h : j < n then x ⟨j, h⟩ else false := by
  by_cases h : j < n
  · simp [h, List.getD_eq_getElem?_getD]
  · simp [h, List.getD_eq_getElem?_getD]


abbrev X (n : ℕ) := Fin n → Bool
abbrev F (n : ℕ) := X n → Bool

def Base {n : ℕ} (f : F n) : Prop := (∃ b, f = fun _ => b) ∨ ∃ i : Fin n, f = fun x => x i

def legal (op : GateOp) := op = .and ∨ op = .or ∨ op = .not

def applyGate {n : ℕ} (op : GateOp) (l : List (F n)) : F n := fun x => op.eval (l.map fun f => f x)

def Can {n : ℕ} (A : F n → Prop) (f : F n) : ℕ → Prop
  | 0 => A f
  | s+1 => A f ∨ ∃ op l, legal op ∧ (l.length ≤ 2 ∧ (op = .not → l.length ≤ 1)) ∧ (∀ v ∈ l, A v) ∧
      Can (fun v => A v ∨ v = applyGate op l) f s

theorem fromWires {n : ℕ} (gs : List Gate) (A : F n → Prop) (w : X n → List Bool)
    (hc : ∀ g ∈ gs, legal g.op ∧ g.inputs.length ≤ 2)
    (hA : ∀ i, A (fun x => (w x).getD i false)) (hw : ∃ m, ∀ x, (w x).length = m) (o : ℕ) :
    Can A (fun x => (W gs (w x)).getD o false) gs.length := by
  classical
  induction gs generalizing w A with
  | nil => exact hA o
  | cons g gs ih =>
    obtain ⟨m,hm⟩ := hw
    let ins := if g.op = .not then g.inputs.take 1 else g.inputs
    let l := ins.map fun i (x : X n) => (w x).getD i false
    let w' := fun x => w x ++ [applyGate g.op l x]
    have h (x) : W (g :: gs) (w x) = W gs (w' x) := by
      by_cases ho : g.op = .not
      · cases e : g.inputs <;> simp [W,w',l,ins,applyGate,ho,GateOp.eval,e]
      · simp [W,w',l,ins,applyGate,Function.comp_def,ho]
    simp only [h,List.length_cons]
    apply Or.inr
    refine ⟨g.op,l,(hc g (by simp)).1,by have hh := (hc g (by simp)).2; by_cases ho : g.op = .not <;> simp [l,ins,ho,hh],?_,?_⟩
    · intro v hv
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
      exact hA i
    · apply ih (A := fun v => A v ∨ v = applyGate g.op l) (w := w') (fun t ht => hc t (by simp [ht])) _ ⟨m+1,by simp [w',hm]⟩
      intro i
      by_cases hi : i = m
      · right
        subst i
        funext x
        simp [w',List.getD_eq_getElem?_getD,hm]
      · left
        convert hA i using 1
        funext x
        by_cases lt : i < m
        · simp [w',List.getD_eq_getElem?_getD,List.getElem?_append_left (by rw [hm]; exact lt : i < (w x).length)]
        · have h₁ : (w' x).length ≤ i := by simp [w',hm]; omega
          have h₂ : (w x).length ≤ i := by rw [hm]; omega
          simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_none h₁,List.getElem?_eq_none h₂]

theorem fromCircuit {n : ℕ} (C : Circuit) (h : FanInTwo C) :
    Can Base (fun x : X n => C.eval (List.ofFn x)) C.size := by
  apply fromWires C.gates Base List.ofFn (fun g hg => ⟨(h g hg).1,(h g hg).2⟩) _ ⟨n,by simp⟩
  intro i
  by_cases hi : i < n
  · exact Or.inr ⟨⟨i,hi⟩,funext (fun x => by simp [hi])⟩
  · exact Or.inl ⟨false,funext (fun x => by simp [hi])⟩

def Available {n : ℕ} (gs : List Gate) (f : F n) := (∃ b, f = fun _ => b) ∨
  ∃ i, i < n+gs.length ∧ ∀ x, (W gs (List.ofFn x)).getD i false = f x

theorem collapse {n : ℕ} (A : F n → Prop) (hC : ∀ b, A (fun _ => b))
    (op : GateOp) (ho : legal op) (l : List (F n)) (hl : l.length ≤ 2 ∧ (op = .not → l.length ≤ 1))
    (hA : ∀ f ∈ l, A f) (he : ∃ b, (fun _ => b) ∈ l) : A (applyGate op l) := by
  obtain ⟨b,hb⟩ := he
  match l with
  | [] => simp at hb
  | [u] =>
    simp only [List.mem_singleton] at hb
    subst u
    exact hC (op.eval [b])
  | [u,v] =>
    have hu := hA u (by simp)
    have hv := hA v (by simp)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    have hn : op ≠ .not := by intro h; have := hl.2 h; simp at this
    rcases hb with e | e <;> first | subst u | subst v
    all_goals rcases ho with rfl | rfl | rfl <;> cases b
    all_goals first | contradiction | (unfold applyGate; simp [GateOp.eval]; first | exact hC _ | assumption)
  | _::_::_::_ => simp at hl

theorem realize {n : ℕ} (gs : List Gate) (op : GateOp) (l : List (F n))
    (hgs : FanInTwo ⟨gs,0⟩) (ho : legal op) (hl : l.length ≤ 2 ∧ (op = .not → l.length ≤ 1))
    (hw : ∀ v ∈ l, Available gs v) : ∃ gs' : List Gate, gs'.length ≤ gs.length+1 ∧ FanInTwo ⟨gs',0⟩ ∧
      (∀ v : F n, Available gs v → Available gs' v) ∧ Available gs' (applyGate op l) := by
  classical
  by_cases he : ∃ b, (fun _ => b) ∈ l
  · exact ⟨gs,by omega,hgs,fun _ h => h,collapse _ (fun b => Or.inl ⟨b,rfl⟩) op ho l hl hw he⟩
  · have wire (v : {v // v ∈ l}) : ∃ i, i < n+gs.length ∧ ∀ x, (W gs (List.ofFn x)).getD i false = v.val x := by
      rcases hw v.val v.property with ⟨b,h⟩ | h
      · exact False.elim (he ⟨b,h ▸ v.property⟩)
      · exact h
    let g := Gate.mk op (l.attach.map fun v => (wire v).choose)
    refine ⟨gs++[g],by simp,?_,?_,?_⟩
    · intro u hu
      change u ∈ gs++[g] at hu
      rcases List.mem_append.mp hu with hu | hu
      · exact hgs u hu
      · obtain rfl := List.mem_singleton.mp hu
        exact ⟨ho,by simpa [g] using hl.1⟩
    · rintro v (h | ⟨i,hi,h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨i,by simp; omega,fun x => (W_getD_prefix gs [g] (List.ofFn x) i (by simpa using hi)).trans (h x)⟩
    · refine Or.inr ⟨n+gs.length,by simp,?_⟩
      intro x
      have h := W_last gs g (List.ofFn x)
      simp only [List.length_ofFn] at h
      rw [h]
      unfold applyGate
      congr 1
      change (l.attach.map _).map _ = _
      rw [List.map_map, ← List.attach_map_val (l := l) (f := fun v : F n => v x)]
      apply List.map_congr_left
      intro v _
      exact (wire v).choose_spec.2 x

theorem compileCan {n : ℕ} (s : ℕ) (A : F n → Prop) (f : F n) (gs : List Gate)
    (h : Can A f s) (hgs : FanInTwo ⟨gs,0⟩) (hA : ∀ v, A v → Available gs v) :
    ∃ T : List Gate, T.length ≤ gs.length+s ∧ FanInTwo ⟨T,0⟩ ∧ Available T f := by
  induction s generalizing gs A with
  | zero => exact ⟨gs,by omega,hgs,hA _ h⟩
  | succ s ih =>
    rcases h with hf | ⟨op,l,ho,hl,hm,hr⟩
    · exact ⟨gs,by omega,hgs,hA _ hf⟩
    · obtain ⟨B,lb,hb,pres,hv⟩ := realize gs op l hgs ho hl (fun v h => hA v (hm v h))
      obtain ⟨T,lt,ht,hout⟩ := ih _ B hr hb (fun v h => h.elim (fun e => pres v (hA v e)) (fun e => e ▸ hv))
      exact ⟨T,by omega,ht,hout⟩

theorem equivCan {n : ℕ} (f : F n) (s : ℕ) (nc : ∃ x y, f x ≠ f y) :
    Can Base f s → HasCircuitSize n f s := by
  intro h
  have base : ∀ v : F n, Base v → Available [] v := by
    rintro v (h | ⟨i,rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i.val,by simp,fun x => by simp [W]⟩
  obtain ⟨T,lt,hT,(⟨b,hb⟩ | ⟨i,_,ev⟩)⟩ := compileCan s _ f [] h (by simp [FanInTwo]) base
  · obtain ⟨x,y,he⟩ := nc
    simp [hb] at he
  · exact ⟨⟨T,i⟩,hT,by simpa [Circuit.size] using lt,ev⟩

theorem fixed {n : ℕ} {g : F n} {p : Fin n}
    (h : ∀ x, g (Function.update x p (!(x p))) = g x) (x : X n) (b : Bool) :
    g (Function.update x p b) = g x := by
  by_cases eq : b = x p
  · simp [eq]
  · have he : b = !(x p) := by cases b <;> cases hv : x p <;> simp_all
    exact he ▸ h x

theorem bits {n : ℕ} {g : F n} (h : ∃ x y, g x ≠ g y) :
    (∃ x, g x = true) ∧ ∃ y, g y = false := by
  obtain ⟨x,y,d⟩ := h
  cases hx : g x <;> cases hy : g y <;> simp_all <;> grind

abbrev Fn (α : Type) := α → Bool

def bin (p : Bool) {α : Type} (a b : Fn α) : Fn α :=
  fun x => if p then a x && b x else a x || b x

def Op {α : Type} (S : Set (Fn α)) (v : Fn α) : Prop :=
  (∃ a ∈ S, v = fun x => !(a x)) ∨ ∃ p a, a ∈ S ∧ ∃ b ∈ S, v = bin p a b

theorem op_mono {α : Type} {S T : Set (Fn α)} (h : S ⊆ T) {v} (hv : Op S v) : Op T v := by
  rcases hv with ⟨a,ha,rfl⟩ | ⟨p,a,ha,b,hb,rfl⟩
  · exact Or.inl ⟨a,h ha,rfl⟩
  · exact Or.inr ⟨p,a,h ha,b,h hb,rfl⟩

def Der {α : Type} (S : Set (Fn α)) (f : Fn α) : Nat → Prop
  | 0 => f ∈ S
  | k+1 => f ∈ S ∨ ∃ v, Op S v ∧ Der (insert v S) f k

theorem direct {α} {S : Set (Fn α)} {v} (h : v ∈ S) (k) : Der S v k := by
  cases k
  exact h
  exact Or.inl h

theorem extendD {α} {S T : Set (Fn α)} {f k l} (h : Der S f k) (st : S ⊆ T) (kl : k ≤ l) : Der T f l := by
  induction k generalizing S T l with
  | zero => exact direct (st h) _
  | succ k ih =>
    rcases h with hf | ⟨v,op,tail⟩
    · exact direct (st hf) _
    · cases l with
      | zero => omega
      | succ l => exact Or.inr ⟨v,op_mono st op,ih tail (Set.insert_subset_insert st) (by omega)⟩


theorem transport {α β : Type} (R : α → β → Prop) {S : Set (Fn α)} {T : Set (Fn β)} {f k}
    (h : Der S f k) (m : ∀ v ∈ S, ∃ w ∈ T, ∀ x y, R x y → v x = w y) :
    ∃ g, Der T g k ∧ ∀ x y, R x y → f x = g y := by
  induction k generalizing S T with
  | zero =>
    obtain ⟨g,hg,e⟩ := m f h
    exact ⟨g,hg,e⟩
  | succ k ih =>
    rcases h with hf | ⟨v,op,tail⟩
    · obtain ⟨g,hg,e⟩ := m f hf
      exact ⟨g,Or.inl hg,e⟩
    · have step : ∃ w, Op T w ∧ ∀ x y, R x y → v x = w y := by
        rcases op with ⟨a,ha,rfl⟩ | ⟨p,a,ha,b,hb,rfl⟩
        · obtain ⟨a',ha',ea⟩ := m _ ha
          exact ⟨_,Or.inl ⟨_,ha',rfl⟩,fun x y h => congrArg Bool.not (ea x y h)⟩
        · obtain ⟨a',ha',ea⟩ := m _ ha
          obtain ⟨b',hb',eb⟩ := m _ hb
          exact ⟨_,Or.inr ⟨p,_,ha',_,hb',rfl⟩,fun x y h => by simp [bin,ea x y h,eb x y h]⟩
      obtain ⟨w,hw,ew⟩ := step
      obtain ⟨g,hg,e⟩ := ih tail (T := insert w T) (by
        rintro t (rfl | ht)
        · exact ⟨_,Set.mem_insert ..,ew⟩
        · obtain ⟨u,hu,e⟩ := m _ ht
          exact ⟨_,Set.mem_insert_of_mem _ hu,e⟩)
      exact ⟨g,Or.inr ⟨_,hw,hg⟩,e⟩

theorem appendOp {α} {S : Set (Fn α)} {f k} (h : Der S f k) (op : Bool) {a} (ha : a ∈ S) :
    Der S (bin op a f) (k+1) := by
  induction k generalizing S with
  | zero => exact Or.inr ⟨_,Or.inr ⟨op,a,ha,f,h,rfl⟩,Set.mem_insert ..⟩
  | succ k ih =>
    rcases h with hf | ⟨v,hv,ht⟩
    · exact Or.inr ⟨_,Or.inr ⟨op,a,ha,f,hf,rfl⟩,Or.inl (Set.mem_insert ..)⟩
    · exact Or.inr ⟨v,hv,ih ht (Set.mem_insert_of_mem _ ha)⟩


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
    (S : Set (Fn α)) (f : Fn α) (hc : ∀ b : Bool, (fun _ => b) ∈ S)
    (hw : ∀ i, atWire w i ∈ S)
    (ho : f ∈ Set.range (atWire (fun x => execute gs (w x)))) :
    Der S f gs.length := by
  induction gs generalizing w d S with
  | nil =>
    obtain ⟨i,rfl⟩ := ho
    exact hw i
  | cons g gs ih =>
    let v : Fn α := fun x => g.op.eval (g.inputs.map fun i => (w x).getD i false)
    let w' := fun x => w x ++ [v x]
    have h := hgs g (by simp)
    refine Or.inr ⟨v,gate_step w S hc hw g h.1 h.2,ih (fun t ht => hgs t (List.mem_cons_of_mem _ ht))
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

def initial (n : Nat) : Set (Fn (X n)) := {v | Base v}

theorem origDer {n s} {f : F n} (h : HasCircuitSize n f s) : Der (initial n) f s := by
  obtain ⟨C,hf,hl,ev⟩ := h
  apply extendD (k := C.size) (S := initial n) _ (fun _ e => e) hl
  apply simulate C.gates hf List.ofFn n (by simp) (initial n) f (fun b => Or.inl ⟨b,rfl⟩)
  · intro i
    by_cases hi : i < n
    · exact Or.inr ⟨⟨i,hi⟩,funext (fun x => by simp [atWire,hi])⟩
    · exact Or.inl ⟨false,funext (fun x => by simp [atWire,hi])⟩
  · exact ⟨C.output,funext ev⟩

theorem toCan {n} {S : Set (F n)} {f k} (h : Der S f k) : Can (fun v => v ∈ S) f k := by
  induction k generalizing S with
  | zero => exact h
  | succ k ih =>
    rcases h with hf | ⟨v,hv,ht⟩
    · exact Or.inl hf
    · have step (op l) (hop : legal op) (hl : l.length ≤ 2 ∧ (op = .not → l.length ≤ 1))
          (hm : ∀ w ∈ l, w ∈ S) (eq : applyGate op l = v) : Can (fun v => v ∈ S) f (k+1) := by
        refine Or.inr ⟨op,l,hop,hl,hm,ih (S := {w | w ∈ S ∨ w = applyGate op l}) (extendD ht ?_ (by rfl))⟩
        rintro w (rfl | hw)
        exact Or.inr eq.symm
        exact Or.inl hw
      rcases hv with ⟨a,ha,rfl⟩ | ⟨p,a,ha,b,hb,rfl⟩
      · exact step .not [a] (Or.inr (Or.inr rfl)) (by simp) (by simpa) rfl
      · cases p
        · exact step .or [a,b] (Or.inr (Or.inl rfl)) (by simp) (by simp [ha,hb])
            (by funext x; simp [applyGate,GateOp.eval,bin])
        · exact step .and [a,b] (Or.inl rfl) (by simp) (by simp [ha,hb])
            (by funext x; simp [applyGate,GateOp.eval,bin])


def Rch {α : Type} (S : Set (Fn α)) (P : Set (Fn α) → Prop) : Nat → Prop
  | 0 => P S
  | k+1 => P S ∨ ∃ v, Op S v ∧ Rch (insert v S) P k


def active (g : Gate) : List Nat :=
  GateOp.casesOn (motive := fun _ => List Nat) g.op g.inputs g.inputs (g.inputs.take 1)
    (fun _ => g.inputs) g.inputs

def val (g : Gate) (w : List Bool) := g.op.eval (g.inputs.map fun i => w.getD i false)

theorem val_congr (g : Gate) (x z : List Bool)
    (h : ∀ i ∈ active g, x.getD i false = z.getD i false) : val g x = val g z := by
  rcases g with ⟨op, l⟩
  cases op <;> unfold val <;> try (congr 1; apply List.map_congr_left; exact h)
  cases l with
  | nil => rfl
  | cons i l =>
    have hi := h i (by simp [active])
    simpa [val, GateOp.eval] using congrArg Bool.not hi

theorem upd {n : Nat} (x : Fin n → Bool) (y : Fin n) (b : Bool) (i : Nat) (hi : i ≠ y.val) :
    (List.ofFn (Function.update x y b)).getD i false = (List.ofFn x).getD i false := by
  by_cases h : i < n
  · simp [List.getD_eq_getElem?_getD, h, Function.update_of_ne, Fin.ext_iff, hi]
  · simp [List.getD_eq_getElem?_getD, h]

theorem gate_split {gs : List Gate} {j : Nat} {g : Gate} (h : gs[j]? = some g) :
    ∃ A B, gs = A ++ g :: B ∧ A.length = j := by
  induction gs generalizing j with
  | nil => simp at h
  | cons a gs ih =>
    cases j with
    | zero =>
      simp at h
      exact ⟨[], gs, by simp [h], rfl⟩
    | succ j =>
      obtain ⟨A, B, he, hl⟩ := ih (by simpa using h : gs[j]? = some g)
      exact ⟨a :: A, B, by simp [he], by simp [hl]⟩

theorem idx_gate {gs A B : List Gate} {g : Gate} (he : gs = A ++ g :: B) :
    gs[A.length]? = some g := by
  simp [he]

theorem W_cons (g : Gate) (gs : List Gate) (x : List Bool) :
    W (g :: gs) x = W gs (x ++ [val g x]) := rfl

theorem W_append (A B : List Gate) (x : List Bool) : W (A ++ B) x = W B (W A x) := by
  simp [W, List.foldl_append]

theorem getD_snoc (x : List Bool) (v : Bool) (i : Nat) :
    (x ++ [v]).getD i false = if i < x.length then x.getD i false else if i = x.length then v else false := by
  by_cases h1 : i < x.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h1, h1]
  · by_cases h2 : i = x.length
    · subst h2
      simp [List.getD_eq_getElem?_getD]
    · have h3 : x.length < i := by omega
      have e : (x ++ [v])[i]? = none := List.getElem?_eq_none (by simp; omega)
      simp [List.getD_eq_getElem?_getD, e, h1, h2]

theorem indK (κ : Nat → Prop) (gs : List Gate) (x z : List Bool) (hlen : x.length = z.length)
    (hκ : ∀ i, κ i → i < x.length)
    (hin : ∀ i, ¬ κ i → x.getD i false = z.getD i false)
    (hg : ∀ g ∈ gs, ∀ i ∈ active g, ¬ κ i) :
    ∀ i, ¬ κ i → (W gs x).getD i false = (W gs z).getD i false := by
  induction gs generalizing x z with
  | nil => exact hin
  | cons g gs ih =>
    have hv : val g x = val g z :=
      val_congr g x z (fun i hi => hin i (hg g (by simp) i hi))
    rw [W_cons, W_cons]
    apply ih
    · simp [hlen]
    · intro i hi
      have := hκ i hi
      simp
      omega
    · intro i hi
      rw [getD_snoc, getD_snoc, hv, hlen, hin i hi]
    · exact fun t ht => hg t (List.mem_cons_of_mem _ ht)

theorem red {α : Type} (w : α → List Bool) (S : Set (Fn α))
    (hc : ∀ b : Bool, (fun _ => b) ∈ S) (hw : ∀ i, atWire w i ∈ S) (g : Gate)
    (hop : g.op ∈ ({GateOp.and, .or, .not} : Set GateOp)) (hlen : g.inputs.length ≤ 2)
    (i : Nat) (hi : i ∈ active g) (b : Bool) (hb : atWire w i = fun _ => b) :
    (fun x => val g (w x)) ∈ S := by
  obtain ⟨op,ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  change op = _ ∨ op = _ ∨ op = _ at hop
  change ins.length ≤ 2 at hlen
  have hbx : ∀ x, (w x)[i]?.getD false = b := fun x => by
    simpa [atWire, List.getD_eq_getElem?_getD] using congrFun hb x
  rcases ins with _ | ⟨a,_ | ⟨c,_ | ⟨t,l⟩⟩⟩
  · rcases hop with rfl | rfl | rfl <;> simp [active] at hi
  · rcases hop with rfl | rfl | rfl
    · convert hw a using 1; funext x; simp [val, GateOp.eval, atWire]
    · convert hw a using 1; funext x; simp [val, GateOp.eval, atWire]
    · have e : i = a := by simpa [active] using hi
      subst e
      convert hc (!b) using 1
      funext x
      simp [val, GateOp.eval, hbx x]
  · rcases hop with rfl | rfl | rfl
    · have e : i = a ∨ i = c := by simpa [active] using hi
      rcases e with rfl | rfl
      · cases b
        · convert hc false using 1; funext x; simp [val, GateOp.eval, hbx x]
        · convert hw c using 1; funext x; simp [val, GateOp.eval, hbx x, atWire]
      · cases b
        · convert hc false using 1; funext x; simp [val, GateOp.eval, hbx x]
        · convert hw a using 1; funext x; simp [val, GateOp.eval, hbx x, atWire]
    · have e : i = a ∨ i = c := by simpa [active] using hi
      rcases e with rfl | rfl
      · cases b
        · convert hw c using 1; funext x; simp [val, GateOp.eval, hbx x, atWire]
        · convert hc true using 1; funext x; simp [val, GateOp.eval, hbx x]
      · cases b
        · convert hw a using 1; funext x; simp [val, GateOp.eval, hbx x, atWire]
        · convert hc true using 1; funext x; simp [val, GateOp.eval, hbx x]
    · have e : i = a := by simpa [active] using hi
      subst e
      convert hc (!b) using 1
      funext x
      simp [val, GateOp.eval, hbx x]
  · simp at hlen

theorem leR {α : Type} {S : Set (Fn α)} {P : Set (Fn α) → Prop} {k l}
    (h : Rch S P k) (kl : k ≤ l) : Rch S P l := by
  induction k generalizing S l with
  | zero =>
    cases l with
    | zero => exact h
    | succ l => exact Or.inl h
  | succ k ih =>
    cases l with
    | zero => omega
    | succ l =>
      rcases h with hP | ⟨v,op,tail⟩
      · exact Or.inl hP
      · exact Or.inr ⟨v,op,ih tail (by omega)⟩

theorem compR {α : Type} {S : Set (Fn α)} {P : Set (Fn α) → Prop} {k1 k2}
    (h : Rch S (fun U => Rch U P k2) k1) : Rch S P (k1 + k2) := by
  induction k1 generalizing S with
  | zero => exact leR h (by omega)
  | succ k ih =>
    rcases h with hP | ⟨v,op,tail⟩
    · exact leR hP (by omega)
    · have e : k + 1 + k2 = (k + k2) + 1 := by omega
      rw [e]
      exact Or.inr ⟨v,op,ih tail⟩

theorem derR {α : Type} {S : Set (Fn α)} {f : Fn α} {k} (h : Rch S (fun U => f ∈ U) k) :
    Der S f k := by
  induction k generalizing S with
  | zero => exact h
  | succ k ih =>
    rcases h with hP | ⟨v,op,tail⟩
    · exact Or.inl hP
    · exact Or.inr ⟨v,op,ih tail⟩

theorem simK {α : Type} (κ : Nat → Prop) (q : Gate → Bool)
    (hq : ∀ g, q g = true → ∃ i ∈ active g, κ i)
    (gs : List Gate) (hgs : FanInTwo ⟨gs,0⟩)
    (w : α → List Bool) (d : ℕ) (hl : ∀ x, (w x).length = d)
    (S : Set (Fn α)) (P : Set (Fn α) → Prop) (hc : ∀ b : Bool, (fun _ => b) ∈ S)
    (hw : ∀ i, atWire w i ∈ S)
    (hκ : ∀ i, κ i → i < d ∧ ∃ b : Bool, atWire w i = fun _ => b)
    (hP : ∀ U : Set (Fn α), S ⊆ U → (∀ i, atWire (fun x => W gs (w x)) i ∈ U) → P U) :
    Rch S P (gs.length - gs.countP q) := by
  induction gs generalizing w d S with
  | nil => exact hP S (fun _ e => e) hw
  | cons g gs ih =>
    let v : Fn α := fun x => val g (w x)
    let w' := fun x => w x ++ [v x]
    have h := hgs g (by simp)
    have hgs' : FanInTwo ⟨gs,0⟩ := fun t ht => hgs t (List.mem_cons_of_mem _ ht)
    have hl' : ∀ x, (w' x).length = d + 1 := fun x => by simp [w',hl]
    have hκ' : ∀ i, κ i → i < d + 1 ∧ ∃ b : Bool, atWire w' i = fun _ => b := by
      intro i hi
      obtain ⟨hid,b,hb⟩ := hκ i hi
      refine ⟨by omega,b,funext fun x => ?_⟩
      have := congrFun hb x
      simp only [atWire] at this
      simp only [atWire, w', getD_snoc, hl x, hid, ite_true, this]
    have hle := List.countP_le_length (p := q) (l := gs)
    have wires : ∀ T : Set (Fn α), v ∈ T → (∀ i, atWire w i ∈ T) → (∀ b : Bool, (fun _ => b) ∈ T) →
        ∀ i, atWire w' i ∈ T := by
      intro T hv hT hcT i
      by_cases h1 : i < d
      · convert hT i using 1
        funext x
        simp only [atWire, w', getD_snoc, hl x, h1, ite_true]
      · by_cases h2 : i = d
        · subst h2
          convert hv using 1
          funext x
          simp [atWire, w', hl x]
        · convert hcT false using 1
          funext x
          simp only [atWire, w', getD_snoc, hl x, h1, h2, ite_false]
    by_cases hqg : q g = true
    · obtain ⟨i,hi,hki⟩ := hq g hqg
      obtain ⟨_,b,hb⟩ := hκ i hki
      have hv : v ∈ S := red w S hc hw g h.1 h.2 i hi b hb
      have e : (g :: gs).length - (g :: gs).countP q = gs.length - gs.countP q := by
        simp [hqg]
      rw [e]
      exact ih hgs' w' (d+1) hl' S hc (wires S hv hw hc) hκ' hP
    · have e : (g :: gs).length - (g :: gs).countP q = (gs.length - gs.countP q) + 1 := by
        simp [hqg]
        omega
      rw [e]
      refine Or.inr ⟨v,gate_step w S hc hw g h.1 h.2,
        ih hgs' w' (d+1) hl' (insert v S) (fun b => Set.mem_insert_of_mem _ (hc b))
          (wires _ (Set.mem_insert ..) (fun i => Set.mem_insert_of_mem _ (hw i))
            (fun b => Set.mem_insert_of_mem _ (hc b))) hκ'
          (fun U hU hwU => hP U (fun _ e => hU (Set.mem_insert_of_mem _ e)) hwU)⟩

theorem zcLow (p : Nat → Bool) (q : Gate → Bool) (A : List Gate) (k : Nat)
    (h : ∀ i, k ≤ i → i < k + A.length → p i = false) :
    (A.zipIdx k).countP (fun t => p t.2 && q t.1) = 0 := by
  induction A generalizing k with
  | nil => simp
  | cons a A ih =>
    rw [List.zipIdx_cons, List.countP_cons, ih (k+1) (fun i h1 h2 => h i (by omega) (by simp; omega))]
    simp [h k (le_refl k) (by simp)]

theorem zcHigh (p : Nat → Bool) (q : Gate → Bool) (A : List Gate) (k : Nat)
    (h : ∀ i, k ≤ i → p i = true) :
    (A.zipIdx k).countP (fun t => p t.2 && q t.1) = A.countP q := by
  induction A generalizing k with
  | nil => simp
  | cons a A ih =>
    rw [List.zipIdx_cons, List.countP_cons, List.countP_cons, ih (k+1) (fun i h1 => h i (by omega))]
    simp [h k (le_refl k)]

theorem split1 (q : Gate → Bool) (T : List Gate) (h : T.countP q = 1) :
    ∃ T1 gk T2, T = T1 ++ gk :: T2 ∧ q gk = true ∧ T1.countP q = 0 ∧ T2.countP q = 0 := by
  induction T with
  | nil => simp at h
  | cons g T ih =>
    by_cases hg : q g = true
    · refine ⟨[],g,T,rfl,hg,by simp,?_⟩
      simpa [List.countP_cons, hg] using h
    · have h' : T.countP q = 1 := by simpa [List.countP_cons, hg] using h
      obtain ⟨T1,gk,T2,e,hk,c1,c2⟩ := ih h'
      exact ⟨g :: T1,gk,T2,by simp [e],hk,by simp [hg, c1],c2⟩


theorem W_snoc (A : List Gate) (g : Gate) (x : List Bool) :
    W (A ++ [g]) x = W A x ++ [val g (W A x)] := W_concat A g x

theorem W_mid (A : List Gate) (g : Gate) (B : List Gate) (x : List Bool) :
    W (A ++ g :: B) x = W B (W A x ++ [val g (W A x)]) := by
  rw [W_append, W_cons]

theorem stageK {α : Type} (κ : Nat → Prop) (q : Gate → Bool)
    (hq : ∀ g, q g = true → ∃ i ∈ active g, κ i)
    (gs : List Gate) (hgs : FanInTwo ⟨gs,0⟩)
    (w : α → List Bool) (d : ℕ) (hl : ∀ x, (w x).length = d) (c : Bool)
    (S : Set (Fn α)) (P : Set (Fn α) → Prop) (hc : ∀ b : Bool, (fun _ => b) ∈ S)
    (hw : ∀ i, atWire w i ∈ S)
    (hκ : ∀ i, κ i → i = d ∨ (i < d ∧ ∃ b : Bool, atWire w i = fun _ => b))
    (hP : ∀ U : Set (Fn α), S ⊆ U → (∀ i, atWire (fun x => W gs (w x ++ [c])) i ∈ U) → P U) :
    Rch S P (gs.length - gs.countP q) := by
  apply simK κ q hq gs hgs (fun x => w x ++ [c]) (d+1) (fun x => by simp [hl]) S P hc _ _ hP
  · intro i
    by_cases h1 : i < d
    · convert hw i using 1
      funext x
      simp only [atWire, getD_snoc, hl x, h1, ite_true]
    · by_cases h2 : i = d
      · subst h2
        convert hc c using 1
        funext x
        simp [atWire, hl x]
      · convert hc false using 1
        funext x
        simp only [atWire, getD_snoc, hl x, h1, h2, ite_false]
  · intro i hi
    rcases hκ i hi with rfl | ⟨hid,b,hb⟩
    · exact ⟨by omega,c,funext fun x => by simp [atWire, hl x]⟩
    · refine ⟨by omega,b,funext fun x => ?_⟩
      have := congrFun hb x
      simp only [atWire] at this
      simp only [atWire, getD_snoc, hl x, hid, ite_true, this]

theorem countSplit (p : Nat → Bool) (q : Gate → Bool) (A T : List Gate)
    (h1 : ∀ i, i < A.length → p i = false) (h2 : ∀ i, A.length ≤ i → p i = true) :
    ((A ++ T).zipIdx).countP (fun t => p t.2 && q t.1) = T.countP q := by
  rw [List.zipIdx_append, List.countP_append,
    zcLow p q A 0 (by intro i _ hi; exact h1 i (by omega)),
    zcHigh p q T _ (by intro i hi; exact h2 i (by omega))]
  simp

theorem noRead (T : List Gate) (i0 : Nat) (h : T.countP (fun t => (active t).contains i0) = 0) :
    ∀ t ∈ T, ∀ i ∈ active t, i ≠ i0 := by
  intro t ht i hi e
  subst e
  have := List.countP_eq_zero.1 h t ht
  simp at this
  exact this hi

theorem constRead (g : Gate) (hop : g.op ∈ ({GateOp.and, .or, .not} : Set GateOp))
    (hlen : g.inputs.length ≤ 2) (i : Nat) (hi : i ∈ active g)
    (ngood : ¬ ∃ v, g = ⟨GateOp.and,[i,v]⟩ ∨ g = ⟨GateOp.and,[v,i]⟩) :
    ∃ c : Bool, ∀ wl : List Bool, wl.getD i false = true → val g wl = c := by
  obtain ⟨op,ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  change op = _ ∨ op = _ ∨ op = _ at hop
  change ins.length ≤ 2 at hlen
  have key : ∀ wl : List Bool, wl.getD i false = true → wl[i]?.getD false = true := fun wl h => by
    simpa [List.getD_eq_getElem?_getD] using h
  rcases ins with _ | ⟨a,_ | ⟨c,_ | ⟨t,l⟩⟩⟩
  · rcases hop with rfl | rfl | rfl <;> simp [active] at hi
  · rcases hop with rfl | rfl | rfl
    · have e : i = a := by simpa [active] using hi
      subst e
      exact ⟨true,fun wl h => by simp [val, GateOp.eval, key wl h]⟩
    · have e : i = a := by simpa [active] using hi
      subst e
      exact ⟨true,fun wl h => by simp [val, GateOp.eval, key wl h]⟩
    · have e : i = a := by simpa [active] using hi
      subst e
      exact ⟨false,fun wl h => by simp [val, GateOp.eval, key wl h]⟩
  · rcases hop with rfl | rfl | rfl
    · have e : i = a ∨ i = c := by simpa [active] using hi
      rcases e with rfl | rfl
      · exact (ngood ⟨c,Or.inl rfl⟩).elim
      · exact (ngood ⟨a,Or.inr rfl⟩).elim
    · have e : i = a ∨ i = c := by simpa [active] using hi
      rcases e with rfl | rfl
      · exact ⟨true,fun wl h => by simp [val, GateOp.eval, key wl h]⟩
      · exact ⟨true,fun wl h => by simp [val, GateOp.eval, key wl h]⟩
    · have e : i = a := by simpa [active] using hi
      subst e
      exact ⟨false,fun wl h => by simp [val, GateOp.eval, key wl h]⟩
  · simp at hlen


theorem indY {n : ℕ} (y : Fin n) (gs : List Gate) (x : X n) (b : Bool)
    (h0 : gs.countP (fun t => (active t).contains y.val) = 0) (i : ℕ) (hi : i ≠ y.val) :
    (W gs (List.ofFn (Function.update x y b))).getD i false = (W gs (List.ofFn x)).getD i false :=
  indK (fun i => i = y.val) gs _ _ (by simp) (by rintro i rfl; simp)
    (fun i hi => upd x y b i hi) (fun t ht i hi => noRead gs y.val h0 t ht i hi) i hi

theorem oneCore {n : ℕ} (y : Fin n) (g : F n) (s : ℕ) (pb : Bool) (nc : ∃ x x', g x ≠ g x')
    (hy : ∀ x, g (Function.update x y (!(x y))) = g x) :
    HasCircuitSize n (bin pb (fun x : X n => x y) g) (s + 1) ↔ HasCircuitSize n g s := by
  have ncf : ∃ x x', bin pb (fun x : X n => x y) g x ≠ bin pb (fun x : X n => x y) g x' := by
    obtain ⟨x1,x2,h⟩ := nc
    refine ⟨Function.update x1 y pb,Function.update x2 y pb,?_⟩
    cases pb <;> simpa [bin, fixed hy] using h
  constructor
  · rintro ⟨C,hC,hsz,hev⟩
    apply equivCan g s nc
    apply toCan (S := initial n)
    have hev' : ∀ x : X n, (W C.gates (List.ofFn x)).getD C.output false =
        bin pb (fun x : X n => x y) g x := hev
    have key : ∀ x, g x = (W C.gates (List.ofFn (Function.update x y pb))).getD C.output false := by
      intro x
      rw [hev']
      cases pb <;> simp [bin, fixed hy]
    by_cases h0 : C.gates.countP (fun t => (active t).contains y.val) = 0
    · exfalso
      obtain ⟨x1,x2,h⟩ := nc
      apply h
      by_cases ho : C.output = y.val
      · have e : ∀ x, g x = pb := fun x => by
          rw [key x, ho, W_input _ _ _ (by simp), ofFn_getD]
          simp
        rw [e x1, e x2]
      · have e : ∀ x, g x = !pb := fun x => by
          have h1 := key (Function.update x y (!pb))
          rw [fixed hy, indY y C.gates _ pb h0 C.output ho, hev'] at h1
          rw [h1]
          cases pb <;> simp [bin]
        rw [e x1, e x2]
    · have hle := List.countP_le_length (p := fun t => (active t).contains y.val) (l := C.gates)
      have hR := simK (α := X n) (fun i => i = y.val) (fun t => (active t).contains y.val)
        (fun t ht => ⟨y.val,by simpa using ht,rfl⟩) C.gates hC
        (fun x => List.ofFn (Function.update x y pb)) n (by simp) (initial n) (fun U => g ∈ U)
        (fun b => Or.inl ⟨b,rfl⟩)
        (by
          intro i
          by_cases hi : i < n
          · by_cases hiy : (⟨i,hi⟩ : Fin n) = y
            · exact Or.inl ⟨pb,funext fun x => by simp [atWire, hi, hiy]⟩
            · exact Or.inr ⟨⟨i,hi⟩,funext fun x => by simp [atWire, hi, Function.update_of_ne hiy]⟩
          · exact Or.inl ⟨false,funext fun x => by simp [atWire, hi]⟩)
        (by
          rintro i rfl
          exact ⟨y.2,pb,funext fun x => by simp [atWire]⟩)
        (fun U _ hU => by
          convert hU C.output using 1
          funext x
          exact key x)
      simp only [Circuit.size] at hsz
      exact extendD (derR hR) (fun _ e => e) (by omega)
  · intro h
    have d := appendOp (origDer h) pb (a := fun x : X n => x y) (Or.inr ⟨y,rfl⟩)
    exact equivCan _ (s + 1) ncf (toCan d)

theorem hcsMono {n : ℕ} {f : F n} {s t : ℕ} (h : HasCircuitSize n f s) (st : s ≤ t) :
    HasCircuitSize n f t := by
  obtain ⟨C,hC,hs,he⟩ := h
  exact ⟨C,hC,by omega,he⟩

theorem notCore {n : ℕ} (y z : Fin n) (h : F n) (s : ℕ) (nc : ∃ x x', h x ≠ h x')
    (hy : ∀ x, h (Function.update x y (!(x y))) = h x)
    (hz : ∀ x, h (Function.update x z true) = false) :
    HasCircuitSize n (fun x : X n => !(x y) && h x) (s + 1) ↔ HasCircuitSize n h s := by
  have ncf : ∃ x x', (fun x : X n => !(x y) && h x) x ≠ (fun x : X n => !(x y) && h x) x' := by
    obtain ⟨x1,x2,hh⟩ := nc
    refine ⟨Function.update x1 y false,Function.update x2 y false,?_⟩
    simpa [fixed hy] using hh
  constructor
  · rintro ⟨C,hC,hsz,hev⟩
    apply equivCan h s nc
    apply toCan (S := initial n)
    have hev' : ∀ x : X n, (W C.gates (List.ofFn x)).getD C.output false =
        (!(x y) && h x) := hev
    have key : ∀ x, h x = (W C.gates (List.ofFn (Function.update x y false))).getD C.output false := by
      intro x
      rw [hev']
      simp [fixed hy]
    by_cases h0 : C.gates.countP (fun t => (active t).contains y.val) = 0
    · exfalso
      obtain ⟨x1,x2,hh⟩ := nc
      apply hh
      by_cases ho : C.output = y.val
      · have e : ∀ x, h x = false := fun x => by
          rw [key x, ho, W_input _ _ _ (by simp), ofFn_getD]
          simp
        rw [e x1, e x2]
      · have e : ∀ x, h x = false := fun x => by
          have h1 := key (Function.update x y true)
          rw [fixed hy, indY y C.gates _ false h0 C.output ho, hev'] at h1
          simpa using h1
        rw [e x1, e x2]
    · have hle := List.countP_le_length (p := fun t => (active t).contains y.val) (l := C.gates)
      have hR := simK (α := X n) (fun i => i = y.val) (fun t => (active t).contains y.val)
        (fun t ht => ⟨y.val,by simpa using ht,rfl⟩) C.gates hC
        (fun x => List.ofFn (Function.update x y false)) n (by simp) (initial n) (fun U => h ∈ U)
        (fun b => Or.inl ⟨b,rfl⟩)
        (by
          intro i
          by_cases hi : i < n
          · by_cases hiy : (⟨i,hi⟩ : Fin n) = y
            · exact Or.inl ⟨false,funext fun x => by simp [atWire, hi, hiy]⟩
            · exact Or.inr ⟨⟨i,hi⟩,funext fun x => by simp [atWire, hi, Function.update_of_ne hiy]⟩
          · exact Or.inl ⟨false,funext fun x => by simp [atWire, hi]⟩)
        (by
          rintro i rfl
          exact ⟨y.2,false,funext fun x => by simp [atWire]⟩)
        (fun U _ hU => by
          convert hU C.output using 1
          funext x
          exact key x)
      simp only [Circuit.size] at hsz
      exact extendD (derR hR) (fun _ e => e) (by omega)
  · intro hh
    have d := origDer hh
    obtain ⟨g,dg,eg⟩ := transport (fun a b : X n => a = Function.update b z (b y || b z))
      (T := insert (bin false (fun x : X n => x y) (fun x : X n => x z)) (initial n)) d (by
        rintro v (⟨b,rfl⟩ | ⟨i,rfl⟩)
        · exact ⟨fun _ => b,Set.mem_insert_of_mem _ (Or.inl ⟨b,rfl⟩),fun _ _ _ => rfl⟩
        · by_cases hi : i = z
          · refine ⟨_,Set.mem_insert _ _,?_⟩
            rintro a b rfl
            simp [bin, hi]
          · refine ⟨fun x => x i,Set.mem_insert_of_mem _ (Or.inr ⟨i,rfl⟩),?_⟩
            rintro a b rfl
            simp [Function.update_of_ne hi])
    have e : g = (fun x : X n => !(x y) && h x) := by
      funext b
      rw [← eg _ b rfl]
      cases hb : b y
      · simp
      · simp [hz]
    rw [e] at dg
    have d2 : Der (initial n) (fun x : X n => !(x y) && h x) (s + 1) :=
      Or.inr ⟨_,Or.inr ⟨false,_,Or.inr ⟨y,rfl⟩,_,Or.inr ⟨z,rfl⟩,rfl⟩,dg⟩
    exact equivCan _ (s + 1) ncf (toCan d2)

theorem norCore {n : ℕ} (z : Fin n) (S : Finset (Fin n)) : ∀ (h : F n) (s : ℕ), (∃ x x', h x ≠ h x') →
    (∀ y ∈ S, ∀ x, h (Function.update x y (!(x y))) = h x) →
    (∀ x, h (Function.update x z true) = false) →
    (HasCircuitSize n (fun x : X n => decide (∀ j ∈ S, x j = false) && h x) (s + S.card) ↔
      HasCircuitSize n h s) := by
  induction S using Finset.induction_on with
  | empty =>
    intro h s _ _ _
    simp
  | insert a S ha ih =>
    intro h s nc hy hz
    have hya : ∀ x, h (Function.update x a (!(x a))) = h x := hy a (Finset.mem_insert_self a S)
    have nc' : ∃ x x', (fun x : X n => !(x a) && h x) x ≠ (fun x : X n => !(x a) && h x) x' := by
      obtain ⟨x1,x2,hh⟩ := nc
      exact ⟨Function.update x1 a false,Function.update x2 a false,by simpa [fixed hya] using hh⟩
    have hy' : ∀ y ∈ S, ∀ x, (fun x : X n => !(x a) && h x) (Function.update x y (!(x y))) =
        (fun x : X n => !(x a) && h x) x := by
      intro y hyS x
      have hne : a ≠ y := fun e => ha (e ▸ hyS)
      have e1 : (Function.update x y (!(x y))) a = x a := Function.update_of_ne hne _ _
      show (!((Function.update x y (!(x y))) a) && h (Function.update x y (!(x y)))) = (!(x a) && h x)
      rw [e1, hy y (Finset.mem_insert_of_mem hyS)]
    have hz' : ∀ x, (fun x : X n => !(x a) && h x) (Function.update x z true) = false := by
      intro x
      simp [hz]
    have h1 := ih (fun x : X n => !(x a) && h x) (s + 1) nc' hy' hz'
    have h2 := notCore a z h s nc hya hz
    have ef : (fun x : X n => decide (∀ j ∈ insert a S, x j = false) && h x) =
        (fun x : X n => decide (∀ j ∈ S, x j = false) && (!(x a) && h x)) := by
      funext x
      cases hxa : x a <;> simp [hxa]
    have ec : s + (insert a S).card = s + 1 + S.card := by
      rw [Finset.card_insert_of_notMem ha]
      omega
    rw [ef, ec, h1, h2]

theorem notLower {n : ℕ} (y : Fin n) (h : F n) (s : ℕ) (nc : ∃ x x', h x ≠ h x')
    (hy : ∀ x, h (Function.update x y (!(x y))) = h x) :
    HasCircuitSize n (fun x : X n => !(x y) && h x) (s + 1) → HasCircuitSize n h s := by
  rintro ⟨C,hC,hsz,hev⟩
  apply equivCan h s nc
  apply toCan (S := initial n)
  have hev' : ∀ x : X n, (W C.gates (List.ofFn x)).getD C.output false =
      (!(x y) && h x) := hev
  have key : ∀ x, h x = (W C.gates (List.ofFn (Function.update x y false))).getD C.output false := by
    intro x
    rw [hev']
    simp [fixed hy]
  by_cases h0 : C.gates.countP (fun t => (active t).contains y.val) = 0
  · exfalso
    obtain ⟨x1,x2,hh⟩ := nc
    apply hh
    by_cases ho : C.output = y.val
    · have e : ∀ x, h x = false := fun x => by
        rw [key x, ho, W_input _ _ _ (by simp), ofFn_getD]
        simp
      rw [e x1, e x2]
    · have e : ∀ x, h x = false := fun x => by
        have h1 := key (Function.update x y true)
        rw [fixed hy, indY y C.gates _ false h0 C.output ho, hev'] at h1
        simpa using h1
      rw [e x1, e x2]
  · have hle := List.countP_le_length (p := fun t => (active t).contains y.val) (l := C.gates)
    have hR := simK (α := X n) (fun i => i = y.val) (fun t => (active t).contains y.val)
      (fun t ht => ⟨y.val,by simpa using ht,rfl⟩) C.gates hC
      (fun x => List.ofFn (Function.update x y false)) n (by simp) (initial n) (fun U => h ∈ U)
      (fun b => Or.inl ⟨b,rfl⟩)
      (by
        intro i
        by_cases hi : i < n
        · by_cases hiy : (⟨i,hi⟩ : Fin n) = y
          · exact Or.inl ⟨false,funext fun x => by simp [atWire, hi, hiy]⟩
          · exact Or.inr ⟨⟨i,hi⟩,funext fun x => by simp [atWire, hi, Function.update_of_ne hiy]⟩
        · exact Or.inl ⟨false,funext fun x => by simp [atWire, hi]⟩)
      (by
        rintro i rfl
        exact ⟨y.2,false,funext fun x => by simp [atWire]⟩)
      (fun U _ hU => by
        convert hU C.output using 1
        funext x
        exact key x)
    simp only [Circuit.size] at hsz
    exact extendD (derR hR) (fun _ e => e) (by omega)

theorem snocD (L : List Bool) (v : Bool) (i d : Nat) (hL : L.length = d) :
    (L ++ [v]).getD i false = if i < d then L.getD i false else if i = d then v else false := by
  rw [getD_snoc, hL]

theorem stuckDer {n : ℕ} (y : Fin n) (g : F n) (A B : List Gate) (gj : Gate) (o : ℕ)
    (hfan : FanInTwo ⟨A ++ gj :: B, o⟩)
    (hev : ∀ x : X n, (W (A ++ gj :: B) (List.ofFn x)).getD o false = g x)
    (hst : ∀ x : X n, (W (A ++ (⟨GateOp.and, []⟩ : Gate) :: B) (List.ofFn x)).getD o false = false) :
    Der (initial n) (fun x : X n => !(x y) && g x) (A.length + 1 + (B.length + 1)) := by
  have fA : FanInTwo ⟨A ++ [gj], 0⟩ := fun t ht => hfan t (by
    have h1 : t ∈ A ++ [gj] := ht
    show t ∈ A ++ gj :: B
    simp only [List.mem_append, List.mem_cons] at h1 ⊢
    tauto)
  have fB : FanInTwo ⟨B, 0⟩ := fun t ht => hfan t (by
    have h1 : t ∈ B := ht
    show t ∈ A ++ gj :: B
    simp only [List.mem_append, List.mem_cons]
    tauto)
  have h1 := simK (α := X n) (fun _ => False) (fun _ => false) (fun t ht => absurd ht (by simp))
    (A ++ [gj]) fA (fun x => List.ofFn x) n (by simp) (initial n)
    (fun U => Rch U (fun V => (fun x : X n => !(x y) && g x) ∈ V) (B.length + 1))
    (fun b => Or.inl ⟨b,rfl⟩)
    (by
      intro i
      by_cases hi : i < n
      · exact Or.inr ⟨⟨i,hi⟩,funext fun x => by simp [atWire, hi]⟩
      · exact Or.inl ⟨false,funext fun x => by simp [atWire, hi]⟩)
    (fun i hi => hi.elim)
    (by
      intro U hSU hU
      have hrho : Op U (bin false (fun x : X n => x y)
          (atWire (fun x : X n => W (A ++ [gj]) (List.ofFn x)) (n + A.length))) :=
        Or.inr ⟨false,_,hSU (Or.inr ⟨y,rfl⟩),_,hU _,rfl⟩
      refine Or.inr ⟨_,hrho,?_⟩
      have h2 := simK (α := X n) (fun _ => False) (fun _ => false) (fun t ht => absurd ht (by simp))
        B fB (fun x => W A (List.ofFn x) ++ [x y || val gj (W A (List.ofFn x))]) (n + A.length + 1)
        (by intro x; simp [W_length])
        (insert (bin false (fun x : X n => x y)
          (atWire (fun x : X n => W (A ++ [gj]) (List.ofFn x)) (n + A.length))) U)
        (fun V => (fun x : X n => !(x y) && g x) ∈ V)
        (fun b => Set.mem_insert_of_mem _ (hSU (Or.inl ⟨b,rfl⟩)))
        (by
          intro i
          rcases Nat.lt_trichotomy i (n + A.length) with hi | hi | hi
          · apply Set.mem_insert_of_mem
            convert hU i using 1
            funext x
            simp only [atWire, W_snoc]
            rw [snocD _ _ _ (n + A.length) (by simp [W_length]),
              snocD _ _ _ (n + A.length) (by simp [W_length])]
            simp only [hi, ↓reduceIte]
          · subst hi
            have e : atWire (fun x : X n => W A (List.ofFn x) ++
                [x y || val gj (W A (List.ofFn x))]) (n + A.length) =
                bin false (fun x : X n => x y)
                  (atWire (fun x : X n => W (A ++ [gj]) (List.ofFn x)) (n + A.length)) := by
              funext x
              simp only [atWire, bin, W_snoc]
              rw [snocD _ _ _ (n + A.length) (by simp [W_length]),
                snocD _ _ _ (n + A.length) (by simp [W_length])]
              simp
            rw [e]
            exact Set.mem_insert _ _
          · apply Set.mem_insert_of_mem
            apply hSU
            refine Or.inl ⟨false,funext fun x => ?_⟩
            have a1 : ¬ i < n + A.length := by omega
            have a2 : ¬ i = n + A.length := by omega
            simp only [atWire]
            rw [snocD _ _ _ (n + A.length) (by simp [W_length])]
            simp only [a1, a2, ↓reduceIte])
        (fun i hi => hi.elim)
        (by
          intro V _ hV
          convert hV o using 1
          funext x
          simp only [atWire]
          cases hxy : x y
          · simp only [Bool.false_or, Bool.not_false, Bool.true_and]
            rw [← W_mid, hev]
          · have eT : val (⟨GateOp.and, []⟩ : Gate) (W A (List.ofFn x)) = true := by
              simp [val, GateOp.eval]
            simp only [Bool.true_or, Bool.not_true, Bool.false_and]
            rw [← eT, ← W_mid, hst])
      simpa using h2)
  have h1' : Rch (initial n) (fun U => Rch U (fun V => (fun x : X n => !(x y) && g x) ∈ V)
      (B.length + 1)) (A.length + 1) := by simpa using h1
  exact derR (compR h1')

theorem stuckCore {n : ℕ} (y : Fin n) (g : F n) (C : Circuit) (j s : ℕ) (nc : ∃ x x', g x ≠ g x')
    (hy : ∀ x, g (Function.update x y (!(x y))) = g x)
    (hmin : IsMinimalCircuit n C) (hC : ∀ x : X n, circuitFun n C x = g x) (hj : j < C.gates.length)
    (hst : ∀ x : X n, circuitFun n ⟨C.gates.set j ⟨GateOp.and, []⟩, C.output⟩ x = false) :
    HasCircuitSize n (fun x : X n => !(x y) && g x) (s + 1) ↔ HasCircuitSize n g s := by
  constructor
  · exact notLower y g s nc hy
  · rintro ⟨D,hD,hsz,hevD⟩
    have ncf : ∃ x x', (fun x : X n => !(x y) && g x) x ≠ (fun x : X n => !(x y) && g x) x' := by
      obtain ⟨x1,x2,hh⟩ := nc
      refine ⟨Function.update x1 y false,Function.update x2 y false,?_⟩
      simpa [fixed hy] using hh
    have hle : C.size ≤ D.size := hmin.2 D hD (by
      funext x
      rw [hC x]
      exact hevD x)
    obtain ⟨gj,hgj⟩ : ∃ gj, C.gates[j]? = some gj := ⟨C.gates[j],by simp [hj]⟩
    obtain ⟨A,B,he,hA⟩ := gate_split hgj
    subst hA
    have hset : C.gates.set A.length ⟨GateOp.and, []⟩ = A ++ (⟨GateOp.and, []⟩ : Gate) :: B := by
      rw [he]
      simp
    have d := stuckDer y g A B gj C.output (by rw [← he]; exact hmin.1)
      (by
        intro x
        rw [← he]
        exact hC x)
      (by
        intro x
        rw [← hset]
        exact hst x)
    have hsize : C.size = A.length + 1 + B.length := by
      simp only [Circuit.size]
      rw [he]
      simp
      omega
    exact hcsMono (equivCan _ _ ncf (toCan d)) (by omega)

theorem valOr (a b : Nat) (L : List Bool) :
    val ⟨GateOp.or,[a,b]⟩ L = (L.getD a false || L.getD b false) := by
  simp [val, GateOp.eval]

theorem readFalse (g : Gate) (hop : g.op ∈ ({GateOp.and, .or, .not} : Set GateOp))
    (hlen : g.inputs.length ≤ 2) (i : Nat) (hi : i ∈ active g) :
    (∃ c : Bool, ∀ wl : List Bool, wl.getD i false = false → val g wl = c) ∨
    ∃ v, v ≠ i ∧ (g = ⟨GateOp.or,[i,v]⟩ ∨ g = ⟨GateOp.or,[v,i]⟩) := by
  obtain ⟨op,ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  change op = _ ∨ op = _ ∨ op = _ at hop
  change ins.length ≤ 2 at hlen
  have key : ∀ wl : List Bool, wl.getD i false = false → wl[i]?.getD false = false := fun wl h => by
    simpa [List.getD_eq_getElem?_getD] using h
  rcases ins with _ | ⟨a,_ | ⟨c,_ | ⟨t,l⟩⟩⟩
  · rcases hop with rfl | rfl | rfl <;> simp [active] at hi
  · rcases hop with rfl | rfl | rfl
    · have e : i = a := by simpa [active] using hi
      subst e
      exact Or.inl ⟨false,fun wl h => by simp [val, GateOp.eval, key wl h]⟩
    · have e : i = a := by simpa [active] using hi
      subst e
      exact Or.inl ⟨false,fun wl h => by simp [val, GateOp.eval, key wl h]⟩
    · have e : i = a := by simpa [active] using hi
      subst e
      exact Or.inl ⟨true,fun wl h => by simp [val, GateOp.eval, key wl h]⟩
  · rcases hop with rfl | rfl | rfl
    · have e : i = a ∨ i = c := by simpa [active] using hi
      rcases e with rfl | rfl
      · exact Or.inl ⟨false,fun wl h => by simp [val, GateOp.eval, key wl h]⟩
      · exact Or.inl ⟨false,fun wl h => by simp [val, GateOp.eval, key wl h]⟩
    · have e : i = a ∨ i = c := by simpa [active] using hi
      by_cases hac : a = c
      · subst hac
        have e' : i = a := by tauto
        subst e'
        exact Or.inl ⟨false,fun wl h => by simp [val, GateOp.eval, key wl h]⟩
      · rcases e with rfl | rfl
        · exact Or.inr ⟨c,fun h => hac h.symm,Or.inl rfl⟩
        · exact Or.inr ⟨a,hac,Or.inr rfl⟩
    · have e : i = a := by simpa [active] using hi
      subst e
      exact Or.inl ⟨true,fun wl h => by simp [val, GateOp.eval, key wl h]⟩
  · simp at hlen

def rho (m u i : Nat) : Nat := if i < m then i else if i = m then u else i - 1

def ren (m u : Nat) (t : Gate) : Gate := ⟨t.op, t.inputs.map (rho m u)⟩

theorem val_ren (m u : Nat) (t : Gate) (L L' : List Bool)
    (h : ∀ i, L'.getD (rho m u i) false = L.getD i false) : val (ren m u t) L' = val t L := by
  simp only [val, ren, List.map_map]
  congr 1
  apply List.map_congr_left
  intro a _
  exact h a

theorem renW (m u : Nat) (hu : u < m) (B : List Gate) : ∀ (L L' : List Bool),
    L.length = L'.length + 1 → m < L.length →
    (∀ i, L'.getD (rho m u i) false = L.getD i false) →
    ∀ i, (W (B.map (ren m u)) L').getD (rho m u i) false = (W B L).getD i false := by
  induction B with
  | nil =>
    intro L L' _ _ h i
    exact h i
  | cons t B ih =>
    intro L L' hlen hm h i
    rw [List.map_cons, W_cons, W_cons, val_ren m u t L L' h]
    apply ih (L ++ [val t L]) (L' ++ [val t L]) (by simp [hlen]) (by simp; omega)
    intro k
    have hk := h k
    rw [snocD _ _ _ L'.length rfl, snocD _ _ _ L.length rfl]
    by_cases h1 : k < L.length
    · have h2 : rho m u k < L'.length := by
        unfold rho
        split_ifs <;> omega
      simp only [h1, h2, ↓reduceIte]
      exact hk
    · by_cases h3 : k = L.length
      · have h2 : rho m u k = L'.length := by
          unfold rho
          split_ifs <;> omega
        subst h3
        simp [h2]
      · have h2 : ¬ rho m u k < L'.length := by
          unfold rho
          split_ifs <;> omega
        have h4 : ¬ rho m u k = L'.length := by
          unfold rho
          split_ifs <;> omega
        simp only [h1, h3, h2, h4, ↓reduceIte]

theorem active_ren (m u : Nat) (t : Gate) : active (ren m u t) = (active t).map (rho m u) := by
  obtain ⟨op,ins⟩ := t
  cases op <;> simp [active, ren, List.map_take]

theorem rho_ne (m u y a : Nat) (hy : y < m) (huy : u ≠ y) (ha : a ≠ y) : rho m u a ≠ y := by
  unfold rho
  split_ifs <;> omega

theorem snocAt (L : List Bool) (v : Bool) : (L ++ [v]).getD L.length false = v := by
  rw [getD_snoc]
  simp

theorem allMono (x z : List Bool) (h : ∀ i, x.getD i false = true → z.getD i false = true)
    (l : List Nat) : (l.map fun i => x.getD i false).all id = true →
      (l.map fun i => z.getD i false).all id = true := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.all_cons, id, Bool.and_eq_true]
    exact fun ⟨h1,h2⟩ => ⟨h a h1,ih h2⟩

theorem anyMono (x z : List Bool) (h : ∀ i, x.getD i false = true → z.getD i false = true)
    (l : List Nat) : (l.map fun i => x.getD i false).any id = true →
      (l.map fun i => z.getD i false).any id = true := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.any_cons, id, Bool.or_eq_true]
    rintro (h1 | h2)
    · exact Or.inl (h a h1)
    · exact Or.inr (ih h2)

theorem monoW (gs : List Gate) : ∀ (x z : List Bool), x.length = z.length →
    (∀ t ∈ gs, t.op = GateOp.and ∨ t.op = GateOp.or) →
    (∀ i, x.getD i false = true → z.getD i false = true) →
    ∀ i, (W gs x).getD i false = true → (W gs z).getD i false = true := by
  induction gs with
  | nil =>
    intro x z _ _ h i
    exact h i
  | cons t gs ih =>
    intro x z hlen hop h i
    rw [W_cons, W_cons]
    apply ih _ _ (by simp [hlen]) (fun t' ht' => hop t' (List.mem_cons_of_mem _ ht'))
    intro k
    by_cases h1 : k < x.length
    · rw [snocD _ _ _ x.length rfl, snocD _ _ _ x.length hlen.symm]
      simp only [h1, ↓reduceIte]
      exact h k
    · by_cases h2 : k = x.length
      · subst h2
        rw [snocAt, hlen, snocAt]
        rcases hop t (List.mem_cons_self) with e | e
        · simp only [val, e, GateOp.eval]
          exact allMono x z h _
        · simp only [val, e, GateOp.eval]
          exact anyMono x z h _
      · rw [snocD _ _ _ x.length rfl, snocD _ _ _ x.length hlen.symm]
        simp only [h1, h2, ↓reduceIte]
        exact fun h => h

theorem cutDer {n : ℕ} (y : Fin n) (h : F n) (C : Circuit) (hC : FanInTwo C)
    (key : ∀ x, h x = (W C.gates (List.ofFn (Function.update x y false))).getD C.output false) :
    Der (initial n) h (C.gates.length - C.gates.countP (fun t => (active t).contains y.val)) := by
  have hR := simK (α := X n) (fun i => i = y.val) (fun t => (active t).contains y.val)
    (fun t ht => ⟨y.val,by simpa using ht,rfl⟩) C.gates hC
    (fun x => List.ofFn (Function.update x y false)) n (by simp) (initial n) (fun U => h ∈ U)
    (fun b => Or.inl ⟨b,rfl⟩)
    (by
      intro i
      by_cases hi : i < n
      · by_cases hiy : (⟨i,hi⟩ : Fin n) = y
        · exact Or.inl ⟨false,funext fun x => by simp [atWire, hi, hiy]⟩
        · exact Or.inr ⟨⟨i,hi⟩,funext fun x => by simp [atWire, hi, Function.update_of_ne hiy]⟩
      · exact Or.inl ⟨false,funext fun x => by simp [atWire, hi]⟩)
    (by
      rintro i rfl
      exact ⟨y.2,false,funext fun x => by simp [atWire]⟩)
    (fun U _ hU => by
      convert hU C.output using 1
      funext x
      exact key x)
  exact derR hR

theorem freeCore {n : ℕ} (y : Fin n) (g : F n) (s : ℕ) (nc : ∃ x x', g x ≠ g x')
    (hy : ∀ x, g (Function.update x y (!(x y))) = g x)
    (hfree : ∀ D : Circuit, IsMinimalCircuit n D → (∀ x : X n, circuitFun n D x = g x) →
      ∀ t ∈ D.gates, t.op ≠ GateOp.not) :
    HasCircuitSize n (fun x : X n => !(x y) && g x) (s + 2) ↔ HasCircuitSize n g s := by
  have ncf : ∃ x x', (fun x : X n => !(x y) && g x) x ≠ (fun x : X n => !(x y) && g x) x' := by
    obtain ⟨x1,x2,hh⟩ := nc
    refine ⟨Function.update x1 y false,Function.update x2 y false,?_⟩
    simpa [fixed hy] using hh
  constructor
  · intro hf
    by_contra hns
    obtain ⟨C,hC,hsz,hev⟩ := hf
    have hev' : ∀ x : X n, (W C.gates (List.ofFn x)).getD C.output false =
        (!(x y) && g x) := hev
    have key : ∀ x, g x = (W C.gates (List.ofFn (Function.update x y false))).getD C.output false := by
      intro x
      rw [hev']
      simp [fixed hy]
    have hone : ∀ x : X n,
        (W C.gates (List.ofFn (Function.update x y true))).getD C.output false = false := by
      intro x
      rw [hev']
      simp
    have gconst : ∀ c : Bool, (∀ x, g x = c) → False := fun c e => by
      obtain ⟨x1,x2,hh⟩ := nc
      exact hh (by rw [e x1, e x2])
    have ho : C.output ≠ y.val := fun ho => gconst false (fun x => by
      rw [key x, ho, W_input _ _ _ (by simp), ofFn_getD]
      simp)
    have hd := cutDer y g C hC key
    have hsz' : C.gates.length ≤ s + 2 := hsz
    have hcnt : C.gates.countP (fun t => (active t).contains y.val) = 1 ∧
        C.gates.length = s + 2 := by
      have hle := List.countP_le_length (p := fun t => (active t).contains y.val) (l := C.gates)
      by_cases h0 : C.gates.countP (fun t => (active t).contains y.val) = 0
      · exfalso
        exact gconst false (fun x => by
          have h1 := key (Function.update x y true)
          rw [fixed hy, indY y C.gates _ false h0 C.output ho, hev'] at h1
          simpa using h1)
      · by_contra hbad
        apply hns
        exact equivCan g s nc (toCan (extendD hd (fun _ e => e) (by omega)))
    obtain ⟨hc1,hlen⟩ := hcnt
    obtain ⟨A,r,B,he,hqr,hA0,hB0⟩ := split1 _ C.gates hc1
    have hr : y.val ∈ active r := by simpa using hqr
    have hrC : r ∈ C.gates := by
      rw [he]
      simp
    have hfr := hC r hrC
    have hlenAB : A.length + B.length = s + 1 := by
      rw [he] at hlen
      simp at hlen
      omega
    have hAy := noRead A y.val hA0
    have hBy := noRead B y.val hB0
    have fA : FanInTwo ⟨A, 0⟩ := fun t ht => hC t (by
      have h1 : t ∈ A := ht
      rw [he]
      simp only [List.mem_append, List.mem_cons]
      tauto)
    have fB : FanInTwo ⟨B, 0⟩ := fun t ht => hC t (by
      have h1 : t ∈ B := ht
      rw [he]
      simp only [List.mem_append, List.mem_cons]
      tauto)
    have hy0 : ∀ x : X n,
        (W A (List.ofFn (Function.update x y false))).getD y.val false = false := fun x => by
      rw [W_input _ _ _ (by simp), ofFn_getD]
      simp
    have hLen : ∀ x : X n, (W A (List.ofFn x)).length = n + A.length := fun x => by
      simp [W_length]
    have constCase : ∀ c0 : Bool,
        (∀ x : X n, val r (W A (List.ofFn (Function.update x y false))) = c0) → False := by
      intro c0 hc0
      have key2 : ∀ x, g x =
          (W B (W A (List.ofFn (Function.update x y false)) ++ [c0])).getD C.output false := by
        intro x
        rw [key x, he, W_mid, hc0 x]
      by_cases hB2 : B.countP (fun t => (active t).contains (n + A.length)) = 0
      · have hB2' := noRead B (n + A.length) hB2
        by_cases ho2 : C.output = n + A.length
        · exact gconst c0 (fun x => by
            rw [key2 x, ho2, W_input _ _ _ (by simp [hLen]), snocD _ _ _ (n + A.length) (hLen _)]
            simp)
        · exact gconst false (fun x => by
            have h9 := hone x
            rw [he, W_mid] at h9
            rw [key2 x]
            refine Eq.trans ?_ h9
            apply indK (fun i => i = y.val ∨ i = n + A.length) B _ _ (by simp [hLen])
              (by
                intro i hi
                simp only [List.length_append, hLen, List.length_singleton]
                rcases hi with rfl | rfl
                · omega
                · omega)
              (by
                intro i hi
                rw [snocD _ _ _ (n + A.length) (hLen _), snocD _ _ _ (n + A.length) (hLen _)]
                have h1 : i ≠ y.val := fun e => hi (Or.inl e)
                have h2 : i ≠ n + A.length := fun e => hi (Or.inr e)
                by_cases h3 : i < n + A.length
                · simp only [h3, ↓reduceIte]
                  rw [indY y A x false hA0 i h1, indY y A x true hA0 i h1]
                · simp only [h3, h2, ↓reduceIte])
              (by
                intro t ht i hi hk
                rcases hk with rfl | rfl
                · exact hBy t ht _ hi rfl
                · exact hB2' t ht _ hi rfl)
              C.output (by
                intro hk
                rcases hk with hk | hk
                · exact ho hk
                · exact ho2 hk))
      · apply hns
        apply equivCan g s nc
        apply toCan (S := initial n)
        have h1 := simK (α := X n) (fun i => i = y.val) (fun t => (active t).contains y.val)
          (fun t ht => ⟨y.val,by simpa using ht,rfl⟩) A fA
          (fun x => List.ofFn (Function.update x y false)) n (by simp) (initial n)
          (fun U => Rch U (fun V => g ∈ V) (B.length - B.countP (fun t =>
            (active t).contains y.val || (active t).contains (n + A.length))))
          (fun b => Or.inl ⟨b,rfl⟩)
          (by
            intro i
            by_cases hi : i < n
            · by_cases hiy : (⟨i,hi⟩ : Fin n) = y
              · exact Or.inl ⟨false,funext fun x => by simp [atWire, hi, hiy]⟩
              · exact Or.inr ⟨⟨i,hi⟩,funext fun x => by simp [atWire, hi, Function.update_of_ne hiy]⟩
            · exact Or.inl ⟨false,funext fun x => by simp [atWire, hi]⟩)
          (by
            rintro i rfl
            exact ⟨y.2,false,funext fun x => by simp [atWire]⟩)
          (by
            intro U hSU hU
            exact stageK (α := X n) (fun i => i = y.val ∨ i = n + A.length)
              (fun t => (active t).contains y.val || (active t).contains (n + A.length))
              (by
                intro t ht
                have ht' : y.val ∈ active t ∨ (n + A.length) ∈ active t := by simpa using ht
                rcases ht' with h | h
                · exact ⟨y.val,h,Or.inl rfl⟩
                · exact ⟨n + A.length,h,Or.inr rfl⟩)
              B fB (fun x => W A (List.ofFn (Function.update x y false))) (n + A.length)
              (fun x => hLen _) c0 U (fun V => g ∈ V)
              (fun b => hSU (Or.inl ⟨b,rfl⟩)) hU
              (by
                rintro i (rfl | rfl)
                · exact Or.inr ⟨by omega,false,funext fun x => hy0 x⟩
                · exact Or.inl rfl)
              (fun V _ hV => by
                convert hV C.output using 1
                funext x
                exact key2 x))
        have hcm : B.countP (fun t => (active t).contains (n + A.length)) ≤
            B.countP (fun t => (active t).contains y.val || (active t).contains (n + A.length)) :=
          List.countP_mono_left (fun t _ h => by rw [h]; simp)
        have hcl := List.countP_le_length (p := fun t => (active t).contains (n + A.length)) (l := B)
        have hcl2 := List.countP_le_length (p := fun t =>
          (active t).contains y.val || (active t).contains (n + A.length)) (l := B)
        rw [hA0, Nat.sub_zero] at h1
        exact extendD (derR (compR h1)) (fun _ e => e) (by omega)
    rcases readFalse r hfr.1 hfr.2 y.val hr with ⟨c0,hc0⟩ | ⟨u,huy,hru⟩
    · exact constCase c0 (fun x => hc0 _ (hy0 x))
    · by_cases hum : u < n + A.length
      swap
      · exact constCase false (fun x => by
          have e1 : (W A (List.ofFn (Function.update x y false))).getD u false = false :=
            W_beyond _ _ _ (by simp; omega)
          rcases hru with rfl | rfl
          · rw [valOr, e1, hy0 x]
            rfl
          · rw [valOr, e1, hy0 x]
            rfl)
      · have hval0 : ∀ x : X n, val r (W A (List.ofFn (Function.update x y false))) =
            (W A (List.ofFn (Function.update x y false))).getD u false := by
          intro x
          rcases hru with rfl | rfl
          · rw [valOr, hy0 x]
            simp
          · rw [valOr, hy0 x]
            simp
        have hDfan : FanInTwo ⟨A ++ B.map (ren (n + A.length) u), rho (n + A.length) u C.output⟩ := by
          intro t ht
          have ht' : t ∈ A ++ B.map (ren (n + A.length) u) := ht
          rcases List.mem_append.1 ht' with h | h
          · exact fA t h
          · obtain ⟨t0,ht0,rfl⟩ := List.mem_map.1 h
            have h2 := fB t0 ht0
            exact ⟨h2.1,by simpa [ren] using h2.2⟩
        have hD0 : ∀ x : X n, (W (A ++ B.map (ren (n + A.length) u))
            (List.ofFn (Function.update x y false))).getD (rho (n + A.length) u C.output) false = g x := by
          intro x
          rw [W_append, renW (n + A.length) u hum B
            (W A (List.ofFn (Function.update x y false)) ++
              [val r (W A (List.ofFn (Function.update x y false)))])
            (W A (List.ofFn (Function.update x y false))) (by simp) (by simp [hLen])
            (by
              intro i
              rw [snocD _ _ _ (n + A.length) (hLen _)]
              unfold rho
              split_ifs with h1 h2
              · rfl
              · exact (hval0 x).symm
              · exact W_beyond _ _ _ (by simp; omega)) C.output, ← W_mid, ← he]
          exact (key x).symm
        have hDy : ∀ x : X n, (W (A ++ B.map (ren (n + A.length) u)) (List.ofFn x)).getD
            (rho (n + A.length) u C.output) false =
            (W (A ++ B.map (ren (n + A.length) u))
              (List.ofFn (Function.update x y false))).getD (rho (n + A.length) u C.output) false := by
          intro x
          apply indK (fun i => i = y.val) _ _ _ (by simp) (by rintro i rfl; simp)
            (fun i hi => (upd x y false i hi).symm)
          · intro t ht i hi
            rcases List.mem_append.1 ht with h | h
            · exact hAy t h i hi
            · obtain ⟨t0,ht0,rfl⟩ := List.mem_map.1 h
              rw [active_ren] at hi
              obtain ⟨a,ha,rfl⟩ := List.mem_map.1 hi
              exact rho_ne (n + A.length) u y.val a (by omega) huy (hBy t0 ht0 a ha)
          · exact rho_ne (n + A.length) u y.val C.output (by omega) huy ho
        have hDg : ∀ x : X n, circuitFun n
            ⟨A ++ B.map (ren (n + A.length) u), rho (n + A.length) u C.output⟩ x = g x := by
          intro x
          show (W (A ++ B.map (ren (n + A.length) u)) (List.ofFn x)).getD
            (rho (n + A.length) u C.output) false = g x
          rw [hDy x]
          exact hD0 x
        have hDmin : IsMinimalCircuit n
            ⟨A ++ B.map (ren (n + A.length) u), rho (n + A.length) u C.output⟩ := by
          refine ⟨hDfan,fun D2 hD2 heq => ?_⟩
          by_contra hlt
          apply hns
          refine ⟨D2,hD2,?_,fun x => ?_⟩
          · simp only [Circuit.size, List.length_append, List.length_map] at hlt
            simp only [Circuit.size]
            omega
          · have h1 := congrFun heq x
            rw [hDg x] at h1
            exact h1
        have hnot := hfree _ hDmin hDg
        have hmonoC : ∀ t ∈ C.gates, t.op = GateOp.and ∨ t.op = GateOp.or := by
          intro t ht
          have h3 := (hC t ht).1
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h3
          have hn : t.op ≠ GateOp.not := by
            rw [he] at ht
            rcases List.mem_append.1 ht with h | h
            · exact hnot t (List.mem_append_left _ h)
            · rcases List.mem_cons.1 h with rfl | h
              · rcases hru with rfl | rfl <;> simp
              · exact hnot (ren (n + A.length) u t)
                  (List.mem_append_right _ (List.mem_map_of_mem h))
          tauto
        exact gconst false (fun x => by
          have h1 := monoW C.gates (List.ofFn (Function.update x y false))
            (List.ofFn (Function.update x y true)) (by simp) hmonoC
            (by
              intro i h
              by_cases hi : i = y.val
              · exfalso
                rw [hi, ofFn_getD] at h
                simp at h
              · rw [upd x y true i hi]
                rw [upd x y false i hi] at h
                exact h) C.output
          rw [← key x, hone x] at h1
          cases hg : g x
          · rfl
          · exact absurd (h1 hg) (by simp))
  · intro hg
    have d := origDer hg
    have d1 : Der (insert (fun x : X n => !(x y)) (initial n))
        (bin true (fun x : X n => !(x y)) g) (s + 1) :=
      appendOp (extendD d (Set.subset_insert _ _) (le_refl s)) true (Set.mem_insert _ _)
    have e : bin true (fun x : X n => !(x y)) g = (fun x : X n => !(x y) && g x) := by
      funext x
      simp [bin]
    rw [e] at d1
    have d2 : Der (initial n) (fun x : X n => !(x y) && g x) (s + 1 + 1) :=
      Or.inr ⟨_,Or.inl ⟨fun x => x y,Or.inr ⟨y,rfl⟩,rfl⟩,d1⟩
    exact equivCan _ (s + 2) ncf (toCan d2)

theorem small {n : ℕ} (f : F n) (C : Circuit) (ncf : ∃ x x', f x ≠ f x')
    (hmin : IsMinimalCircuit n C) (hfun : circuitFun n C = f) (k : ℕ) (hk : k < C.gates.length)
    (d : Der (initial n) f k) : False := by
  obtain ⟨D,hD,hsz,hevD⟩ := equivCan f _ ncf (toCan d)
  have hle := hmin.2 D hD (by rw [hfun]; exact funext hevD)
  simp only [Circuit.size] at hle hsz
  omega

theorem inWires (n : ℕ) : ∀ i, atWire (fun x : X n => List.ofFn x) i ∈ initial n := by
  intro i
  by_cases hi : i < n
  · exact Or.inr ⟨⟨i,hi⟩,funext (fun x => by simp [atWire,hi])⟩
  · exact Or.inl ⟨false,funext (fun x => by simp [atWire,hi])⟩

theorem snocWires {α : Type} (w : α → List Bool) (d : ℕ) (hl : ∀ x, (w x).length = d) (v : Fn α)
    (T : Set (Fn α)) (hv : v ∈ T) (hT : ∀ i, atWire w i ∈ T) (hcT : (fun _ => false) ∈ T) :
    ∀ i, atWire (fun x => w x ++ [v x]) i ∈ T := by
  intro i
  by_cases h1 : i < d
  · convert hT i using 1
    funext x
    simp only [atWire, getD_snoc, hl x, h1, ite_true]
  · by_cases h2 : i = d
    · subst h2
      convert hv using 1
      funext x
      simp [atWire, hl x]
    · convert hcT using 1
      funext x
      simp only [atWire, getD_snoc, hl x, h1, h2, ite_false]

theorem runR {α : Type} (gs : List Gate) (hgs : FanInTwo ⟨gs,0⟩)
    (w : α → List Bool) (d : ℕ) (hl : ∀ x, (w x).length = d)
    (S : Set (Fn α)) (P : Set (Fn α) → Prop) (hc : ∀ b : Bool, (fun _ => b) ∈ S)
    (hw : ∀ i, atWire w i ∈ S)
    (hP : ∀ U : Set (Fn α), S ⊆ U → (∀ i, atWire (fun x => W gs (w x)) i ∈ U) → P U) :
    Rch S P gs.length := by
  have h := simK (fun _ => False) (fun _ => false) (by simp) gs hgs w d hl S P hc hw (by simp) hP
  simpa using h

theorem noFree {n : ℕ} (f : F n) (C : Circuit) (ncf : ∃ x x', f x ≠ f x')
    (hmin : IsMinimalCircuit n C) (hfun : circuitFun n C = f) (A : List Gate) (g : Gate)
    (B : List Gate) (hs : C.gates = A ++ g :: B)
    (hfree : ∀ U : Set (Fn (X n)), (∀ b : Bool, (fun _ => b) ∈ U) →
      (∀ i, atWire (fun x : X n => W A (List.ofFn x)) i ∈ U) →
      (fun x : X n => val g (W A (List.ofFn x))) ∈ U) : False := by
  have hFT : ∀ t ∈ C.gates, t.op ∈ ({GateOp.and, .or, .not} : Set GateOp) ∧ t.inputs.length ≤ 2 :=
    fun t ht => hmin.1 t ht
  have FA : FanInTwo ⟨A,0⟩ := fun t ht => hFT t (by rw [hs]; simp; tauto)
  have FB : FanInTwo ⟨B,0⟩ := fun t ht => hFT t (by rw [hs]; simp; tauto)
  have hev : ∀ x : X n, (W C.gates (List.ofFn x)).getD C.output false = f x :=
    fun x => congrFun hfun x
  have consts : ∀ b : Bool, (fun _ : X n => b) ∈ initial n := fun b => Or.inl ⟨b,rfl⟩
  have r : Rch (initial n) (fun U => Rch U (fun U' => f ∈ U') B.length) A.length :=
    runR A FA (fun x : X n => List.ofFn x) n (by simp) (initial n) _ consts (inWires n)
      (fun U hU hwU =>
        runR B FB (fun x : X n => W A (List.ofFn x) ++ [val g (W A (List.ofFn x))]) (n + A.length + 1)
          (fun x => by simp [W_length]) U _ (fun b => hU (consts b))
          (snocWires (fun x : X n => W A (List.ofFn x)) (n + A.length) (fun x => by simp [W_length])
            (fun x => val g (W A (List.ofFn x))) U (hfree U (fun b => hU (consts b)) hwU) hwU
            (hU (consts false)))
          (fun U' _ hwU' => by
            convert hwU' C.output using 1
            funext x
            simp only [atWire]
            rw [← hev x, hs, W_mid]))
  have d := derR (compR r)
  exact small f C ncf hmin hfun _ (by rw [hs]; simp) d


theorem compileR {n : ℕ} (k : ℕ) (S : Set (F n)) (P : Set (F n) → Prop) (gs : List Gate)
    (h : Rch S P k) (hgs : FanInTwo ⟨gs,0⟩) (hA : ∀ v ∈ S, Available gs v) :
    ∃ (T : List Gate) (U : Set (F n)), T.length ≤ gs.length + k ∧ FanInTwo ⟨T,0⟩ ∧ P U ∧
      ∀ v ∈ U, Available T v := by
  induction k generalizing gs S with
  | zero => exact ⟨gs,S,by omega,hgs,h,hA⟩
  | succ k ih =>
    rcases h with hf | ⟨v,hv,ht⟩
    · exact ⟨gs,S,by omega,hgs,hf,hA⟩
    · have step (op l) (hop : legal op) (hl : l.length ≤ 2 ∧ (op = .not → l.length ≤ 1))
          (hm : ∀ w ∈ l, w ∈ S) (eq : applyGate op l = v) :
          ∃ (T : List Gate) (U : Set (F n)), T.length ≤ gs.length + (k+1) ∧ FanInTwo ⟨T,0⟩ ∧ P U ∧
            ∀ v ∈ U, Available T v := by
        obtain ⟨B,lb,hb,pres,hv'⟩ := realize gs op l hgs hop hl (fun w hw => hA w (hm w hw))
        obtain ⟨T,U,lt,hT,hP,hU⟩ := ih (insert v S) B ht hb (by
          intro w hw
          rcases hw with rfl | hw
          · exact eq ▸ hv'
          · exact pres w (hA w hw))
        exact ⟨T,U,by omega,hT,hP,hU⟩
      rcases hv with ⟨a,ha,rfl⟩ | ⟨p,a,ha,b,hb,rfl⟩
      · exact step .not [a] (Or.inr (Or.inr rfl)) (by simp) (by simpa) rfl
      · cases p
        · exact step .or [a,b] (Or.inr (Or.inl rfl)) (by simp) (by simp [ha,hb])
            (by funext x; simp [applyGate,GateOp.eval,bin])
        · exact step .and [a,b] (Or.inl rfl) (by simp) (by simp [ha,hb])
            (by funext x; simp [applyGate,GateOp.eval,bin])

theorem rchMono {α : Type} {S : Set (Fn α)} {P Q : Set (Fn α) → Prop} {k}
    (h : Rch S P k) (pq : ∀ U, P U → Q U) : Rch S Q k := by
  induction k generalizing S with
  | zero => exact pq S h
  | succ k ih =>
    rcases h with h | ⟨v,hv,h⟩
    · exact Or.inl (pq S h)
    · exact Or.inr ⟨v,hv,ih h⟩

theorem val_renA (m u : Nat) (t : Gate) (L L' : List Bool)
    (h : ∀ i ∈ active t, L'.getD (rho m u i) false = L.getD i false) :
    val (ren m u t) L' = val t L := by
  rcases t with ⟨op, l⟩
  cases op <;> simp only [val, ren, List.map_map] <;>
    try (congr 1; apply List.map_congr_left; exact h)
  cases l with
  | nil => rfl
  | cons i l =>
    have hi := h i (by simp [active])
    simpa [GateOp.eval] using congrArg Bool.not hi

theorem renWK (m u : Nat) (hu : u < m) (κ : Nat → Prop) (B : List Gate) :
    (∀ t ∈ B, ∀ i ∈ active t, ¬ κ i) → ∀ (L L' : List Bool),
    L.length = L'.length + 1 → m < L.length →
    (∀ i, ¬ κ i → L'.getD (rho m u i) false = L.getD i false) →
    ∀ i, ¬ κ i → (W (B.map (ren m u)) L').getD (rho m u i) false = (W B L).getD i false := by
  induction B with
  | nil =>
    intro _ L L' _ _ h i hi
    exact h i hi
  | cons t B ih =>
    intro hB L L' hlen hm h i hi
    rw [List.map_cons, W_cons, W_cons, val_renA m u t L L'
      (fun a ha => h a (hB t List.mem_cons_self a ha))]
    apply ih (fun t' ht' => hB t' (List.mem_cons_of_mem _ ht')) (L ++ [val t L])
      (L' ++ [val t L]) (by simp [hlen]) (by simp; omega) ?_ i hi
    intro k hkκ
    have hk := h k hkκ
    rw [snocD _ _ _ L'.length rfl, snocD _ _ _ L.length rfl]
    by_cases h1 : k < L.length
    · have h2 : rho m u k < L'.length := by
        unfold rho
        split_ifs <;> omega
      simp only [h1, h2, ↓reduceIte]
      exact hk
    · by_cases h3 : k = L.length
      · have h2 : rho m u k = L'.length := by
          unfold rho
          split_ifs <;> omega
        subst h3
        simp [h2]
      · have h2 : ¬ rho m u k < L'.length := by
          unfold rho
          split_ifs <;> omega
        have h4 : ¬ rho m u k = L'.length := by
          unfold rho
          split_ifs <;> omega
        simp only [h1, h3, h2, h4, ↓reduceIte]

theorem twoRead (t : Gate) (hop : t.op ∈ ({GateOp.and, .or, .not} : Set GateOp))
    (hlen : t.inputs.length ≤ 2) (a b : Nat) (ha : a ∈ active t) (hb : b ∈ active t) (hab : a ≠ b) :
    ∀ (m : Nat) (L : List Bool), rho m b a = b → b < m → val (ren m b t) L = L.getD b false := by
  obtain ⟨op,ins⟩ := t
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  change op = _ ∨ op = _ ∨ op = _ at hop
  change ins.length ≤ 2 at hlen
  intro m L hr hbm
  have hrb : rho m b b = b := by
    unfold rho
    simp [hbm]
  rcases ins with _ | ⟨c,_ | ⟨d,_ | ⟨e,l⟩⟩⟩
  · rcases hop with rfl | rfl | rfl <;> simp [active] at ha
  · rcases hop with rfl | rfl | rfl <;> simp [active] at ha hb <;> omega
  · rcases hop with rfl | rfl | rfl
    · have e1 : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
        simp [active] at ha hb
        omega
      rcases e1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [val, ren, GateOp.eval, hr, hrb]
    · have e1 : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
        simp [active] at ha hb
        omega
      rcases e1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [val, ren, GateOp.eval, hr, hrb]
    · simp [active] at ha hb
      omega
  · simp at hlen

theorem tailEval (T : List Gate) (L : List Bool) (i h : Nat) (hh : h < L.length + T.length) :
    (W (T ++ [⟨GateOp.not,[i]⟩] ++ [⟨GateOp.and,[L.length + T.length, h]⟩]) L).getD
      (L.length + T.length + 1) false =
      (!((W T L).getD i false) && (W T L).getD h false) := by
  have h1 := W_last (T ++ [⟨GateOp.not,[i]⟩]) ⟨GateOp.and,[L.length + T.length, h]⟩ L
  simp only [List.length_append, List.length_singleton, ← Nat.add_assoc] at h1
  rw [h1]
  have h2 := W_last T ⟨GateOp.not,[i]⟩ L
  have h3 := W_getD_prefix T [⟨GateOp.not,[i]⟩] L h hh
  simp only [List.map_cons, List.map_nil, h2, h3, GateOp.eval]
  simp

theorem stuckWire (T : List Gate) (j : Nat) (hj : j < T.length) (L : List Bool) :
    (W (T.set j ⟨GateOp.and, []⟩) L).getD (L.length + j) false = true := by
  obtain ⟨t,ht⟩ : ∃ t, T[j]? = some t := ⟨T[j],by simp⟩
  obtain ⟨P,Q,he,hP⟩ := gate_split ht
  subst he
  subst hP
  have e : (P ++ t :: Q).set P.length ⟨GateOp.and, []⟩ = (P ++ [⟨GateOp.and, []⟩]) ++ Q := by
    simp
  rw [e, W_getD_prefix _ _ _ _ (by simp), W_last]
  simp [GateOp.eval]

theorem notLowerD {n : ℕ} (y : Fin n) (h : F n) (s : ℕ) (nc : ∃ x x', h x ≠ h x')
    (hy : ∀ x, h (Function.update x y (!(x y))) = h x) :
    HasCircuitSize n (fun x : X n => !(x y) || h x) (s + 1) → HasCircuitSize n h s := by
  rintro ⟨C,hC,hsz,hev⟩
  apply equivCan h s nc
  apply toCan (S := initial n)
  have hev' : ∀ x : X n, (W C.gates (List.ofFn x)).getD C.output false =
      (!(x y) || h x) := hev
  have key : ∀ x, h x = (W C.gates (List.ofFn (Function.update x y true))).getD C.output false := by
    intro x
    rw [hev']
    simp [fixed hy]
  by_cases h0 : C.gates.countP (fun t => (active t).contains y.val) = 0
  · exfalso
    obtain ⟨x1,x2,hh⟩ := nc
    apply hh
    by_cases ho : C.output = y.val
    · have e : ∀ x, h x = true := fun x => by
        rw [key x, ho, W_input _ _ _ (by simp), ofFn_getD]
        simp
      rw [e x1, e x2]
    · have e : ∀ x, h x = true := fun x => by
        have h1 := key (Function.update x y false)
        rw [fixed hy, indY y C.gates _ true h0 C.output ho, hev'] at h1
        simpa using h1
      rw [e x1, e x2]
  · have hle := List.countP_le_length (p := fun t => (active t).contains y.val) (l := C.gates)
    have hR := simK (α := X n) (fun i => i = y.val) (fun t => (active t).contains y.val)
      (fun t ht => ⟨y.val,by simpa using ht,rfl⟩) C.gates hC
      (fun x => List.ofFn (Function.update x y true)) n (by simp) (initial n) (fun U => h ∈ U)
      (fun b => Or.inl ⟨b,rfl⟩)
      (by
        intro i
        by_cases hi : i < n
        · by_cases hiy : (⟨i,hi⟩ : Fin n) = y
          · exact Or.inl ⟨true,funext fun x => by simp [atWire, hi, hiy]⟩
          · exact Or.inr ⟨⟨i,hi⟩,funext fun x => by simp [atWire, hi, Function.update_of_ne hiy]⟩
        · exact Or.inl ⟨false,funext fun x => by simp [atWire, hi]⟩)
      (by
        rintro i rfl
        exact ⟨y.2,true,funext fun x => by simp [atWire]⟩)
      (fun U _ hU => by
        convert hU C.output using 1
        funext x
        exact key x)
    simp only [Circuit.size] at hsz
    exact extendD (derR hR) (fun _ e => e) (by omega)

theorem notCoreD {n : ℕ} (y z : Fin n) (h : F n) (s : ℕ) (nc : ∃ x x', h x ≠ h x')
    (hy : ∀ x, h (Function.update x y (!(x y))) = h x)
    (hz : ∀ x, h (Function.update x z false) = true) :
    HasCircuitSize n (fun x : X n => !(x y) || h x) (s + 1) ↔ HasCircuitSize n h s := by
  have ncf : ∃ x x', (fun x : X n => !(x y) || h x) x ≠ (fun x : X n => !(x y) || h x) x' := by
    obtain ⟨x1,x2,hh⟩ := nc
    refine ⟨Function.update x1 y true,Function.update x2 y true,?_⟩
    simpa [fixed hy] using hh
  constructor
  · rintro ⟨C,hC,hsz,hev⟩
    apply equivCan h s nc
    apply toCan (S := initial n)
    have hev' : ∀ x : X n, (W C.gates (List.ofFn x)).getD C.output false =
        (!(x y) || h x) := hev
    have key : ∀ x, h x = (W C.gates (List.ofFn (Function.update x y true))).getD C.output false := by
      intro x
      rw [hev']
      simp [fixed hy]
    by_cases h0 : C.gates.countP (fun t => (active t).contains y.val) = 0
    · exfalso
      obtain ⟨x1,x2,hh⟩ := nc
      apply hh
      by_cases ho : C.output = y.val
      · have e : ∀ x, h x = true := fun x => by
          rw [key x, ho, W_input _ _ _ (by simp), ofFn_getD]
          simp
        rw [e x1, e x2]
      · have e : ∀ x, h x = true := fun x => by
          have h1 := key (Function.update x y false)
          rw [fixed hy, indY y C.gates _ true h0 C.output ho, hev'] at h1
          simpa using h1
        rw [e x1, e x2]
    · have hle := List.countP_le_length (p := fun t => (active t).contains y.val) (l := C.gates)
      have hR := simK (α := X n) (fun i => i = y.val) (fun t => (active t).contains y.val)
        (fun t ht => ⟨y.val,by simpa using ht,rfl⟩) C.gates hC
        (fun x => List.ofFn (Function.update x y true)) n (by simp) (initial n) (fun U => h ∈ U)
        (fun b => Or.inl ⟨b,rfl⟩)
        (by
          intro i
          by_cases hi : i < n
          · by_cases hiy : (⟨i,hi⟩ : Fin n) = y
            · exact Or.inl ⟨true,funext fun x => by simp [atWire, hi, hiy]⟩
            · exact Or.inr ⟨⟨i,hi⟩,funext fun x => by simp [atWire, hi, Function.update_of_ne hiy]⟩
          · exact Or.inl ⟨false,funext fun x => by simp [atWire, hi]⟩)
        (by
          rintro i rfl
          exact ⟨y.2,true,funext fun x => by simp [atWire]⟩)
        (fun U _ hU => by
          convert hU C.output using 1
          funext x
          exact key x)
      simp only [Circuit.size] at hsz
      exact extendD (derR hR) (fun _ e => e) (by omega)
  · intro hh
    have d := origDer hh
    obtain ⟨g,dg,eg⟩ := transport (fun a b : X n => a = Function.update b z (b y && b z))
      (T := insert (bin true (fun x : X n => x y) (fun x : X n => x z)) (initial n)) d (by
        rintro v (⟨b,rfl⟩ | ⟨i,rfl⟩)
        · exact ⟨fun _ => b,Set.mem_insert_of_mem _ (Or.inl ⟨b,rfl⟩),fun _ _ _ => rfl⟩
        · by_cases hi : i = z
          · refine ⟨_,Set.mem_insert _ _,?_⟩
            rintro a b rfl
            simp [bin, hi]
          · refine ⟨fun x => x i,Set.mem_insert_of_mem _ (Or.inr ⟨i,rfl⟩),?_⟩
            rintro a b rfl
            simp [Function.update_of_ne hi])
    have e : g = (fun x : X n => !(x y) || h x) := by
      funext b
      rw [← eg _ b rfl]
      cases hb : b y
      · simp [hz]
      · simp
    rw [e] at dg
    have d2 : Der (initial n) (fun x : X n => !(x y) || h x) (s + 1) :=
      Or.inr ⟨_,Or.inr ⟨true,_,Or.inr ⟨y,rfl⟩,_,Or.inr ⟨z,rfl⟩,rfl⟩,dg⟩
    exact equivCan _ (s + 1) ncf (toCan d2)

theorem stuckDerD {n : ℕ} (y : Fin n) (g : F n) (A B : List Gate) (gj : Gate) (o : ℕ)
    (hfan : FanInTwo ⟨A ++ gj :: B, o⟩)
    (hev : ∀ x : X n, (W (A ++ gj :: B) (List.ofFn x)).getD o false = g x)
    (hst : ∀ x : X n, (W (A ++ (⟨GateOp.or, []⟩ : Gate) :: B) (List.ofFn x)).getD o false = true) :
    Der (initial n) (fun x : X n => !(x y) || g x) (A.length + 1 + (B.length + 1)) := by
  have fA : FanInTwo ⟨A ++ [gj], 0⟩ := fun t ht => hfan t (by
    have h1 : t ∈ A ++ [gj] := ht
    show t ∈ A ++ gj :: B
    simp only [List.mem_append, List.mem_cons] at h1 ⊢
    tauto)
  have fB : FanInTwo ⟨B, 0⟩ := fun t ht => hfan t (by
    have h1 : t ∈ B := ht
    show t ∈ A ++ gj :: B
    simp only [List.mem_append, List.mem_cons]
    tauto)
  have h1 := simK (α := X n) (fun _ => False) (fun _ => false) (fun t ht => absurd ht (by simp))
    (A ++ [gj]) fA (fun x => List.ofFn x) n (by simp) (initial n)
    (fun U => Rch U (fun V => (fun x : X n => !(x y) || g x) ∈ V) (B.length + 1))
    (fun b => Or.inl ⟨b,rfl⟩)
    (by
      intro i
      by_cases hi : i < n
      · exact Or.inr ⟨⟨i,hi⟩,funext fun x => by simp [atWire, hi]⟩
      · exact Or.inl ⟨false,funext fun x => by simp [atWire, hi]⟩)
    (fun i hi => hi.elim)
    (by
      intro U hSU hU
      have hrho : Op U (bin true (fun x : X n => x y)
          (atWire (fun x : X n => W (A ++ [gj]) (List.ofFn x)) (n + A.length))) :=
        Or.inr ⟨true,_,hSU (Or.inr ⟨y,rfl⟩),_,hU _,rfl⟩
      refine Or.inr ⟨_,hrho,?_⟩
      have h2 := simK (α := X n) (fun _ => False) (fun _ => false) (fun t ht => absurd ht (by simp))
        B fB (fun x => W A (List.ofFn x) ++ [x y && val gj (W A (List.ofFn x))]) (n + A.length + 1)
        (by intro x; simp [W_length])
        (insert (bin true (fun x : X n => x y)
          (atWire (fun x : X n => W (A ++ [gj]) (List.ofFn x)) (n + A.length))) U)
        (fun V => (fun x : X n => !(x y) || g x) ∈ V)
        (fun b => Set.mem_insert_of_mem _ (hSU (Or.inl ⟨b,rfl⟩)))
        (by
          intro i
          rcases Nat.lt_trichotomy i (n + A.length) with hi | hi | hi
          · apply Set.mem_insert_of_mem
            convert hU i using 1
            funext x
            simp only [atWire, W_snoc]
            rw [snocD _ _ _ (n + A.length) (by simp [W_length]),
              snocD _ _ _ (n + A.length) (by simp [W_length])]
            simp only [hi, ↓reduceIte]
          · subst hi
            have e : atWire (fun x : X n => W A (List.ofFn x) ++
                [x y && val gj (W A (List.ofFn x))]) (n + A.length) =
                bin true (fun x : X n => x y)
                  (atWire (fun x : X n => W (A ++ [gj]) (List.ofFn x)) (n + A.length)) := by
              funext x
              simp only [atWire, bin, W_snoc]
              rw [snocD _ _ _ (n + A.length) (by simp [W_length]),
                snocD _ _ _ (n + A.length) (by simp [W_length])]
              simp
            rw [e]
            exact Set.mem_insert _ _
          · apply Set.mem_insert_of_mem
            apply hSU
            refine Or.inl ⟨false,funext fun x => ?_⟩
            have a1 : ¬ i < n + A.length := by omega
            have a2 : ¬ i = n + A.length := by omega
            simp only [atWire]
            rw [snocD _ _ _ (n + A.length) (by simp [W_length])]
            simp only [a1, a2, ↓reduceIte])
        (fun i hi => hi.elim)
        (by
          intro V _ hV
          convert hV o using 1
          funext x
          simp only [atWire]
          cases hxy : x y
          · have eT : val (⟨GateOp.or, []⟩ : Gate) (W A (List.ofFn x)) = false := by
              simp [val, GateOp.eval]
            simp only [Bool.false_and, Bool.not_false, Bool.true_or]
            have e2 : W B (W A (List.ofFn x) ++ [false]) =
                W (A ++ (⟨GateOp.or, []⟩ : Gate) :: B) (List.ofFn x) := by
              rw [W_mid, eT]
            rw [e2, hst]
          · simp only [Bool.true_and, Bool.not_true, Bool.false_or]
            rw [← W_mid, hev])
      simpa using h2)
  have h1' : Rch (initial n) (fun U => Rch U (fun V => (fun x : X n => !(x y) || g x) ∈ V)
      (B.length + 1)) (A.length + 1) := by simpa using h1
  exact derR (compR h1')

theorem stuckCoreD {n : ℕ} (y : Fin n) (g : F n) (C : Circuit) (j s : ℕ) (nc : ∃ x x', g x ≠ g x')
    (hy : ∀ x, g (Function.update x y (!(x y))) = g x)
    (hmin : IsMinimalCircuit n C) (hC : ∀ x : X n, circuitFun n C x = g x) (hj : j < C.gates.length)
    (hst : ∀ x : X n, circuitFun n ⟨C.gates.set j ⟨GateOp.or, []⟩, C.output⟩ x = true) :
    HasCircuitSize n (fun x : X n => !(x y) || g x) (s + 1) ↔ HasCircuitSize n g s := by
  constructor
  · exact notLowerD y g s nc hy
  · rintro ⟨D,hD,hsz,hevD⟩
    have ncf : ∃ x x', (fun x : X n => !(x y) || g x) x ≠ (fun x : X n => !(x y) || g x) x' := by
      obtain ⟨x1,x2,hh⟩ := nc
      refine ⟨Function.update x1 y true,Function.update x2 y true,?_⟩
      simpa [fixed hy] using hh
    have hle : C.size ≤ D.size := hmin.2 D hD (by
      funext x
      rw [hC x]
      exact hevD x)
    obtain ⟨gj,hgj⟩ : ∃ gj, C.gates[j]? = some gj := ⟨C.gates[j],by simp [hj]⟩
    obtain ⟨A,B,he,hA⟩ := gate_split hgj
    subst hA
    have hset : C.gates.set A.length ⟨GateOp.or, []⟩ = A ++ (⟨GateOp.or, []⟩ : Gate) :: B := by
      rw [he]
      simp
    have d := stuckDerD y g A B gj C.output (by rw [← he]; exact hmin.1)
      (by
        intro x
        rw [← he]
        exact hC x)
      (by
        intro x
        rw [← hset]
        exact hst x)
    have hsize : C.size = A.length + 1 + B.length := by
      simp only [Circuit.size]
      rw [he]
      simp
      omega
    exact hcsMono (equivCan _ _ ncf (toCan d)) (by omega)

theorem valAnd (a b : Nat) (L : List Bool) :
    val ⟨GateOp.and,[a,b]⟩ L = (L.getD a false && L.getD b false) := by
  simp [val, GateOp.eval]

theorem readTrue (g : Gate) (hop : g.op ∈ ({GateOp.and, .or, .not} : Set GateOp))
    (hlen : g.inputs.length ≤ 2) (i : Nat) (hi : i ∈ active g) :
    (∃ c : Bool, ∀ wl : List Bool, wl.getD i false = true → val g wl = c) ∨
    ∃ v, v ≠ i ∧ (g = ⟨GateOp.and,[i,v]⟩ ∨ g = ⟨GateOp.and,[v,i]⟩) := by
  obtain ⟨op,ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  change op = _ ∨ op = _ ∨ op = _ at hop
  change ins.length ≤ 2 at hlen
  have key : ∀ wl : List Bool, wl.getD i false = true → wl[i]?.getD false = true := fun wl h => by
    simpa [List.getD_eq_getElem?_getD] using h
  rcases ins with _ | ⟨a,_ | ⟨c,_ | ⟨t,l⟩⟩⟩
  · rcases hop with rfl | rfl | rfl <;> simp [active] at hi
  · rcases hop with rfl | rfl | rfl
    · have e : i = a := by simpa [active] using hi
      subst e
      exact Or.inl ⟨true,fun wl h => by simp [val, GateOp.eval, key wl h]⟩
    · have e : i = a := by simpa [active] using hi
      subst e
      exact Or.inl ⟨true,fun wl h => by simp [val, GateOp.eval, key wl h]⟩
    · have e : i = a := by simpa [active] using hi
      subst e
      exact Or.inl ⟨false,fun wl h => by simp [val, GateOp.eval, key wl h]⟩
  · rcases hop with rfl | rfl | rfl
    · have e : i = a ∨ i = c := by simpa [active] using hi
      by_cases hac : a = c
      · subst hac
        have e' : i = a := by tauto
        subst e'
        exact Or.inl ⟨true,fun wl h => by simp [val, GateOp.eval, key wl h]⟩
      · rcases e with rfl | rfl
        · exact Or.inr ⟨c,fun h => hac h.symm,Or.inl rfl⟩
        · exact Or.inr ⟨a,hac,Or.inr rfl⟩
    · have e : i = a ∨ i = c := by simpa [active] using hi
      rcases e with rfl | rfl
      · exact Or.inl ⟨true,fun wl h => by simp [val, GateOp.eval, key wl h]⟩
      · exact Or.inl ⟨true,fun wl h => by simp [val, GateOp.eval, key wl h]⟩
    · have e : i = a := by simpa [active] using hi
      subst e
      exact Or.inl ⟨false,fun wl h => by simp [val, GateOp.eval, key wl h]⟩
  · simp at hlen

theorem cutDerD {n : ℕ} (y : Fin n) (h : F n) (C : Circuit) (hC : FanInTwo C)
    (key : ∀ x, h x = (W C.gates (List.ofFn (Function.update x y true))).getD C.output false) :
    Der (initial n) h (C.gates.length - C.gates.countP (fun t => (active t).contains y.val)) := by
  have hR := simK (α := X n) (fun i => i = y.val) (fun t => (active t).contains y.val)
    (fun t ht => ⟨y.val,by simpa using ht,rfl⟩) C.gates hC
    (fun x => List.ofFn (Function.update x y true)) n (by simp) (initial n) (fun U => h ∈ U)
    (fun b => Or.inl ⟨b,rfl⟩)
    (by
      intro i
      by_cases hi : i < n
      · by_cases hiy : (⟨i,hi⟩ : Fin n) = y
        · exact Or.inl ⟨true,funext fun x => by simp [atWire, hi, hiy]⟩
        · exact Or.inr ⟨⟨i,hi⟩,funext fun x => by simp [atWire, hi, Function.update_of_ne hiy]⟩
      · exact Or.inl ⟨false,funext fun x => by simp [atWire, hi]⟩)
    (by
      rintro i rfl
      exact ⟨y.2,true,funext fun x => by simp [atWire]⟩)
    (fun U _ hU => by
      convert hU C.output using 1
      funext x
      exact key x)
  exact derR hR

theorem tailEvalD (T : List Gate) (L : List Bool) (i h : Nat) (hh : h < L.length + T.length) :
    (W (T ++ [⟨GateOp.not,[i]⟩] ++ [⟨GateOp.or,[L.length + T.length, h]⟩]) L).getD
      (L.length + T.length + 1) false =
      (!((W T L).getD i false) || (W T L).getD h false) := by
  have h1 := W_last (T ++ [⟨GateOp.not,[i]⟩]) ⟨GateOp.or,[L.length + T.length, h]⟩ L
  simp only [List.length_append, List.length_singleton, ← Nat.add_assoc] at h1
  rw [h1]
  have h2 := W_last T ⟨GateOp.not,[i]⟩ L
  have h3 := W_getD_prefix T [⟨GateOp.not,[i]⟩] L h hh
  simp only [List.map_cons, List.map_nil, h2, h3, GateOp.eval]
  simp

theorem stuckWireD (T : List Gate) (j : Nat) (hj : j < T.length) (L : List Bool) :
    (W (T.set j ⟨GateOp.or, []⟩) L).getD (L.length + j) false = false := by
  obtain ⟨t,ht⟩ : ∃ t, T[j]? = some t := ⟨T[j],by simp⟩
  obtain ⟨P,Q,he,hP⟩ := gate_split ht
  subst he
  subst hP
  have e : (P ++ t :: Q).set P.length ⟨GateOp.or, []⟩ = (P ++ [⟨GateOp.or, []⟩]) ++ Q := by
    simp
  rw [e, W_getD_prefix _ _ _ _ (by simp), W_last]
  simp [GateOp.eval]

theorem convCoreD {n : ℕ} (y : Fin n) (g : F n) (s : ℕ) (nc : ∃ x x', g x ≠ g x')
    (hy : ∀ x, g (Function.update x y (!(x y))) = g x)
    (hf : HasCircuitSize n (fun x : X n => !(x y) || g x) (s + 1))
    (hmin : ∀ t : ℕ, HasCircuitSize n g t → s ≤ t) :
    (∃ z : Fin n, ∀ x : X n, g (Function.update x z false) = true) ∨
    ∃ (E : Circuit) (j : ℕ), IsMinimalCircuit n E ∧ (∀ x : X n, circuitFun n E x = g x) ∧
      j < E.gates.length ∧
      ∀ x : X n, circuitFun n ⟨E.gates.set j ⟨GateOp.or, []⟩, E.output⟩ x = true := by
  have low : ∀ k, k < s → Der (initial n) g k → False := fun k hk d => by
    have h1 := hmin k (equivCan g k nc (toCan d))
    omega
  have consts : ∀ b : Bool, (fun _ : X n => b) ∈ initial n := fun b => Or.inl ⟨b,rfl⟩
  have hw0 : ∀ i, atWire (fun x : X n => List.ofFn (Function.update x y true)) i ∈ initial n := by
    intro i
    by_cases hi : i < n
    · by_cases hiy : (⟨i,hi⟩ : Fin n) = y
      · exact Or.inl ⟨true,funext fun x => by simp [atWire, hi, hiy]⟩
      · exact Or.inr ⟨⟨i,hi⟩,funext fun x => by simp [atWire, hi, Function.update_of_ne hiy]⟩
    · exact Or.inl ⟨false,funext fun x => by simp [atWire, hi]⟩
  obtain ⟨C,hC,hsz,hev⟩ := hf
  have hev' : ∀ x : X n, (W C.gates (List.ofFn x)).getD C.output false =
      (!(x y) || g x) := hev
  have key : ∀ x, g x = (W C.gates (List.ofFn (Function.update x y true))).getD C.output false := by
    intro x
    rw [hev']
    simp [fixed hy]
  have hone : ∀ x : X n,
      (W C.gates (List.ofFn (Function.update x y false))).getD C.output false = true := by
    intro x
    rw [hev']
    simp
  have gconst : ∀ c : Bool, (∀ x, g x = c) → False := fun c e => by
    obtain ⟨x1,x2,hh⟩ := nc
    exact hh (by rw [e x1, e x2])
  have ho : C.output ≠ y.val := fun ho => gconst true (fun x => by
    rw [key x, ho, W_input _ _ _ (by simp), ofFn_getD]
    simp)
  have hd := cutDerD y g C hC key
  have hsz' : C.gates.length ≤ s + 1 := hsz
  have hcnt : C.gates.countP (fun t => (active t).contains y.val) = 1 ∧
      C.gates.length = s + 1 := by
    have hle := List.countP_le_length (p := fun t => (active t).contains y.val) (l := C.gates)
    by_cases h0 : C.gates.countP (fun t => (active t).contains y.val) = 0
    · exfalso
      exact gconst true (fun x => by
        have h1 := key (Function.update x y false)
        rw [fixed hy, indY y C.gates _ true h0 C.output ho, hev'] at h1
        simpa using h1)
    · by_contra hbad
      exact low _ (by omega) hd
  obtain ⟨hc1,hlen⟩ := hcnt
  obtain ⟨A,r,B,he,hqr,hA0,hB0⟩ := split1 _ C.gates hc1
  have hr : y.val ∈ active r := by simpa using hqr
  have hrC : r ∈ C.gates := by
    rw [he]
    simp
  have hfr := hC r hrC
  have hlenAB : A.length + B.length = s := by
    rw [he] at hlen
    simp at hlen
    omega
  have hAy := noRead A y.val hA0
  have hBy := noRead B y.val hB0
  have fA : FanInTwo ⟨A, 0⟩ := fun t ht => hC t (by
    have h1 : t ∈ A := ht
    rw [he]
    simp only [List.mem_append, List.mem_cons]
    tauto)
  have fB : FanInTwo ⟨B, 0⟩ := fun t ht => hC t (by
    have h1 : t ∈ B := ht
    rw [he]
    simp only [List.mem_append, List.mem_cons]
    tauto)
  have hy0 : ∀ x : X n,
      (W A (List.ofFn (Function.update x y true))).getD y.val false = true := fun x => by
    rw [W_input _ _ _ (by simp), ofFn_getD]
    simp
  have hy1 : ∀ x : X n,
      (W A (List.ofFn (Function.update x y false))).getD y.val false = false := fun x => by
    rw [W_input _ _ _ (by simp), ofFn_getD]
    simp
  have hLen : ∀ x : X n, (W A (List.ofFn x)).length = n + A.length := fun x => by
    simp [W_length]
  have agree : ∀ (x : X n) (i : Nat), i ≠ y.val →
      (W A (List.ofFn (Function.update x y true))).getD i false =
      (W A (List.ofFn (Function.update x y false))).getD i false := fun x i hi => by
    rw [indY y A x true hA0 i hi, indY y A x false hA0 i hi]
  have constCase : ∀ c0 : Bool,
      (∀ x : X n, val r (W A (List.ofFn (Function.update x y true))) = c0) → False := by
    intro c0 hc0
    have key2 : ∀ x, g x =
        (W B (W A (List.ofFn (Function.update x y true)) ++ [c0])).getD C.output false := by
      intro x
      rw [key x, he, W_mid, hc0 x]
    have h1 := simK (α := X n) (fun i => i = y.val) (fun t => (active t).contains y.val)
      (fun t ht => ⟨y.val,by simpa using ht,rfl⟩) A fA
      (fun x => List.ofFn (Function.update x y true)) n (by simp) (initial n)
      (fun U => Rch U (fun V => g ∈ V) (B.length - B.countP (fun t =>
        (active t).contains y.val || (active t).contains (n + A.length))))
      consts hw0
      (by
        rintro i rfl
        exact ⟨y.2,true,funext fun x => by simp [atWire]⟩)
      (by
        intro U hSU hU
        exact stageK (α := X n) (fun i => i = y.val ∨ i = n + A.length)
          (fun t => (active t).contains y.val || (active t).contains (n + A.length))
          (by
            intro t ht
            have ht' : y.val ∈ active t ∨ (n + A.length) ∈ active t := by simpa using ht
            rcases ht' with h | h
            · exact ⟨y.val,h,Or.inl rfl⟩
            · exact ⟨n + A.length,h,Or.inr rfl⟩)
          B fB (fun x => W A (List.ofFn (Function.update x y true))) (n + A.length)
          (fun x => hLen _) c0 U (fun V => g ∈ V)
          (fun b => hSU (Or.inl ⟨b,rfl⟩)) hU
          (by
            rintro i (rfl | rfl)
            · exact Or.inr ⟨by omega,true,funext fun x => hy0 x⟩
            · exact Or.inl rfl)
          (fun V _ hV => by
            convert hV C.output using 1
            funext x
            exact key2 x))
    rw [hA0, Nat.sub_zero] at h1
    have hd2 := derR (compR h1)
    by_cases hB2 : B.countP (fun t => (active t).contains (n + A.length)) = 0
    · have hB2' := noRead B (n + A.length) hB2
      by_cases ho2 : C.output = n + A.length
      · exact gconst c0 (fun x => by
          rw [key2 x, ho2, W_input _ _ _ (by simp [hLen]), snocD _ _ _ (n + A.length) (hLen _)]
          simp)
      · exact gconst true (fun x => by
          have h9 := hone x
          rw [he, W_mid] at h9
          rw [key2 x]
          refine Eq.trans ?_ h9
          apply indK (fun i => i = y.val ∨ i = n + A.length) B _ _ (by simp [hLen])
            (by
              intro i hi
              simp only [List.length_append, hLen, List.length_singleton]
              rcases hi with rfl | rfl
              · omega
              · omega)
            (by
              intro i hi
              rw [snocD _ _ _ (n + A.length) (hLen _), snocD _ _ _ (n + A.length) (hLen _)]
              have h1 : i ≠ y.val := fun e => hi (Or.inl e)
              have h2 : i ≠ n + A.length := fun e => hi (Or.inr e)
              by_cases h3 : i < n + A.length
              · simp only [h3, ↓reduceIte]
                exact agree x i h1
              · simp only [h3, h2, ↓reduceIte])
            (by
              intro t ht i hi hk
              rcases hk with rfl | rfl
              · exact hBy t ht _ hi rfl
              · exact hB2' t ht _ hi rfl)
            C.output (by
              intro hk
              rcases hk with hk | hk
              · exact ho hk
              · exact ho2 hk))
    · have hcm : B.countP (fun t => (active t).contains (n + A.length)) ≤
          B.countP (fun t => (active t).contains y.val || (active t).contains (n + A.length)) :=
        List.countP_mono_left (fun t _ h => by rw [h]; simp)
      have hcl2 := List.countP_le_length (p := fun t =>
        (active t).contains y.val || (active t).contains (n + A.length)) (l := B)
      exact low _ (by omega) hd2
  rcases readTrue r hfr.1 hfr.2 y.val hr with ⟨c0,hc0⟩ | ⟨u,huy,hru⟩
  · exact (constCase c0 (fun x => hc0 _ (hy0 x))).elim
  by_cases hum : u < n + A.length
  swap
  · exfalso
    exact constCase false (fun x => by
      have e1 : (W A (List.ofFn (Function.update x y true))).getD u false = false :=
        W_beyond _ _ _ (by simp; omega)
      rcases hru with rfl | rfl
      · rw [valAnd, e1, hy0 x]
        rfl
      · rw [valAnd, e1, hy0 x]
        rfl)
  have hval0 : ∀ x : X n, val r (W A (List.ofFn (Function.update x y true))) =
      (W A (List.ofFn (Function.update x y true))).getD u false := by
    intro x
    rcases hru with rfl | rfl
    · rw [valAnd, hy0 x]
      simp
    · rw [valAnd, hy0 x]
      simp
  have hval1 : ∀ x : X n, val r (W A (List.ofFn (Function.update x y false))) = false := by
    intro x
    rcases hru with rfl | rfl
    · rw [valAnd, hy1 x]
      simp
    · rw [valAnd, hy1 x]
      simp
  have hK : ∀ x : X n, (W A (List.ofFn (Function.update x y true))).getD u false = false →
      g x = true := by
    intro x hu
    have h9 := hone x
    rw [he, W_mid, hval1 x] at h9
    rw [key x, he, W_mid, hval0 x, hu]
    refine Eq.trans ?_ h9
    apply indK (fun i => i = y.val) B _ _ (by simp [hLen])
      (by
        rintro i rfl
        simp only [List.length_append, hLen, List.length_singleton]
        omega)
      (by
        intro i hi
        rw [snocD _ _ _ (n + A.length) (hLen _), snocD _ _ _ (n + A.length) (hLen _)]
        by_cases h3 : i < n + A.length
        · simp only [h3, ↓reduceIte]
          exact agree x i hi
        · simp only [h3, ↓reduceIte])
      (fun t ht i hi => hBy t ht i hi) C.output ho
  have hDfan : FanInTwo ⟨A ++ B.map (ren (n + A.length) u), rho (n + A.length) u C.output⟩ := by
    intro t ht
    have ht' : t ∈ A ++ B.map (ren (n + A.length) u) := ht
    rcases List.mem_append.1 ht' with h | h
    · exact fA t h
    · obtain ⟨t0,ht0,rfl⟩ := List.mem_map.1 h
      have h2 := fB t0 ht0
      exact ⟨h2.1,by simpa [ren] using h2.2⟩
  have hD0 : ∀ x : X n, (W (A ++ B.map (ren (n + A.length) u))
      (List.ofFn (Function.update x y true))).getD (rho (n + A.length) u C.output) false = g x := by
    intro x
    rw [W_append, renW (n + A.length) u hum B
      (W A (List.ofFn (Function.update x y true)) ++
        [val r (W A (List.ofFn (Function.update x y true)))])
      (W A (List.ofFn (Function.update x y true))) (by simp) (by simp [hLen])
      (by
        intro i
        rw [snocD _ _ _ (n + A.length) (hLen _)]
        unfold rho
        split_ifs with h1 h2
        · rfl
        · exact (hval0 x).symm
        · exact W_beyond _ _ _ (by simp; omega)) C.output, ← W_mid, ← he]
    exact (key x).symm
  have hDy : ∀ x : X n, (W (A ++ B.map (ren (n + A.length) u)) (List.ofFn x)).getD
      (rho (n + A.length) u C.output) false =
      (W (A ++ B.map (ren (n + A.length) u))
        (List.ofFn (Function.update x y true))).getD (rho (n + A.length) u C.output) false := by
    intro x
    apply indK (fun i => i = y.val) _ _ _ (by simp) (by rintro i rfl; simp)
      (fun i hi => (upd x y true i hi).symm)
    · intro t ht i hi
      rcases List.mem_append.1 ht with h | h
      · exact hAy t h i hi
      · obtain ⟨t0,ht0,rfl⟩ := List.mem_map.1 h
        rw [active_ren] at hi
        obtain ⟨a,ha,rfl⟩ := List.mem_map.1 hi
        exact rho_ne (n + A.length) u y.val a (by omega) huy (hBy t0 ht0 a ha)
    · exact rho_ne (n + A.length) u y.val C.output (by omega) huy ho
  have hDg : ∀ x : X n, circuitFun n
      ⟨A ++ B.map (ren (n + A.length) u), rho (n + A.length) u C.output⟩ x = g x := by
    intro x
    show (W (A ++ B.map (ren (n + A.length) u)) (List.ofFn x)).getD
      (rho (n + A.length) u C.output) false = g x
    rw [hDy x]
    exact hD0 x
  have hDmin : IsMinimalCircuit n
      ⟨A ++ B.map (ren (n + A.length) u), rho (n + A.length) u C.output⟩ := by
    refine ⟨hDfan,fun D2 hD2 heq => ?_⟩
    have h1 := hmin D2.size ⟨D2,hD2,le_refl _,fun x => by
      have h1 := congrFun heq x
      rw [hDg x] at h1
      exact h1⟩
    simp only [Circuit.size, List.length_append, List.length_map]
    simp only [Circuit.size] at h1
    omega
  by_cases hun : u < n
  · left
    refine ⟨⟨u,hun⟩,fun x => hK _ ?_⟩
    have hzy : (⟨u,hun⟩ : Fin n) ≠ y := fun e => huy (by rw [← e])
    rw [W_input _ _ _ (by simpa using hun), ofFn_getD]
    simp only [hun, ↓reduceDIte]
    rw [Function.update_of_ne hzy, Function.update_self]
  obtain ⟨gu,hgu⟩ : ∃ t, A[u - n]? = some t := ⟨A[u - n]'(by omega),by simp⟩
  obtain ⟨A1,A2,heA,hA1⟩ := gate_split hgu
  have hu1 : u = n + A1.length := by omega
  have hlenA : A.length = A1.length + 1 + A2.length := by
    rw [heA]
    simp
    omega
  have hWA : ∀ L : List Bool, W A L = W A2 (W A1 L ++ [val gu (W A1 L)]) := fun L => by
    rw [heA, W_mid]
  have hl1 : ∀ x : X n, (W A1 (List.ofFn x)).length = n + A1.length := fun x => by
    simp [W_length]
  have hgu0 : ∀ x : X n, (W A (List.ofFn x)).getD u false = val gu (W A1 (List.ofFn x)) := by
    intro x
    rw [hWA, W_input _ _ _ (by simp [W_length]; omega), snocD _ _ _ (n + A1.length) (hl1 _)]
    simp [hu1]
  have fA1g : FanInTwo ⟨A1 ++ [gu], 0⟩ := fun t ht => fA t (by
    have h1 : t ∈ A1 ++ [gu] := ht
    show t ∈ A
    rw [heA]
    simp only [List.mem_append, List.mem_cons] at h1 ⊢
    tauto)
  have fA2 : FanInTwo ⟨A2, 0⟩ := fun t ht => fA t (by
    have h1 : t ∈ A2 := ht
    show t ∈ A
    rw [heA]
    simp only [List.mem_append, List.mem_cons]
    tauto)
  have hA1y : ∀ t ∈ A1, ∀ i ∈ active t, i ≠ y.val := fun t ht => hAy t (by
    rw [heA]
    simp [ht])
  have hA2y : ∀ t ∈ A2, ∀ i ∈ active t, i ≠ y.val := fun t ht => hAy t (by
    rw [heA]
    simp [ht])
  have hw2y : ∀ (x : X n) (c : Bool), (W A1 (List.ofFn (Function.update x y true)) ++ [c]).getD
      y.val false = true := fun x c => by
    rw [snocD _ _ _ (n + A1.length) (hl1 _)]
    simp only [show y.val < n + A1.length by omega, ↓reduceIte]
    rw [W_input _ _ _ (by simp), ofFn_getD]
    simp
  have hw2u : ∀ (L : List Bool) (c : Bool), L.length = n → (W A1 L ++ [c]).getD u false = c :=
    fun L c hL => by
    rw [snocD _ _ _ (n + A1.length) (by simp [W_length, hL])]
    simp [hu1]
  have hq2 : ∀ t : Gate, (fun t : Gate => (active t).contains y.val || (active t).contains u) t = true → ∃ i ∈ active t, (i = y.val ∨ i = u) := by
    intro t ht
    have ht' : y.val ∈ active t ∨ u ∈ active t := by simpa using ht
    rcases ht' with h | h
    · exact ⟨y.val,h,Or.inl rfl⟩
    · exact ⟨u,h,Or.inr rfl⟩
  have hq3 : ∀ t : Gate, (fun t : Gate => (active t).contains y.val || (active t).contains u || (active t).contains (n + A.length)) t = true → ∃ i ∈ active t, (i = y.val ∨ i = u ∨ i = n + A.length) := by
    intro t ht
    have ht' : (y.val ∈ active t ∨ u ∈ active t) ∨ (n + A.length) ∈ active t := by simpa using ht
    rcases ht' with (h | h) | h
    · exact ⟨y.val,h,Or.inl rfl⟩
    · exact ⟨u,h,Or.inr (Or.inl rfl)⟩
    · exact ⟨n + A.length,h,Or.inr (Or.inr rfl)⟩
  have hcl2 := List.countP_le_length (p := (fun t : Gate => (active t).contains y.val || (active t).contains u)) (l := A2)
  have hcl3 := List.countP_le_length (p := (fun t : Gate => (active t).contains y.val || (active t).contains u || (active t).contains (n + A.length))) (l := B)
  by_cases hc : 2 ≤ A2.countP (fun t : Gate => (active t).contains y.val || (active t).contains u) + B.countP (fun t : Gate => (active t).contains y.val || (active t).contains u || (active t).contains (n + A.length))
  · have hR : Rch (initial n) (fun Z : Set (Fn (X n)) => (fun x : X n => (W A (List.ofFn (Function.update x y true))).getD u false) ∈ Z ∧ (fun x : X n => (W B (W A2 (W A1 (List.ofFn (Function.update x y true)) ++ [true]) ++ [true])).getD C.output false) ∈ Z)
        ((A1 ++ [gu]).length + ((A2.length - A2.countP (fun t : Gate => (active t).contains y.val || (active t).contains u)) + (B.length - B.countP (fun t : Gate => (active t).contains y.val || (active t).contains u || (active t).contains (n + A.length))))) := by
      apply compR
      exact runR (A1 ++ [gu]) fA1g (fun x : X n => List.ofFn (Function.update x y true)) n
        (by simp) (initial n) _ consts hw0 (fun U hSU hU => by
        have hT : ∀ i, atWire (fun x : X n => W A1 (List.ofFn (Function.update x y true))) i ∈ U := by
          intro i
          by_cases hi : i < n + A1.length
          · convert hU i using 1
            funext x
            simp only [atWire]
            rw [W_getD_prefix A1 [gu] _ i (by simpa using hi)]
          · convert hSU (consts false) using 1
            funext x
            exact W_beyond _ _ _ (by simp; omega)
        have hUm : (fun x : X n => (W A (List.ofFn (Function.update x y true))).getD u false) ∈ U := by
          convert hU u using 1
          funext x
          simp only [atWire]
          rw [heA, show A1 ++ gu :: A2 = (A1 ++ [gu]) ++ A2 by simp,
            W_getD_prefix _ _ _ _ (by simp; omega)]
        apply compR
        exact simK (α := X n) (fun i => i = y.val ∨ i = u) (fun t : Gate => (active t).contains y.val || (active t).contains u) hq2 A2 fA2
          (fun x => W A1 (List.ofFn (Function.update x y true)) ++ [true]) (n + A1.length + 1)
          (fun x => by simp [W_length]) U _ (fun b => hSU (consts b))
          (snocWires (fun x : X n => W A1 (List.ofFn (Function.update x y true))) (n + A1.length) (fun x => hl1 _) (fun _ => true) U
            (hSU (consts true)) hT (hSU (consts false)))
          (by
            rintro i (rfl | rfl)
            · exact ⟨by omega,true,funext fun x => hw2y x true⟩
            · exact ⟨by omega,true,funext fun x => hw2u _ true (by simp)⟩)
          (fun V hUV hV =>
            stageK (α := X n) (fun i => i = y.val ∨ i = u ∨ i = n + A.length) (fun t : Gate => (active t).contains y.val || (active t).contains u || (active t).contains (n + A.length)) hq3 B fB
              (fun x => W A2 (W A1 (List.ofFn (Function.update x y true)) ++ [true])) (n + A.length)
              (fun x => by simp [W_length, hlenA]; omega) true V _
              (fun b => hUV (hSU (consts b))) hV
              (by
                rintro i (rfl | rfl | rfl)
                · exact Or.inr ⟨by omega,true,funext fun x => by
                    simp only [atWire]
                    rw [W_input _ _ _ (by simp [W_length]; omega)]
                    exact hw2y x true⟩
                · exact Or.inr ⟨by omega,true,funext fun x => by
                    simp only [atWire]
                    rw [W_input _ _ _ (by simp [W_length]; omega)]
                    exact hw2u _ true (by simp)⟩
                · exact Or.inl rfl)
              (fun Z hVZ hZ => ⟨hVZ (hUV hUm),hZ C.output⟩)))
    have hsem : ∀ x : X n, g x = (!((W A (List.ofFn (Function.update x y true))).getD u false) || (W B (W A2 (W A1 (List.ofFn (Function.update x y true)) ++ [true]) ++ [true])).getD C.output false) := by
      intro x
      rcases (Bool.eq_false_or_eq_true ((W A (List.ofFn (Function.update x y true))).getD u false)).symm with hu | hu
      · rw [hu, hK x hu]
        rfl
      · have e0 : val gu (W A1 (List.ofFn (Function.update x y true))) = true := by
          rw [← hgu0]
          exact hu
        have e1 : W A (List.ofFn (Function.update x y true)) = W A2 (W A1 (List.ofFn (Function.update x y true)) ++ [true]) := by
          rw [hWA, e0]
        rw [hu, key x, he, W_mid, hval0 x, hu, e1]
        rfl
    have hs2 : 2 ≤ s := by omega
    have hR' := leR hR (l := s - 2) (by
      simp only [List.length_append, List.length_singleton]
      omega)
    have base : ∀ v ∈ initial n, Available ([] : List Gate) v := by
      rintro v (h | ⟨i,rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨i.val,by simp,fun x => by simp [W]⟩
    obtain ⟨T,Z,lt,hT,⟨hUZ,hHZ⟩,av⟩ := compileR (s - 2) (initial n) _ [] hR'
      (by simp [FanInTwo]) base
    have small1 : ∀ j, j ≤ 1 → (∀ Z : Set (Fn (X n)), (fun x : X n => (W A (List.ofFn (Function.update x y true))).getD u false) ∈ Z ∧ (fun x : X n => (W B (W A2 (W A1 (List.ofFn (Function.update x y true)) ++ [true]) ++ [true])).getD C.output false) ∈ Z →
        Rch Z (fun V => g ∈ V) j) → False := fun j hj hz =>
      low (s - 2 + j) (by omega) (derR (compR (rchMono hR' hz)))
    rcases av _ hHZ with ⟨bH,hbH⟩ | ⟨h,hh,hHw⟩
    · exfalso
      have hbH' : ∀ x : X n, (W B (W A2 (W A1 (List.ofFn (Function.update x y true)) ++ [true]) ++ [true])).getD C.output false = bH := fun x => congrFun hbH x
      cases bH
      · exact small1 1 (le_refl _) (fun Z hz => Or.inr ⟨g,Or.inl ⟨_,hz.1,funext fun x => by
          show g x = !((W A (List.ofFn (Function.update x y true))).getD u false)
          rw [hsem x, hbH' x]
          simp⟩,Set.mem_insert _ _⟩)
      · exact gconst true (fun x => by
          rw [hsem x, hbH' x]
          simp)
    have hHw' : ∀ x : X n, (W T (List.ofFn x)).getD h false = (W B (W A2 (W A1 (List.ofFn (Function.update x y true)) ++ [true]) ++ [true])).getD C.output false := hHw
    rcases av _ hUZ with ⟨bU,hbU⟩ | ⟨i,hi,hUw⟩
    · exfalso
      have hbU' : ∀ x : X n, (W A (List.ofFn (Function.update x y true))).getD u false = bU := fun x => congrFun hbU x
      cases bU
      · exact gconst true (fun x => by
          rw [hsem x, hbU' x]
          rfl)
      · exact small1 0 (by omega) (fun Z hz => by
          have e : g = (fun x : X n => (W B (W A2 (W A1 (List.ofFn (Function.update x y true)) ++ [true]) ++ [true])).getD C.output false) := funext fun x => by
            show g x = (W B (W A2 (W A1 (List.ofFn (Function.update x y true)) ++ [true]) ++ [true])).getD C.output false
            rw [hsem x, hbU' x]
            rfl
          show g ∈ Z
          rw [e]
          exact hz.2)
    have hUw' : ∀ x : X n, (W T (List.ofFn x)).getD i false = (W A (List.ofFn (Function.update x y true))).getD u false := hUw
    by_cases hin : i < n
    · left
      refine ⟨⟨i,hin⟩,fun x => ?_⟩
      have e := hUw' (Function.update x ⟨i,hin⟩ false)
      rw [W_input _ _ _ (by simpa using hin), ofFn_getD] at e
      simp only [hin, ↓reduceDIte, Function.update_self] at e
      rw [hsem, ← e]
      rfl
    · right
      have hE : ∀ x : X n, (W (T ++ [(⟨GateOp.not,[i]⟩ : Gate)] ++ [(⟨GateOp.or,[n + T.length, h]⟩ : Gate)]) (List.ofFn x)).getD (n + T.length + 1) false =
          g x := by
        intro x
        have h1 := tailEvalD T (List.ofFn x) i h (by simpa using hh)
        simp only [List.length_ofFn] at h1
        rw [h1, hUw' x, hHw' x, hsem x]
      have fanE : FanInTwo ⟨T ++ [(⟨GateOp.not,[i]⟩ : Gate)] ++ [(⟨GateOp.or,[n + T.length, h]⟩ : Gate)], n + T.length + 1⟩ := by
        intro t ht
        have ht' : t ∈ T ++ [(⟨GateOp.not,[i]⟩ : Gate)] ++ [(⟨GateOp.or,[n + T.length, h]⟩ : Gate)] := ht
        simp only [List.mem_append, List.mem_singleton] at ht'
        rcases ht' with (h1 | rfl) | rfl
        · exact hT t h1
        · exact ⟨by simp,by simp⟩
        · exact ⟨by simp,by simp⟩
      refine ⟨⟨T ++ [(⟨GateOp.not,[i]⟩ : Gate)] ++ [(⟨GateOp.or,[n + T.length, h]⟩ : Gate)], n + T.length + 1⟩,i - n,⟨fanE,fun D2 hD2 heq => ?_⟩,hE,?_,
        fun x => ?_⟩
      · have h1 := hmin D2.size ⟨D2,hD2,le_refl _,fun x => (congrFun heq x).trans (hE x)⟩
        simp only [Circuit.size, List.length_append, List.length_singleton] at h1 ⊢
        simp only [List.length_nil, Nat.zero_add] at lt
        omega
      · simp only [List.length_append, List.length_singleton]
        omega
      · show (W ((T ++ [(⟨GateOp.not,[i]⟩ : Gate)] ++ [(⟨GateOp.or,[n + T.length, h]⟩ : Gate)]).set (i - n) (⟨GateOp.or, []⟩ : Gate)) (List.ofFn x)).getD (n + T.length + 1) false =
          true
        have e : (T ++ [(⟨GateOp.not,[i]⟩ : Gate)] ++ [(⟨GateOp.or,[n + T.length, h]⟩ : Gate)]).set (i - n) (⟨GateOp.or, []⟩ : Gate) = T.set (i - n) (⟨GateOp.or, []⟩ : Gate) ++ [(⟨GateOp.not,[i]⟩ : Gate)] ++ [(⟨GateOp.or,[n + T.length, h]⟩ : Gate)] := by
          rw [List.set_append_left _ _ (by simp; omega), List.set_append_left _ _ (by omega)]
        rw [e]
        have h1 := tailEvalD (T.set (i - n) (⟨GateOp.or, []⟩ : Gate)) (List.ofFn x) i h (by simpa using hh)
        simp only [List.length_ofFn, List.length_set] at h1
        have h2 := stuckWireD T (i - n) (by omega) (List.ofFn x)
        simp only [List.length_ofFn] at h2
        rw [show n + (i - n) = i by omega] at h2
        rw [h1, h2]
        rfl
  have hc' : A2.countP (fun t : Gate => (active t).contains y.val || (active t).contains u) + B.countP (fun t : Gate => (active t).contains y.val || (active t).contains u || (active t).contains (n + A.length)) ≤ 1 := by omega
  by_cases hB2 : B.countP (fun t : Gate => (active t).contains (n + A.length)) = 0
  · exfalso
    have hB2' := noRead B (n + A.length) hB2
    by_cases ho2 : C.output = n + A.length
    · obtain ⟨x,_,_⟩ := nc
      have h9 := hone x
      rw [he, W_mid, ho2, W_input _ _ _ (by simp [hLen]), snocD _ _ _ (n + A.length) (hLen _),
        hval1 x] at h9
      simp at h9
    · exact gconst true (fun x => by
        have h9 := hone x
        rw [he, W_mid] at h9
        rw [key x, he, W_mid]
        refine Eq.trans ?_ h9
        apply indK (fun i => i = y.val ∨ i = n + A.length) B _ _ (by simp [hLen])
          (by
            intro i hi
            simp only [List.length_append, hLen, List.length_singleton]
            rcases hi with rfl | rfl
            · omega
            · omega)
          (by
            intro i hi
            rw [snocD _ _ _ (n + A.length) (hLen _), snocD _ _ _ (n + A.length) (hLen _)]
            have h1 : i ≠ y.val := fun e => hi (Or.inl e)
            have h2 : i ≠ n + A.length := fun e => hi (Or.inr e)
            by_cases h3 : i < n + A.length
            · simp only [h3, ↓reduceIte]
              exact agree x i h1
            · simp only [h3, h2, ↓reduceIte])
          (by
            intro t ht i hi hk
            rcases hk with rfl | rfl
            · exact hBy t ht _ hi rfl
            · exact hB2' t ht _ hi rfl)
          C.output (by
            intro hk
            rcases hk with hk | hk
            · exact ho hk
            · exact ho2 hk))
  have hcm : B.countP (fun t : Gate => (active t).contains (n + A.length)) ≤ B.countP (fun t : Gate => (active t).contains y.val || (active t).contains u || (active t).contains (n + A.length)) :=
    List.countP_mono_left (fun t _ h => by
      have h' : (n + A.length) ∈ active t := by simpa using h
      simp [h'])
  have hcB : B.countP (fun t : Gate => (active t).contains y.val || (active t).contains u || (active t).contains (n + A.length)) = 1 := by omega
  have hcA : A2.countP (fun t : Gate => (active t).contains y.val || (active t).contains u) = 0 := by omega
  obtain ⟨B1,t,B2,heB,hqt,hB10,hB20⟩ := split1 _ B hcB
  have nQ3 : ∀ a : Gate, ¬ ((fun t : Gate => (active t).contains y.val || (active t).contains u || (active t).contains (n + A.length)) a = true) → ∀ i ∈ active a, i ≠ u ∧ i ≠ n + A.length := by
    intro a ha i hi
    constructor
    · rintro rfl
      exact ha (by simp [hi])
    · rintro rfl
      exact ha (by simp [hi])
  have nB1 := fun a (h : a ∈ B1) => nQ3 a (List.countP_eq_zero.1 hB10 a h)
  have nB2 := fun a (h : a ∈ B2) => nQ3 a (List.countP_eq_zero.1 hB20 a h)
  have nA2 : ∀ a ∈ A2, ∀ i ∈ active a, i ≠ u := by
    intro a ha i hi
    rintro rfl
    exact List.countP_eq_zero.1 hcA a ha (by simp [hi])
  have htB : t ∈ B := by
    rw [heB]
    simp
  have hmt : (n + A.length) ∈ active t := by
    by_contra hno
    apply hB2
    rw [List.countP_eq_zero]
    intro a ha
    rw [heB] at ha
    simp only [List.mem_append, List.mem_cons] at ha
    rcases ha with h | rfl | h
    · have h1 := (nB1 a h)
      intro h2
      exact (h1 (n + A.length) (by simpa using h2)).2 rfl
    · simpa using hno
    · have h1 := (nB2 a h)
      intro h2
      exact (h1 (n + A.length) (by simpa using h2)).2 rfl
  by_cases htu : u ∈ active t
  · exfalso
    have hft := fB t htB
    refine noFree g ⟨A ++ B.map (ren (n + A.length) u), rho (n + A.length) u C.output⟩ nc hDmin (funext hDg)
      (A ++ B1.map (ren (n + A.length) u)) (ren (n + A.length) u t) (B2.map (ren (n + A.length) u)) (by rw [heB]; simp)
      (fun U _ hU => ?_)
    convert hU u using 1
    funext x
    simp only [atWire]
    exact twoRead t hft.1 hft.2 (n + A.length) u hmt htu (by omega) (n + A.length) _
      (by unfold rho; simp) hum
  by_cases hou : C.output = u
  · exfalso
    exact gconst true (fun x => by
      have h9 := hone x
      rw [he, hou, W_getD_prefix A (r :: B) _ u (by simpa using hum)] at h9
      rw [key x, he, hou, W_getD_prefix A (r :: B) _ u (by simpa using hum), agree x u huy]
      exact h9)
  right
  refine ⟨⟨A ++ B.map (ren (n + A.length) u), rho (n + A.length) u C.output⟩,A1.length,hDmin,hDg,?_,fun x => ?_⟩
  · simp only [List.length_append, List.length_map]
    omega
  show (W ((A ++ B.map (ren (n + A.length) u)).set A1.length (⟨GateOp.or, []⟩ : Gate)) (List.ofFn x)).getD
    (rho (n + A.length) u C.output) false = true
  have e : (A ++ B.map (ren (n + A.length) u)).set A1.length (⟨GateOp.or, []⟩ : Gate) = A1 ++ (⟨GateOp.or, []⟩ : Gate) :: (A2 ++ B.map (ren (n + A.length) u)) := by
    rw [heA]
    simp
  have hvc : ∀ L : List Bool, val (⟨GateOp.or, []⟩ : Gate) L = false := fun L => by simp [val, GateOp.eval]
  rw [e, W_mid, W_append, hvc]
  have h9 := hone x
  rw [he, W_mid, hval1 x] at h9
  refine Eq.trans ?_ h9
  have hBκ : ∀ t' ∈ B, ∀ i ∈ active t', ¬ (i = y.val ∨ i = u) := by
    intro t' ht' i hi hk
    rcases hk with rfl | rfl
    · exact hBy t' ht' _ hi rfl
    · rw [heB] at ht'
      simp only [List.mem_append, List.mem_cons] at ht'
      rcases ht' with h | rfl | h
      · exact (nB1 t' h _ hi).1 rfl
      · exact htu hi
      · exact (nB2 t' h _ hi).1 rfl
  apply renWK (n + A.length) u hum (fun i => i = y.val ∨ i = u) B hBκ
    (W A (List.ofFn (Function.update x y false)) ++ [false]) (W A2 (W A1 (List.ofFn x) ++ [false]))
    (by simp [W_length, hlenA]; omega) (by simp [W_length]) ?_ C.output (by
      rintro (h | h)
      · exact ho h
      · exact hou h)
  intro i hi
  have h1 : i ≠ y.val := fun e => hi (Or.inl e)
  have h2 : i ≠ u := fun e => hi (Or.inr e)
  rw [snocD _ _ _ (n + A.length) (hLen _)]
  by_cases h3 : i < n + A.length
  · have hr : rho (n + A.length) u i = i := by simp [rho, h3]
    rw [hr]
    simp only [h3, ↓reduceIte]
    rw [hWA]
    apply indK (fun i => i = y.val ∨ i = u) A2 _ _ (by simp [W_length])
      (by
        rintro i (rfl | rfl) <;> simp [W_length] <;> omega)
      (by
        intro k hk
        have k1 : k ≠ y.val := fun e => hk (Or.inl e)
        have k2 : k ≠ u := fun e => hk (Or.inr e)
        rw [snocD _ _ _ (n + A1.length) (hl1 _), snocD _ _ _ (n + A1.length) (hl1 _)]
        by_cases k3 : k < n + A1.length
        · simp only [k3, ↓reduceIte]
          exact indK (fun i => i = y.val) A1 _ _ (by simp) (by rintro i rfl; simp)
            (fun i hi => (upd x y false i hi).symm) hA1y k k1
        · have k4 : k ≠ n + A1.length := by omega
          simp only [k3, k4, ↓reduceIte])
      (by
        intro a ha k hk hκ
        rcases hκ with rfl | rfl
        · exact hA2y a ha _ hk rfl
        · exact nA2 a ha _ hk rfl)
      i hi
  · by_cases h4 : i = n + A.length
    · have hr : rho (n + A.length) u i = u := by simp [rho, h4]
      rw [hr]
      simp only [h4, Nat.lt_irrefl, ↓reduceIte]
      rw [W_input _ _ _ (by simp [W_length]; omega)]
      exact hw2u _ false (by simp)
    · have hr : rho (n + A.length) u i = i - 1 := by simp [rho, h3, h4]
      rw [hr]
      simp only [h3, h4, ↓reduceIte]
      exact W_beyond _ _ _ (by simp [W_length]; omega)

theorem iffCoreD {n : ℕ} (y : Fin n) (g : F n) (s : ℕ) (nc : ∃ x x', g x ≠ g x')
    (hy : ∀ x, g (Function.update x y (!(x y))) = g x)
    (hs : HasCircuitSize n g s) (hmin : ∀ t : ℕ, HasCircuitSize n g t → s ≤ t) :
    HasCircuitSize n (fun x : X n => !(x y) || g x) (s + 1) ↔
    ((∃ z : Fin n, ∀ x : X n, g (Function.update x z false) = true) ∨
    ∃ (E : Circuit) (j : ℕ), IsMinimalCircuit n E ∧ (∀ x : X n, circuitFun n E x = g x) ∧
      j < E.gates.length ∧
      ∀ x : X n, circuitFun n ⟨E.gates.set j ⟨GateOp.or, []⟩, E.output⟩ x = true) := by
  constructor
  · intro hf
    exact convCoreD y g s nc hy hf hmin
  · rintro (⟨z,hz⟩ | ⟨E,j,hmE,hE,hj,hst⟩)
    · exact (notCoreD y z g s nc hy hz).2 hs
    · exact (stuckCoreD y g E j s nc hy hmE hE hj hst).2 hs

theorem twoCoreD {n : ℕ} (y : Fin n) (g : F n) (nc : ∃ x x', g x ≠ g x')
    (hy : ∀ x, g (Function.update x y (!(x y))) = g x)
    (hno : ¬ ((∃ z : Fin n, ∀ x : X n, g (Function.update x z false) = true) ∨
    ∃ (E : Circuit) (j : ℕ), IsMinimalCircuit n E ∧ (∀ x : X n, circuitFun n E x = g x) ∧
      j < E.gates.length ∧
      ∀ x : X n, circuitFun n ⟨E.gates.set j ⟨GateOp.or, []⟩, E.output⟩ x = true)) (s : ℕ) :
    HasCircuitSize n (fun x : X n => !(x y) || g x) (s + 2) ↔ HasCircuitSize n g s := by
  have ncf : ∃ x x', (fun x : X n => !(x y) || g x) x ≠ (fun x : X n => !(x y) || g x) x' := by
    obtain ⟨x1,x2,hh⟩ := nc
    refine ⟨Function.update x1 y true,Function.update x2 y true,?_⟩
    simpa [fixed hy] using hh
  constructor
  · intro hf
    by_contra hns
    exact hno (convCoreD y g (s + 1) nc hy hf (fun t ht => by
      by_contra hlt
      exact hns (hcsMono ht (by omega))))
  · intro hg
    have d := origDer hg
    have d1 : Der (insert (fun x : X n => !(x y)) (initial n))
        (bin false (fun x : X n => !(x y)) g) (s + 1) :=
      appendOp (extendD d (Set.subset_insert _ _) (le_refl s)) false (Set.mem_insert _ _)
    have e : bin false (fun x : X n => !(x y)) g = (fun x : X n => !(x y) || g x) := by
      funext x
      simp [bin]
    rw [e] at d1
    have d2 : Der (initial n) (fun x : X n => !(x y) || g x) (s + 1 + 1) :=
      Or.inr ⟨_,Or.inl ⟨fun x => x y,Or.inr ⟨y,rfl⟩,rfl⟩,d1⟩
    exact equivCan _ (s + 2) ncf (toCan d2)

theorem norCoreD {n : ℕ} (z : Fin n) (S : Finset (Fin n)) : ∀ (h : F n) (s : ℕ), (∃ x x', h x ≠ h x') →
    (∀ y ∈ S, ∀ x, h (Function.update x y (!(x y))) = h x) →
    (∀ x, h (Function.update x z false) = true) →
    (HasCircuitSize n (fun x : X n => decide (∃ j ∈ S, x j = false) || h x) (s + S.card) ↔
      HasCircuitSize n h s) := by
  induction S using Finset.induction_on with
  | empty =>
    intro h s _ _ _
    simp
  | insert a S ha ih =>
    intro h s nc hy hz
    have hya : ∀ x, h (Function.update x a (!(x a))) = h x := hy a (Finset.mem_insert_self a S)
    have nc' : ∃ x x', (fun x : X n => !(x a) || h x) x ≠ (fun x : X n => !(x a) || h x) x' := by
      obtain ⟨x1,x2,hh⟩ := nc
      exact ⟨Function.update x1 a true,Function.update x2 a true,by simpa [fixed hya] using hh⟩
    have hy' : ∀ y ∈ S, ∀ x, (fun x : X n => !(x a) || h x) (Function.update x y (!(x y))) =
        (fun x : X n => !(x a) || h x) x := by
      intro y hyS x
      have hne : a ≠ y := fun e => ha (e ▸ hyS)
      have e1 : (Function.update x y (!(x y))) a = x a := Function.update_of_ne hne _ _
      show (!((Function.update x y (!(x y))) a) || h (Function.update x y (!(x y)))) = (!(x a) || h x)
      rw [e1, hy y (Finset.mem_insert_of_mem hyS)]
    have hz' : ∀ x, (fun x : X n => !(x a) || h x) (Function.update x z false) = true := by
      intro x
      simp [hz]
    have h1 := ih (fun x : X n => !(x a) || h x) (s + 1) nc' hy' hz'
    have h2 := notCoreD a z h s nc hya hz
    have ef : (fun x : X n => decide (∃ j ∈ insert a S, x j = false) || h x) =
        (fun x : X n => decide (∃ j ∈ S, x j = false) || (!(x a) || h x)) := by
      funext x
      cases hxa : x a <;> simp [hxa]
    have ec : s + (insert a S).card = s + 1 + S.card := by
      rw [Finset.card_insert_of_notMem ha]
      omega
    rw [ef, ec, h1, h2]

theorem setSplitD {n : ℕ} (S : Finset (Fin n)) (a : Fin n) (ha : a ∈ S) (g : F n)
    (nc : ∃ x x', g x ≠ g x')
    (hy : ∀ y ∈ S, ∀ x, g (Function.update x y (!(x y))) = g x) (t : ℕ) :
    HasCircuitSize n (fun x : X n => decide (∃ j ∈ S, x j = false) || g x) (t + S.card) ↔
      HasCircuitSize n (fun x : X n => !(x a) || g x) (t + 1) := by
  have hya : ∀ x, g (Function.update x a (!(x a))) = g x := hy a ha
  have nc' : ∃ x x', (fun x : X n => !(x a) || g x) x ≠ (fun x : X n => !(x a) || g x) x' := by
    obtain ⟨x1,x2,hh⟩ := nc
    exact ⟨Function.update x1 a true,Function.update x2 a true,by simpa [fixed hya] using hh⟩
  have hy' : ∀ y ∈ S.erase a, ∀ x, (fun x : X n => !(x a) || g x) (Function.update x y (!(x y))) =
      (fun x : X n => !(x a) || g x) x := by
    intro y hyS x
    have hne : a ≠ y := fun e => (Finset.ne_of_mem_erase hyS) e.symm
    have e1 : (Function.update x y (!(x y))) a = x a := Function.update_of_ne hne _ _
    show (!((Function.update x y (!(x y))) a) || g (Function.update x y (!(x y)))) = (!(x a) || g x)
    rw [e1, hy y (Finset.mem_of_mem_erase hyS)]
  have hz' : ∀ x, (fun x : X n => !(x a) || g x) (Function.update x a false) = true := by
    intro x
    simp
  have h1 := norCoreD a (S.erase a) (fun x : X n => !(x a) || g x) (t + 1) nc' hy' hz'
  have ef : (fun x : X n => decide (∃ j ∈ S, x j = false) || g x) =
      (fun x : X n => decide (∃ j ∈ S.erase a, x j = false) || (!(x a) || g x)) := by
    funext x
    have hp : (∃ j ∈ S, x j = false) ↔ ((∃ j ∈ S.erase a, x j = false) ∨ x a = false) := by
      constructor
      · rintro ⟨j,hj,h⟩
        by_cases e : j = a
        · exact Or.inr (e ▸ h)
        · exact Or.inl ⟨j,Finset.mem_erase.2 ⟨e,hj⟩,h⟩
      · rintro (⟨j,hj,h⟩ | h)
        · exact ⟨j,Finset.mem_of_mem_erase hj,h⟩
        · exact ⟨a,ha,h⟩
    cases hxa : x a <;> simp only [hp, hxa] <;> simp
  have ec : t + S.card = t + 1 + (S.erase a).card := by
    have := Finset.card_erase_add_one ha
    omega
  rw [ef, ec, h1]

theorem setIffD {n : ℕ} (S : Finset (Fin n)) (hne : S.Nonempty) (g : F n) (s : ℕ)
    (nc : ∃ x x', g x ≠ g x')
    (hy : ∀ y ∈ S, ∀ x, g (Function.update x y (!(x y))) = g x)
    (hs : HasCircuitSize n g s) (hmin : ∀ t : ℕ, HasCircuitSize n g t → s ≤ t) :
    HasCircuitSize n (fun x : X n => decide (∃ j ∈ S, x j = false) || g x) (s + S.card) ↔
    ((∃ z : Fin n, ∀ x : X n, g (Function.update x z false) = true) ∨
    ∃ (E : Circuit) (j : ℕ), IsMinimalCircuit n E ∧ (∀ x : X n, circuitFun n E x = g x) ∧
      j < E.gates.length ∧
      ∀ x : X n, circuitFun n ⟨E.gates.set j ⟨GateOp.or, []⟩, E.output⟩ x = true) := by
  obtain ⟨a,ha⟩ := hne
  rw [setSplitD S a ha g nc hy s]
  exact iffCoreD a g s nc (hy a ha) hs hmin

theorem setTwoD {n : ℕ} (S : Finset (Fin n)) (hne : S.Nonempty) (g : F n)
    (nc : ∃ x x', g x ≠ g x')
    (hy : ∀ y ∈ S, ∀ x, g (Function.update x y (!(x y))) = g x)
    (hno : ¬ ((∃ z : Fin n, ∀ x : X n, g (Function.update x z false) = true) ∨
    ∃ (E : Circuit) (j : ℕ), IsMinimalCircuit n E ∧ (∀ x : X n, circuitFun n E x = g x) ∧
      j < E.gates.length ∧
      ∀ x : X n, circuitFun n ⟨E.gates.set j ⟨GateOp.or, []⟩, E.output⟩ x = true)) (s : ℕ) :
    HasCircuitSize n (fun x : X n => decide (∃ j ∈ S, x j = false) || g x) (s + S.card + 1) ↔
      HasCircuitSize n g s := by
  obtain ⟨a,ha⟩ := hne
  have e : s + S.card + 1 = s + 1 + S.card := by omega
  rw [e, setSplitD S a ha g nc hy (s + 1)]
  exact twoCoreD a g nc (hy a ha) hno s


theorem manyCoreD {n : ℕ} (S : Finset (Fin n)) : ∀ (g : F n) (s : ℕ), (∃ x x', g x ≠ g x') →
    (∀ y ∈ S, ∀ x, g (Function.update x y (!(x y))) = g x) →
    (HasCircuitSize n (fun x : X n => decide (∃ j ∈ S, x j = true) || g x) (s + S.card) ↔
      HasCircuitSize n g s) := by
  induction S using Finset.induction_on with
  | empty =>
    intro g s _ _
    simp
  | insert a S ha ih =>
    intro g s nc hy
    have hya : ∀ x, g (Function.update x a (!(x a))) = g x := hy a (Finset.mem_insert_self a S)
    have nc' : ∃ x x', (fun x : X n => x a || g x) x ≠ (fun x : X n => x a || g x) x' := by
      obtain ⟨x1,x2,h⟩ := nc
      exact ⟨Function.update x1 a false,Function.update x2 a false,by simpa [fixed hya] using h⟩
    have hy' : ∀ y ∈ S, ∀ x, (fun x : X n => x a || g x) (Function.update x y (!(x y))) =
        (fun x : X n => x a || g x) x := by
      intro y hyS x
      have hne : a ≠ y := fun e => ha (e ▸ hyS)
      have e1 : (Function.update x y (!(x y))) a = x a := Function.update_of_ne hne _ _
      show ((Function.update x y (!(x y))) a || g (Function.update x y (!(x y)))) = (x a || g x)
      rw [e1, hy y (Finset.mem_insert_of_mem hyS)]
    have h1 := ih (fun x : X n => x a || g x) (s + 1) nc' hy'
    have h2 : HasCircuitSize n (fun x : X n => x a || g x) (s + 1) ↔ HasCircuitSize n g s := by
      have h := oneCore a g s false nc hya
      have e : bin false (fun x : X n => x a) g = (fun x : X n => x a || g x) := by
        funext x
        simp [bin]
      rw [e] at h
      exact h
    have ef : (fun x : X n => decide (∃ j ∈ insert a S, x j = true) || g x) =
        (fun x : X n => decide (∃ j ∈ S, x j = true) || (x a || g x)) := by
      funext x
      cases hxa : x a <;> simp [hxa]
    have ec : s + (insert a S).card = s + 1 + S.card := by
      rw [Finset.card_insert_of_notMem ha]
      omega
    rw [ef, ec, h1, h2]

theorem fixedSet {n : ℕ} (S : Finset (Fin n)) (b : Bool) (g : F n) :
    (∀ y ∈ S, ∀ x, g (Function.update x y (!(x y))) = g x) →
    ∀ x : X n, g (fun j => if j ∈ S then b else x j) = g x := by
  induction S using Finset.induction_on with
  | empty =>
    intro _ x
    simp
  | insert a S ha ih =>
    intro hy x
    have e : (fun j => if j ∈ insert a S then b else x j) =
        Function.update (fun j => if j ∈ S then b else x j) a b := by
      funext j
      by_cases hj : j = a
      · subst hj
        simp
      · simp [Finset.mem_insert, hj]
    rw [e, fixed (hy a (Finset.mem_insert_self a S))]
    exact ih (fun y hyS => hy y (Finset.mem_insert_of_mem hyS)) x

theorem litSplitD {n : ℕ} (P N : Finset (Fin n)) (hd : Disjoint P N) (g : F n)
    (nc : ∃ x x', g x ≠ g x')
    (hP : ∀ y ∈ P, ∀ x, g (Function.update x y (!(x y))) = g x)
    (hN : ∀ y ∈ N, ∀ x, g (Function.update x y (!(x y))) = g x) (t : ℕ) :
    HasCircuitSize n (fun x : X n => decide (∃ j ∈ P, x j = true) ||
      (decide (∃ j ∈ N, x j = false) || g x)) (t + P.card) ↔
    HasCircuitSize n (fun x : X n => decide (∃ j ∈ N, x j = false) || g x) t := by
  have nc' : ∃ x x', (fun x : X n => decide (∃ j ∈ N, x j = false) || g x) x ≠
      (fun x : X n => decide (∃ j ∈ N, x j = false) || g x) x' := by
    obtain ⟨x1,x2,hh⟩ := nc
    refine ⟨fun j => if j ∈ N then true else x1 j, fun j => if j ∈ N then true else x2 j, ?_⟩
    have e1 := fixedSet N true g hN x1
    have e2 := fixedSet N true g hN x2
    have d : ∀ x : X n, decide (∃ j ∈ N, (fun j => if j ∈ N then true else x j) j = false) = false := by
      intro x
      simp only [decide_eq_false_iff_not]
      rintro ⟨j,hj,h⟩
      simp [hj] at h
    show (decide (∃ j ∈ N, (fun j => if j ∈ N then true else x1 j) j = false) ||
        g (fun j => if j ∈ N then true else x1 j)) ≠
      (decide (∃ j ∈ N, (fun j => if j ∈ N then true else x2 j) j = false) ||
        g (fun j => if j ∈ N then true else x2 j))
    rw [d x1, d x2, e1, e2]
    simpa using hh
  have hy' : ∀ y ∈ P, ∀ x, (fun x : X n => decide (∃ j ∈ N, x j = false) || g x)
      (Function.update x y (!(x y))) = (fun x : X n => decide (∃ j ∈ N, x j = false) || g x) x := by
    intro y hyP x
    have hyN : y ∉ N := Finset.disjoint_left.1 hd hyP
    have e : ∀ j ∈ N, Function.update x y (!(x y)) j = x j := fun j hj =>
      Function.update_of_ne (fun (e : j = y) => hyN (e ▸ hj)) _ _
    have e2 : decide (∃ j ∈ N, Function.update x y (!(x y)) j = false) =
        decide (∃ j ∈ N, x j = false) := by
      apply decide_eq_decide.2
      constructor
      · rintro ⟨j,hj,h⟩
        exact ⟨j,hj,by rw [← e j hj]; exact h⟩
      · rintro ⟨j,hj,h⟩
        exact ⟨j,hj,by rw [e j hj]; exact h⟩
    show (decide (∃ j ∈ N, Function.update x y (!(x y)) j = false) ||
      g (Function.update x y (!(x y)))) = (decide (∃ j ∈ N, x j = false) || g x)
    rw [e2, hP y hyP]
  exact manyCoreD P (fun x : X n => decide (∃ j ∈ N, x j = false) || g x) t nc' hy'

theorem litIffD {n : ℕ} (P N : Finset (Fin n)) (hne : N.Nonempty) (hd : Disjoint P N) (g : F n) (s : ℕ)
    (nc : ∃ x x', g x ≠ g x')
    (hP : ∀ y ∈ P, ∀ x, g (Function.update x y (!(x y))) = g x)
    (hN : ∀ y ∈ N, ∀ x, g (Function.update x y (!(x y))) = g x)
    (hs : HasCircuitSize n g s) (hmin : ∀ t : ℕ, HasCircuitSize n g t → s ≤ t) :
    HasCircuitSize n (fun x : X n => decide (∃ j ∈ P, x j = true) ||
      (decide (∃ j ∈ N, x j = false) || g x)) (s + P.card + N.card) ↔
    ((∃ z : Fin n, ∀ x : X n, g (Function.update x z false) = true) ∨
    ∃ (E : Circuit) (j : ℕ), IsMinimalCircuit n E ∧ (∀ x : X n, circuitFun n E x = g x) ∧
      j < E.gates.length ∧
      ∀ x : X n, circuitFun n ⟨E.gates.set j ⟨GateOp.or, []⟩, E.output⟩ x = true) := by
  have e : s + P.card + N.card = s + N.card + P.card := by omega
  rw [e, litSplitD P N hd g nc hP hN (s + N.card)]
  exact setIffD N hne g s nc hN hs hmin

theorem litTwoD {n : ℕ} (P N : Finset (Fin n)) (hne : N.Nonempty) (hd : Disjoint P N) (g : F n)
    (nc : ∃ x x', g x ≠ g x')
    (hP : ∀ y ∈ P, ∀ x, g (Function.update x y (!(x y))) = g x)
    (hN : ∀ y ∈ N, ∀ x, g (Function.update x y (!(x y))) = g x)
    (hno : ¬ ((∃ z : Fin n, ∀ x : X n, g (Function.update x z false) = true) ∨
    ∃ (E : Circuit) (j : ℕ), IsMinimalCircuit n E ∧ (∀ x : X n, circuitFun n E x = g x) ∧
      j < E.gates.length ∧
      ∀ x : X n, circuitFun n ⟨E.gates.set j ⟨GateOp.or, []⟩, E.output⟩ x = true)) (s : ℕ) :
    HasCircuitSize n (fun x : X n => decide (∃ j ∈ P, x j = true) ||
      (decide (∃ j ∈ N, x j = false) || g x)) (s + P.card + N.card + 1) ↔
      HasCircuitSize n g s := by
  have e : s + P.card + N.card + 1 = s + N.card + 1 + P.card := by omega
  rw [e, litSplitD P N hd g nc hP hN (s + N.card + 1)]
  exact setTwoD N hne g nc hN hno s

theorem litExactD {n : ℕ} (P N : Finset (Fin n)) (hne : N.Nonempty) (hd : Disjoint P N) (g : F n) (c : ℕ)
    (nc : ∃ x x', g x ≠ g x')
    (hP : ∀ y ∈ P, ∀ x, g (Function.update x y (!(x y))) = g x)
    (hN : ∀ y ∈ N, ∀ x, g (Function.update x y (!(x y))) = g x)
    (hc : ∀ r : ℕ, HasCircuitSize n g r ↔ c ≤ r) :
    (((∃ z : Fin n, ∀ x : X n, g (Function.update x z false) = true) ∨
    ∃ (E : Circuit) (j : ℕ), IsMinimalCircuit n E ∧ (∀ x : X n, circuitFun n E x = g x) ∧
      j < E.gates.length ∧
      ∀ x : X n, circuitFun n ⟨E.gates.set j ⟨GateOp.or, []⟩, E.output⟩ x = true) →
      ∀ t : ℕ, (HasCircuitSize n (fun x : X n => decide (∃ j ∈ P, x j = true) ||
        (decide (∃ j ∈ N, x j = false) || g x)) t ↔ c + P.card + N.card ≤ t)) ∧
    (¬ ((∃ z : Fin n, ∀ x : X n, g (Function.update x z false) = true) ∨
    ∃ (E : Circuit) (j : ℕ), IsMinimalCircuit n E ∧ (∀ x : X n, circuitFun n E x = g x) ∧
      j < E.gates.length ∧
      ∀ x : X n, circuitFun n ⟨E.gates.set j ⟨GateOp.or, []⟩, E.output⟩ x = true) →
      ∀ t : ℕ, (HasCircuitSize n (fun x : X n => decide (∃ j ∈ P, x j = true) ||
        (decide (∃ j ∈ N, x j = false) || g x)) t ↔ c + P.card + N.card + 1 ≤ t)) := by
  have hs : HasCircuitSize n g c := (hc c).2 (le_refl c)
  have hmin : ∀ t : ℕ, HasCircuitSize n g t → c ≤ t := fun t ht => (hc t).1 ht
  constructor
  · intro hk t
    constructor
    · intro hf
      by_contra hlt
      have hcpos : 1 ≤ c := by
        by_contra h0
        have hc0 : c = 0 := by omega
        subst hc0
        have d : Der (initial n) g 0 := origDer hs
        have d' : Base g := d
        rcases hk with ⟨z,hz⟩ | ⟨E,j,hmE,hE,hj,_⟩
        · rcases d' with ⟨b,hb⟩ | ⟨i,hi⟩
          · obtain ⟨x,y,he⟩ := nc
            simp [hb] at he
          · have hzz := hz (fun _ => false)
            simp [hi] at hzz
        · exact small g E nc hmE (funext hE) 0 (Nat.lt_of_le_of_lt (Nat.zero_le j) hj) d
      have hf' : HasCircuitSize n (fun x : X n => decide (∃ j ∈ P, x j = true) ||
          (decide (∃ j ∈ N, x j = false) || g x)) (c - 1 + N.card + P.card) := hcsMono hf (by omega)
      have h1 := (litSplitD P N hd g nc hP hN (c - 1 + N.card)).1 hf'
      obtain ⟨a,ha⟩ := hne
      have h2 := (setSplitD N a ha g nc hN (c - 1)).1 h1
      have h3 := notLowerD a g (c - 1) nc (hN a ha) h2
      have h4 := hmin _ h3
      omega
    · intro hle
      exact hcsMono ((litIffD P N hne hd g c nc hP hN hs hmin).2 hk) hle
  · intro hno t
    constructor
    · intro hf
      by_contra hlt
      have hf' : HasCircuitSize n (fun x : X n => decide (∃ j ∈ P, x j = true) ||
          (decide (∃ j ∈ N, x j = false) || g x)) (c + P.card + N.card) := hcsMono hf (by omega)
      exact hno ((litIffD P N hne hd g c nc hP hN hs hmin).1 hf')
    · intro hle
      exact hcsMono ((litTwoD P N hne hd g nc hP hN hno c).2 hs) hle

theorem core : ∀ (n : ℕ) (P N : Finset (Fin n)) (g : (Fin n → Bool) → Bool) (c : ℕ), N.Nonempty → Disjoint P N → (∃ x x' : Fin n → Bool, g x ≠ g x') → (∀ x x' : Fin n → Bool, (∀ i, i ∉ P → x i = x' i) → g x = g x') → (∀ x x' : Fin n → Bool, (∀ i, i ∉ N → x i = x' i) → g x = g x') → (∀ r : ℕ, PEqualNP.MetaComplexity.HasCircuitSize n g r ↔ c ≤ r) → (((∃ z : Fin n, ∀ x : Fin n → Bool, x z = false → g x = true) ∨ ∃ (E : PEqualNP.CircuitLowerBounds.Circuit) (j : ℕ), PEqualNP.MetaComplexity.IsMinimalCircuit n E ∧ (∀ x : Fin n → Bool, PEqualNP.MetaComplexity.circuitFun n E x = g x) ∧ j < E.gates.length ∧ ∀ x : Fin n → Bool, PEqualNP.MetaComplexity.circuitFun n { gates := E.gates.set j { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [] }, output := E.output } x = true) → ∀ t : ℕ, (PEqualNP.MetaComplexity.HasCircuitSize n (fun x : Fin n → Bool => decide (∃ j ∈ P, x j = true) || (decide (∃ j ∈ N, x j = false) || g x)) t ↔ c + P.card + N.card ≤ t)) ∧ (¬ ((∃ z : Fin n, ∀ x : Fin n → Bool, x z = false → g x = true) ∨ ∃ (E : PEqualNP.CircuitLowerBounds.Circuit) (j : ℕ), PEqualNP.MetaComplexity.IsMinimalCircuit n E ∧ (∀ x : Fin n → Bool, PEqualNP.MetaComplexity.circuitFun n E x = g x) ∧ j < E.gates.length ∧ ∀ x : Fin n → Bool, PEqualNP.MetaComplexity.circuitFun n { gates := E.gates.set j { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [] }, output := E.output } x = true) → ∀ t : ℕ, (PEqualNP.MetaComplexity.HasCircuitSize n (fun x : Fin n → Bool => decide (∃ j ∈ P, x j = true) || (decide (∃ j ∈ N, x j = false) || g x)) t ↔ c + P.card + N.card + 1 ≤ t)) := by
  intro n P N g c hne hd nc hdP hdN hc
  have hP : ∀ y ∈ P, ∀ x : Fin n → Bool, g (Function.update x y (!(x y))) = g x := by
    intro y hy x
    refine hdP _ _ (fun i hi => Function.update_of_ne ?_ _ _)
    intro e
    rw [e] at hi
    exact hi hy
  have hN : ∀ y ∈ N, ∀ x : Fin n → Bool, g (Function.update x y (!(x y))) = g x := by
    intro y hy x
    refine hdN _ _ (fun i hi => Function.update_of_ne ?_ _ _)
    intro e
    rw [e] at hi
    exact hi hy
  have ha : (∃ z : Fin n, ∀ x : Fin n → Bool, x z = false → g x = true) ↔
      (∃ z : Fin n, ∀ x : Fin n → Bool, g (Function.update x z false) = true) := by
    constructor
    · rintro ⟨z,hz⟩
      exact ⟨z,fun x => hz _ (by simp)⟩
    · rintro ⟨z,hz⟩
      refine ⟨z,fun x hx => ?_⟩
      have e : Function.update x z false = x := by
        rw [← hx]
        exact Function.update_eq_self z x
      rw [← e]
      exact hz x
  rw [ha]
  exact PEqualNP.Outside.L_meta_148373.litExactD P N hne hd g c nc hP hN hc

end PEqualNP.Outside.L_meta_148373

theorem PEqualNP.Outside.L_meta_148373 :
    ∀ (n : ℕ) (Pos Neg : Finset (Fin n)) (g : (Fin n → Bool) → Bool) (c : ℕ),
  Neg.Nonempty → Disjoint Pos Neg →
  (∃ x x' : Fin n → Bool, g x ≠ g x') →
  (∀ x x' : Fin n → Bool, (∀ i, i ∉ Pos → x i = x' i) → g x = g x') →
  (∀ x x' : Fin n → Bool, (∀ i, i ∉ Neg → x i = x' i) → g x = g x') →
  (∀ r : ℕ, PEqualNP.MetaComplexity.HasCircuitSize n g r ↔ c ≤ r) →
  (((∃ z : Fin n, ∀ x : Fin n → Bool, x z = false → g x = true) ∨
      ∃ (E : PEqualNP.CircuitLowerBounds.Circuit) (j : ℕ), PEqualNP.MetaComplexity.IsMinimalCircuit n E ∧
        (∀ x : Fin n → Bool, PEqualNP.MetaComplexity.circuitFun n E x = g x) ∧ j < E.gates.length ∧
        ∀ x : Fin n → Bool, PEqualNP.MetaComplexity.circuitFun n
          { gates := E.gates.set j { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [] }, output := E.output } x = true) →
    ∀ t : ℕ, (PEqualNP.MetaComplexity.HasCircuitSize n (fun x : Fin n → Bool => decide (∃ j ∈ Pos, x j = true) || (decide (∃ j ∈ Neg, x j = false) || g x)) t ↔ c + Pos.card + Neg.card ≤ t)) ∧
  (¬ ((∃ z : Fin n, ∀ x : Fin n → Bool, x z = false → g x = true) ∨
      ∃ (E : PEqualNP.CircuitLowerBounds.Circuit) (j : ℕ), PEqualNP.MetaComplexity.IsMinimalCircuit n E ∧
        (∀ x : Fin n → Bool, PEqualNP.MetaComplexity.circuitFun n E x = g x) ∧ j < E.gates.length ∧
        ∀ x : Fin n → Bool, PEqualNP.MetaComplexity.circuitFun n
          { gates := E.gates.set j { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [] }, output := E.output } x = true) →
    ∀ t : ℕ, (PEqualNP.MetaComplexity.HasCircuitSize n (fun x : Fin n → Bool => decide (∃ j ∈ Pos, x j = true) || (decide (∃ j ∈ Neg, x j = false) || g x)) t ↔ c + Pos.card + Neg.card + 1 ≤ t)) := by
  exact PEqualNP.Outside.L_meta_148373.core
