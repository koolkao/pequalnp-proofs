import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169591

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



theorem cntRange (p : Nat → Bool) (d m : ℕ) (Z : Finset ℕ)
    (hZ : ∀ i ∈ Z, d ≤ i ∧ i < d + m ∧ p i = true) :
    Z.card ≤ (List.range' d m).countP p := by
  have hsub : Z ⊆ ((List.range' d m).filter p).toFinset := by
    intro i hi
    obtain ⟨h1,h2,h3⟩ := hZ i hi
    simp [List.mem_range', h3]
    exact ⟨i - d, by omega, by omega⟩
  have h := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup ((List.nodup_range' (step := 1) (by omega)).filter _)] at h
  rw [List.countP_eq_length_filter]
  exact h

theorem simFree {α : Type} (p : Nat → Bool)
    (gs : List Gate) (hgs : FanInTwo ⟨gs,0⟩)
    (w : α → List Bool) (d : ℕ) (hl : ∀ x, (w x).length = d)
    (S : Set (Fn α)) (P : Set (Fn α) → Prop) (hc : ∀ b : Bool, (fun _ => b) ∈ S)
    (hw : ∀ i, atWire w i ∈ S)
    (hp : ∀ i, d ≤ i → i < d + gs.length → p i = true → ∀ U : Set (Fn α),
      (∀ b : Bool, (fun _ => b) ∈ U) → (∀ i', i' < i → atWire (fun x => W gs (w x)) i' ∈ U) →
      atWire (fun x => W gs (w x)) i ∈ U)
    (hP : ∀ U : Set (Fn α), S ⊆ U → (∀ i, atWire (fun x => W gs (w x)) i ∈ U) → P U) :
    Rch S P (gs.length - (List.range' d gs.length).countP p) := by
  induction gs generalizing w d S with
  | nil => exact hP S (fun _ e => e) hw
  | cons g gs ih =>
    let v : Fn α := fun x => val g (w x)
    let w' := fun x => w x ++ [v x]
    have h := hgs g (by simp)
    have hgs' : FanInTwo ⟨gs,0⟩ := fun t ht => hgs t (List.mem_cons_of_mem _ ht)
    have hl' : ∀ x, (w' x).length = d + 1 := fun x => by simp [w',hl]
    have hle : (List.range' (d+1) gs.length).countP p ≤ gs.length := by
      have := List.countP_le_length (p := p) (l := List.range' (d+1) gs.length)
      simpa using this
    have hp' : ∀ i, d + 1 ≤ i → i < d + 1 + gs.length → p i = true → ∀ U : Set (Fn α),
        (∀ b : Bool, (fun _ => b) ∈ U) → (∀ i', i' < i → atWire (fun x => W gs (w' x)) i' ∈ U) →
        atWire (fun x => W gs (w' x)) i ∈ U := by
      intro i h1 h2 h3 U hU hi'
      exact hp i (by omega) (by simp; omega) h3 U hU hi'
    have wires : ∀ T : Set (Fn α), v ∈ T → (∀ i, atWire w i ∈ T) → (∀ b : Bool, (fun _ => b) ∈ T) →
        ∀ i, atWire w' i ∈ T := fun T hv hT hcT =>
      snocWires w d hl v T hv hT (hcT false)
    by_cases hqg : p d = true
    · have hv : v ∈ S := by
        have := hp d (le_refl d) (by simp) hqg S hc (by
          intro i' hi'
          convert hw i' using 1
          funext x
          simp only [atWire]
          rw [W_input _ _ _ (by rw [hl x]; exact hi')])
        convert this using 1
        funext x
        simp only [atWire]
        rw [W_cons, W_input _ _ _ (by simp [hl x]), getD_snoc]
        simp [hl x, v]
      have e : (g :: gs).length - (List.range' d (g :: gs).length).countP p =
          gs.length - (List.range' (d+1) gs.length).countP p := by
        simp [List.range'_succ, hqg]
      rw [e]
      exact ih hgs' w' (d+1) hl' S hc (wires S hv hw hc) hp' hP
    · have e : (g :: gs).length - (List.range' d (g :: gs).length).countP p =
          (gs.length - (List.range' (d+1) gs.length).countP p) + 1 := by
        simp [List.range'_succ, hqg]
        omega
      rw [e]
      refine Or.inr ⟨v,gate_step w S hc hw g h.1 h.2,
        ih hgs' w' (d+1) hl' (insert v S) (fun b => Set.mem_insert_of_mem _ (hc b))
          (wires _ (Set.mem_insert ..) (fun i => Set.mem_insert_of_mem _ (hw i))
            (fun b => Set.mem_insert_of_mem _ (hc b))) hp'
          (fun U hU hwU => hP U (fun _ e => hU (Set.mem_insert_of_mem _ e)) hwU)⟩

theorem indQ (Q : Nat → Prop) (gs : List Gate) (x z : List Bool) (hlen : x.length = z.length)
    (hin : ∀ i, ¬ Q i → x.getD i false = z.getD i false)
    (hg : ∀ A t B, gs = A ++ t :: B → ¬ Q (x.length + A.length) →
      (∀ i, ¬ Q i → (W A x).getD i false = (W A z).getD i false) →
      val t (W A x) = val t (W A z)) :
    ∀ i, ¬ Q i → (W gs x).getD i false = (W gs z).getD i false := by
  induction gs using List.reverseRecOn with
  | nil => exact hin
  | append_singleton A t ih =>
    have ihA := ih (fun A1 t1 B1 e => hg A1 t1 (B1 ++ [t]) (by simp [e]))
    intro i hi
    rw [W_snoc, W_snoc, getD_snoc, getD_snoc, W_length, W_length, hlen]
    by_cases h1 : i < z.length + A.length
    · simp only [h1, ite_true]
      exact ihA i hi
    · by_cases h2 : i = z.length + A.length
      · simp only [h2, lt_irrefl, ite_false, ite_true]
        exact hg A t [] (by simp) (by rw [hlen, ← h2]; exact hi) ihA
      · simp [h1, h2]

def bn (p : Bool) (u v : Bool) : Bool := if p then u && v else u || v

theorem shape (t : Gate) (hop : t.op ∈ ({GateOp.and, .or, .not} : Set GateOp))
    (hlen : t.inputs.length ≤ 2) (i0 : Nat) (hi : i0 ∈ active t) :
    ((∀ i ∈ active t, i = i0) ∧ ∀ wl : List Bool, val t wl = wl.getD i0 false) ∨
    ((∀ i ∈ active t, i = i0) ∧ ∀ wl : List Bool, val t wl = !wl.getD i0 false) ∨
    ∃ p a, a ≠ i0 ∧ a ∈ active t ∧ (∀ i ∈ active t, i = i0 ∨ i = a) ∧
      ∀ wl : List Bool, val t wl = bn p (wl.getD i0 false) (wl.getD a false) := by
  obtain ⟨op,ins⟩ := t
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  change op = _ ∨ op = _ ∨ op = _ at hop
  change ins.length ≤ 2 at hlen
  rcases ins with _ | ⟨a,_ | ⟨c,_ | ⟨t,l⟩⟩⟩
  · rcases hop with rfl | rfl | rfl <;> simp [active] at hi
  · have e : i0 = a := by rcases hop with rfl | rfl | rfl <;> simpa [active] using hi
    subst e
    rcases hop with rfl | rfl | rfl
    · exact Or.inl ⟨by simp [active], fun wl => by simp [val, GateOp.eval, List.getD_eq_getElem?_getD]⟩
    · exact Or.inl ⟨by simp [active], fun wl => by simp [val, GateOp.eval, List.getD_eq_getElem?_getD]⟩
    · exact Or.inr (Or.inl ⟨by simp [active], fun wl => by simp [val, GateOp.eval, List.getD_eq_getElem?_getD]⟩)
  · rcases hop with rfl | rfl | rfl
    · by_cases hac : a = c
      · subst hac
        have e : i0 = a := by simpa [active] using hi
        subst e
        exact Or.inl ⟨by simp [active], fun wl => by simp [val, GateOp.eval, List.getD_eq_getElem?_getD]⟩
      · have e : i0 = a ∨ i0 = c := by simpa [active] using hi
        rcases e with rfl | rfl
        · exact Or.inr (Or.inr ⟨true,c,fun h => hac h.symm,by simp [active],by simp [active],
            fun wl => by simp [val, GateOp.eval, bn, List.getD_eq_getElem?_getD]⟩)
        · exact Or.inr (Or.inr ⟨true,a,hac,by simp [active],by simp [active],
            fun wl => by simp [val, GateOp.eval, bn, List.getD_eq_getElem?_getD, Bool.and_comm]⟩)
    · by_cases hac : a = c
      · subst hac
        have e : i0 = a := by simpa [active] using hi
        subst e
        exact Or.inl ⟨by simp [active], fun wl => by simp [val, GateOp.eval, List.getD_eq_getElem?_getD]⟩
      · have e : i0 = a ∨ i0 = c := by simpa [active] using hi
        rcases e with rfl | rfl
        · exact Or.inr (Or.inr ⟨false,c,fun h => hac h.symm,by simp [active],by simp [active],
            fun wl => by simp [val, GateOp.eval, bn, List.getD_eq_getElem?_getD]⟩)
        · exact Or.inr (Or.inr ⟨false,a,hac,by simp [active],by simp [active],
            fun wl => by simp [val, GateOp.eval, bn, List.getD_eq_getElem?_getD, Bool.or_comm]⟩)
    · have e : i0 = a := by simpa [active] using hi
      subst e
      exact Or.inr (Or.inl ⟨by simp [active], fun wl => by simp [val, GateOp.eval, List.getD_eq_getElem?_getD]⟩)
  · simp at hlen

def om (gs : List Gate) (n : ℕ) (i : ℕ) : F n := fun x => (W gs (List.ofFn x)).getD i false

def flp {n : ℕ} (y : Fin n) (x : X n) : X n := Function.update x y (!(x y))

def Ctx (n : ℕ) (y : Fin n) (g : F n) (gs : List Gate) (o : ℕ) : Prop :=
  FanInTwo ⟨gs,0⟩ ∧
  (∀ A t B, gs = A ++ t :: B → ∀ i, (fun x : X n => val t (W A (List.ofFn x))) ≠
      atWire (fun x : X n => W A (List.ofFn x)) i) ∧
  (∀ A t B, gs = A ++ t :: B → ∀ c : Bool, (fun x : X n => val t (W A (List.ofFn x))) ≠ fun _ => c) ∧
  (∀ x, om gs n o x = xor (x y) (g x)) ∧ (∀ x, g (flp y x) = g x) ∧ ∃ x x', g x ≠ g x'

theorem omWire {n : ℕ} {gs A B : List Gate} {t : Gate} (hd : gs = A ++ t :: B) (x : X n) :
    om gs n (n + A.length) x = val t (W A (List.ofFn x)) := by
  unfold om
  rw [hd, W_mid, W_input _ _ _ (by simp [W_length]), getD_snoc]
  simp [W_length]

theorem omPre {n : ℕ} {gs A B : List Gate} {t : Gate} (hd : gs = A ++ t :: B) (x : X n) (i : ℕ)
    (hi : i < n + A.length) : (W A (List.ofFn x)).getD i false = om gs n i x := by
  unfold om
  rw [hd, W_getD_prefix A (t :: B) _ i (by simpa using hi)]

theorem omIn {n : ℕ} (gs : List Gate) (y : Fin n) (x : X n) : om gs n y.val x = x y := by
  unfold om
  rw [W_input _ _ _ (by simp), ofFn_getD]
  simp

theorem gateAt {n : ℕ} (gs : List Gate) (i : ℕ) (h1 : n ≤ i) (h2 : i < n + gs.length) :
    ∃ A t B, gs = A ++ t :: B ∧ i = n + A.length := by
  have hj : i - n < gs.length := by omega
  obtain ⟨A,B,he,hl⟩ := gate_split (gs := gs) (j := i - n) (g := gs[i - n]) (by simp [hj])
  exact ⟨A,_,B,he,by omega⟩

theorem sameGate {gs A B A' B' : List Gate} {t t' : Gate} (h : gs = A ++ t :: B)
    (h' : gs = A' ++ t' :: B') (hl : A.length = A'.length) : A = A' ∧ t = t' := by
  have e : A ++ t :: B = A' ++ t' :: B' := h ▸ h'
  obtain ⟨h1,h2⟩ := List.append_inj e hl
  exact ⟨h1,by injection h2⟩

theorem decLen {gs A B : List Gate} {t : Gate} (h : gs = A ++ t :: B) : A.length < gs.length := by
  rw [h]; simp

def rdw (gs : List Gate) (n : ℕ) (i0 i : ℕ) : Prop :=
  ∃ A t B, gs = A ++ t :: B ∧ i = n + A.length ∧ i0 ∈ active t

def FreeAt (gs : List Gate) (n : ℕ) (y : Fin n) (b : Bool) (i : ℕ) : Prop :=
  ∀ U : Set (F n), (∀ c : Bool, (fun _ => c) ∈ U) →
    (∀ i', i' < i → (fun x => om gs n i' (Function.update x y b)) ∈ U) →
    (fun x => om gs n i (Function.update x y b)) ∈ U

theorem freeRead {n : ℕ} {gs A B : List Gate} {t : Gate} (y : Fin n) (b : Bool)
    (hgs : FanInTwo ⟨gs,0⟩) (hd : gs = A ++ t :: B) (a : ℕ) (ha : a ∈ active t) (c : Bool)
    (hc : ∀ x : X n, om gs n a (Function.update x y b) = c) : FreeAt gs n y b (n + A.length) := by
  intro U hU hpre
  have ht := hgs t (by rw [hd]; simp)
  have e : (fun x : X n => om gs n (n + A.length) (Function.update x y b)) =
      fun x => val t (W A (List.ofFn (Function.update x y b))) := funext fun x => omWire hd _
  rw [e]
  have hw : ∀ i, atWire (fun x : X n => W A (List.ofFn (Function.update x y b))) i ∈ U := by
    intro i
    by_cases hi : i < n + A.length
    · convert hpre i hi using 1
      funext x
      exact omPre hd _ i hi
    · convert hU false using 1
      funext x
      exact W_beyond _ _ _ (by simp; omega)
  by_cases hi : a < n + A.length
  · exact red _ U hU hw t ht.1 ht.2 a ha c (funext fun x => by
      simp only [atWire]
      rw [omPre hd _ a hi]
      exact hc x)
  · exact red _ U hU hw t ht.1 ht.2 a ha false (funext fun x => W_beyond _ _ _ (by simp; omega))

theorem side {n : ℕ} (gs : List Gate) (y : Fin n) (b : Bool) (hgs : FanInTwo ⟨gs,0⟩)
    (Z : Finset ℕ) (hZ : ∀ i ∈ Z, n ≤ i ∧ i < n + gs.length ∧ FreeAt gs n y b i) (o : ℕ) :
    Der (initial n) (fun x => om gs n o (Function.update x y b)) (gs.length - Z.card) ∧
      Z.card ≤ gs.length := by
  classical
  have hcnt := cntRange (fun i => decide (i ∈ Z)) n gs.length Z
    (fun i hi => ⟨(hZ i hi).1,(hZ i hi).2.1,by simpa using hi⟩)
  have hle : (List.range' n gs.length).countP (fun i => decide (i ∈ Z)) ≤ gs.length := by
    have := List.countP_le_length (p := fun i => decide (i ∈ Z)) (l := List.range' n gs.length)
    simpa using this
  refine ⟨?_,by omega⟩
  have hR := simFree (α := X n) (fun i => decide (i ∈ Z)) gs hgs
    (fun x => List.ofFn (Function.update x y b)) n (by simp) (initial n)
    (fun U => (fun x => om gs n o (Function.update x y b)) ∈ U)
    (fun c => Or.inl ⟨c,rfl⟩)
    (by
      intro i
      by_cases hi : i < n
      · by_cases hiy : (⟨i,hi⟩ : Fin n) = y
        · exact Or.inl ⟨b,funext fun x => by simp [atWire, hi, hiy]⟩
        · exact Or.inr ⟨⟨i,hi⟩,funext fun x => by simp [atWire, hi, Function.update_of_ne hiy]⟩
      · exact Or.inl ⟨false,funext fun x => by simp [atWire, hi]⟩)
    (by
      intro i _ _ hp U hU hpre
      exact (hZ i (by simpa using hp)).2.2 U hU hpre)
    (fun U _ hU => hU o)
  exact extendD (derR hR) (fun _ e => e) (by omega)

theorem sens {n : ℕ} (gs : List Gate) (y : Fin n) (Q : ℕ → Prop) (x : X n) (hQy : Q y.val)
    (hg : ∀ A t B, gs = A ++ t :: B → ¬ Q (n + A.length) →
      (∀ i, ¬ Q i → (W A (List.ofFn x)).getD i false = (W A (List.ofFn (flp y x))).getD i false) →
      val t (W A (List.ofFn x)) = val t (W A (List.ofFn (flp y x)))) :
    ∀ i, ¬ Q i → om gs n i x = om gs n i (flp y x) := by
  intro i hi
  unfold om
  refine indQ Q gs _ _ (by simp) ?_ ?_ i hi
  · intro j hj
    exact (upd x y _ j (fun e => hj (e ▸ hQy))).symm
  · intro A t B hd hq hpre
    exact hg A t B hd (by simpa using hq) hpre

theorem cNC {n : ℕ} {y : Fin n} {g : F n} {gs : List Gate} {o : ℕ} (h : Ctx n y g gs o)
    {A B : List Gate} {t : Gate} (hd : gs = A ++ t :: B) (c : Bool) :
    ∃ x, om gs n (n + A.length) x ≠ c := by
  by_contra hc
  push Not at hc
  exact h.2.2.1 A t B hd c (funext fun x => by rw [← omWire hd]; exact hc x)

theorem cInj {n : ℕ} {y : Fin n} {g : F n} {gs : List Gate} {o : ℕ} (h : Ctx n y g gs o)
    {A B : List Gate} {t : Gate} (hd : gs = A ++ t :: B) (i : ℕ) (hi : i < n + A.length) :
    ∃ x, om gs n (n + A.length) x ≠ om gs n i x := by
  by_contra hc
  push Not at hc
  exact h.2.1 A t B hd i (funext fun x => by
    simp only [atWire]
    rw [← omWire hd, omPre hd x i hi]; exact hc x)

theorem hit {n : ℕ} {y : Fin n} {g : F n} {gs : List Gate} {o : ℕ} (h : Ctx n y g gs o)
    (i : ℕ) (hi : i < n + gs.length) (c : Bool) : ∃ x, om gs n i x = c := by
  by_cases h1 : i < n
  · refine ⟨fun _ => c,?_⟩
    have := omIn gs (⟨i,h1⟩ : Fin n) (fun _ => c)
    simpa using this
  · obtain ⟨A,t,B,hd,rfl⟩ := gateAt gs i (by omega) hi
    obtain ⟨x,hx⟩ := cNC h hd (!c)
    exact ⟨x,by cases c <;> simpa using hx⟩

theorem copyNo {n : ℕ} {y : Fin n} {g : F n} {gs : List Gate} {o : ℕ} (h : Ctx n y g gs o)
    {A B : List Gate} {t : Gate} (hd : gs = A ++ t :: B) (i0 : ℕ)
    (hv : ∀ wl : List Bool, val t wl = wl.getD i0 false) : False :=
  h.2.1 A t B hd i0 (funext fun x => by simp only [atWire]; exact hv _)

theorem negV {n : ℕ} {y : Fin n} {g : F n} {gs : List Gate} {o : ℕ} (h : Ctx n y g gs o)
    {A B : List Gate} {t : Gate} (hd : gs = A ++ t :: B) (i0 : ℕ)
    (hv : ∀ wl : List Bool, val t wl = !wl.getD i0 false) :
    i0 < n + A.length ∧ ∀ x, om gs n (n + A.length) x = !om gs n i0 x := by
  have h1 : i0 < n + A.length := by
    by_contra hc
    exact h.2.2.1 A t B hd true (funext fun x => by
      rw [hv, W_beyond _ _ _ (by simp; omega)]; rfl)
  exact ⟨h1,fun x => by rw [omWire hd, hv, omPre hd x i0 h1]⟩

theorem binV {n : ℕ} {y : Fin n} {g : F n} {gs : List Gate} {o : ℕ} (h : Ctx n y g gs o)
    {A B : List Gate} {t : Gate} (hd : gs = A ++ t :: B) (p : Bool) (i0 a : ℕ)
    (hv : ∀ wl : List Bool, val t wl = bn p (wl.getD i0 false) (wl.getD a false)) :
    i0 < n + A.length ∧ a < n + A.length ∧
      ∀ x, om gs n (n + A.length) x = bn p (om gs n i0 x) (om gs n a x) := by
  have key : ∀ i1 i2 : ℕ, (∀ wl : List Bool, val t wl = bn p (wl.getD i1 false) (wl.getD i2 false)) →
      i1 < n + A.length := by
    intro i1 i2 hv'
    by_contra hc
    cases p
    · exact h.2.1 A t B hd i2 (funext fun x => by
        simp only [atWire]
        rw [hv', W_beyond _ _ _ (by simp; omega)]; simp [bn])
    · exact h.2.2.1 A t B hd false (funext fun x => by
        rw [hv', W_beyond _ _ _ (by simp; omega)]; simp [bn])
  have h1 := key i0 a hv
  have h2 := key a i0 (fun wl => by rw [hv]; cases p <;> simp [bn, Bool.and_comm, Bool.or_comm])
  exact ⟨h1,h2,fun x => by rw [omWire hd, hv, omPre hd x i0 h1, omPre hd x a h2]⟩

theorem outEq {n : ℕ} {y : Fin n} {g : F n} {gs : List Gate} {o : ℕ} (h : Ctx n y g gs o)
    (b : Bool) (x : X n) : om gs n o (Function.update x y b) = xor b (g x) := by
  rw [h.2.2.2.1]
  have hy := h.2.2.2.2.1
  have : g (Function.update x y b) = g x := fixed (fun x => hy x) x b
  simp [this]

theorem outNC {n : ℕ} {y : Fin n} {g : F n} {gs : List Gate} {o : ℕ} (h : Ctx n y g gs o)
    (b c : Bool) (hc : ∀ x : X n, om gs n o (Function.update x y b) = c) : False := by
  obtain ⟨x1,x2,hne⟩ := h.2.2.2.2.2
  have h1 := hc x1
  have h2 := hc x2
  rw [outEq h] at h1 h2
  apply hne
  cases b <;> cases hg1 : g x1 <;> cases hg2 : g x2 <;> simp_all

theorem contra {n : ℕ} {y : Fin n} {g : F n} {gs : List Gate} {o : ℕ} (h : Ctx n y g gs o)
    (Q : ℕ → Prop) (x : X n) (hQy : Q y.val) (hQo : ¬ Q o)
    (hg : ∀ A t B, gs = A ++ t :: B → ¬ Q (n + A.length) →
      (∀ i, ¬ Q i → (W A (List.ofFn x)).getD i false = (W A (List.ofFn (flp y x))).getD i false) →
      val t (W A (List.ofFn x)) = val t (W A (List.ofFn (flp y x)))) : False := by
  have e := sens gs y Q x hQy hg o hQo
  rw [h.2.2.2.1, h.2.2.2.1, h.2.2.2.2.1] at e
  simp [flp] at e

def Good (gs : List Gate) (n : ℕ) (y : Fin n) (b : Bool) (i : ℕ) : Prop :=
  n ≤ i ∧ i < n + gs.length ∧ FreeAt gs n y b i

theorem freeY {n : ℕ} {y : Fin n} {g : F n} {gs : List Gate} {o : ℕ} (h : Ctx n y g gs o)
    (b : Bool) (i : ℕ) (hr : rdw gs n y.val i) : Good gs n y b i := by
  obtain ⟨A,t,B,hd,rfl,ha⟩ := hr
  have := decLen hd
  exact ⟨by omega,by omega,freeRead y b h.1 hd y.val ha b (fun x => by rw [omIn]; simp)⟩

theorem freeC {n : ℕ} {y : Fin n} {g : F n} {gs : List Gate} {o : ℕ} (h : Ctx n y g gs o)
    (b : Bool) (i a : ℕ) (hr : rdw gs n a i) (c : Bool)
    (hc : ∀ x : X n, om gs n a (Function.update x y b) = c) : Good gs n y b i := by
  obtain ⟨A,t,B,hd,rfl,ha⟩ := hr
  have := decLen hd
  exact ⟨by omega,by omega,freeRead y b h.1 hd a ha c hc⟩

theorem rdFin (gs : List Gate) (n a : ℕ) : ∃ R : Finset ℕ, ∀ i, i ∈ R ↔ rdw gs n a i := by
  classical
  refine ⟨(Finset.range (n + gs.length)).filter (fun i => rdw gs n a i),fun i => ?_⟩
  simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  rintro ⟨A,t,B,hd,rfl,_⟩
  have := decLen hd
  omega

theorem oNe {n : ℕ} {y : Fin n} {g : F n} {gs : List Gate} {o : ℕ} (h : Ctx n y g gs o)
    (a : ℕ) (b c : Bool) (hc : ∀ x : X n, om gs n a (Function.update x y b) = c) : o ≠ a := by
  rintro rfl
  exact outNC h b c hc

theorem oNeY {n : ℕ} {y : Fin n} {g : F n} {gs : List Gate} {o : ℕ} (h : Ctx n y g gs o) :
    o ≠ y.val :=
  oNe h y.val true true (fun x => by rw [omIn]; simp)

theorem third {n : ℕ} {y : Fin n} {g : F n} {gs : List Gate} {o : ℕ} (h : Ctx n y g gs o)
    (r0 : ℕ) {AB BB : List Gate} {tB : Gate} (hdB : gs = AB ++ tB :: BB)
    (hR : ∀ i, rdw gs n y.val i → i = r0 ∨ i = n + AB.length)
    (b0 c0 : Bool) (hc0 : ∀ x : X n, om gs n r0 (Function.update x y b0) = c0)
    (hself : ¬ rdw gs n r0 r0) (hnB : ¬ rdw gs n r0 (n + AB.length))
    (p : Bool) (a : ℕ) (hay : a ≠ y.val) (haB : a ∈ active tB)
    (hvB : ∀ wl : List Bool, val tB wl = bn p (wl.getD y.val false) (wl.getD a false)) :
    ∃ q, rdw gs n r0 q ∧ q ≠ r0 ∧ q ≠ n + AB.length := by
  by_contra hno
  push Not at hno
  obtain ⟨_,ha',_⟩ := binV h hdB p y.val a hvB
  have noRead : ∀ q, ¬ rdw gs n r0 q := by
    intro q hq
    by_cases e : q = r0
    · exact hself (e ▸ hq)
    · exact hnB (hno q hq e ▸ hq)
  have har : a ≠ r0 := by
    rintro rfl
    exact hnB ⟨AB,tB,BB,hdB,rfl,haB⟩
  obtain ⟨x,hx⟩ := hit h a (by have := decLen hdB; omega) (!p)
  refine contra h (fun i => i = y.val ∨ i = r0) x (Or.inl rfl) ?_ ?_
  · rintro (e | e)
    · exact oNeY h e
    · exact oNe h r0 b0 c0 hc0 e
  · intro A' t' B' hd' hq hpre
    by_cases e : A'.length = AB.length
    · obtain ⟨rfl,rfl⟩ := sameGate hd' hdB e
      have e1 := omPre hdB x a ha'
      have e2 := hpre a (by rintro (e | e); exact hay e; exact har e)
      rw [hvB, hvB, ← e2, e1, hx]
      cases p <;> simp [bn]
    · apply val_congr
      intro i hi
      apply hpre
      rintro (rfl | rfl)
      · rcases hR _ ⟨A',t',B',hd',rfl,hi⟩ with e' | e'
        · exact hq (Or.inr e')
        · exact e (by omega)
      · exact noRead _ ⟨A',t',B',hd',rfl,hi⟩

theorem three (a b c : ℕ) (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) :
    3 ≤ ({a,b,c} : Finset ℕ).card := by
  rw [Finset.card_eq_three.2 ⟨a,b,c,h1,h2,h3,rfl⟩]

theorem mixedSide {n : ℕ} {y : Fin n} {g : F n} {gs : List Gate} {o : ℕ} (h : Ctx n y g gs o)
    {A0 B0 AB BB : List Gate} {t0 tB : Gate} (hd0 : gs = A0 ++ t0 :: B0) (hdB : gs = AB ++ tB :: BB)
    (hR : ∀ i, rdw gs n y.val i → i = n + A0.length ∨ i = n + AB.length)
    (hne : n + A0.length ≠ n + AB.length)
    (hy0 : y.val ∈ active t0) (hyB : y.val ∈ active tB)
    (p : Bool) (a0 a : ℕ) (hact0 : ∀ i ∈ active t0, i = y.val ∨ i = a0)
    (hv0 : ∀ wl : List Bool, val t0 wl = bn p (wl.getD y.val false) (wl.getD a0 false))
    (hay : a ≠ y.val) (haB : a ∈ active tB) (hactB : ∀ i ∈ active tB, i = y.val ∨ i = a)
    (hvB : ∀ wl : List Bool, val tB wl = bn (!p) (wl.getD y.val false) (wl.getD a false)) :
    ∃ Z : Finset ℕ, 3 ≤ Z.card ∧ ∀ i ∈ Z, Good gs n y (!p) i := by
  obtain ⟨_,ha0,hom0⟩ := binV h hd0 p y.val a0 hv0
  obtain ⟨hyB',haB',homB⟩ := binV h hdB (!p) y.val a hvB
  have hy := y.2
  have hc0 : ∀ x : X n, om gs n (n + A0.length) (Function.update x y (!p)) = !p := by
    intro x
    rw [hom0, omIn]
    cases p <;> simp [bn]
  have hself : ¬ rdw gs n (n + A0.length) (n + A0.length) := by
    rintro ⟨A',t',B',hd',e,ha''⟩
    obtain ⟨rfl,rfl⟩ := sameGate hd' hd0 (by omega)
    rcases hact0 _ ha'' with e' | e' <;> omega
  have hnB : ¬ rdw gs n (n + A0.length) (n + AB.length) := by
    rintro ⟨A',t',B',hd',e,ha''⟩
    obtain ⟨rfl,rfl⟩ := sameGate hd' hdB (by omega)
    rcases hactB _ ha'' with e' | e'
    · omega
    · obtain ⟨x,hx⟩ := cInj h hdB y.val (by omega)
      apply hx
      rw [homB, ← e', hom0, omIn]
      cases p <;> cases x y <;> cases om gs n a0 x <;> simp [bn]
  obtain ⟨q,hq,hq0,hqB⟩ := third h (n + A0.length) hdB hR (!p) (!p) hc0 hself hnB (!p) a hay haB hvB
  refine ⟨{n + A0.length, n + AB.length, q},three _ _ _ hne (Ne.symm hq0) (Ne.symm hqB),?_⟩
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · exact freeY h _ _ ⟨A0,t0,B0,hd0,rfl,hy0⟩
  · exact freeY h _ _ ⟨AB,tB,BB,hdB,rfl,hyB⟩
  · exact freeC h _ _ _ hq (!p) hc0

theorem caseNB {n : ℕ} {y : Fin n} {g : F n} {gs : List Gate} {o : ℕ} (h : Ctx n y g gs o)
    {AN BN AB BB : List Gate} {tN tB : Gate} (hdN : gs = AN ++ tN :: BN) (hdB : gs = AB ++ tB :: BB)
    (hR : ∀ i, rdw gs n y.val i → i = n + AN.length ∨ i = n + AB.length)
    (hne : n + AN.length ≠ n + AB.length)
    (hyN : y.val ∈ active tN) (hyB : y.val ∈ active tB)
    (hactN : ∀ i ∈ active tN, i = y.val)
    (hvN : ∀ wl : List Bool, val tN wl = !wl.getD y.val false)
    (p : Bool) (a : ℕ) (hay : a ≠ y.val) (haB : a ∈ active tB)
    (hactB : ∀ i ∈ active tB, i = y.val ∨ i = a)
    (hvB : ∀ wl : List Bool, val tB wl = bn p (wl.getD y.val false) (wl.getD a false)) (b : Bool) :
    ∃ Z : Finset ℕ, 3 ≤ Z.card ∧ ∀ i ∈ Z, Good gs n y b i := by
  obtain ⟨_,homN⟩ := negV h hdN y.val hvN
  obtain ⟨_,haB',homB⟩ := binV h hdB p y.val a hvB
  have hy := y.2
  have hcN : ∀ x : X n, om gs n (n + AN.length) (Function.update x y b) = !b := by
    intro x
    rw [homN, omIn]
    simp
  have hself : ¬ rdw gs n (n + AN.length) (n + AN.length) := by
    rintro ⟨A',t',B',hd',e,ha''⟩
    obtain ⟨rfl,rfl⟩ := sameGate hd' hdN (by omega)
    have := hactN _ ha''
    omega
  have hnB : ¬ rdw gs n (n + AN.length) (n + AB.length) := by
    rintro ⟨A',t',B',hd',e,ha''⟩
    obtain ⟨rfl,rfl⟩ := sameGate hd' hdB (by omega)
    rcases hactB _ ha'' with e' | e'
    · omega
    · obtain ⟨x,hx⟩ := cNC h hdB (!p)
      apply hx
      rw [homB, ← e', homN, omIn]
      cases p <;> cases x y <;> simp [bn]
  obtain ⟨q,hq,hq0,hqB⟩ := third h (n + AN.length) hdB hR b (!b) hcN hself hnB p a hay haB hvB
  refine ⟨{n + AN.length, n + AB.length, q},three _ _ _ hne (Ne.symm hq0) (Ne.symm hqB),?_⟩
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · exact freeY h _ _ ⟨AN,tN,BN,hdN,rfl,hyN⟩
  · exact freeY h _ _ ⟨AB,tB,BB,hdB,rfl,hyB⟩
  · exact freeC h _ _ _ hq (!b) hcN

theorem bflip (u p : Bool) (h : ¬ u = !p) : (!u) = !p := by
  cases u <;> cases p <;> simp_all

theorem bfin (u p v : Bool) (h : ¬ u = !p) (h2 : v ≠ !p) : v = u := by
  cases u <;> cases p <;> cases v <;> simp_all

theorem four (a b c d : ℕ) (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) (h4 : b ≠ c) (h5 : b ≠ d)
    (h6 : c ≠ d) : 4 ≤ ({a,b,c,d} : Finset ℕ).card := by
  rw [Finset.card_insert_of_notMem (by simp [h1, h2, h3]),
    Finset.card_eq_three.2 ⟨b,c,d,h4,h5,h6,rfl⟩]

theorem caseSame {n : ℕ} {y : Fin n} {g : F n} {gs : List Gate} {o : ℕ} (h : Ctx n y g gs o)
    {A1 B1 A2 B2 : List Gate} {t1 t2 : Gate} (hd1 : gs = A1 ++ t1 :: B1) (hd2 : gs = A2 ++ t2 :: B2)
    (hR : ∀ i, rdw gs n y.val i → i = n + A1.length ∨ i = n + A2.length)
    (hne : n + A1.length ≠ n + A2.length)
    (hy1 : y.val ∈ active t1) (hy2 : y.val ∈ active t2)
    (p : Bool) (a1 a2 : ℕ) (hay1 : a1 ≠ y.val) (ha1 : a1 ∈ active t1)
    (hact1 : ∀ i ∈ active t1, i = y.val ∨ i = a1)
    (hv1 : ∀ wl : List Bool, val t1 wl = bn p (wl.getD y.val false) (wl.getD a1 false))
    (hay2 : a2 ≠ y.val) (ha2 : a2 ∈ active t2)
    (hact2 : ∀ i ∈ active t2, i = y.val ∨ i = a2)
    (hv2 : ∀ wl : List Bool, val t2 wl = bn p (wl.getD y.val false) (wl.getD a2 false)) :
    ∃ Z : Finset ℕ, 4 ≤ Z.card ∧ ∀ i ∈ Z, Good gs n y (!p) i := by
  obtain ⟨_,ha1',hom1⟩ := binV h hd1 p y.val a1 hv1
  obtain ⟨_,ha2',hom2⟩ := binV h hd2 p y.val a2 hv2
  have hy := y.2
  have hc1 : ∀ x : X n, om gs n (n + A1.length) (Function.update x y (!p)) = !p := by
    intro x
    rw [hom1, omIn]
    cases p <;> simp [bn]
  have hc2 : ∀ x : X n, om gs n (n + A2.length) (Function.update x y (!p)) = !p := by
    intro x
    rw [hom2, omIn]
    cases p <;> simp [bn]
  have hself1 : ¬ rdw gs n (n + A1.length) (n + A1.length) := by
    rintro ⟨A',t',B',hd',e,ha''⟩
    obtain ⟨rfl,rfl⟩ := sameGate hd' hd1 (by omega)
    rcases hact1 _ ha'' with e' | e' <;> omega
  have hself2 : ¬ rdw gs n (n + A2.length) (n + A2.length) := by
    rintro ⟨A',t',B',hd',e,ha''⟩
    obtain ⟨rfl,rfl⟩ := sameGate hd' hd2 (by omega)
    rcases hact2 _ ha'' with e' | e' <;> omega
  have h12 : ¬ rdw gs n (n + A1.length) (n + A2.length) := by
    rintro ⟨A',t',B',hd',e,ha''⟩
    obtain ⟨rfl,rfl⟩ := sameGate hd' hd2 (by omega)
    rcases hact2 _ ha'' with e' | e'
    · omega
    · obtain ⟨x,hx⟩ := cInj h hd2 (n + A1.length) (by omega)
      apply hx
      rw [hom2, ← e', hom1, omIn]
      cases p <;> cases x y <;> cases om gs n a1 x <;> simp [bn]
  have h21 : ¬ rdw gs n (n + A2.length) (n + A1.length) := by
    rintro ⟨A',t',B',hd',e,ha''⟩
    obtain ⟨rfl,rfl⟩ := sameGate hd' hd1 (by omega)
    rcases hact1 _ ha'' with e' | e'
    · omega
    · obtain ⟨x,hx⟩ := cInj h hd1 (n + A2.length) (by omega)
      apply hx
      rw [hom1, ← e', hom2, omIn]
      cases p <;> cases x y <;> cases om gs n a2 x <;> simp [bn]
  have build : ∀ q1 q2 : ℕ, q1 ≠ q2 → q1 ≠ n + A1.length → q1 ≠ n + A2.length →
      q2 ≠ n + A1.length → q2 ≠ n + A2.length →
      (rdw gs n (n + A1.length) q1 ∨ rdw gs n (n + A2.length) q1) →
      (rdw gs n (n + A1.length) q2 ∨ rdw gs n (n + A2.length) q2) →
      ∃ Z : Finset ℕ, 4 ≤ Z.card ∧ ∀ i ∈ Z, Good gs n y (!p) i := by
    intro q1 q2 n12 n11 n1' n21 n2' r1 r2
    refine ⟨{n + A1.length, n + A2.length, q1, q2},
      four _ _ _ _ hne (Ne.symm n11) (Ne.symm n21) (Ne.symm n1') (Ne.symm n2') n12,?_⟩
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact freeY h _ _ ⟨A1,t1,B1,hd1,rfl,hy1⟩
    · exact freeY h _ _ ⟨A2,t2,B2,hd2,rfl,hy2⟩
    · rcases r1 with r | r
      · exact freeC h _ _ _ r (!p) hc1
      · exact freeC h _ _ _ r (!p) hc2
    · rcases r2 with r | r
      · exact freeC h _ _ _ r (!p) hc1
      · exact freeC h _ _ _ r (!p) hc2
  obtain ⟨q,hq,hq1,hq2⟩ := third h (n + A1.length) hd2 hR (!p) (!p) hc1 hself1 h12 p a2 hay2 ha2 hv2
  obtain ⟨q',hq',hq2',hq1'⟩ := third h (n + A2.length) hd1 (fun i hi => (hR i hi).symm) (!p) (!p) hc2
    hself2 h21 p a1 hay1 ha1 hv1
  by_cases hqq : q = q'
  swap
  · exact build q q' hqq hq1 hq2 hq1' hq2' (Or.inl hq) (Or.inr hq')
  subst hqq
  by_cases hx : ∃ q'', (rdw gs n (n + A1.length) q'' ∨ rdw gs n (n + A2.length) q'') ∧
      q'' ≠ n + A1.length ∧ q'' ≠ n + A2.length ∧ q'' ≠ q
  · obtain ⟨q'',hr,h1,h2,h3⟩ := hx
    exact build q q'' (Ne.symm h3) hq1 hq2 h1 h2 (Or.inl hq) hr
  exfalso
  push Not at hx
  obtain ⟨Aq,tq,Bq,hdq,rfl,hr1q⟩ := hq
  obtain ⟨A',t',B',hd',e,hr2q⟩ := hq'
  obtain ⟨rfl,rfl⟩ := sameGate hd' hdq (by omega)
  have htq := h.1 t' (by rw [hdq]; simp)
  rcases shape t' htq.1 htq.2 _ hr1q with ⟨hact,_⟩ | ⟨hact,_⟩ | ⟨p',e',hne',he,hact,hv⟩
  · exact hne (hact _ hr2q).symm
  · exact hne (hact _ hr2q).symm
  · have ee : n + A2.length = e' := by
      rcases hact _ hr2q with e2 | e2
      · exact (hne e2.symm).elim
      · exact e2
    subst ee
    obtain ⟨_,_,homq⟩ := binV h hdq p' _ _ hv
    have htog : ∀ x, om gs n (n + A'.length) x ≠ om gs n (n + A'.length) (flp y x) := by
      intro x heq
      refine contra h (fun i => i = y.val ∨ i = n + A1.length ∨ i = n + A2.length) x (Or.inl rfl) ?_ ?_
      · rintro (e | e | e)
        · exact oNeY h e
        · exact oNe h _ (!p) (!p) hc1 e
        · exact oNe h _ (!p) (!p) hc2 e
      · intro A'' t'' B'' hd'' hq hpre
        by_cases e : A''.length = A'.length
        · obtain ⟨rfl,rfl⟩ := sameGate hd'' hdq e
          rw [← omWire hdq, ← omWire hdq]
          exact heq
        · apply val_congr
          intro i hi
          apply hpre
          rintro (rfl | rfl | rfl)
          · rcases hR _ ⟨A'',t'',B'',hd'',rfl,hi⟩ with e' | e'
            · exact hq (Or.inr (Or.inl e'))
            · exact hq (Or.inr (Or.inr e'))
          · have := hx _ (Or.inl ⟨A'',t'',B'',hd'',rfl,hi⟩) (fun e' => hq (Or.inr (Or.inl e')))
              (fun e' => hq (Or.inr (Or.inr e')))
            exact e (by omega)
          · have := hx _ (Or.inr ⟨A'',t'',B'',hd'',rfl,hi⟩) (fun e' => hq (Or.inr (Or.inl e')))
              (fun e' => hq (Or.inr (Or.inr e')))
            exact e (by omega)
    have hval : ∀ x : X n, x y = !p → om gs n (n + A'.length) x = !p := by
      intro x hxy
      rw [homq, hom1, hom2, omIn, hxy]
      cases p <;> cases p' <;> simp [bn]
    obtain ⟨x,hxne⟩ := cInj h hdq y.val (by omega)
    apply hxne
    rw [omIn]
    by_cases hxy : x y = !p
    · rw [hval x hxy, hxy]
    · have h1 := hval (flp y x) (by
        simp only [flp, Function.update_self]
        exact bflip _ _ hxy)
      have h2 := htog x
      rw [h1] at h2
      exact bfin _ _ _ hxy h2

theorem caseOne {n : ℕ} {y : Fin n} {g : F n} {gs : List Gate} {o : ℕ} (h : Ctx n y g gs o)
    {A B : List Gate} {t : Gate} (hd : gs = A ++ t :: B)
    (hR : ∀ i, rdw gs n y.val i → i = n + A.length) (hy : y.val ∈ active t) (b : Bool) :
    ∃ Z : Finset ℕ, 3 ≤ Z.card ∧ ∀ i ∈ Z, Good gs n y b i := by
  have ht := h.1 t (by rw [hd]; simp)
  have hyn := y.2
  rcases shape t ht.1 ht.2 y.val hy with ⟨_,hv⟩ | ⟨hact,hv⟩ | ⟨p,a,hay,ha,hact,hv⟩
  · exact (copyNo h hd y.val hv).elim
  · obtain ⟨_,hom⟩ := negV h hd y.val hv
    have hc : ∀ (b : Bool) (x : X n), om gs n (n + A.length) (Function.update x y b) = !b := by
      intro b x
      rw [hom, omIn]
      simp
    have hself : ¬ rdw gs n (n + A.length) (n + A.length) := by
      rintro ⟨A',t',B',hd',e,ha''⟩
      obtain ⟨rfl,rfl⟩ := sameGate hd' hd (by omega)
      have := hact _ ha''
      omega
    have hQo : ¬ (o = y.val ∨ o = n + A.length) := by
      rintro (e | e)
      · exact oNeY h e
      · exact oNe h _ true _ (hc true) e
    obtain ⟨E,hE⟩ := rdFin gs n (n + A.length)
    by_cases hE2 : 2 ≤ E.card
    · refine ⟨insert (n + A.length) E,?_,?_⟩
      · rw [Finset.card_insert_of_notMem (fun hm => hself ((hE _).1 hm))]
        omega
      · intro i hi
        rcases Finset.mem_insert.1 hi with rfl | hi
        · exact freeY h _ _ ⟨A,t,B,hd,rfl,hy⟩
        · exact freeC h _ _ _ ((hE i).1 hi) (!b) (hc b)
    · exfalso
      by_cases hE0 : ∃ q, rdw gs n (n + A.length) q
      · obtain ⟨q,hq⟩ := hE0
        have uniq : ∀ q', rdw gs n (n + A.length) q' → q' = q := by
          intro q' hq'
          by_contra hne
          apply hE2
          have hsub : ({q', q} : Finset ℕ) ⊆ E := by
            intro i hi
            simp only [Finset.mem_insert, Finset.mem_singleton] at hi
            rcases hi with rfl | rfl
            · exact (hE _).2 hq'
            · exact (hE _).2 hq
          have := Finset.card_le_card hsub
          rw [Finset.card_pair hne] at this
          exact this
        obtain ⟨Aq,tq,Bq,hdq,rfl,hrq⟩ := hq
        have hqr : Aq.length ≠ A.length := fun e => hself ⟨Aq,tq,Bq,hdq,by omega,hrq⟩
        have hyq : y.val ∉ active tq := fun hm => hqr (by
          have := hR _ ⟨Aq,tq,Bq,hdq,rfl,hm⟩
          omega)
        have htq := h.1 tq (by rw [hdq]; simp)
        rcases shape tq htq.1 htq.2 _ hrq with ⟨_,hv'⟩ | ⟨_,hv'⟩ | ⟨p,e,hne',he,hact',hv'⟩
        · exact copyNo h hdq _ hv'
        · obtain ⟨_,homq⟩ := negV h hdq _ hv'
          obtain ⟨x,hx⟩ := cInj h hdq y.val (by omega)
          apply hx
          rw [homq, hom, omIn]
          simp
        · obtain ⟨_,he',homq⟩ := binV h hdq p _ e hv'
          have hey : e ≠ y.val := fun e' => hyq (e' ▸ he)
          obtain ⟨x,hx⟩ := hit h e (by have := decLen hdq; omega) (!p)
          refine contra h (fun i => i = y.val ∨ i = n + A.length) x (Or.inl rfl) hQo ?_
          intro A' t' B' hd' hq hpre
          by_cases e0 : A'.length = Aq.length
          · obtain ⟨rfl,rfl⟩ := sameGate hd' hdq e0
            have e1 := omPre hdq x e he'
            have e2 := hpre e (by rintro (e3 | e3); exact hey e3; exact hne' e3)
            rw [hv', hv', ← e2, e1, hx]
            cases p <;> simp [bn]
          · apply val_congr
            intro i hi
            apply hpre
            rintro (rfl | rfl)
            · exact hq (Or.inr (hR _ ⟨A',t',B',hd',rfl,hi⟩))
            · have := uniq _ ⟨A',t',B',hd',rfl,hi⟩
              exact e0 (by omega)
      · push Not at hE0
        refine contra h (fun i => i = y.val ∨ i = n + A.length) (fun _ => false) (Or.inl rfl) hQo ?_
        intro A' t' B' hd' hq hpre
        apply val_congr
        intro i hi
        apply hpre
        rintro (rfl | rfl)
        · exact hq (Or.inr (hR _ ⟨A',t',B',hd',rfl,hi⟩))
        · exact hE0 _ ⟨A',t',B',hd',rfl,hi⟩
  · exfalso
    obtain ⟨_,ha',hom⟩ := binV h hd p y.val a hv
    obtain ⟨x,hx⟩ := hit h a (by have := decLen hd; omega) (!p)
    refine contra h (fun i => i = y.val) x rfl (oNeY h) ?_
    intro A' t' B' hd' hq hpre
    by_cases e0 : A'.length = A.length
    · obtain ⟨rfl,rfl⟩ := sameGate hd' hd e0
      have e1 := omPre hd x a ha'
      have e2 := hpre a hay
      rw [hv, hv, ← e2, e1, hx]
      cases p <;> simp [bn]
    · apply val_congr
      intro i hi
      apply hpre
      rintro rfl
      have := hR _ ⟨A',t',B',hd',rfl,hi⟩
      exact e0 (by omega)

theorem xorFree {n : ℕ} {y : Fin n} {g : F n} {gs : List Gate} {o : ℕ} (h : Ctx n y g gs o) :
    (∀ b : Bool, ∃ Z : Finset ℕ, 3 ≤ Z.card ∧ ∀ i ∈ Z, Good gs n y b i) ∨
    ∃ (b : Bool) (Z : Finset ℕ), 4 ≤ Z.card ∧ ∀ i ∈ Z, Good gs n y b i := by
  obtain ⟨R,hR⟩ := rdFin gs n y.val
  by_cases h3 : 3 ≤ R.card
  · exact Or.inl fun b => ⟨R,h3,fun i hi => freeY h b i ((hR i).1 hi)⟩
  have hc : R.card = 0 ∨ R.card = 1 ∨ R.card = 2 := by omega
  rcases hc with h0 | h1 | h2
  · exfalso
    have hR0 := Finset.card_eq_zero.1 h0
    refine contra h (fun i => i = y.val) (fun _ => false) rfl (oNeY h) ?_
    intro A' t' B' hd' hq hpre
    apply val_congr
    intro i hi
    apply hpre
    rintro rfl
    have := (hR _).2 ⟨A',t',B',hd',rfl,hi⟩
    simp [hR0] at this
  · obtain ⟨r,hr⟩ := Finset.card_eq_one.1 h1
    obtain ⟨A,t,B,hd,rfl,hy⟩ := (hR r).1 (by simp [hr])
    exact Or.inl fun b => caseOne h hd (fun i hi => by simpa [hr] using (hR i).2 hi) hy b
  · obtain ⟨r1,r2,hne,hr⟩ := Finset.card_eq_two.1 h2
    obtain ⟨A1,t1,B1,hd1,rfl,hy1⟩ := (hR r1).1 (by simp [hr])
    obtain ⟨A2,t2,B2,hd2,rfl,hy2⟩ := (hR r2).1 (by simp [hr])
    have hR' : ∀ i, rdw gs n y.val i → i = n + A1.length ∨ i = n + A2.length :=
      fun i hi => by simpa [hr] using (hR i).2 hi
    have hR'' : ∀ i, rdw gs n y.val i → i = n + A2.length ∨ i = n + A1.length :=
      fun i hi => (hR' i hi).symm
    have ht1 := h.1 t1 (by rw [hd1]; simp)
    have ht2 := h.1 t2 (by rw [hd2]; simp)
    rcases shape t1 ht1.1 ht1.2 y.val hy1 with ⟨_,hv1⟩ | ⟨hact1,hv1⟩ | ⟨p1,a1,hay1,ha1,hact1,hv1⟩
    · exact (copyNo h hd1 y.val hv1).elim
    · rcases shape t2 ht2.1 ht2.2 y.val hy2 with ⟨_,hv2⟩ | ⟨hact2,hv2⟩ | ⟨p2,a2,hay2,ha2,hact2,hv2⟩
      · exact (copyNo h hd2 y.val hv2).elim
      · exfalso
        obtain ⟨_,hom1⟩ := negV h hd1 y.val hv1
        obtain ⟨_,hom2⟩ := negV h hd2 y.val hv2
        rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
        · obtain ⟨x,hx⟩ := cInj h hd2 (n + A1.length) hlt
          exact hx (by rw [hom1, hom2])
        · obtain ⟨x,hx⟩ := cInj h hd1 (n + A2.length) hlt
          exact hx (by rw [hom1, hom2])
      · exact Or.inl fun b => caseNB h hd1 hd2 hR' hne hy1 hy2 hact1 hv1 p2 a2 hay2 ha2 hact2 hv2 b
    · rcases shape t2 ht2.1 ht2.2 y.val hy2 with ⟨_,hv2⟩ | ⟨hact2,hv2⟩ | ⟨p2,a2,hay2,ha2,hact2,hv2⟩
      · exact (copyNo h hd2 y.val hv2).elim
      · exact Or.inl fun b =>
          caseNB h hd2 hd1 hR'' hne.symm hy2 hy1 hact2 hv2 p1 a1 hay1 ha1 hact1 hv1 b
      · by_cases hp : p1 = p2
        · subst hp
          exact Or.inr ⟨!p1,caseSame h hd1 hd2 hR' hne hy1 hy2 p1 a1 a2 hay1 ha1 hact1 hv1
            hay2 ha2 hact2 hv2⟩
        · have e : p2 = !p1 := by cases p1 <;> cases p2 <;> simp_all
          subst e
          have s1 := mixedSide h hd1 hd2 hR' hne hy1 hy2 p1 a1 a2 hact1 hv1 hay2 ha2 hact2 hv2
          have s2 := mixedSide h hd2 hd1 hR'' hne.symm hy2 hy1 (!p1) a2 a1 hact2 hv2 hay1 ha1 hact1
            (by simpa using hv1)
          refine Or.inl fun b => ?_
          by_cases hb : b = !p1
          · subst hb
            exact s1
          · have e : b = !(!p1) := by cases b <;> cases p1 <;> simp_all
            rw [e]
            exact s2

theorem xorDer {n : ℕ} {y : Fin n} {g : F n} {gs : List Gate} {o : ℕ} (h : Ctx n y g gs o) :
    (3 ≤ gs.length ∧ Der (initial n) g (gs.length - 3) ∧
      Der (initial n) (fun x => !g x) (gs.length - 3)) ∨
    (4 ≤ gs.length ∧ Der (initial n) g (gs.length - 4)) ∨
    (4 ≤ gs.length ∧ Der (initial n) (fun x => !g x) (gs.length - 4)) := by
  have e0 : (fun x : X n => om gs n o (Function.update x y false)) = g :=
    funext fun x => by rw [outEq h]; simp
  have e1 : (fun x : X n => om gs n o (Function.update x y true)) = fun x => !g x :=
    funext fun x => by rw [outEq h]; simp
  rcases xorFree h with h3 | ⟨b,Z,hZ,hg⟩
  · obtain ⟨Z0,hZ0,hg0⟩ := h3 false
    obtain ⟨Z1,hZ1,hg1⟩ := h3 true
    obtain ⟨d0,l0⟩ := side gs y false h.1 Z0 hg0 o
    obtain ⟨d1,l1⟩ := side gs y true h.1 Z1 hg1 o
    rw [e0] at d0
    rw [e1] at d1
    exact Or.inl ⟨by omega,extendD d0 (fun _ e => e) (by omega),extendD d1 (fun _ e => e) (by omega)⟩
  · obtain ⟨d,l⟩ := side gs y b h.1 Z hg o
    cases b
    · rw [e0] at d
      exact Or.inr (Or.inl ⟨by omega,extendD d (fun _ e => e) (by omega)⟩)
    · rw [e1] at d
      exact Or.inr (Or.inr ⟨by omega,extendD d (fun _ e => e) (by omega)⟩)

theorem derThen {α : Type} {S : Set (Fn α)} {f f' : Fn α} {k m : ℕ} (h : Der S f k)
    (hn : ∀ U : Set (Fn α), S ⊆ U → f ∈ U → Der U f' m) : Der S f' (k + m) := by
  induction k generalizing S with
  | zero => simpa using hn S (fun _ e => e) h
  | succ k ih =>
    rcases h with hf | ⟨v,hv,ht⟩
    · exact extendD (hn S (fun _ e => e) hf) (fun _ e => e) (by omega)
    · rw [show k + 1 + m = (k + m) + 1 by omega]
      exact Or.inr ⟨v,hv,ih ht (fun U hU hf => hn U (fun _ e => hU (Set.mem_insert_of_mem _ e)) hf)⟩

theorem derNot {α : Type} {S : Set (Fn α)} {f : Fn α} {k : ℕ} (h : Der S f k) :
    Der S (fun x => !f x) (k + 1) :=
  derThen h (fun _ _ hf => Or.inr ⟨fun x => !f x,Or.inl ⟨f,hf,rfl⟩,Set.mem_insert ..⟩)

theorem derUp {n k : ℕ} {f : F n} (h : Der (initial n) f k) :
    Der (initial (n + 1)) (fun x : X (n + 1) => f (fun i : Fin n => x i.castSucc)) k := by
  obtain ⟨g',hd,he⟩ := transport (fun (z : X n) (x : X (n + 1)) => z = fun i : Fin n => x i.castSucc)
    (T := initial (n + 1)) h (by
      rintro v (⟨b,rfl⟩ | ⟨i,rfl⟩)
      · exact ⟨fun _ => b,Or.inl ⟨b,rfl⟩,fun _ _ _ => rfl⟩
      · exact ⟨fun x => x i.castSucc,Or.inr ⟨i.castSucc,rfl⟩,fun z x e => by rw [e]⟩)
  have e : g' = fun x : X (n + 1) => f (fun i : Fin n => x i.castSucc) :=
    funext fun x => (he _ x rfl).symm
  rw [← e]
  exact hd

theorem derDown {n k : ℕ} {f : F n}
    (h : Der (initial (n + 1)) (fun x : X (n + 1) => f (fun i : Fin n => x i.castSucc)) k) :
    Der (initial n) f k := by
  obtain ⟨g',hd,he⟩ := transport (fun (x : X (n + 1)) (z : X n) =>
      x = fun i : Fin (n + 1) => if hi : i.val < n then z ⟨i.val,hi⟩ else false)
    (T := initial n) h (by
      rintro v (⟨b,rfl⟩ | ⟨i,rfl⟩)
      · exact ⟨fun _ => b,Or.inl ⟨b,rfl⟩,fun _ _ _ => rfl⟩
      · by_cases hi : i.val < n
        · exact ⟨fun z => z ⟨i.val,hi⟩,Or.inr ⟨⟨i.val,hi⟩,rfl⟩,fun x z e => by rw [e]; simp [hi]⟩
        · exact ⟨fun _ => false,Or.inl ⟨false,rfl⟩,fun x z e => by rw [e]; simp [hi]⟩)
  have e : g' = f := funext fun z => by
    rw [← he _ z rfl]
    congr 1
    funext i
    simp
  rw [← e]
  exact hd

theorem lowDer {n : ℕ} (y : Fin n) (g : F n) (nc : ∃ x x', g x ≠ g x')
    (hy : ∀ x, g (flp y x) = g x) (r : ℕ)
    (hH : HasCircuitSize n (fun x : X n => xor (x y) (g x)) r) :
    (3 ≤ r ∧ Der (initial n) g (r - 3) ∧ Der (initial n) (fun x => !g x) (r - 3)) ∨
    (4 ≤ r ∧ Der (initial n) g (r - 4)) ∨
    (4 ≤ r ∧ Der (initial n) (fun x => !g x) (r - 4)) := by
  classical
  have hex : ∃ k, HasCircuitSize n (fun x : X n => xor (x y) (g x)) k := ⟨r,hH⟩
  obtain ⟨C,hC,hsz,hev⟩ := Nat.find_spec hex
  have hmr : Nat.find hex ≤ r := Nat.find_min' hex hH
  have hfun : circuitFun n C = fun x : X n => xor (x y) (g x) := funext hev
  have hmin : IsMinimalCircuit n C := by
    refine ⟨hC,fun D hD hDf => ?_⟩
    have hD' : HasCircuitSize n (fun x : X n => xor (x y) (g x)) D.size :=
      ⟨D,hD,le_refl _,fun x => by
        have := congrFun hDf x
        rw [hfun] at this
        exact this⟩
    have := Nat.find_min' hex hD'
    omega
  have ncf : ∃ x x', (fun x : X n => xor (x y) (g x)) x ≠ (fun x : X n => xor (x y) (g x)) x' := by
    obtain ⟨x,_⟩ := nc
    refine ⟨x,flp y x,?_⟩
    show xor (x y) (g x) ≠ xor (flp y x y) (g (flp y x))
    rw [hy x]
    simp [flp]
  have ctx : Ctx n y g C.gates C.output := by
    refine ⟨fun t ht => hC t ht,?_,?_,hev,hy,nc⟩
    · intro A t B hd i e
      exact noFree _ C ncf hmin hfun A t B hd (fun _ _ hw => by rw [e]; exact hw i)
    · intro A t B hd c e
      exact noFree _ C ncf hmin hfun A t B hd (fun _ hc _ => by rw [e]; exact hc c)
  simp only [Circuit.size] at hsz
  rcases xorDer ctx with ⟨h3,d0,d1⟩ | ⟨h4,d⟩ | ⟨h4,d⟩
  · exact Or.inl ⟨by omega,extendD d0 (fun _ e => e) (by omega),extendD d1 (fun _ e => e) (by omega)⟩
  · exact Or.inr (Or.inl ⟨by omega,extendD d (fun _ e => e) (by omega)⟩)
  · exact Or.inr (Or.inr ⟨by omega,extendD d (fun _ e => e) (by omega)⟩)

theorem lowBoth {n : ℕ} (y : Fin n) (g : F n) (nc : ∃ x x', g x ≠ g x')
    (hy : ∀ x, g (flp y x) = g x) (s : ℕ)
    (hH : HasCircuitSize n (fun x : X n => xor (x y) (g x)) (s + 3)) :
    Der (initial n) g s ∧ Der (initial n) (fun x => !g x) s := by
  rcases lowDer y g nc hy (s + 3) hH with ⟨_,d0,d1⟩ | ⟨h4,d⟩ | ⟨h4,d⟩
  · exact ⟨by simpa using d0,by simpa using d1⟩
  · have e : s + 3 - 4 + 1 = s := by omega
    exact ⟨extendD d (fun _ e => e) (by omega),e ▸ derNot d⟩
  · have e : s + 3 - 4 + 1 = s := by omega
    have d' := derNot d
    rw [e] at d'
    have e2 : (fun x : X n => !!g x) = g := funext fun x => by simp
    exact ⟨e2 ▸ d',extendD d (fun _ e => e) (by omega)⟩

theorem xorLow (n s : ℕ) (g : F n) (nc : ∃ y y' : X n, g y ≠ g y')
    (hH : HasCircuitSize (n + 1)
      (fun x : X (n + 1) => xor (x (Fin.last n)) (g (fun i : Fin n => x i.castSucc))) (s + 3)) :
    HasCircuitSize n g s ∧ HasCircuitSize n (fun y : X n => !(g y)) s := by
  have nc' : ∃ x x' : X (n + 1), (fun x : X (n + 1) => g (fun i : Fin n => x i.castSucc)) x ≠
      (fun x : X (n + 1) => g (fun i : Fin n => x i.castSucc)) x' := by
    obtain ⟨z1,z2,hne⟩ := nc
    refine ⟨fun i => if hi : i.val < n then z1 ⟨i.val,hi⟩ else false,
      fun i => if hi : i.val < n then z2 ⟨i.val,hi⟩ else false,?_⟩
    simpa using hne
  have hy' : ∀ x : X (n + 1), (fun x : X (n + 1) => g (fun i : Fin n => x i.castSucc))
      (flp (Fin.last n) x) = (fun x : X (n + 1) => g (fun i : Fin n => x i.castSucc)) x := by
    intro x
    simp [flp, Function.update_of_ne, Fin.castSucc_ne_last]
  obtain ⟨d0,d1⟩ := lowBoth (Fin.last n) _ nc' hy' s hH
  have nc2 : ∃ y y' : X n, (fun y : X n => !(g y)) y ≠ (fun y : X n => !(g y)) y' := by
    obtain ⟨z1,z2,hne⟩ := nc
    exact ⟨z1,z2,by simpa using hne⟩
  exact ⟨equivCan g s nc (toCan (S := initial n) (derDown d0)),
    equivCan _ s nc2 (toCan (S := initial n) (derDown (f := fun y : X n => !(g y)) d1))⟩

theorem xorUp1 {n k : ℕ} (y : Fin n) {g : F n} (h : Der (initial n) g k) :
    Der (initial n) (fun x : X n => xor (x y) (g x)) (k + 4) := by
  refine derThen h (fun U hU hg => ?_)
  have hy : (fun x : X n => x y) ∈ U := hU (Or.inr ⟨y,rfl⟩)
  refine Or.inr ⟨bin false (fun x : X n => x y) g,Or.inr ⟨false,_,hy,g,hg,rfl⟩,
    Or.inr ⟨bin true (fun x : X n => x y) g,Or.inr ⟨true,_,Or.inr hy,g,Or.inr hg,rfl⟩,
    Or.inr ⟨fun x => !(bin true (fun x : X n => x y) g x),Or.inl ⟨_,Or.inl rfl,rfl⟩,
    Or.inr ⟨bin true (bin false (fun x : X n => x y) g) (fun x => !(bin true (fun x : X n => x y) g x)),
      Or.inr ⟨true,_,Or.inr (Or.inr (Or.inl rfl)),_,Or.inl rfl,rfl⟩,Or.inl ?_⟩⟩⟩⟩
  funext x
  cases hx : x y <;> cases hgx : g x <;> simp [bin, hx, hgx]

theorem xorUp2 {n k : ℕ} (y : Fin n) {g : F n} (h : Der (initial n) (fun x => !g x) k) :
    Der (initial n) (fun x : X n => xor (x y) (g x)) (k + 4) := by
  refine derThen h (fun U hU hg => ?_)
  have hy : (fun x : X n => x y) ∈ U := hU (Or.inr ⟨y,rfl⟩)
  refine Or.inr ⟨bin true (fun x : X n => x y) (fun x => !g x),Or.inr ⟨true,_,hy,_,hg,rfl⟩,
    Or.inr ⟨bin false (fun x : X n => x y) (fun x => !g x),Or.inr ⟨false,_,Or.inr hy,_,Or.inr hg,rfl⟩,
    Or.inr ⟨fun x => !(bin false (fun x : X n => x y) (fun x => !g x) x),Or.inl ⟨_,Or.inl rfl,rfl⟩,
    Or.inr ⟨bin false (bin true (fun x : X n => x y) (fun x => !g x))
        (fun x => !(bin false (fun x : X n => x y) (fun x => !g x) x)),
      Or.inr ⟨false,_,Or.inr (Or.inr (Or.inl rfl)),_,Or.inl rfl,rfl⟩,Or.inl ?_⟩⟩⟩⟩
  funext x
  cases hx : x y <;> cases hgx : g x <;> simp [bin, hx, hgx]

theorem xorExact (n s t : ℕ) (g : F n) (nc : ∃ y y' : X n, g y ≠ g y')
    (hs : ∀ r : ℕ, HasCircuitSize n g r ↔ s ≤ r)
    (ht : ∀ r : ℕ, HasCircuitSize n (fun y : X n => !(g y)) r ↔ t ≤ r) (hst : s ≠ t) (r : ℕ) :
    HasCircuitSize (n + 1)
      (fun x : X (n + 1) => xor (x (Fin.last n)) (g (fun i : Fin n => x i.castSucc))) r ↔
      min s t + 4 ≤ r := by
  constructor
  · intro hH
    by_cases h3 : r < 3
    · obtain ⟨h0,h1⟩ := xorLow n 0 g nc (hcsMono hH (by omega))
      have := (hs 0).1 h0
      have := (ht 0).1 h1
      omega
    · obtain ⟨h0,h1⟩ := xorLow n (r - 3) g nc (hcsMono hH (by omega))
      have := (hs _).1 h0
      have := (ht _).1 h1
      omega
  · intro hr
    have ncf : ∃ x x' : X (n + 1),
        (fun x : X (n + 1) => xor (x (Fin.last n)) (g (fun i : Fin n => x i.castSucc))) x ≠
        (fun x : X (n + 1) => xor (x (Fin.last n)) (g (fun i : Fin n => x i.castSucc))) x' := by
      refine ⟨fun _ => false,Function.update (fun _ => false) (Fin.last n) true,?_⟩
      simp [Function.update_of_ne, Fin.castSucc_ne_last]
    rcases le_total s t with hle | hle
    · have d := xorUp1 (Fin.last n) (derUp (origDer ((hs s).2 (le_refl s))))
      exact hcsMono (equivCan _ _ ncf (toCan (S := initial (n + 1)) d)) (by omega)
    · have d := xorUp2 (Fin.last n) (g := fun x : X (n + 1) => g (fun i : Fin n => x i.castSucc))
        (derUp (f := fun y : X n => !(g y)) (origDer ((ht t).2 (le_refl t))))
      exact hcsMono (equivCan _ _ ncf (toCan (S := initial (n + 1)) d)) (by omega)

def Mn (n : ℕ) (f : F n) (gs : List Gate) (o : ℕ) : Prop :=
  FanInTwo ⟨gs,0⟩ ∧
  (∀ A t B, gs = A ++ t :: B → ∀ i, (fun x : X n => val t (W A (List.ofFn x))) ≠
      atWire (fun x : X n => W A (List.ofFn x)) i) ∧
  (∀ A t B, gs = A ++ t :: B → ∀ c : Bool, (fun x : X n => val t (W A (List.ofFn x))) ≠ fun _ => c) ∧
  (∀ x, om gs n o x = f x)

theorem mnOf {n : ℕ} (f : F n) (ncf : ∃ x x', f x ≠ f x') (r : ℕ) (hH : HasCircuitSize n f r) :
    ∃ gs o, Mn n f gs o ∧ gs.length ≤ r := by
  classical
  have hex : ∃ k, HasCircuitSize n f k := ⟨r,hH⟩
  obtain ⟨C,hC,hsz,hev⟩ := Nat.find_spec hex
  have hmr : Nat.find hex ≤ r := Nat.find_min' hex hH
  have hfun : circuitFun n C = f := funext hev
  have hmin : IsMinimalCircuit n C := by
    refine ⟨hC,fun D hD hDf => ?_⟩
    have hD' : HasCircuitSize n f D.size :=
      ⟨D,hD,le_refl _,fun x => by
        have := congrFun hDf x
        rw [hfun] at this
        exact this⟩
    have := Nat.find_min' hex hD'
    omega
  simp only [Circuit.size] at hsz
  refine ⟨C.gates,C.output,⟨fun t ht => hC t ht,?_,?_,hev⟩,by omega⟩
  · intro A t B hd i e
    exact noFree _ C ncf hmin hfun A t B hd (fun _ _ hw => by rw [e]; exact hw i)
  · intro A t B hd c e
    exact noFree _ C ncf hmin hfun A t B hd (fun _ hc _ => by rw [e]; exact hc c)

theorem mNC {n : ℕ} {f : F n} {gs : List Gate} {o : ℕ} (h : Mn n f gs o)
    {A B : List Gate} {t : Gate} (hd : gs = A ++ t :: B) (c : Bool) :
    ∃ x, om gs n (n + A.length) x ≠ c := by
  by_contra hc
  push Not at hc
  exact h.2.2.1 A t B hd c (funext fun x => by rw [← omWire hd]; exact hc x)

theorem mHit {n : ℕ} {f : F n} {gs : List Gate} {o : ℕ} (h : Mn n f gs o)
    (i : ℕ) (hi : i < n + gs.length) (c : Bool) : ∃ x, om gs n i x = c := by
  by_cases h1 : i < n
  · refine ⟨fun _ => c,?_⟩
    have := omIn gs (⟨i,h1⟩ : Fin n) (fun _ => c)
    simpa using this
  · obtain ⟨A,t,B,hd,rfl⟩ := gateAt gs i (by omega) hi
    obtain ⟨x,hx⟩ := mNC h hd (!c)
    exact ⟨x,by cases c <;> simpa using hx⟩

theorem mCopyNo {n : ℕ} {f : F n} {gs : List Gate} {o : ℕ} (h : Mn n f gs o)
    {A B : List Gate} {t : Gate} (hd : gs = A ++ t :: B) (i0 : ℕ)
    (hv : ∀ wl : List Bool, val t wl = wl.getD i0 false) : False :=
  h.2.1 A t B hd i0 (funext fun x => by simp only [atWire]; exact hv _)

theorem mNegV {n : ℕ} {f : F n} {gs : List Gate} {o : ℕ} (h : Mn n f gs o)
    {A B : List Gate} {t : Gate} (hd : gs = A ++ t :: B) (i0 : ℕ)
    (hv : ∀ wl : List Bool, val t wl = !wl.getD i0 false) :
    i0 < n + A.length ∧ ∀ x, om gs n (n + A.length) x = !om gs n i0 x := by
  have h1 : i0 < n + A.length := by
    by_contra hc
    exact h.2.2.1 A t B hd true (funext fun x => by
      rw [hv, W_beyond _ _ _ (by simp; omega)]; rfl)
  exact ⟨h1,fun x => by rw [omWire hd, hv, omPre hd x i0 h1]⟩

theorem mBinV {n : ℕ} {f : F n} {gs : List Gate} {o : ℕ} (h : Mn n f gs o)
    {A B : List Gate} {t : Gate} (hd : gs = A ++ t :: B) (p : Bool) (i0 a : ℕ)
    (hv : ∀ wl : List Bool, val t wl = bn p (wl.getD i0 false) (wl.getD a false)) :
    i0 < n + A.length ∧ a < n + A.length ∧
      ∀ x, om gs n (n + A.length) x = bn p (om gs n i0 x) (om gs n a x) := by
  have key : ∀ i1 i2 : ℕ, (∀ wl : List Bool, val t wl = bn p (wl.getD i1 false) (wl.getD i2 false)) →
      i1 < n + A.length := by
    intro i1 i2 hv'
    by_contra hc
    cases p
    · exact h.2.1 A t B hd i2 (funext fun x => by
        simp only [atWire]
        rw [hv', W_beyond _ _ _ (by simp; omega)]; simp [bn])
    · exact h.2.2.1 A t B hd false (funext fun x => by
        rw [hv', W_beyond _ _ _ (by simp; omega)]; simp [bn])
  have h1 := key i0 a hv
  have h2 := key a i0 (fun wl => by rw [hv]; cases p <;> simp [bn, Bool.and_comm, Bool.or_comm])
  exact ⟨h1,h2,fun x => by rw [omWire hd, hv, omPre hd x i0 h1, omPre hd x a h2]⟩

theorem freeIn {n : ℕ} (gs : List Gate) (hgs : FanInTwo ⟨gs,0⟩) (z : Fin n) (b : Bool) (i : ℕ)
    (hr : rdw gs n z.val i) : Good gs n z b i := by
  obtain ⟨A,t,B,hd,rfl,ha⟩ := hr
  have := decLen hd
  exact ⟨by omega,by omega,freeRead z b hgs hd z.val ha b (fun x => by rw [omIn]; simp)⟩

theorem soleQ {n : ℕ} (gs : List Gate) (z : Fin n) (Q : ℕ → Prop) (hQz : Q z.val)
    (hQ : ∀ A t B, gs = A ++ t :: B → ¬ Q (n + A.length) → ∀ i ∈ active t, Q i → n + A.length ≤ i)
    (v : X n) : ∀ i, ¬ Q i → om gs n i v = om gs n i (flp z v) := by
  refine sens gs z Q v hQz (fun A t B hd hq hpre => ?_)
  refine val_congr t _ _ (fun i hi => ?_)
  by_cases hqi : Q i
  · have := hQ A t B hd hq i hi hqi
    rw [W_beyond _ _ _ (by simp; omega), W_beyond _ _ _ (by simp; omega)]
  · exact hpre i hqi

theorem selfUpd {n : ℕ} (v : X n) (z : Fin n) (b : Bool) (h : v z = b) : Function.update v z b = v := by
  rw [← h]
  exact Function.update_eq_self z v

theorem elim1 {n : ℕ} (f : F n) (z : Fin n) (b : Bool) (r : ℕ)
    (dep : ∃ v, f (flp z v) ≠ f v) (ncb : ∃ v v', v z = b ∧ v' z = b ∧ f v ≠ f v')
    (hH : HasCircuitSize n f r) :
    1 ≤ r ∧ Der (initial n) (fun v => f (Function.update v z b)) (r - 1) := by
  classical
  obtain ⟨C,hC,hsz,hev⟩ := hH
  have hgs : FanInTwo ⟨C.gates,0⟩ := fun t ht => hC t ht
  have hom : ∀ x, om C.gates n C.output x = f x := hev
  obtain ⟨R,hR⟩ := rdFin C.gates n z.val
  simp only [Circuit.size] at hsz
  by_cases hne : R.Nonempty
  · obtain ⟨i,hi⟩ := hne
    have hg := freeIn C.gates hgs z b i ((hR i).1 hi)
    have hsd := side C.gates z b hgs {i} (fun j hj => by
      rw [Finset.mem_singleton] at hj; subst hj; exact hg) C.output
    simp only [Finset.card_singleton] at hsd
    refine ⟨by omega,?_⟩
    have e : (fun x => om C.gates n C.output (Function.update x z b)) =
        fun v => f (Function.update v z b) := funext fun x => hom _
    rw [← e]
    exact extendD hsd.1 (fun _ e => e) (by omega)
  · exfalso
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have key : ∀ v i, i ≠ z.val → om C.gates n i v = om C.gates n i (flp z v) := fun v =>
      soleQ C.gates z (fun i => i = z.val) rfl (fun A t B hd _ i hi hq => by
        exfalso
        have : n + A.length ∈ R := (hR _).2 ⟨A,t,B,hd,rfl,hq ▸ hi⟩
        rw [hne] at this
        simp at this) v
    by_cases ho : C.output = z.val
    · obtain ⟨v,v',h1,h2,hv⟩ := ncb
      apply hv
      rw [← hom, ← hom, ho, omIn, omIn, h1, h2]
    · obtain ⟨v,hv⟩ := dep
      apply hv
      rw [← hom, ← hom]
      exact (key v _ ho).symm

theorem elim2 {n : ℕ} {f : F n} {gs : List Gate} {o : ℕ} (h : Mn n f gs o) (z : Fin n) (b : Bool)
    (dep : ∃ v, f (flp z v) ≠ f v) (ncb : ∃ v v', v z = b ∧ v' z = b ∧ f v ≠ f v') :
    (∃ Z : Finset ℕ, 2 ≤ Z.card ∧ ∀ i ∈ Z, Good gs n z b i) ∨
    ∃ A t B a, gs = A ++ t :: B ∧ (∀ i, rdw gs n z.val i → i = n + A.length) ∧ a ≠ z.val ∧
      a < n + A.length ∧ a ∈ active t ∧
      ∀ v, om gs n (n + A.length) v = bn b (v z) (om gs n a v) := by
  classical
  obtain ⟨R,hR⟩ := rdFin gs n z.val
  have hfree : ∀ i ∈ R, Good gs n z b i := fun i hi => freeIn gs h.1 z b i ((hR i).1 hi)
  have indep : ∀ (Q : ℕ → Prop), Q z.val → ¬ Q o →
      (∀ A t B, gs = A ++ t :: B → ¬ Q (n + A.length) → ∀ i ∈ active t, Q i → n + A.length ≤ i) →
      False := by
    intro Q hQz hQo hQ
    obtain ⟨v,hv⟩ := dep
    apply hv
    rw [← h.2.2.2, ← h.2.2.2]
    exact (soleQ gs z Q hQz hQ v o hQo).symm
  obtain ⟨w,w',hw1,hw2,hw⟩ := ncb
  have oz : o ≠ z.val := by
    intro ho
    apply hw
    rw [← h.2.2.2, ← h.2.2.2, ho, omIn, omIn, hw1, hw2]
  rcases Nat.lt_or_ge R.card 2 with hc | hc
  swap
  · exact Or.inl ⟨R,hc,hfree⟩
  have hc1 : R.card = 0 ∨ R.card = 1 := by omega
  rcases hc1 with hc0 | hc1
  · exfalso
    rw [Finset.card_eq_zero] at hc0
    refine indep (fun i => i = z.val) rfl oz (fun A t B hd _ i hi hq => ?_)
    exfalso
    have : n + A.length ∈ R := (hR _).2 ⟨A,t,B,hd,rfl,hq ▸ hi⟩
    rw [hc0] at this
    simp at this
  obtain ⟨i0,hi0⟩ := Finset.card_eq_one.1 hc1
  have hsole : ∀ i, rdw gs n z.val i → i = i0 := fun i hi => by
    have := (hR i).2 hi
    rw [hi0] at this
    simpa using this
  obtain ⟨A,t,B,hd,rfl,hza⟩ := (hR i0).1 (by rw [hi0]; simp)
  have hmem : t ∈ gs := by rw [hd]; simp
  have constCase : ∀ c : Bool, (∀ v, om gs n (n + A.length) (Function.update v z b) = c) →
      ∃ Z : Finset ℕ, 2 ≤ Z.card ∧ ∀ i ∈ Z, Good gs n z b i := by
    intro c hcst
    by_cases hq : ∃ q, rdw gs n (n + A.length) q ∧ q ≠ n + A.length
    · obtain ⟨q,hq,hne⟩ := hq
      refine ⟨{n + A.length, q},by rw [Finset.card_pair hne.symm],fun i hi => ?_⟩
      rw [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact hfree _ (by rw [hi0]; simp)
      · obtain ⟨A',t',B',hd',rfl,ha'⟩ := hq
        have := decLen hd'
        exact ⟨by omega,by omega,freeRead z b h.1 hd' _ ha' c hcst⟩
    · exfalso
      push Not at hq
      by_cases ho : o = n + A.length
      · apply hw
        rw [← h.2.2.2, ← h.2.2.2, ho, ← selfUpd w z b hw1, ← selfUpd w' z b hw2, hcst, hcst]
      · refine indep (fun i => i = z.val ∨ i = n + A.length) (Or.inl rfl)
          (fun e => e.elim oz ho) (fun A' t' B' hd' hQ' i hi hq' => ?_)
        rcases hq' with rfl | rfl
        · exact absurd (hsole _ ⟨A',t',B',hd',rfl,hi⟩) (fun e => hQ' (Or.inr e))
        · exact absurd (hq _ ⟨A',t',B',hd',rfl,hi⟩) (fun e => hQ' (Or.inr e))
  rcases shape t (h.1 t hmem).1 (h.1 t hmem).2 z.val hza with ⟨_,hv⟩ | ⟨_,hv⟩ | ⟨p,a,haz,haa,hact,hv⟩
  · exact (mCopyNo h hd z.val hv).elim
  · obtain ⟨_,he⟩ := mNegV h hd z.val hv
    exact Or.inl (constCase (!b) (fun v => by rw [he, omIn]; simp))
  · obtain ⟨_,ha,he⟩ := mBinV h hd p z.val a hv
    by_cases hpb : p = b
    · subst hpb
      exact Or.inr ⟨A,t,B,a,hd,hsole,haz,ha,haa,fun v => by rw [he, omIn]⟩
    · exact Or.inl (constCase b (fun v => by
        rw [he, omIn]
        cases p <;> cases b <;> simp_all [bn]))

theorem derH {n k : ℕ} {f : F n} (nc : ∃ x y, f x ≠ f y) (d : Der (initial n) f k) :
    HasCircuitSize n f k :=
  equivCan f k nc (toCan d)

theorem before {n : ℕ} (gs : List Gate) (x : Fin n) (L : ℕ)
    (hs : ∀ i, rdw gs n x.val i → i = n + L) (v : X n) (i : ℕ) (hi : i ≠ x.val) (hl : i < n + L) :
    om gs n i v = om gs n i (flp x v) := by
  refine soleQ gs x (fun j => j = x.val ∨ n + L ≤ j) (Or.inl rfl)
    (fun A t B hd hq j hj hqj => ?_) v i (fun e => e.elim hi (by omega))
  rcases hqj with rfl | hqj
  · exact absurd (hs _ ⟨A,t,B,hd,rfl,hj⟩) (fun e => hq (Or.inr (by omega)))
  · have : ¬ (n + L ≤ n + A.length) := fun e => hq (Or.inr e)
    omega

theorem absorb {n : ℕ} {f : F n} {gs : List Gate} {o : ℕ} (h : Mn n f gs o) (z : Fin n) (b : Bool)
    {A B : List Gate} {t : Gate} (a : ℕ) (hd : gs = A ++ t :: B)
    (hs : ∀ i, rdw gs n z.val i → i = n + A.length) (haz : a ≠ z.val) (ha : a < n + A.length)
    (he : ∀ v, om gs n (n + A.length) v = bn b (v z) (om gs n a v)) (oz : o ≠ z.val)
    (v : X n) (hv : om gs n a v = !b) : f (flp z v) = f v := by
  rw [← h.2.2.2, ← h.2.2.2]
  symm
  refine sens gs z (fun i => i = z.val) v rfl (fun A' t' B' hd' _ hpre => ?_) o oz
  by_cases hr : z.val ∈ active t'
  · have hl : n + A'.length = n + A.length := hs _ ⟨A',t',B',hd',rfl,hr⟩
    obtain ⟨rfl,rfl⟩ := sameGate hd' hd (by omega)
    rw [← omWire hd, ← omWire hd, he, he]
    have e2 : om gs n a (flp z v) = om gs n a v := by
      rw [← omPre hd _ a ha, ← omPre hd _ a ha]
      exact (hpre a haz).symm
    rw [e2, hv]
    cases b <;> simp [bn]
  · exact val_congr t' _ _ (fun i hi => hpre i (fun e => hr (e ▸ hi)))

theorem clash {n : ℕ} {f : F n} {gs : List Gate} {o : ℕ} (h : Mn n f gs o) (x z : Fin n)
    (hxz : x ≠ z)
    (sz : ∀ v, v x = true → f (flp z v) ≠ f v) (sx : ∀ v, v z = false → f (flp x v) ≠ f v)
    (oz : o ≠ z.val) (ox : o ≠ x.val)
    {Az Bz : List Gate} {tz : Gate} (az : ℕ) (hdz : gs = Az ++ tz :: Bz)
    (hsz : ∀ i, rdw gs n z.val i → i = n + Az.length) (hazz : az ≠ z.val)
    (haz : az < n + Az.length) (hmz : az ∈ active tz)
    (hez : ∀ v, om gs n (n + Az.length) v = bn false (v z) (om gs n az v))
    {Ax Bx : List Gate} {tx : Gate} (ax : ℕ) (hdx : gs = Ax ++ tx :: Bx)
    (hsx : ∀ i, rdw gs n x.val i → i = n + Ax.length) (haxx : ax ≠ x.val)
    (hax : ax < n + Ax.length) (hmx : ax ∈ active tx)
    (hex : ∀ v, om gs n (n + Ax.length) v = bn true (v x) (om gs n ax v)) : False := by
  have Sz : ∀ v, v x = true → om gs n az v = false := fun v hv => by
    by_contra hc
    exact sz v hv (absorb h z false az hdz hsz hazz haz hez oz v (by simpa using hc))
  have Sx : ∀ v, v z = false → om gs n ax v = true := fun v hv => by
    by_contra hc
    exact sx v hv (absorb h x true ax hdx hsx haxx hax hex ox v (by simpa using hc))
  have lz := decLen hdz
  have lx := decLen hdx
  rcases Nat.lt_trichotomy Az.length Ax.length with hlt | heq | hgt
  · have hne : az ≠ x.val := by
      rintro rfl
      have := hsx _ ⟨Az,tz,Bz,hdz,rfl,hmz⟩
      omega
    obtain ⟨v,hv⟩ := mHit h az (by omega) true
    have e := before gs x Ax.length hsx v az hne (by omega)
    by_cases hvx : v x = true
    · have := Sz v hvx
      rw [hv] at this
      exact Bool.noConfusion this
    · have := Sz (flp x v) (by simpa [flp] using hvx)
      rw [← e, hv] at this
      exact Bool.noConfusion this
  · obtain ⟨rfl,rfl⟩ := sameGate hdz hdx heq
    have e1 := hez (fun i => decide (i = z))
    have e2 := hex (fun i => decide (i = z))
    rw [e2] at e1
    simp [bn, hxz] at e1
  · have hne : ax ≠ z.val := by
      rintro rfl
      have := hsz _ ⟨Ax,tx,Bx,hdx,rfl,hmx⟩
      omega
    obtain ⟨v,hv⟩ := mHit h ax (by omega) false
    have e := before gs z Az.length hsz v ax hne (by omega)
    by_cases hvz : v z = false
    · have := Sx v hvz
      rw [hv] at this
      exact Bool.noConfusion this
    · have := Sx (flp z v) (by simpa [flp] using hvz)
      rw [← e, hv] at this
      exact Bool.noConfusion this

def pf {n : ℕ} (g : F n) (x z : Fin n) : F n := fun v => xor (g v) (v x && !(v z))

theorem pairLow {n : ℕ} (g : F n) (x z : Fin n) (hxz : x ≠ z) (nc : ∃ v v', g v ≠ g v')
    (hgx : ∀ v, g (flp x v) = g v) (hgz : ∀ v, g (flp z v) = g v) (s : ℕ)
    (hH : HasCircuitSize n (pf g x z) (s + 5)) :
    Der (initial n) g s ∧ Der (initial n) (fun v => !g v) s := by
  have fz : ∀ v, pf g x z (flp z v) = xor (g v) (v x && v z) := fun v => by
    unfold pf
    rw [hgz]
    simp [flp, Function.update_of_ne hxz]
  have fx : ∀ v, pf g x z (flp x v) = xor (g v) (!(v x) && !(v z)) := fun v => by
    unfold pf
    rw [hgx]
    simp [flp, Function.update_of_ne hxz.symm]
  have sz : ∀ v, v x = true → pf g x z (flp z v) ≠ pf g x z v := fun v hv => by
    rw [fz]
    unfold pf
    rw [hv]
    cases g v <;> cases v z <;> simp
  have sx : ∀ v, v z = false → pf g x z (flp x v) ≠ pf g x z v := fun v hv => by
    rw [fx]
    unfold pf
    rw [hv]
    cases g v <;> cases v x <;> simp
  have gx : ∀ v b, g (Function.update v x b) = g v := fun v b => fixed (fun w => hgx w) v b
  have gz : ∀ v b, g (Function.update v z b) = g v := fun v b => fixed (fun w => hgz w) v b
  obtain ⟨u1,u2,hu⟩ := nc
  have ncf : ∃ v v', pf g x z v ≠ pf g x z v' :=
    ⟨Function.update u1 x false,Function.update u2 x false,by simpa [pf, gx] using hu⟩
  obtain ⟨gs,o,hM,hlen⟩ := mnOf (pf g x z) ncf (s + 5) hH
  have depz : ∃ v, pf g x z (flp z v) ≠ pf g x z v := ⟨fun _ => true,sz _ rfl⟩
  have depx : ∃ v, pf g x z (flp x v) ≠ pf g x z v := ⟨fun _ => false,sx _ rfl⟩
  have ncz : ∃ v v', v z = false ∧ v' z = false ∧ pf g x z v ≠ pf g x z v' :=
    ⟨fun _ => false,flp x (fun _ => false),rfl,by simp [flp, Function.update_of_ne hxz.symm],
      (sx _ rfl).symm⟩
  have ncx : ∃ v v', v x = true ∧ v' x = true ∧ pf g x z v ≠ pf g x z v' :=
    ⟨fun _ => true,flp z (fun _ => true),rfl,by simp [flp, Function.update_of_ne hxz],
      (sz _ rfl).symm⟩
  have ez : (fun v => om gs n o (Function.update v z false)) = fun v => xor (v x) (g v) :=
    funext fun v => by
      rw [hM.2.2.2]
      simp [pf, gz, Function.update_of_ne hxz, Bool.xor_comm]
  have ex : (fun v => om gs n o (Function.update v x true)) =
      fun v => xor (v z) ((fun w => !g w) v) :=
    funext fun v => by
      rw [hM.2.2.2]
      simp [pf, gx, Function.update_of_ne hxz.symm, Bool.xor_comm]
  have nc1 : ∃ v v', (fun v : X n => xor (v x) (g v)) v ≠ (fun v : X n => xor (v x) (g v)) v' :=
    ⟨Function.update u1 x false,Function.update u2 x false,by simpa [gx] using hu⟩
  have nc2 : ∃ v v', (fun v : X n => xor (v z) ((fun w => !g w) v)) v ≠
      (fun v : X n => xor (v z) ((fun w => !g w) v)) v' :=
    ⟨Function.update u1 z false,Function.update u2 z false,by simpa [gz] using hu⟩
  rcases elim2 hM z false depz ncz with ⟨Z,hZ2,hZ⟩ | ⟨Az,tz,Bz,az,hdz,hsz,hazz,haz,hmz,hez⟩
  · have hsd := side gs z false hM.1 Z hZ o
    rw [ez] at hsd
    have hh := derH nc1 (extendD hsd.1 (fun _ e => e) (by omega : gs.length - Z.card ≤ s + 3))
    exact lowBoth x g ⟨u1,u2,hu⟩ hgx s hh
  rcases elim2 hM x true depx ncx with ⟨Z,hZ2,hZ⟩ | ⟨Ax,tx,Bx,ax,hdx,hsx,haxx,hax,hmx,hex⟩
  · have hsd := side gs x true hM.1 Z hZ o
    rw [ex] at hsd
    have hh := derH nc2 (extendD hsd.1 (fun _ e => e) (by omega : gs.length - Z.card ≤ s + 3))
    have hb := lowBoth z (fun w => !g w) ⟨u1,u2,by simpa using hu⟩ (fun v => by simp [hgz]) s hh
    have e : (fun v => !(fun w => !g w) v) = g := funext fun v => by simp
    rw [e] at hb
    exact ⟨hb.2,hb.1⟩
  · exfalso
    have oz : o ≠ z.val := by
      intro ho
      obtain ⟨v,v',h1,h2,hv⟩ := ncz
      apply hv
      rw [← hM.2.2.2, ← hM.2.2.2, ho, omIn, omIn, h1, h2]
    have ox : o ≠ x.val := by
      intro ho
      obtain ⟨v,v',h1,h2,hv⟩ := ncx
      apply hv
      rw [← hM.2.2.2, ← hM.2.2.2, ho, omIn, omIn, h1, h2]
    exact clash hM x z hxz sz sx oz ox az hdz hsz hazz haz hmz hez ax hdx hsx haxx hax hmx hex

def tm {n : ℕ} (P N : Finset (Fin n)) : F n :=
  fun v => decide (∀ j ∈ P, v j = true) && decide (∀ j ∈ N, v j = false)

theorem andSet {n : ℕ} (S : Set (F n)) (hS : ∀ i : Fin n, (fun v : X n => v i) ∈ S)
    (P : Finset (Fin n)) (hP : P.Nonempty) :
    Der S (fun v : X n => decide (∀ j ∈ P, v j = true)) (P.card - 1) := by
  classical
  induction hP using Finset.Nonempty.cons_induction with
  | singleton a =>
    have e : (fun v : X n => decide (∀ j ∈ ({a} : Finset (Fin n)), v j = true)) = fun v => v a :=
      funext fun v => by simp
    rw [e]
    exact direct (hS a) _
  | cons a P ha hP ih =>
    have hc : (Finset.cons a P ha).card - 1 = (P.card - 1) + 1 := by
      rw [Finset.card_cons]
      have := hP.card_pos
      omega
    rw [hc]
    refine derThen ih (fun U hU hA => Or.inr ⟨bin true (fun v : X n => v a)
      (fun v : X n => decide (∀ j ∈ P, v j = true)),Or.inr ⟨true,_,hU (hS a),_,hA,rfl⟩,Or.inl ?_⟩)
    funext v
    simp [bin]

theorem orSet {n : ℕ} (S : Set (F n)) (hS : ∀ i : Fin n, (fun v : X n => v i) ∈ S)
    (P : Finset (Fin n)) (hP : P.Nonempty) :
    Der S (fun v : X n => decide (∃ j ∈ P, v j = true)) (P.card - 1) := by
  classical
  induction hP using Finset.Nonempty.cons_induction with
  | singleton a =>
    have e : (fun v : X n => decide (∃ j ∈ ({a} : Finset (Fin n)), v j = true)) = fun v => v a :=
      funext fun v => by simp
    rw [e]
    exact direct (hS a) _
  | cons a P ha hP ih =>
    have hc : (Finset.cons a P ha).card - 1 = (P.card - 1) + 1 := by
      rw [Finset.card_cons]
      have := hP.card_pos
      omega
    rw [hc]
    refine derThen ih (fun U hU hA => Or.inr ⟨bin false (fun v : X n => v a)
      (fun v : X n => decide (∃ j ∈ P, v j = true)),Or.inr ⟨false,_,hU (hS a),_,hA,rfl⟩,Or.inl ?_⟩)
    funext v
    simp [bin]

theorem norEq {n : ℕ} (N : Finset (Fin n)) (v : X n) :
    decide (∀ j ∈ N, v j = false) = !decide (∃ j ∈ N, v j = true) := by
  by_cases h : ∃ j ∈ N, v j = true
  · have h' : ¬ ∀ j ∈ N, v j = false := fun a => by
      obtain ⟨j,hj,e⟩ := h
      rw [a j hj] at e
      exact Bool.noConfusion e
    simp only [decide_eq_true h, decide_eq_false h', Bool.not_true]
  · have h' : ∀ j ∈ N, v j = false := fun j hj => by
      cases e : v j
      · rfl
      · exact (h ⟨j,hj,e⟩).elim
    simp only [decide_eq_false h, decide_eq_true h', Bool.not_false]

theorem termDer {n : ℕ} (S : Set (F n)) (hS : ∀ i : Fin n, (fun v : X n => v i) ∈ S)
    (P N : Finset (Fin n)) (hP : P.Nonempty) (hN : N.Nonempty) :
    Der S (tm P N) (P.card + N.card) ∧ Der S (fun v => !tm P N v) (P.card + N.card) := by
  have h1 := hP.card_pos
  have h2 := hN.card_pos
  constructor
  · have d : Der S (tm P N) ((P.card - 1) + ((N.card - 1) + 2)) := by
      refine derThen (andSet S hS P hP) (fun U hU hA => derThen
        (orSet U (fun i => hU (hS i)) N hN) (fun U' hU' hO => ?_))
      refine Or.inr ⟨fun v => !decide (∃ j ∈ N, v j = true),Or.inl ⟨_,hO,rfl⟩,
        Or.inr ⟨bin true (fun v : X n => decide (∀ j ∈ P, v j = true))
          (fun v => !decide (∃ j ∈ N, v j = true)),
          Or.inr ⟨true,_,Or.inr (hU' hA),_,Or.inl rfl,rfl⟩,Or.inl ?_⟩⟩
      funext v
      simp [tm, bin, norEq]
    exact extendD d (fun _ e => e) (by omega)
  · have d : Der S (fun v => !tm P N v) ((P.card - 1) + ((N.card - 1) + 2)) := by
      refine derThen (andSet S hS P hP) (fun U hU hA => derThen
        (orSet U (fun i => hU (hS i)) N hN) (fun U' hU' hO => ?_))
      refine Or.inr ⟨fun v => !decide (∀ j ∈ P, v j = true),Or.inl ⟨_,hU' hA,rfl⟩,
        Or.inr ⟨bin false (fun v : X n => !decide (∀ j ∈ P, v j = true))
          (fun v => decide (∃ j ∈ N, v j = true)),
          Or.inr ⟨false,_,Or.inl rfl,_,Or.inr hO,rfl⟩,Or.inl ?_⟩⟩
      funext v
      simp [tm, bin, norEq]
    exact extendD d (fun _ e => e) (by omega)

theorem xor4 {α : Type} {U : Set (Fn α)} {f h : Fn α} (hf : f ∈ U) (hh : h ∈ U) :
    Der U (fun v => xor (f v) (h v)) 4 := by
  refine Or.inr ⟨bin false f h,Or.inr ⟨false,_,hf,h,hh,rfl⟩,
    Or.inr ⟨bin true f h,Or.inr ⟨true,_,Or.inr hf,h,Or.inr hh,rfl⟩,
    Or.inr ⟨fun x => !(bin true f h x),Or.inl ⟨_,Or.inl rfl,rfl⟩,
    Or.inr ⟨bin true (bin false f h) (fun x => !(bin true f h x)),
      Or.inr ⟨true,_,Or.inr (Or.inr (Or.inl rfl)),_,Or.inl rfl,rfl⟩,Or.inl ?_⟩⟩⟩⟩
  funext x
  cases hx : f x <;> cases hgx : h x <;> simp [bin, hx, hgx]

theorem termUp1 {n k : ℕ} {g : F n} (P N : Finset (Fin n)) (hP : P.Nonempty) (hN : N.Nonempty)
    (h : Der (initial n) g k) :
    Der (initial n) (fun v : X n => xor (g v) (tm P N v)) (k + (P.card + N.card + 4)) :=
  derThen h (fun U hU hg => derThen
    (termDer U (fun i => hU (Or.inr ⟨i,rfl⟩)) P N hP hN).1 (fun _ hU' hT => xor4 (hU' hg) hT))

theorem termUp2 {n k : ℕ} {g : F n} (P N : Finset (Fin n)) (hP : P.Nonempty) (hN : N.Nonempty)
    (h : Der (initial n) (fun v => !g v) k) :
    Der (initial n) (fun v : X n => xor (g v) (tm P N v)) (k + (P.card + N.card + 4)) := by
  have d := derThen h (fun U hU hg => derThen
    (termDer U (fun i => hU (Or.inr ⟨i,rfl⟩)) P N hP hN).2 (fun _ hU' hT => xor4 (hU' hg) hT))
  have e : (fun v : X n => xor ((fun v => !g v) v) ((fun v => !tm P N v) v)) =
      fun v : X n => xor (g v) (tm P N v) := funext fun v => by
    cases hg : g v <;> cases ht : tm P N v <;> simp [hg, ht]
  rw [e] at d
  exact d

theorem fillPt {n : ℕ} (g : F n) (P N : Finset (Fin n)) (hP : P.Nonempty) (hN : N.Nonempty)
    (iP : ∀ v v' : X n, (∀ i, i ∉ P → v i = v' i) → g v = g v')
    (iN : ∀ v v' : X n, (∀ i, i ∉ N → v i = v' i) → g v = g v') (c : Bool) (u : X n) :
    ∃ v : X n, (∀ i ∈ P, v i = c) ∧ (∀ i ∈ N, v i = c) ∧ g v = g u ∧ tm P N v = false := by
  classical
  refine ⟨fun i => if i ∈ P ∨ i ∈ N then c else u i,fun i hi => by simp [hi],
    fun i hi => by simp [hi],?_,?_⟩
  · have e1 : g (fun i => if i ∈ P then c else u i) = g u :=
      iP _ _ (fun i hi => by simp [hi])
    rw [← e1]
    exact iN _ _ (fun i hi => by simp [hi])
  · cases c
    · obtain ⟨j,hj⟩ := hP
      have : ¬ ∀ j ∈ P, (fun i => if i ∈ P ∨ i ∈ N then false else u i) j = true :=
        fun h => by simpa [hj] using h j hj
      simp only [tm, decide_eq_false this, Bool.false_and]
    · obtain ⟨j,hj⟩ := hN
      have : ¬ ∀ j ∈ N, (fun i => if i ∈ P ∨ i ∈ N then true else u i) j = false :=
        fun h => by simpa [hj] using h j hj
      simp only [tm, decide_eq_false this, Bool.and_false]

theorem termNC {n : ℕ} (g : F n) (P N : Finset (Fin n)) (hP : P.Nonempty) (hN : N.Nonempty)
    (nc : ∃ v v', g v ≠ g v')
    (iP : ∀ v v' : X n, (∀ i, i ∉ P → v i = v' i) → g v = g v')
    (iN : ∀ v v' : X n, (∀ i, i ∉ N → v i = v' i) → g v = g v') (c : Bool) :
    ∃ v v' : X n, ((∀ i ∈ P, v i = c) ∧ ∀ i ∈ N, v i = c) ∧ ((∀ i ∈ P, v' i = c) ∧ ∀ i ∈ N, v' i = c) ∧
      xor (g v) (tm P N v) ≠ xor (g v') (tm P N v') := by
  obtain ⟨u1,u2,hu⟩ := nc
  obtain ⟨v,a1,a2,a3,a4⟩ := fillPt g P N hP hN iP iN c u1
  obtain ⟨v',b1,b2,b3,b4⟩ := fillPt g P N hP hN iP iN c u2
  exact ⟨v,v',⟨a1,a2⟩,⟨b1,b2⟩,by rw [a3, a4, b3, b4]; simpa using hu⟩

theorem termLow {n : ℕ} (g : F n) (nc : ∃ v v', g v ≠ g v') (k : ℕ) :
    ∀ (P N : Finset (Fin n)), P.card + N.card = k + 2 → P.Nonempty → N.Nonempty → Disjoint P N →
    (∀ v v' : X n, (∀ i, i ∉ P → v i = v' i) → g v = g v') →
    (∀ v v' : X n, (∀ i, i ∉ N → v i = v' i) → g v = g v') →
    ∀ s : ℕ, HasCircuitSize n (fun v : X n => xor (g v) (tm P N v)) (s + k + 5) →
    Der (initial n) g s ∧ Der (initial n) (fun v => !g v) s := by
  classical
  induction k with
  | zero =>
    intro P N hc hP hN hd iP iN s hH
    have h1 := hP.card_pos
    have h2 := hN.card_pos
    obtain ⟨x,rfl⟩ := Finset.card_eq_one.1 (by omega : P.card = 1)
    obtain ⟨z,rfl⟩ := Finset.card_eq_one.1 (by omega : N.card = 1)
    have hxz : x ≠ z := by
      rintro rfl
      simp at hd
    have e : (fun v : X n => xor (g v) (tm {x} {z} v)) = pf g x z := funext fun v => by
      simp only [tm, pf]
      cases hx : v x <;> cases hz : v z <;> simp [hx, hz]
    rw [e] at hH
    exact pairLow g x z hxz nc
      (fun v => iP _ _ (fun i hi => by
        have : i ≠ x := by simpa using hi
        simp [flp, Function.update_of_ne this]))
      (fun v => iN _ _ (fun i hi => by
        have : i ≠ z := by simpa using hi
        simp [flp, Function.update_of_ne this])) s hH
  | succ k ih =>
    intro P N hc hP hN hd iP iN s hH
    have dj : ∀ i, i ∈ P → i ∈ N → False := fun i h1 h2 => Finset.disjoint_left.1 hd h1 h2
    by_cases hN2 : 2 ≤ N.card
    · obtain ⟨z,hz⟩ := hN
      have hzP : z ∉ P := fun h => dj z h hz
      have hN' : (N.erase z).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hz]
        omega
      have iN' : ∀ v v' : X n, (∀ i, i ∉ N.erase z → v i = v' i) → g v = g v' := fun v v' hv =>
        iN v v' (fun i hi => hv i (fun h => hi (Finset.mem_of_mem_erase h)))
      have dep : ∃ v, (fun v : X n => xor (g v) (tm P N v)) (flp z v) ≠
          (fun v : X n => xor (g v) (tm P N v)) v := by
        refine ⟨fun i => decide (i ∈ P),?_⟩
        have eg : g (flp z (fun i => decide (i ∈ P))) = g (fun i => decide (i ∈ P)) :=
          iN _ _ (fun i hi => by
            have : i ≠ z := fun e => hi (e ▸ hz)
            simp [flp, Function.update_of_ne this])
        have t1 : tm P N (fun i => decide (i ∈ P)) = true := by
          simp only [tm, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨fun j hj => by simpa using hj,fun j hj => by simpa using fun h => dj j h hj⟩
        have t2 : tm P N (flp z (fun i => decide (i ∈ P))) = false := by
          have : ¬ ∀ j ∈ N, flp z (fun i => decide (i ∈ P)) j = false :=
            fun h => by simpa [flp, hzP] using h z hz
          simp only [tm, decide_eq_false this, Bool.and_false]
        show xor _ _ ≠ xor _ _
        rw [eg, t1, t2]
        cases g (fun i => decide (i ∈ P)) <;> simp
      obtain ⟨w,w',hw1,hw2,hw⟩ := termNC g P N hP ⟨z,hz⟩ nc iP iN false
      have hr := elim1 (fun v : X n => xor (g v) (tm P N v)) z false (s + (k + 1) + 5) dep
        ⟨w,w',hw1.2 z hz,hw2.2 z hz,hw⟩ hH
      have e : (fun v => (fun v : X n => xor (g v) (tm P N v)) (Function.update v z false)) =
          fun v : X n => xor (g v) (tm P (N.erase z) v) := funext fun v => by
        have eg : g (Function.update v z false) = g v :=
          iN _ _ (fun i hi => by
            have : i ≠ z := fun e => hi (e ▸ hz)
            simp [Function.update_of_ne this])
        have e1 : (∀ j ∈ P, Function.update v z false j = true) ↔ ∀ j ∈ P, v j = true :=
          forall₂_congr fun j hj => by
            have : j ≠ z := fun e => hzP (e ▸ hj)
            rw [Function.update_of_ne this]
        have e2 : (∀ j ∈ N, Function.update v z false j = false) ↔
            ∀ j ∈ N.erase z, v j = false := by
          constructor
          · intro h j hj
            have := h j (Finset.mem_of_mem_erase hj)
            rwa [Function.update_of_ne (Finset.ne_of_mem_erase hj)] at this
          · intro h j hj
            by_cases hjz : j = z
            · subst hjz
              simp
            · rw [Function.update_of_ne hjz]
              exact h j (Finset.mem_erase.2 ⟨hjz,hj⟩)
        show xor _ _ = xor _ _
        rw [eg]
        simp only [tm, e1, e2]
      rw [e] at hr
      obtain ⟨u,u',_,_,hu⟩ := termNC g P (N.erase z) hP hN' nc iP iN' false
      have hh := derH ⟨u,u',hu⟩ hr.2
      refine ih P (N.erase z) (by rw [Finset.card_erase_of_mem hz]; omega) hP hN'
        (Finset.disjoint_left.2 fun i h1 h2 => dj i h1 (Finset.mem_of_mem_erase h2)) iP iN' s ?_
      exact hcsMono hh (by omega)
    · have hP2 : 2 ≤ P.card := by
        have := hN.card_pos
        omega
      obtain ⟨x,hx⟩ := hP
      have hxN : x ∉ N := fun h => dj x hx h
      have hP' : (P.erase x).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hx]
        omega
      have iP' : ∀ v v' : X n, (∀ i, i ∉ P.erase x → v i = v' i) → g v = g v' := fun v v' hv =>
        iP v v' (fun i hi => hv i (fun h => hi (Finset.mem_of_mem_erase h)))
      have dep : ∃ v, (fun v : X n => xor (g v) (tm P N v)) (flp x v) ≠
          (fun v : X n => xor (g v) (tm P N v)) v := by
        refine ⟨fun i => decide (i ∈ P),?_⟩
        have eg : g (flp x (fun i => decide (i ∈ P))) = g (fun i => decide (i ∈ P)) :=
          iP _ _ (fun i hi => by
            have : i ≠ x := fun e => hi (e ▸ hx)
            simp [flp, Function.update_of_ne this])
        have t1 : tm P N (fun i => decide (i ∈ P)) = true := by
          simp only [tm, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨fun j hj => by simpa using hj,fun j hj => by simpa using fun h => dj j h hj⟩
        have t2 : tm P N (flp x (fun i => decide (i ∈ P))) = false := by
          have : ¬ ∀ j ∈ P, flp x (fun i => decide (i ∈ P)) j = true :=
            fun h => by simpa [flp, hx] using h x hx
          simp only [tm, decide_eq_false this, Bool.false_and]
        show xor _ _ ≠ xor _ _
        rw [eg, t1, t2]
        cases g (fun i => decide (i ∈ P)) <;> simp
      obtain ⟨w,w',hw1,hw2,hw⟩ := termNC g P N ⟨x,hx⟩ hN nc iP iN true
      have hr := elim1 (fun v : X n => xor (g v) (tm P N v)) x true (s + (k + 1) + 5) dep
        ⟨w,w',hw1.1 x hx,hw2.1 x hx,hw⟩ hH
      have e : (fun v => (fun v : X n => xor (g v) (tm P N v)) (Function.update v x true)) =
          fun v : X n => xor (g v) (tm (P.erase x) N v) := funext fun v => by
        have eg : g (Function.update v x true) = g v :=
          iP _ _ (fun i hi => by
            have : i ≠ x := fun e => hi (e ▸ hx)
            simp [Function.update_of_ne this])
        have e1 : (∀ j ∈ N, Function.update v x true j = false) ↔ ∀ j ∈ N, v j = false :=
          forall₂_congr fun j hj => by
            have : j ≠ x := fun e => hxN (e ▸ hj)
            rw [Function.update_of_ne this]
        have e2 : (∀ j ∈ P, Function.update v x true j = true) ↔
            ∀ j ∈ P.erase x, v j = true := by
          constructor
          · intro h j hj
            have := h j (Finset.mem_of_mem_erase hj)
            rwa [Function.update_of_ne (Finset.ne_of_mem_erase hj)] at this
          · intro h j hj
            by_cases hjx : j = x
            · subst hjx
              simp
            · rw [Function.update_of_ne hjx]
              exact h j (Finset.mem_erase.2 ⟨hjx,hj⟩)
        show xor _ _ = xor _ _
        rw [eg]
        simp only [tm, e1, e2]
      rw [e] at hr
      obtain ⟨u,u',_,_,hu⟩ := termNC g (P.erase x) N hP' hN nc iP' iN true
      have hh := derH ⟨u,u',hu⟩ hr.2
      refine ih (P.erase x) N (by rw [Finset.card_erase_of_mem hx]; omega) hP' hN
        (Finset.disjoint_left.2 fun i h1 h2 => dj i (Finset.mem_of_mem_erase h1) h2) iP' iN s ?_
      exact hcsMono hh (by omega)

theorem termLowH {n : ℕ} (g : F n) (P N : Finset (Fin n)) (hP : P.Nonempty) (hN : N.Nonempty)
    (hd : Disjoint P N) (nc : ∃ v v', g v ≠ g v')
    (iP : ∀ v v' : X n, (∀ i, i ∉ P → v i = v' i) → g v = g v')
    (iN : ∀ v v' : X n, (∀ i, i ∉ N → v i = v' i) → g v = g v') (s : ℕ)
    (hH : HasCircuitSize n (fun v : X n => xor (g v) (tm P N v)) (s + P.card + N.card + 3)) :
    HasCircuitSize n g s ∧ HasCircuitSize n (fun v : X n => !(g v)) s := by
  have h1 := hP.card_pos
  have h2 := hN.card_pos
  obtain ⟨d1,d2⟩ := termLow g nc (P.card + N.card - 2) P N (by omega) hP hN hd iP iN s
    (hcsMono hH (by omega))
  obtain ⟨u,u',hu⟩ := nc
  exact ⟨derH ⟨u,u',hu⟩ d1,derH ⟨u,u',by simpa using hu⟩ d2⟩

theorem termExact {n : ℕ} (g : F n) (P N : Finset (Fin n)) (hP : P.Nonempty) (hN : N.Nonempty)
    (hd : Disjoint P N) (nc : ∃ v v', g v ≠ g v')
    (iP : ∀ v v' : X n, (∀ i, i ∉ P → v i = v' i) → g v = g v')
    (iN : ∀ v v' : X n, (∀ i, i ∉ N → v i = v' i) → g v = g v') (s t : ℕ)
    (hs : ∀ r : ℕ, HasCircuitSize n g r ↔ s ≤ r)
    (ht : ∀ r : ℕ, HasCircuitSize n (fun v : X n => !(g v)) r ↔ t ≤ r) (hst : s ≠ t) (r : ℕ) :
    HasCircuitSize n (fun v : X n => xor (g v) (tm P N v)) r ↔
      min s t + P.card + N.card + 4 ≤ r := by
  have ncf : ∃ v v', (fun v : X n => xor (g v) (tm P N v)) v ≠
      (fun v : X n => xor (g v) (tm P N v)) v' := by
    obtain ⟨v,v',_,_,h⟩ := termNC g P N hP hN nc iP iN false
    exact ⟨v,v',h⟩
  have ncn : ∃ v v', (fun v : X n => !(g v)) v ≠ (fun v : X n => !(g v)) v' := by
    obtain ⟨u,u',hu⟩ := nc
    exact ⟨u,u',by simpa using hu⟩
  have dg : Der (initial n) g s := origDer ((hs s).2 le_rfl)
  have dn : Der (initial n) (fun v => !g v) t := origDer ((ht t).2 le_rfl)
  have ts : t ≤ s + 1 := (ht (s + 1)).1 (derH ncn (derNot dg))
  have st : s ≤ t + 1 := (hs (t + 1)).1 (by
    have d := derNot dn
    have e : (fun x => !(fun v => !g v) x) = g := funext fun v => by simp
    rw [e] at d
    exact derH nc d)
  constructor
  · intro hH
    by_contra hlt
    have := termLowH g P N hP hN hd nc iP iN (max s t - 1) (hcsMono hH (by omega))
    have a := (hs _).1 this.1
    have b := (ht _).1 this.2
    omega
  · intro hr
    rcases Nat.le_total s t with h | h
    · exact hcsMono (derH ncf (termUp1 P N hP hN dg)) (by omega)
    · exact hcsMono (derH ncf (termUp2 P N hP hN dn)) (by omega)

theorem projS {n : ℕ} (y : Fin n) (r : ℕ) : HasCircuitSize n (fun v : X n => v y) r ↔ 0 ≤ r := by
  have d : Der (initial n) (fun v : X n => v y) 0 := Or.inr ⟨y,rfl⟩
  exact ⟨fun _ => Nat.zero_le _,fun _ =>
    hcsMono (derH ⟨fun _ => true,fun _ => false,by simp⟩ d) (Nat.zero_le _)⟩

theorem projT {n : ℕ} (y : Fin n) (r : ℕ) :
    HasCircuitSize n (fun v : X n => !(v y)) r ↔ 1 ≤ r := by
  constructor
  · intro h
    by_contra hc
    have h0 : r = 0 := by omega
    subst h0
    have d : Base (fun v : X n => !(v y)) := origDer h
    rcases d with ⟨b,hb⟩ | ⟨i,hi⟩
    · have e1 := congrFun hb (fun _ => true)
      have e2 := congrFun hb (fun _ => false)
      simp only [Bool.not_true, Bool.not_false] at e1 e2
      rw [← e1] at e2
      exact Bool.noConfusion e2
    · have e := congrFun hi (fun _ => false)
      simp at e
  · intro h
    have d : Der (initial n) (fun v : X n => v y) 0 := Or.inr ⟨y,rfl⟩
    exact hcsMono (derH ⟨fun _ => true,fun _ => false,by simp⟩ (derNot d)) h

theorem termFam {n : ℕ} (y : Fin n) (P N : Finset (Fin n)) (hP : P.Nonempty) (hN : N.Nonempty)
    (hd : Disjoint P N) (hyP : y ∉ P) (hyN : y ∉ N) (r : ℕ) :
    HasCircuitSize n (fun v : X n => xor (v y) (tm P N v)) r ↔ P.card + N.card + 4 ≤ r := by
  have h := termExact (fun v : X n => v y) P N hP hN hd ⟨fun _ => true,fun _ => false,by simp⟩
    (fun v v' hv => hv y hyP) (fun v v' hv => hv y hyN) 0 1 (projS y) (projT y) (by omega) r
  exact h.trans (by omega)

def bo (o : PEqualNP.ReadOnceFormula.Op) (a b : Bool) : Bool :=
  match o with
  | .and => a && b
  | .or => a || b

def nt (o : PEqualNP.ReadOnceFormula.Op) : Bool :=
  match o with
  | .and => true
  | .or => false

theorem bn1 (o : PEqualNP.ReadOnceFormula.Op) (a : Bool) : bo o a (nt o) = a := by
  cases o <;> simp [bo, nt]

theorem bn2 (o : PEqualNP.ReadOnceFormula.Op) (b : Bool) : bo o (nt o) b = b := by
  cases o <;> simp [bo, nt]

theorem boComm (o : PEqualNP.ReadOnceFormula.Op) (a b : Bool) : bo o a b = bo o b a := by
  cases o <;> simp [bo, Bool.and_comm, Bool.or_comm]

def sub1 {n : ℕ} (f : F n) (p q : Fin n) (o : PEqualNP.ReadOnceFormula.Op) : F n :=
  fun v => f (Function.update v p (bo o (v p) (v q)))

theorem stepSub {n : ℕ} (f : F n) (p q : Fin n) (hpq : q ≠ p) (o : PEqualNP.ReadOnceFormula.Op)
    (dep : ∃ w, f (Function.update w p true) ≠ f (Function.update w p false))
    (iq : ∀ v (b : Bool), f (Function.update v q b) = f v) (t : ℕ) :
    HasCircuitSize n (sub1 f p q o) t ↔ ∃ r, r + 1 ≤ t ∧ HasCircuitSize n f r := by
  obtain ⟨w,hw⟩ := dep
  have ncf : ∃ x y, f x ≠ f y := ⟨_,_,hw⟩
  have fq : ∀ v (c d : Bool),
      f (Function.update (Function.update v q c) p d) = f (Function.update v p d) := fun v c d => by
    rw [Function.update_comm hpq]
    exact iq _ _
  have key : ∀ v (b : Bool), sub1 f p q o (Function.update v q b) =
      f (Function.update v p (bo o (v p) b)) := fun v b => by
    show f (Function.update (Function.update v q b) p
      (bo o ((Function.update v q b) p) ((Function.update v q b) q))) = _
    rw [Function.update_of_ne hpq.symm, Function.update_self, fq]
  have res : ∀ v, sub1 f p q o (Function.update v q (nt o)) = f v := fun v => by
    rw [key, bn1, Function.update_eq_self]
  have val : ∀ b : Bool, sub1 f p q o (Function.update (Function.update w p (nt o)) q b) =
      f (Function.update w p b) := fun b => by
    rw [key, Function.update_self, bn2, Function.update_idem]
  have ncb : ∃ v v', v q = nt o ∧ v' q = nt o ∧ sub1 f p q o v ≠ sub1 f p q o v' :=
    ⟨Function.update (Function.update w p true) q (nt o),
      Function.update (Function.update w p false) q (nt o),by simp,by simp,by
        rw [res, res]
        exact hw⟩
  constructor
  · intro hH
    have dep1 : ∃ v, sub1 f p q o (flp q v) ≠ sub1 f p q o v := by
      refine ⟨Function.update (Function.update w p (nt o)) q true,?_⟩
      have e : flp q (Function.update (Function.update w p (nt o)) q true) =
          Function.update (Function.update w p (nt o)) q false := by
        simp [flp]
      rw [e, val, val]
      exact hw.symm
    obtain ⟨h1,d⟩ := elim1 (sub1 f p q o) q (nt o) t dep1 ncb hH
    have e : (fun v => sub1 f p q o (Function.update v q (nt o))) = f := funext res
    rw [e] at d
    exact ⟨t - 1,by omega,derH ncf d⟩
  · rintro ⟨r,hr,hH⟩
    have d := origDer hH
    obtain ⟨g',hd,he⟩ := transport
      (fun (z : X n) (x : X n) => z = Function.update x p (bo o (x p) (x q)))
      (T := insert (fun x : X n => bo o (x p) (x q)) (initial n)) d (by
        rintro v (⟨b,rfl⟩ | ⟨i,rfl⟩)
        · exact ⟨fun _ => b,Set.mem_insert_of_mem _ (Or.inl ⟨b,rfl⟩),fun _ _ _ => rfl⟩
        · by_cases hi : i = p
          · subst hi
            exact ⟨_,Set.mem_insert ..,fun z x e => by rw [e]; exact Function.update_self _ _ _⟩
          · exact ⟨fun x => x i,Set.mem_insert_of_mem _ (Or.inr ⟨i,rfl⟩),fun z x e => by
              rw [e]; exact Function.update_of_ne hi _ _⟩)
    have e : g' = sub1 f p q o := funext fun x => (he _ x rfl).symm
    rw [e] at hd
    have hop : Op (initial n) (fun x : X n => bo o (x p) (x q)) := by
      cases o
      · exact Or.inr ⟨true,fun x => x p,Or.inr ⟨p,rfl⟩,fun x => x q,Or.inr ⟨q,rfl⟩,rfl⟩
      · exact Or.inr ⟨false,fun x => x p,Or.inr ⟨p,rfl⟩,fun x => x q,Or.inr ⟨q,rfl⟩,rfl⟩
    have d1 : Der (initial n) (sub1 f p q o) (r + 1) := Or.inr ⟨_,hop,hd⟩
    obtain ⟨v,v',_,_,hv⟩ := ncb
    exact hcsMono (derH ⟨v,v',hv⟩ d1) hr

def SubOK {n : ℕ} (e : X n → Bool) (ls : List (Fin n)) : Prop :=
  ∀ (f : F n) (p : Fin n), p ∈ ls →
    (∃ w, f (Function.update w p true) ≠ f (Function.update w p false)) →
    (∀ x x' : X n, (∀ i, (i ∉ ls ∨ i = p) → x i = x' i) → f x = f x') →
    ∀ t, HasCircuitSize n (fun x => f (Function.update x p (e x))) t ↔
      ∃ r, r + (ls.length - 1) ≤ t ∧ HasCircuitSize n f r

theorem combine {n : ℕ} (o : PEqualNP.ReadOnceFormula.Op) (e1 e2 : X n → Bool)
    (l1 l2 : List (Fin n)) (h1 : SubOK e1 l1) (h2 : SubOK e2 l2)
    (c1 : ∀ x x' : X n, (∀ i ∈ l1, x i = x' i) → e1 x = e1 x')
    (k1 : ∀ (x : X n) (c : Bool), (∀ i ∈ l1, x i = c) → e1 x = c)
    (ne2 : l2 ≠ []) (dj : ∀ i, i ∈ l1 → i ∈ l2 → False)
    (f : F n) (p : Fin n) (hp : p ∈ l1)
    (dep : ∃ w, f (Function.update w p true) ≠ f (Function.update w p false))
    (ind : ∀ x x' : X n, (∀ i, (i ∉ l1 ++ l2 ∨ i = p) → x i = x' i) → f x = f x') (t : ℕ) :
    HasCircuitSize n (fun x => f (Function.update x p (bo o (e1 x) (e2 x)))) t ↔
      ∃ r, r + ((l1 ++ l2).length - 1) ≤ t ∧ HasCircuitSize n f r := by
  classical
  obtain ⟨q,hq⟩ := List.exists_mem_of_ne_nil l2 ne2
  have hqp : q ≠ p := fun e => dj p hp (e ▸ hq)
  have hq1 : q ∉ l1 := fun h => dj q h hq
  obtain ⟨w,hw⟩ := dep
  have fset : ∀ (x x' : X n) (c : Bool), (∀ i, i ∉ l1 ++ l2 → x i = x' i) →
      f (Function.update x p c) = f (Function.update x' p c) := fun x x' c h =>
    ind _ _ (fun i hi => by
      by_cases hip : i = p
      · subst hip
        simp
      · rw [Function.update_of_ne hip, Function.update_of_ne hip]
        exact h i (hi.resolve_right hip))
  have iq : ∀ v (b : Bool), f (Function.update v q b) = f v := fun v b =>
    ind _ _ (fun i hi => by
      have : i ≠ q := by
        rintro rfl
        rcases hi with hi | hi
        · exact hi (List.mem_append_right _ hq)
        · exact hqp hi
      rw [Function.update_of_ne this])
  have A : ∀ x (c : Bool), sub1 f p q o (Function.update x p c) =
      f (Function.update x p (bo o c (x q))) := fun x c => by
    show f (Function.update (Function.update x p c) p
      (bo o ((Function.update x p c) p) ((Function.update x p c) q))) = _
    rw [Function.update_self, Function.update_of_ne hqp, Function.update_idem]
  have A2 : ∀ x, sub1 f p q o (Function.update x p (e1 x)) =
      f (Function.update x p (bo o (e1 x) (x q))) := fun x => A x (e1 x)
  have B : ∀ x, sub1 f p q o (Function.update (Function.update x q (e2 x)) p
      (e1 (Function.update x q (e2 x)))) = f (Function.update x p (bo o (e1 x) (e2 x))) := fun x => by
    rw [A2, Function.update_self]
    have : e1 (Function.update x q (e2 x)) = e1 x :=
      c1 _ _ (fun i hi => Function.update_of_ne (fun e => hq1 (by rw [← e]; exact hi)) _ _)
    rw [this, Function.update_comm hqp]
    exact iq _ _
  have dep1 : ∃ w', sub1 f p q o (Function.update w' p true) ≠
      sub1 f p q o (Function.update w' p false) := by
    refine ⟨Function.update w q (nt o),?_⟩
    rw [A, A, Function.update_self, bn1, bn1, Function.update_comm hqp, Function.update_comm hqp,
      iq, iq]
    exact hw
  have ind1 : ∀ x x' : X n, (∀ i, (i ∉ l1 ∨ i = p) → x i = x' i) →
      sub1 f p q o x = sub1 f p q o x' := fun x x' h => by
    show f (Function.update x p (bo o (x p) (x q))) = f (Function.update x' p (bo o (x' p) (x' q)))
    rw [h p (Or.inr rfl), h q (Or.inl hq1)]
    exact fset _ _ _ (fun i hi => h i (Or.inl (fun hh => hi (List.mem_append_left _ hh))))
  have dep2 : ∃ w2, (fun x => sub1 f p q o (Function.update x p (e1 x))) (Function.update w2 q true) ≠
      (fun x => sub1 f p q o (Function.update x p (e1 x))) (Function.update w2 q false) := by
    refine ⟨fun i => if i ∈ l1 then nt o else w i,?_⟩
    have ev : ∀ b : Bool, sub1 f p q o (Function.update
        (Function.update (fun i => if i ∈ l1 then nt o else w i) q b) p
        (e1 (Function.update (fun i => if i ∈ l1 then nt o else w i) q b))) =
        f (Function.update w p b) := fun b => by
      rw [A2, Function.update_self]
      have : e1 (Function.update (fun i => if i ∈ l1 then nt o else w i) q b) = nt o :=
        k1 _ _ (fun i hi => by
          rw [Function.update_of_ne (fun e => hq1 (by rw [← e]; exact hi))]
          simp [hi])
      rw [this, bn2]
      exact fset _ _ _ (fun i hi => by
        have h1 : i ≠ q := fun e => hi (e ▸ List.mem_append_right _ hq)
        have h2 : i ∉ l1 := fun hh => hi (List.mem_append_left _ hh)
        rw [Function.update_of_ne h1]
        simp [h2])
    show sub1 f p q o _ ≠ sub1 f p q o _
    rw [ev, ev]
    exact hw
  have ind2 : ∀ x x' : X n, (∀ i, (i ∉ l2 ∨ i = q) → x i = x' i) →
      (fun x => sub1 f p q o (Function.update x p (e1 x))) x =
      (fun x => sub1 f p q o (Function.update x p (e1 x))) x' := fun x x' h => by
    show sub1 f p q o _ = sub1 f p q o _
    rw [A2, A2]
    have : e1 x = e1 x' := c1 _ _ (fun i hi => h i (Or.inl (fun hh => dj i hi hh)))
    rw [this, h q (Or.inr rfl)]
    exact fset _ _ _ (fun i hi => h i (Or.inl (fun hh => hi (List.mem_append_right _ hh))))
  have e : (fun x => f (Function.update x p (bo o (e1 x) (e2 x)))) =
      fun x => (fun x => sub1 f p q o (Function.update x p (e1 x))) (Function.update x q (e2 x)) :=
    funext fun x => (B x).symm
  rw [e, h2 (fun x => sub1 f p q o (Function.update x p (e1 x))) q hq dep2 ind2 t]
  have L1 := List.length_pos_of_mem hp
  have L2 := List.length_pos_of_mem hq
  rw [List.length_append]
  constructor
  · rintro ⟨r2,hr2,H2⟩
    obtain ⟨r1,hr1,H1⟩ := (h1 (sub1 f p q o) p hp dep1 ind1 r2).1 H2
    obtain ⟨r,hr,H0⟩ := (stepSub f p q hqp o ⟨w,hw⟩ iq r1).1 H1
    exact ⟨r,by omega,H0⟩
  · rintro ⟨r,hr,H0⟩
    exact ⟨r + 1 + (l1.length - 1),by omega,(h1 (sub1 f p q o) p hp dep1 ind1 _).2
      ⟨r + 1,le_refl _,(stepSub f p q hqp o ⟨w,hw⟩ iq (r + 1)).2 ⟨r,le_refl _,H0⟩⟩⟩

theorem fCongr {n : ℕ} (φ : PEqualNP.ReadOnceFormula.Formula n) (x x' : X n)
    (h : ∀ i ∈ φ.leaves, x i = x' i) : φ.eval x = φ.eval x' := by
  induction φ with
  | leaf i => exact h i (by simp [PEqualNP.ReadOnceFormula.Formula.leaves])
  | node o l r ihl ihr =>
    have hl := ihl (fun i hi => h i (by simp [PEqualNP.ReadOnceFormula.Formula.leaves, hi]))
    have hr := ihr (fun i hi => h i (by simp [PEqualNP.ReadOnceFormula.Formula.leaves, hi]))
    cases o <;> simp [PEqualNP.ReadOnceFormula.Formula.eval, hl, hr]

theorem fConst {n : ℕ} (φ : PEqualNP.ReadOnceFormula.Formula n) (x : X n) (c : Bool)
    (h : ∀ i ∈ φ.leaves, x i = c) : φ.eval x = c := by
  induction φ with
  | leaf i => exact h i (by simp [PEqualNP.ReadOnceFormula.Formula.leaves])
  | node o l r ihl ihr =>
    have hl := ihl (fun i hi => h i (by simp [PEqualNP.ReadOnceFormula.Formula.leaves, hi]))
    have hr := ihr (fun i hi => h i (by simp [PEqualNP.ReadOnceFormula.Formula.leaves, hi]))
    cases o <;> simp [PEqualNP.ReadOnceFormula.Formula.eval, hl, hr]

theorem fNe {n : ℕ} (φ : PEqualNP.ReadOnceFormula.Formula n) : φ.leaves ≠ [] := by
  induction φ with
  | leaf i => simp [PEqualNP.ReadOnceFormula.Formula.leaves]
  | node o l r ihl ihr => simp [PEqualNP.ReadOnceFormula.Formula.leaves, ihl]

theorem subF {n : ℕ} (φ : PEqualNP.ReadOnceFormula.Formula n) (hnd : φ.leaves.Nodup) :
    SubOK (fun x : X n => φ.eval x) φ.leaves := by
  induction φ with
  | leaf i =>
    intro f p hp dep ind t
    have hpi : p = i := by simpa [PEqualNP.ReadOnceFormula.Formula.leaves] using hp
    subst hpi
    have e : (fun x : X n => f (Function.update x p
        ((fun x : X n => (PEqualNP.ReadOnceFormula.Formula.leaf p).eval x) x))) = f :=
      funext fun x => by simp [PEqualNP.ReadOnceFormula.Formula.eval]
    rw [e]
    simp only [PEqualNP.ReadOnceFormula.Formula.leaves, List.length_singleton]
    exact ⟨fun h => ⟨t,by omega,h⟩,fun ⟨r,hr,h⟩ => hcsMono h (by omega)⟩
  | node o l r ihl ihr =>
    have hnd' : (l.leaves ++ r.leaves).Nodup := by
      simpa [PEqualNP.ReadOnceFormula.Formula.leaves] using hnd
    have nl := hnd'.of_append_left
    have nr := hnd'.of_append_right
    have dj : ∀ i, i ∈ l.leaves → i ∈ r.leaves → False := fun i a b =>
      (List.disjoint_of_nodup_append hnd') a b
    intro f p hp dep ind t
    have hp' : p ∈ l.leaves ++ r.leaves := by
      simpa [PEqualNP.ReadOnceFormula.Formula.leaves] using hp
    have ind0 : ∀ x x' : X n, (∀ i, (i ∉ l.leaves ++ r.leaves ∨ i = p) → x i = x' i) →
        f x = f x' := fun x x' hh => ind x x' (fun i hi => hh i (by
          simpa [PEqualNP.ReadOnceFormula.Formula.leaves] using hi))
    show HasCircuitSize n (fun x : X n => f (Function.update x p
      ((PEqualNP.ReadOnceFormula.Formula.node o l r).eval x))) t ↔
      ∃ r', r' + ((PEqualNP.ReadOnceFormula.Formula.node o l r).leaves.length - 1) ≤ t ∧
        HasCircuitSize n f r'
    have ev : (fun x : X n => f (Function.update x p
        ((PEqualNP.ReadOnceFormula.Formula.node o l r).eval x))) =
        fun x => f (Function.update x p (bo o (l.eval x) (r.eval x))) :=
      funext fun x => by cases o <;> rfl
    have el : (PEqualNP.ReadOnceFormula.Formula.node o l r).leaves.length =
        (l.leaves ++ r.leaves).length := by
      simp [PEqualNP.ReadOnceFormula.Formula.leaves]
    rw [ev, el]
    rcases List.mem_append.1 hp' with h | h
    · exact combine o _ _ l.leaves r.leaves (ihl nl) (ihr nr) (fCongr l) (fConst l) (fNe r) dj
        f p h dep ind0 t
    · have ind' : ∀ x x' : X n, (∀ i, (i ∉ r.leaves ++ l.leaves ∨ i = p) → x i = x' i) →
          f x = f x' := fun x x' hh => ind0 x x' (fun i hi => hh i (by
            simpa [List.mem_append, or_comm] using hi))
      have hc := combine o _ _ r.leaves l.leaves (ihr nr) (ihl nl) (fCongr r) (fConst r) (fNe l)
        (fun i h1 h2 => dj i h2 h1) f p h dep ind' t
      have e2 : (fun x : X n => f (Function.update x p (bo o (r.eval x) (l.eval x)))) =
          fun x => f (Function.update x p (bo o (l.eval x) (r.eval x))) :=
        funext fun x => by rw [boComm]
      have e3 : (r.leaves ++ l.leaves).length = (l.leaves ++ r.leaves).length := by
        simp [Nat.add_comm]
      rw [e2, e3] at hc
      exact hc

def lft {k n : ℕ} (p : Fin k → Fin n) (y : X k) : X n :=
  fun j => decide (∃ i, p i = j ∧ y i = true)

theorem lftAt {k n : ℕ} (p : Fin k → Fin n) (hp : Function.Injective p) (y : X k) (i : Fin k) :
    lft p y (p i) = y i := by
  cases h : y i
  · simp only [lft, decide_eq_false_iff_not]
    rintro ⟨i',e,h'⟩
    rw [hp e] at h'
    rw [h] at h'
    cases h'
  · simp only [lft, decide_eq_true_eq]
    exact ⟨i,rfl,h⟩

theorem moveIn {k n : ℕ} (p : Fin k → Fin n) (hp : Function.Injective p) (f : F k)
    (nc : ∃ y y', f y ≠ f y') (r : ℕ) :
    HasCircuitSize n (fun x : X n => f (fun i => x (p i))) r ↔ HasCircuitSize k f r := by
  have back : ∀ y : X k, (fun i => lft p y (p i)) = y := fun y => funext fun i => lftAt p hp y i
  constructor
  · intro h
    have d := origDer h
    obtain ⟨g',hd,he⟩ := transport (fun (x : X n) (y : X k) => x = lft p y)
      (T := initial k) d (by
        rintro v (⟨b,rfl⟩ | ⟨j,rfl⟩)
        · exact ⟨fun _ => b,Or.inl ⟨b,rfl⟩,fun _ _ _ => rfl⟩
        · by_cases hj : ∃ i, p i = j
          · obtain ⟨i,rfl⟩ := hj
            exact ⟨fun y => y i,Or.inr ⟨i,rfl⟩,fun x y e => by rw [e]; exact lftAt p hp y i⟩
          · refine ⟨fun _ => false,Or.inl ⟨false,rfl⟩,fun x y e => ?_⟩
            rw [e]
            simp only [lft, decide_eq_false_iff_not]
            rintro ⟨i,e',_⟩
            exact hj ⟨i,e'⟩)
    have e : g' = f := funext fun y => by
      rw [← he _ y rfl, back]
    rw [e] at hd
    exact derH nc hd
  · intro h
    have d := origDer h
    obtain ⟨g',hd,he⟩ := transport (fun (y : X k) (x : X n) => y = fun i => x (p i))
      (T := initial n) d (by
        rintro v (⟨b,rfl⟩ | ⟨i,rfl⟩)
        · exact ⟨fun _ => b,Or.inl ⟨b,rfl⟩,fun _ _ _ => rfl⟩
        · exact ⟨fun x => x (p i),Or.inr ⟨p i,rfl⟩,fun y x e => by rw [e]⟩)
    have e : g' = fun x : X n => f (fun i => x (p i)) := funext fun x => (he _ x rfl).symm
    rw [e] at hd
    obtain ⟨y,y',hy⟩ := nc
    exact derH ⟨lft p y,lft p y',by rw [back, back]; exact hy⟩ hd

def mix {k n : ℕ} (φ : Fin k → PEqualNP.ReadOnceFormula.Formula n) (p : Fin k → Fin n) (f : F k)
    (S : Finset (Fin k)) : F n :=
  fun x => f (fun i => if i ∈ S then (φ i).eval x else x (p i))

def lfm {k n : ℕ} (φ : Fin k → PEqualNP.ReadOnceFormula.Formula n) (y : X k) : X n :=
  fun j => decide (∃ i, j ∈ (φ i).leaves ∧ y i = true)

theorem lfmAt {k n : ℕ} (φ : Fin k → PEqualNP.ReadOnceFormula.Formula n)
    (dj : ∀ i j, i ≠ j → ∀ a, a ∈ (φ i).leaves → a ∉ (φ j).leaves) (y : X k) (i : Fin k)
    (j : Fin n) (hj : j ∈ (φ i).leaves) : lfm φ y j = y i := by
  cases h : y i
  · simp only [lfm, decide_eq_false_iff_not]
    rintro ⟨i',e,h'⟩
    by_cases ii : i = i'
    · subst ii
      rw [h] at h'
      cases h'
    · exact dj i i' ii j hj e
  · simp only [lfm, decide_eq_true_eq]
    exact ⟨i,hj,h⟩

theorem multi {k n : ℕ} (φ : Fin k → PEqualNP.ReadOnceFormula.Formula n) (p : Fin k → Fin n)
    (f : F k) (hnd : ∀ i, (φ i).leaves.Nodup)
    (dj : ∀ i j, i ≠ j → ∀ a, a ∈ (φ i).leaves → a ∉ (φ j).leaves)
    (hp : ∀ i, p i ∈ (φ i).leaves)
    (dep : ∀ i, ∃ y : X k, f (Function.update y i true) ≠ f (Function.update y i false))
    (S : Finset (Fin k)) : ∀ t, HasCircuitSize n (mix φ p f S) t ↔
      ∃ r, r + (∑ i ∈ S, ((φ i).leaves.length - 1)) ≤ t ∧ HasCircuitSize n (mix φ p f ∅) r := by
  induction S using Finset.induction_on with
  | empty =>
    intro t
    simp only [Finset.sum_empty, Nat.add_zero]
    exact ⟨fun h => ⟨t,le_refl _,h⟩,fun ⟨r,hr,h⟩ => hcsMono h hr⟩
  | insert a S ha ih =>
    intro t
    have pne : ∀ i, i ≠ a → p i ≠ p a := fun i hi e => dj i a hi (p i) (hp i) (e ▸ hp a)
    have evS : ∀ i, i ≠ a → ∀ (x : X n) (b : Bool),
        (φ i).eval (Function.update x (p a) b) = (φ i).eval x := fun i hi x b =>
      fCongr (φ i) _ _ (fun j hj => Function.update_of_ne
        (fun e => dj i a hi j hj (by rw [e]; exact hp a)) _ _)
    have e : mix φ p f (insert a S) =
        fun x => mix φ p f S (Function.update x (p a) ((fun x : X n => (φ a).eval x) x)) := by
      funext x
      show f _ = f _
      congr 1
      funext i
      by_cases hia : i = a
      · subst hia
        simp [ha]
      · by_cases hiS : i ∈ S
        · simp only [Finset.mem_insert, hia, hiS, or_true, ite_true]
          exact (evS i hia x _).symm
        · simp only [Finset.mem_insert, hia, hiS, or_self, ite_false]
          exact (Function.update_of_ne (pne i hia) _ _).symm
    have dep' : ∃ w, mix φ p f S (Function.update w (p a) true) ≠
        mix φ p f S (Function.update w (p a) false) := by
      obtain ⟨y,hy⟩ := dep a
      have val : ∀ b : Bool, mix φ p f S (Function.update (lfm φ y) (p a) b) =
          f (Function.update y a b) := fun b => by
        show f _ = f _
        congr 1
        funext i
        by_cases hia : i = a
        · subst hia
          simp [ha]
        · rw [Function.update_of_ne hia]
          by_cases hiS : i ∈ S
          · simp only [hiS, ite_true]
            rw [evS i hia]
            exact fConst (φ i) _ _ (fun j hj => lfmAt φ dj y i j hj)
          · simp only [hiS, ite_false]
            rw [Function.update_of_ne (pne i hia)]
            exact lfmAt φ dj y i _ (hp i)
      exact ⟨lfm φ y,by rw [val, val]; exact hy⟩
    have ind' : ∀ x x' : X n, (∀ j, (j ∉ (φ a).leaves ∨ j = p a) → x j = x' j) →
        mix φ p f S x = mix φ p f S x' := fun x x' hx => by
      show f _ = f _
      congr 1
      funext i
      by_cases hiS : i ∈ S
      · have hia : i ≠ a := fun e => ha (e ▸ hiS)
        simp only [hiS, ite_true]
        exact fCongr (φ i) _ _ (fun j hj => hx j (Or.inl (dj i a hia j hj)))
      · simp only [hiS, ite_false]
        by_cases hia : i = a
        · subst hia
          exact hx _ (Or.inr rfl)
        · exact hx _ (Or.inl (dj i a hia _ (hp i)))
    rw [e, subF (φ a) (hnd a) (mix φ p f S) (p a) (hp a) dep' ind' t, Finset.sum_insert ha]
    constructor
    · rintro ⟨r,hr,h⟩
      obtain ⟨r',hr',h'⟩ := (ih r).1 h
      exact ⟨r',by omega,h'⟩
    · rintro ⟨r,hr,h⟩
      exact ⟨r + ∑ i ∈ S, ((φ i).leaves.length - 1),by omega,(ih _).2 ⟨r,le_refl _,h⟩⟩

theorem comp {k n : ℕ} (φ : Fin k → PEqualNP.ReadOnceFormula.Formula n) (f : F k) (hk : 0 < k)
    (hnd : ∀ i, (φ i).leaves.Nodup)
    (dj : ∀ i j, i ≠ j → ∀ a, a ∈ (φ i).leaves → a ∉ (φ j).leaves)
    (dep : ∀ i, ∃ y : X k, f (Function.update y i true) ≠ f (Function.update y i false)) (t : ℕ) :
    HasCircuitSize n (fun x : X n => f (fun i => (φ i).eval x)) t ↔
      ∃ r, r + (∑ i, ((φ i).leaves.length - 1)) ≤ t ∧ HasCircuitSize k f r := by
  have hx : ∀ i, ∃ j, j ∈ (φ i).leaves := fun i => List.exists_mem_of_ne_nil _ (fNe (φ i))
  choose p hp using hx
  have inj : Function.Injective p := fun i j e => by
    by_contra hij
    exact dj i j hij (p i) (hp i) (e ▸ hp j)
  obtain ⟨y,hy⟩ := dep ⟨0,hk⟩
  have h := multi φ p f hnd dj hp dep Finset.univ t
  have e1 : mix φ p f Finset.univ = fun x : X n => f (fun i => (φ i).eval x) := by
    funext x
    simp [mix]
  have e2 : mix φ p f ∅ = fun x : X n => f (fun i => x (p i)) := by
    funext x
    simp [mix]
  rw [e1, e2] at h
  rw [h]
  constructor
  · rintro ⟨r,hr,hh⟩
    exact ⟨r,hr,(moveIn p inj f ⟨_,_,hy⟩ r).1 hh⟩
  · rintro ⟨r,hr,hh⟩
    exact ⟨r,hr,(moveIn p inj f ⟨_,_,hy⟩ r).2 hh⟩

def mx : F 3 := fun y => (y 0 && y 1) || (!(y 0) && y 2)

def pt (s a c : Bool) : X 3 := fun i => if i = 0 then s else if i = 1 then a else c

theorem nb3 {h : F 3} (h0 : ∃ v, h v ≠ v 0) (h1 : ∃ v, h v ≠ v 1) (h2 : ∃ v, h v ≠ v 2)
    (hc : ∃ v v', h v ≠ h v') : h ∉ initial 3 := by
  intro hb
  rcases hb with ⟨b,rfl⟩ | ⟨i,rfl⟩
  · obtain ⟨v,v',hv⟩ := hc
    exact hv rfl
  · fin_cases i
    · obtain ⟨v,hv⟩ := h0
      exact hv rfl
    · obtain ⟨v,hv⟩ := h1
      exact hv rfl
    · obtain ⟨v,hv⟩ := h2
      exact hv rfl

theorem der1 {h : F 3} (hn : h ∉ initial 3) {k : ℕ} (d : Der (initial 3) h k) : 1 ≤ k := by
  cases k with
  | zero => exact (hn d).elim
  | succ k => omega

theorem negNB : (fun v : X 3 => !(v 0)) ∉ initial 3 :=
  nb3 ⟨fun _ => true,by simp⟩ ⟨fun _ => true,by simp⟩ ⟨fun _ => true,by simp⟩
    ⟨fun _ => true,pt false false false,by simp [pt]⟩

theorem lbA {k : ℕ} (d : Der (initial 3) (fun v : X 3 => !(v 0) && v 2) k) : 2 ≤ k := by
  have nc : ∃ v v' : X 3, (fun v : X 3 => !(v 0) && v 2) v ≠
      (fun v : X 3 => !(v 0) && v 2) v' :=
    ⟨pt false false true,pt false false false,by simp [pt]⟩
  obtain ⟨h1,d'⟩ := elim1 (fun v : X 3 => !(v 0) && v 2) (2 : Fin 3) true k
    ⟨pt false false true,by simp [pt, flp]⟩
    ⟨pt false false true,pt true false true,by simp [pt],by simp [pt],by simp [pt]⟩ (derH nc d)
  have e : (fun v : X 3 => (fun v : X 3 => !(v 0) && v 2) (Function.update v 2 true)) =
      fun v => !(v 0) := by
    funext v
    simp
  rw [e] at d'
  have := der1 negNB d'
  omega

theorem lbC {k : ℕ} (d : Der (initial 3) (fun v : X 3 => v 1 || !(v 0)) k) : 2 ≤ k := by
  have nc : ∃ v v' : X 3, (fun v : X 3 => v 1 || !(v 0)) v ≠
      (fun v : X 3 => v 1 || !(v 0)) v' :=
    ⟨pt false false true,pt true false false,by simp [pt]⟩
  obtain ⟨h1,d'⟩ := elim1 (fun v : X 3 => v 1 || !(v 0)) (1 : Fin 3) false k
    ⟨pt true false true,by simp [pt, flp]⟩
    ⟨pt false false true,pt true false true,by simp [pt],by simp [pt],by simp [pt]⟩ (derH nc d)
  have e : (fun v : X 3 => (fun v : X 3 => v 1 || !(v 0)) (Function.update v 1 false)) =
      fun v => !(v 0) := by
    funext v
    simp
  rw [e] at d'
  have := der1 negNB d'
  omega

theorem mxLow (t : ℕ) (hH : HasCircuitSize 3 mx t) : 4 ≤ t := by
  have ncf : ∃ v v' : X 3, mx v ≠ mx v' := ⟨fun _ => true,fun _ => false,by simp [mx]⟩
  obtain ⟨gs,o,hM,hlen⟩ := mnOf mx ncf t hH
  suffices h4 : 4 ≤ gs.length by omega
  have fT : mx (fun _ => true) = true := by simp [mx]
  have eA : (fun v : X 3 => mx (Function.update v 1 false)) = fun v => !(v 0) && v 2 := by
    funext v
    simp [mx]
  have eC : (fun v : X 3 => mx (Function.update v 2 true)) = fun v => v 1 || !(v 0) := by
    funext v
    simp only [mx, Function.update_apply]
    cases v 0 <;> cases v 1 <;> simp
  have dep1 : ∃ v, mx (flp 1 v) ≠ mx v :=
    ⟨pt true true false,by simp [mx, pt, flp]⟩
  have ncb1 : ∃ v v' : X 3, v 1 = false ∧ v' 1 = false ∧ mx v ≠ mx v' :=
    ⟨pt false false true,pt false false false,by simp [pt],by simp [pt],by simp [mx, pt]⟩
  have dep2 : ∃ v, mx (flp 2 v) ≠ mx v :=
    ⟨pt false false false,by simp [mx, pt, flp]⟩
  have ncb2 : ∃ v v' : X 3, v 2 = true ∧ v' 2 = true ∧ mx v ≠ mx v' :=
    ⟨pt true true true,pt true false true,by simp [pt],by simp [pt],by simp [mx, pt]⟩
  rcases elim2 hM (1 : Fin 3) false dep1 ncb1 with ⟨Z,hZ2,hZ⟩ |
    ⟨A1,t1,B1,a1,hd1,hs1,ha1z,ha1,_,he1⟩
  · have hsd := side gs (1 : Fin 3) false hM.1 Z hZ o
    have e : (fun x : X 3 => om gs 3 o (Function.update x 1 false)) =
        fun v => !(v 0) && v 2 := by
      rw [← eA]
      funext x
      exact hM.2.2.2 _
    rw [e] at hsd
    have := lbA hsd.1
    omega
  rcases elim2 hM (2 : Fin 3) true dep2 ncb2 with ⟨Z,hZ2,hZ⟩ |
    ⟨A2,t2,B2,a2,hd2,hs2,ha2z,ha2,_,he2⟩
  · have hsd := side gs (2 : Fin 3) true hM.1 Z hZ o
    have e : (fun x : X 3 => om gs 3 o (Function.update x 2 true)) =
        fun v => v 1 || !(v 0) := by
      rw [← eC]
      funext x
      exact hM.2.2.2 _
    rw [e] at hsd
    have := lbC hsd.1
    omega
  have o1 : o ≠ (1 : Fin 3).val := by
    intro ho
    have := hM.2.2.2 (pt false true false)
    rw [ho, omIn] at this
    simp [mx, pt] at this
  have o2 : o ≠ (2 : Fin 3).val := by
    intro ho
    have := hM.2.2.2 (pt true false true)
    rw [ho, omIn] at this
    simp [mx, pt] at this
  have l1 := decLen hd1
  have l2 := decLen hd2
  have oLt : o < 3 + gs.length := by
    by_contra hc
    have := hM.2.2.2 (fun _ => true)
    rw [fT] at this
    unfold om at this
    rw [W_beyond _ _ _ (by simp; omega)] at this
    exact absurd this (by simp)
  rcases Nat.lt_trichotomy A1.length A2.length with hlt | heq | hgt
  · have hw : om gs 3 a1 (fun _ => true) = false := by
      by_contra hc
      have := absorb hM (1 : Fin 3) false a1 hd1 hs1 ha1z ha1 he1 o1 (fun _ => true)
        (by simpa using hc)
      simp [mx, flp] at this
    have ha3 : 3 ≤ a1 := by
      by_contra hc
      have hl : a1 < 3 := by omega
      have e : om gs 3 a1 (fun _ => true) = true := omIn gs (⟨a1,hl⟩ : Fin 3) (fun _ => true)
      rw [hw] at e
      exact absurd e (by simp)
    have hoGe : 3 + A2.length < o := by
      by_contra hc
      have hle : o ≤ 3 + A2.length := by omega
      rcases Nat.lt_or_eq_of_le hle with hlt2 | heq2
      · have e := before gs (2 : Fin 3) A2.length hs2 (pt false false false) o o2 hlt2
        rw [hM.2.2.2, hM.2.2.2] at e
        simp [mx, pt, flp] at e
      · have e := he2 (pt true true false)
        rw [← heq2, hM.2.2.2] at e
        simp [mx, pt, bn] at e
    omega
  · obtain ⟨rfl,rfl⟩ := sameGate hd1 hd2 heq
    have e1 := he1 (pt false true false)
    have e2 := he2 (pt false true false)
    rw [e1] at e2
    simp [pt, bn] at e2
  · have hw : om gs 3 a2 (fun _ => false) = true := by
      by_contra hc
      have := absorb hM (2 : Fin 3) true a2 hd2 hs2 ha2z ha2 he2 o2 (fun _ => false)
        (by simpa using hc)
      simp [mx, flp] at this
    have ha3 : 3 ≤ a2 := by
      by_contra hc
      have hl : a2 < 3 := by omega
      have e : om gs 3 a2 (fun _ => false) = false := omIn gs (⟨a2,hl⟩ : Fin 3) (fun _ => false)
      rw [hw] at e
      exact absurd e (by simp)
    have hoGe : 3 + A1.length < o := by
      by_contra hc
      have hle : o ≤ 3 + A1.length := by omega
      rcases Nat.lt_or_eq_of_le hle with hlt2 | heq2
      · have e := before gs (1 : Fin 3) A1.length hs1 (pt true false false) o o1 hlt2
        rw [hM.2.2.2, hM.2.2.2] at e
        simp [mx, pt, flp] at e
      · have e := he1 (pt false true false)
        rw [← heq2, hM.2.2.2] at e
        simp [mx, pt, bn] at e
    omega

theorem mxUp : HasCircuitSize 3 mx 4 := by
  have ncf : ∃ v v' : X 3, mx v ≠ mx v' := ⟨fun _ => true,fun _ => false,by simp [mx]⟩
  have h0 : (fun v : X 3 => v 0) ∈ initial 3 := Or.inr ⟨0,rfl⟩
  have h1 : (fun v : X 3 => v 1) ∈ initial 3 := Or.inr ⟨1,rfl⟩
  have h2 : (fun v : X 3 => v 2) ∈ initial 3 := Or.inr ⟨2,rfl⟩
  have e : mx = bin false (bin true (fun v : X 3 => v 0) (fun v => v 1))
      (bin true (fun v : X 3 => !(v 0)) (fun v => v 2)) := by
    funext v
    simp [bin, mx]
  refine derH ncf (Or.inr ⟨fun v => !(v 0),Or.inl ⟨_,h0,rfl⟩,
    Or.inr ⟨bin true (fun v : X 3 => v 0) (fun v => v 1),
      Or.inr ⟨true,_,Set.mem_insert_of_mem _ h0,_,Set.mem_insert_of_mem _ h1,rfl⟩,
    Or.inr ⟨bin true (fun v : X 3 => !(v 0)) (fun v => v 2),
      Or.inr ⟨true,_,Set.mem_insert_of_mem _ (Set.mem_insert _ _),_,
        Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ h2),rfl⟩,
    Or.inr ⟨bin false (bin true (fun v : X 3 => v 0) (fun v => v 1))
        (bin true (fun v : X 3 => !(v 0)) (fun v => v 2)),
      Or.inr ⟨false,_,Set.mem_insert_of_mem _ (Set.mem_insert _ _),_,Set.mem_insert _ _,rfl⟩,
      ?_⟩⟩⟩⟩)
  show mx ∈ _
  rw [e]
  exact Set.mem_insert _ _

theorem mxSize (t : ℕ) : HasCircuitSize 3 mx t ↔ 4 ≤ t :=
  ⟨mxLow t,fun h => hcsMono mxUp h⟩

def tri {n : ℕ} (A B C : PEqualNP.ReadOnceFormula.Formula n) :
    Fin 3 → PEqualNP.ReadOnceFormula.Formula n
  | 0 => A
  | 1 => B
  | 2 => C

theorem muxF {n : ℕ} (S A C : PEqualNP.ReadOnceFormula.Formula n)
    (hS : S.leaves.Nodup) (hA : A.leaves.Nodup) (hC : C.leaves.Nodup)
    (hSA : ∀ i, i ∈ S.leaves → i ∉ A.leaves) (hSC : ∀ i, i ∈ S.leaves → i ∉ C.leaves)
    (hAC : ∀ i, i ∈ A.leaves → i ∉ C.leaves) (r : ℕ) :
    HasCircuitSize n (fun x : X n =>
      (S.eval x && A.eval x) || (!(S.eval x) && C.eval x)) r ↔
      S.leaves.length + A.leaves.length + C.leaves.length + 1 ≤ r := by
  have h := comp (tri S A C) mx (by omega)
    (fun i => by fin_cases i <;> assumption)
    (fun i j hij a ha hb => by
      fin_cases i <;> fin_cases j <;> first
        | exact hij rfl
        | exact hSA a ha hb
        | exact hSA a hb ha
        | exact hSC a ha hb
        | exact hSC a hb ha
        | exact hAC a ha hb
        | exact hAC a hb ha)
    (fun i => by
      fin_cases i
      · exact ⟨fun j => decide (j = 1),by decide⟩
      · exact ⟨fun j => decide (j = 0),by decide⟩
      · exact ⟨fun _ => false,by decide⟩) r
  have e : (fun x : X n => mx (fun i => (tri S A C i).eval x)) = fun x : X n =>
      (S.eval x && A.eval x) || (!(S.eval x) && C.eval x) := rfl
  rw [e] at h
  rw [h]
  have hs : (∑ i : Fin 3, ((tri S A C i).leaves.length - 1)) =
      (S.leaves.length - 1) + (A.leaves.length - 1) + (C.leaves.length - 1) := by
    rw [Fin.sum_univ_three]
    rfl
  rw [hs]
  have lS := List.length_pos_of_ne_nil (fNe S)
  have lA := List.length_pos_of_ne_nil (fNe A)
  have lC := List.length_pos_of_ne_nil (fNe C)
  constructor
  · rintro ⟨r',hr',hh⟩
    have := (mxSize r').1 hh
    omega
  · intro hr
    exact ⟨4,by omega,(mxSize 4).2 (le_refl _)⟩

theorem core : ∀ (n : ℕ) (S A C : PEqualNP.ReadOnceFormula.Formula n), S.leaves.Nodup → A.leaves.Nodup → C.leaves.Nodup → (∀ i, i ∈ S.leaves → i ∉ A.leaves) → (∀ i, i ∈ S.leaves → i ∉ C.leaves) → (∀ i, i ∈ A.leaves → i ∉ C.leaves) → ∀ r : ℕ, (PEqualNP.MetaComplexity.HasCircuitSize n (fun x : Fin n → Bool => (S.eval x && A.eval x) || (!(S.eval x) && C.eval x)) r ↔ S.leaves.length + A.leaves.length + C.leaves.length + 1 ≤ r) := by
  intro n S A C hS hA hC hSA hSC hAC r
  exact muxF S A C hS hA hC hSA hSC hAC r

end PEqualNP.Outside.L_meta_169591

theorem PEqualNP.Outside.L_meta_169591 :
    ∀ (n : ℕ) (sel yes no : PEqualNP.ReadOnceFormula.Formula n),
  sel.leaves.Nodup → yes.leaves.Nodup → no.leaves.Nodup →
  List.Disjoint sel.leaves yes.leaves → List.Disjoint sel.leaves no.leaves → List.Disjoint yes.leaves no.leaves →
  ∀ s : ℕ,
    PEqualNP.MetaComplexity.HasCircuitSize n
      (fun x : Fin n → Bool => if sel.eval x then yes.eval x else no.eval x) s ↔
    sel.leaves.length + yes.leaves.length + no.leaves.length + 1 ≤ s := by
  intro n sel yes no h1 h2 h3 d1 d2 d3 s
  have e : ∀ p q r : Bool, (if p = true then q else r) = ((p && q) || (!p && r)) := by decide
  have e2 : (fun x : Fin n → Bool => if sel.eval x then yes.eval x else no.eval x) =
      (fun x : Fin n → Bool => (sel.eval x && yes.eval x) || (!(sel.eval x) && no.eval x)) := by
    funext x
    exact e _ _ _
  rw [e2]
  exact PEqualNP.Outside.L_meta_169591.core n sel yes no h1 h2 h3 (fun i a b => d1 a b) (fun i a b => d2 a b)
    (fun i a b => d3 a b) s
