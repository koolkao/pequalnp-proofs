import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148778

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

theorem binMono (p a b a' b' : Bool) (ha : a = true → a' = true) (hb : b = true → b' = true) :
    (if p then a && b else a || b) = true → (if p then a' && b' else a' || b') = true := by
  cases p <;> cases a <;> cases b <;> simp_all

theorem boolEq (u v : Bool) (h1 : u = true → v = true) (h2 : v = true → u = true) : u = v := by
  cases u <;> cases v <;> simp_all

theorem supp {α : Type} {S : Set (Fn α)} {f : Fn α} {k : ℕ} (h : Der S f k) :
    (∃ T : List (Fn α), (∀ u ∈ T, u ∈ S) ∧ T.length ≤ k ∧
      ∀ x x', (∀ u ∈ T, u x = u x') → f x = f x') ∨
    (∃ T : List (Fn α), (∀ u ∈ T, u ∈ S) ∧ T.length ≤ k + 1 ∧
      ∀ x x', (∀ u ∈ T, u x = true → u x' = true) → f x = true → f x' = true) := by
  classical
  have base : ∀ (S : Set (Fn α)) (j : ℕ), f ∈ S → ∃ T : List (Fn α), (∀ u ∈ T, u ∈ S) ∧
      T.length ≤ j + 1 ∧ ∀ x x', (∀ u ∈ T, u x = true → u x' = true) → f x = true → f x' = true :=
    fun S j hf => ⟨[f],by simpa using hf,by simp,fun x x' hu => hu f (by simp)⟩
  induction k generalizing S with
  | zero => exact Or.inr (base S 0 h)
  | succ k ih =>
    rcases h with hf | ⟨v,hv,ht⟩
    · exact Or.inr (base S (k + 1) hf)
    · have keep : ∀ T : List (Fn α), (∀ u ∈ T, u ∈ insert v S) → v ∉ T → ∀ u ∈ T, u ∈ S := by
        intro T hT hvT u hu
        rcases hT u hu with e | e
        · exact (hvT (e ▸ hu)).elim
        · exact e
      have flen : ∀ T : List (Fn α), v ∈ T → (T.filter (fun u => decide (u ≠ v))).length + 1 ≤ T.length := by
        intro T hvT
        have := (List.length_filter_lt_length_iff_exists (p := fun u => decide (u ≠ v)) (l := T)).2
          ⟨v,hvT,by simp⟩
        omega
      have fmem : ∀ T : List (Fn α), (∀ u ∈ T, u ∈ insert v S) →
          ∀ u ∈ T.filter (fun u => decide (u ≠ v)), u ∈ S := by
        intro T hT u hu
        obtain ⟨h1,h2⟩ := List.mem_filter.1 hu
        rcases hT u h1 with e | e
        · simp [e] at h2
        · exact e
      rcases ih ht with ⟨T,hT,hl,hP⟩ | ⟨T,hT,hl,hP⟩
      · by_cases hvT : v ∈ T
        · have hfl := flen T hvT
          rcases hv with ⟨a,ha,rfl⟩ | ⟨p,a,ha,b,hb,rfl⟩
          · refine Or.inl ⟨a :: T.filter (fun u => decide (u ≠ fun x => !a x)),?_,?_,?_⟩
            · intro u hu
              rcases List.mem_cons.1 hu with rfl | hu
              · exact ha
              · exact fmem T hT u hu
            · simp only [List.length_cons]; omega
            · intro x x' hu
              apply hP
              intro u huT
              by_cases e : u = fun x => !a x
              · rw [e]
                simp [hu a (by simp)]
              · exact hu u (List.mem_cons_of_mem _ (List.mem_filter.2 ⟨huT,by simpa using e⟩))
          · refine Or.inl ⟨a :: b :: T.filter (fun u => decide (u ≠ bin p a b)),?_,?_,?_⟩
            · intro u hu
              rcases List.mem_cons.1 hu with rfl | hu
              · exact ha
              · rcases List.mem_cons.1 hu with rfl | hu
                · exact hb
                · exact fmem T hT u hu
            · simp only [List.length_cons]; omega
            · intro x x' hu
              apply hP
              intro u huT
              by_cases e : u = bin p a b
              · rw [e]
                simp [bin, hu a (by simp), hu b (by simp)]
              · exact hu u (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_filter.2 ⟨huT,by simpa using e⟩)))
        · exact Or.inl ⟨T,keep T hT hvT,by omega,hP⟩
      · by_cases hvT : v ∈ T
        · have hfl := flen T hvT
          rcases hv with ⟨a,ha,rfl⟩ | ⟨p,a,ha,b,hb,rfl⟩
          · refine Or.inl ⟨a :: T.filter (fun u => decide (u ≠ fun x => !a x)),?_,?_,?_⟩
            · intro u hu
              rcases List.mem_cons.1 hu with rfl | hu
              · exact ha
              · exact fmem T hT u hu
            · simp only [List.length_cons]; omega
            · intro x x' hu
              have all : ∀ u ∈ T, u x = u x' := by
                intro u huT
                by_cases e : u = fun x => !a x
                · rw [e]
                  simp [hu a (by simp)]
                · exact hu u (List.mem_cons_of_mem _ (List.mem_filter.2 ⟨huT,by simpa using e⟩))
              have h1 := hP x x' (fun u hu' hx => by rw [← all u hu']; exact hx)
              have h2 := hP x' x (fun u hu' hx => by rw [all u hu']; exact hx)
              exact boolEq _ _ h1 h2
          · refine Or.inr ⟨a :: b :: T.filter (fun u => decide (u ≠ bin p a b)),?_,?_,?_⟩
            · intro u hu
              rcases List.mem_cons.1 hu with rfl | hu
              · exact ha
              · rcases List.mem_cons.1 hu with rfl | hu
                · exact hb
                · exact fmem T hT u hu
            · simp only [List.length_cons]; omega
            · intro x x' hu
              apply hP
              intro u huT
              by_cases e : u = bin p a b
              · rw [e]
                exact binMono p _ _ _ _ (hu a (by simp)) (hu b (by simp))
              · exact hu u (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_filter.2 ⟨huT,by simpa using e⟩)))
        · exact Or.inr ⟨T,keep T hT hvT,by omega,hP⟩

def Mono {n : ℕ} (f : F n) : Prop :=
  ∀ x x' : X n, (∀ i, x i = true → x' i = true) → f x = true → f x' = true

theorem essLow {n k : ℕ} {f : F n} (h : Der (initial n) f k) (A : Finset (Fin n))
    (hA : ∀ a ∈ A, ∃ x : X n, f (Function.update x a true) ≠ f (Function.update x a false)) :
    A.card ≤ k ∨ (A.card ≤ k + 1 ∧ Mono f) := by
  classical
  have count : ∀ (T : List (F n)) (j : ℕ), (∀ u ∈ T, u ∈ initial n) → T.length ≤ j →
      (∀ x x', (∀ u ∈ T, u x = u x') → f x = f x') → A.card ≤ j := by
    intro T j hT hl hP
    by_contra hlt
    have hJ : (A.filter (fun a => (fun x : X n => x a) ∈ T)).card ≤ T.length := by
      have h1 : (A.filter (fun a => (fun x : X n => x a) ∈ T)).card ≤ T.toFinset.card := by
        apply Finset.card_le_card_of_injOn (fun a => (fun x : X n => x a))
        · intro a ha
          have := (Finset.mem_filter.1 ha).2
          simpa using this
        · intro a _ b _ e
          have := congrFun e (fun i => decide (i = b))
          simpa using this
      exact h1.trans (List.toFinset_card_le T)
    have hex : ∃ a ∈ A, a ∉ A.filter (fun a => (fun x : X n => x a) ∈ T) := by
      by_contra hc
      push Not at hc
      have := Finset.card_le_card (fun a ha => hc a ha : A ⊆ _)
      omega
    obtain ⟨a,haA,haJ⟩ := hex
    have hpa : (fun x : X n => x a) ∉ T := fun hm => haJ (Finset.mem_filter.2 ⟨haA,hm⟩)
    obtain ⟨x,hx⟩ := hA a haA
    apply hx
    apply hP
    intro u hu
    rcases hT u hu with ⟨b,rfl⟩ | ⟨i,rfl⟩
    · rfl
    · have hia : i ≠ a := by
        rintro rfl
        exact hpa hu
      simp [Function.update_of_ne hia]
  rcases supp h with ⟨T,hT,hl,hP⟩ | ⟨T,hT,hl,hP⟩
  · exact Or.inl (count T k hT hl hP)
  · refine Or.inr ⟨count T (k + 1) hT hl (fun x x' hu => boolEq _ _
      (hP x x' (fun u hu' hx => by rw [← hu u hu']; exact hx))
      (hP x' x (fun u hu' hx => by rw [hu u hu']; exact hx))),?_⟩
    intro x x' hxx
    apply hP
    intro u hu
    rcases hT u hu with ⟨b,rfl⟩ | ⟨i,rfl⟩
    · exact fun e => e
    · exact hxx i

theorem monoBoth (u v : Bool) (a1 : u = true → v = true) (a2 : (!u) = true → (!v) = true) :
    u = v := by
  cases u <;> cases v <;> simp_all

theorem readOnce3 (n : ℕ) (A : Finset (Fin n)) (g : F n)
    (hA : ∀ a ∈ A, ∃ x : X n, g (Function.update x a true) ≠ g (Function.update x a false))
    (h1 : 1 ≤ A.card) (hg : HasCircuitSize n g (A.card - 1)) (r : ℕ) :
    (HasCircuitSize n g r ↔ A.card - 1 ≤ r) ∧
    (HasCircuitSize n (fun y : X n => !(g y)) r ↔ A.card ≤ r) ∧
    (HasCircuitSize (n + 1)
      (fun x : X (n + 1) => xor (x (Fin.last n)) (g (fun i : Fin n => x i.castSucc))) r ↔
      A.card + 3 ≤ r) := by
  have nc : ∃ y y' : X n, g y ≠ g y' := by
    obtain ⟨a,ha⟩ := Finset.card_pos.1 h1
    obtain ⟨x,hx⟩ := hA a ha
    exact ⟨_,_,hx⟩
  have nc2 : ∃ y y' : X n, (fun y : X n => !(g y)) y ≠ (fun y : X n => !(g y)) y' := by
    obtain ⟨z1,z2,hne⟩ := nc
    exact ⟨z1,z2,by simpa using hne⟩
  have hA2 : ∀ a ∈ A, ∃ x : X n, (fun y : X n => !(g y)) (Function.update x a true) ≠
      (fun y : X n => !(g y)) (Function.update x a false) := fun a ha => by
    obtain ⟨x,hx⟩ := hA a ha
    exact ⟨x,by simpa using hx⟩
  have mg : Mono g := by
    rcases essLow (origDer hg) A hA with h | ⟨_,h⟩
    · omega
    · exact h
  have hs : ∀ r : ℕ, HasCircuitSize n g r ↔ A.card - 1 ≤ r := fun r =>
    ⟨fun h => by rcases essLow (origDer h) A hA with h | ⟨h,_⟩ <;> omega,fun h => hcsMono hg h⟩
  have ht : ∀ r : ℕ, HasCircuitSize n (fun y : X n => !(g y)) r ↔ A.card ≤ r := by
    intro r
    constructor
    · intro h
      rcases essLow (origDer h) A hA2 with h | ⟨_,mn⟩
      · exact h
      · exfalso
        obtain ⟨z1,z2,hne⟩ := nc
        have key : ∀ z : X n, g z = g (fun _ => true) := fun z =>
          monoBoth _ _ (mg z (fun _ => true) (fun _ _ => rfl)) (mn z (fun _ => true) (fun _ _ => rfl))
        exact hne (by rw [key z1, key z2])
    · intro h
      have d := derNot (origDer hg)
      have e : A.card - 1 + 1 = A.card := by omega
      rw [e] at d
      exact hcsMono (equivCan _ _ nc2 (toCan (S := initial n) d)) h
  refine ⟨hs r,ht r,?_⟩
  have := xorExact n (A.card - 1) A.card g nc hs ht (by omega) r
  rw [this]
  omega

theorem readOnce (n : ℕ) (A : Finset (Fin n)) (g : F n)
    (hA : ∀ a ∈ A, ∃ x : X n, g (Function.update x a true) ≠ g (Function.update x a false))
    (h1 : 1 ≤ A.card) (hg : HasCircuitSize n g (A.card - 1)) (r : ℕ) :
    HasCircuitSize (n + 1)
      (fun x : X (n + 1) => xor (x (Fin.last n)) (g (fun i : Fin n => x i.castSucc))) r ↔
      A.card + 3 ≤ r :=
  (readOnce3 n A g hA h1 hg r).2.2

theorem andDer : ∀ m : ℕ,
    Der (initial (m + 1)) (fun x : X (m + 1) => decide (∀ i : Fin (m + 1), x i = true)) m
  | 0 => by
    show (fun x : X 1 => decide (∀ i : Fin 1, x i = true)) ∈ initial 1
    exact Or.inr ⟨0,funext fun x => by simp [Fin.forall_fin_one]⟩
  | m + 1 => by
    have d := appendOp (derUp (andDer m)) true (a := fun x : X (m + 2) => x (Fin.last (m + 1)))
      (Or.inr ⟨_,rfl⟩)
    convert d using 1
    funext x
    simp [bin, Fin.forall_fin_succ', and_comm]

theorem orDer : ∀ m : ℕ,
    Der (initial (m + 1)) (fun x : X (m + 1) => decide (∃ i : Fin (m + 1), x i = true)) m
  | 0 => by
    show (fun x : X 1 => decide (∃ i : Fin 1, x i = true)) ∈ initial 1
    exact Or.inr ⟨0,funext fun x => by simp [Fin.exists_fin_one]⟩
  | m + 1 => by
    have d := appendOp (derUp (orDer m)) false (a := fun x : X (m + 2) => x (Fin.last (m + 1)))
      (Or.inr ⟨_,rfl⟩)
    convert d using 1
    funext x
    simp [bin, Fin.exists_fin_succ', or_comm]

theorem andFam (m r : ℕ) (h1 : 1 ≤ m) :
    HasCircuitSize (m + 1)
      (fun x : X (m + 1) => xor (x (Fin.last m)) (decide (∀ i : Fin m, x i.castSucc = true))) r ↔
      m + 3 ≤ r := by
  obtain ⟨k,rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1,by omega⟩
  have nc : ∃ y y' : X (k + 1), (fun z : X (k + 1) => decide (∀ i : Fin (k + 1), z i = true)) y ≠
      (fun z : X (k + 1) => decide (∀ i : Fin (k + 1), z i = true)) y' :=
    ⟨fun _ => true,fun _ => false,by simp⟩
  have := readOnce (k + 1) Finset.univ (fun z : X (k + 1) => decide (∀ i : Fin (k + 1), z i = true))
    (fun a _ => ⟨fun _ => true,by
      simp only [Function.update_eq_self, ne_eq]
      simp
      exact ⟨a,by simp⟩⟩)
    (by simp) (by simpa using equivCan _ _ nc (toCan (S := initial (k + 1)) (andDer k))) r
  simpa using this

theorem orFam (m r : ℕ) (h1 : 1 ≤ m) :
    HasCircuitSize (m + 1)
      (fun x : X (m + 1) => xor (x (Fin.last m)) (decide (∃ i : Fin m, x i.castSucc = true))) r ↔
      m + 3 ≤ r := by
  obtain ⟨k,rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1,by omega⟩
  have nc : ∃ y y' : X (k + 1), (fun z : X (k + 1) => decide (∃ i : Fin (k + 1), z i = true)) y ≠
      (fun z : X (k + 1) => decide (∃ i : Fin (k + 1), z i = true)) y' :=
    ⟨fun _ => true,fun _ => false,by simp⟩
  have := readOnce (k + 1) Finset.univ (fun z : X (k + 1) => decide (∃ i : Fin (k + 1), z i = true))
    (fun a _ => ⟨fun _ => false,by
      simp only [Function.update_eq_self, ne_eq]
      simp
      exact ⟨a,by simp⟩⟩)
    (by simp) (by simpa using equivCan _ _ nc (toCan (S := initial (k + 1)) (orDer k))) r
  simpa using this

theorem fEvalConst {n : ℕ} (φ : PEqualNP.ReadOnceFormula.Formula n) (x : X n) (c : Bool)
    (h : ∀ i ∈ φ.leaves, x i = c) : φ.eval x = c := by
  induction φ with
  | leaf i => exact h i (by simp [PEqualNP.ReadOnceFormula.Formula.leaves])
  | node o l r ihl ihr =>
    have hl := ihl (fun i hi => h i (by simp [PEqualNP.ReadOnceFormula.Formula.leaves, hi]))
    have hr := ihr (fun i hi => h i (by simp [PEqualNP.ReadOnceFormula.Formula.leaves, hi]))
    cases o <;> simp [PEqualNP.ReadOnceFormula.Formula.eval, hl, hr]

theorem fEss {n : ℕ} (φ : PEqualNP.ReadOnceFormula.Formula n) (hnd : φ.leaves.Nodup) (a : Fin n)
    (ha : a ∈ φ.leaves) (z : X n) :
    ∃ x : X n, (∀ i, i ∉ φ.leaves → x i = z i) ∧ φ.eval (Function.update x a true) = true ∧
      φ.eval (Function.update x a false) = false := by
  classical
  induction φ generalizing z with
  | leaf i =>
    have e : a = i := by simpa [PEqualNP.ReadOnceFormula.Formula.leaves] using ha
    subst e
    exact ⟨z,fun _ _ => rfl,by simp [PEqualNP.ReadOnceFormula.Formula.eval],
      by simp [PEqualNP.ReadOnceFormula.Formula.eval]⟩
  | node o l r ihl ihr =>
    simp only [PEqualNP.ReadOnceFormula.Formula.leaves] at hnd ha
    have hl := (List.nodup_append.1 hnd).1
    have hr := (List.nodup_append.1 hnd).2.1
    have hdis : ∀ i ∈ l.leaves, ∀ j ∈ r.leaves, i ≠ j := (List.nodup_append.1 hnd).2.2
    have hc : ∃ c : Bool, ∀ u v : Bool, (PEqualNP.ReadOnceFormula.Formula.node o
        (PEqualNP.ReadOnceFormula.Formula.leaf (n := 2) 0)
        (PEqualNP.ReadOnceFormula.Formula.leaf 1)).eval ![u, v] = bn c u v ∧ bn c u c = u ∧ bn c c u = u := by
      cases o
      · exact ⟨true,fun u v => by cases u <;> cases v <;> simp [PEqualNP.ReadOnceFormula.Formula.eval, bn]⟩
      · exact ⟨false,fun u v => by cases u <;> cases v <;> simp [PEqualNP.ReadOnceFormula.Formula.eval, bn]⟩
    obtain ⟨c,hc⟩ := hc
    have hev : ∀ x : X n, (PEqualNP.ReadOnceFormula.Formula.node o l r).eval x = bn c (l.eval x) (r.eval x) := by
      intro x
      cases o
      · have := (hc true true).1
        have e : c = true := by simpa [PEqualNP.ReadOnceFormula.Formula.eval, bn] using (hc true false).1
        simp [PEqualNP.ReadOnceFormula.Formula.eval, bn, e]
      · have e : c = false := by simpa [PEqualNP.ReadOnceFormula.Formula.eval, bn] using (hc true false).1
        simp [PEqualNP.ReadOnceFormula.Formula.eval, bn, e]
    rcases List.mem_append.1 ha with ha | ha
    · obtain ⟨x,hx,h1,h0⟩ := ihl hl ha (fun i => if i ∈ r.leaves then c else z i)
      have hrc : ∀ b : Bool, r.eval (Function.update x a b) = c := fun b =>
        fEvalConst r _ c (fun i hi => by
          have hia : i ≠ a := fun e => hdis a ha i hi e.symm
          rw [Function.update_of_ne hia, hx i (fun hil => hdis i hil i hi rfl)]
          simp [hi])
      refine ⟨x,?_,?_,?_⟩
      · intro i hi
        have hi' : i ∉ l.leaves ∧ i ∉ r.leaves := by simpa [PEqualNP.ReadOnceFormula.Formula.leaves] using hi
        rw [hx i hi'.1]
        simp [hi'.2]
      · rw [hev, hrc, h1, (hc true true).2.1]
      · rw [hev, hrc, h0, (hc false true).2.1]
    · obtain ⟨x,hx,h1,h0⟩ := ihr hr ha (fun i => if i ∈ l.leaves then c else z i)
      have hlc : ∀ b : Bool, l.eval (Function.update x a b) = c := fun b =>
        fEvalConst l _ c (fun i hi => by
          have hia : i ≠ a := fun e => hdis i hi a ha e
          rw [Function.update_of_ne hia, hx i (fun hir => hdis i hi i hir rfl)]
          simp [hi])
      refine ⟨x,?_,?_,?_⟩
      · intro i hi
        have hi' : i ∉ l.leaves ∧ i ∉ r.leaves := by simpa [PEqualNP.ReadOnceFormula.Formula.leaves] using hi
        rw [hx i hi'.2]
        simp [hi'.1]
      · rw [hev, hlc, h1, (hc true true).2.2]
      · rw [hev, hlc, h0, (hc false true).2.2]

theorem fDer {n : ℕ} (φ : PEqualNP.ReadOnceFormula.Formula n) :
    Der (initial n) (fun x : X n => φ.eval x) (φ.leaves.length - 1) ∧ 1 ≤ φ.leaves.length := by
  induction φ with
  | leaf i => exact ⟨Or.inr ⟨i,rfl⟩,by simp [PEqualNP.ReadOnceFormula.Formula.leaves]⟩
  | node o l r ihl ihr =>
    obtain ⟨dl,nl⟩ := ihl
    obtain ⟨dr,nr⟩ := ihr
    refine ⟨?_,by simp [PEqualNP.ReadOnceFormula.Formula.leaves]; omega⟩
    have e : (PEqualNP.ReadOnceFormula.Formula.node o l r).leaves.length - 1 =
        l.leaves.length - 1 + (r.leaves.length - 1 + 1) := by
      simp [PEqualNP.ReadOnceFormula.Formula.leaves]; omega
    rw [e]
    cases o
    · have d := derThen dl (fun U hU hlU => derThen (extendD dr hU (le_refl _)) (m := 1)
        (fun U' hU' hrU' => Or.inr ⟨bin true (fun x : X n => l.eval x) (fun x : X n => r.eval x),
          Or.inr ⟨true,_,hU' hlU,_,hrU',rfl⟩,Set.mem_insert ..⟩))
      exact d
    · have d := derThen dl (fun U hU hlU => derThen (extendD dr hU (le_refl _)) (m := 1)
        (fun U' hU' hrU' => Or.inr ⟨bin false (fun x : X n => l.eval x) (fun x : X n => r.eval x),
          Or.inr ⟨false,_,hU' hlU,_,hrU',rfl⟩,Set.mem_insert ..⟩))
      exact d

theorem formulaXor (n : ℕ) (φ : PEqualNP.ReadOnceFormula.Formula n)
    (hro : PEqualNP.ReadOnceFormula.ReadOnce φ) (r : ℕ) :
    (HasCircuitSize n (fun x : X n => φ.eval x) r ↔ n - 1 ≤ r) ∧
    (HasCircuitSize n (fun x : X n => !(φ.eval x)) r ↔ n ≤ r) ∧
    (HasCircuitSize (n + 1)
      (fun x : X (n + 1) => xor (x (Fin.last n)) (φ.eval (fun i : Fin n => x i.castSucc))) r ↔
      n + 3 ≤ r) := by
  have hnd : φ.leaves.Nodup := List.nodup_iff_count_le_one.2 (fun i => by rw [hro i])
  have hall : ∀ i : Fin n, i ∈ φ.leaves := fun i => List.count_pos_iff.1 (by rw [hro i]; omega)
  have hlen : φ.leaves.length = n := by
    have h1 := List.toFinset_card_of_nodup hnd
    have h2 : φ.leaves.toFinset = Finset.univ := Finset.eq_univ_iff_forall.2 (fun i => by simpa using hall i)
    rw [h2] at h1
    simpa using h1.symm
  obtain ⟨d,hpos⟩ := fDer φ
  rw [hlen] at d hpos
  have ess : ∀ a ∈ (Finset.univ : Finset (Fin n)), ∃ x : X n,
      (fun x : X n => φ.eval x) (Function.update x a true) ≠
      (fun x : X n => φ.eval x) (Function.update x a false) := fun a _ => by
    obtain ⟨x,_,h1,h0⟩ := fEss φ hnd a (hall a) (fun _ => false)
    exact ⟨x,by simp [h1, h0]⟩
  have nc : ∃ y y' : X n, (fun x : X n => φ.eval x) y ≠ (fun x : X n => φ.eval x) y' := by
    obtain ⟨x,hx⟩ := ess ⟨0,hpos⟩ (Finset.mem_univ _)
    exact ⟨_,_,hx⟩
  have := readOnce3 n Finset.univ (fun x : X n => φ.eval x) ess (by simpa using hpos)
    (by simpa using equivCan _ _ nc (toCan (S := initial n) d)) r
  simpa using this

theorem core : ∀ (n : ℕ) (φ : PEqualNP.ReadOnceFormula.Formula n), PEqualNP.ReadOnceFormula.ReadOnce φ → ∀ r : ℕ, (PEqualNP.MetaComplexity.HasCircuitSize n (fun x : Fin n → Bool => φ.eval x) r ↔ n - 1 ≤ r) ∧ (PEqualNP.MetaComplexity.HasCircuitSize n (fun x : Fin n → Bool => !(φ.eval x)) r ↔ n ≤ r) ∧ (PEqualNP.MetaComplexity.HasCircuitSize (n + 1) (fun x : Fin (n + 1) → Bool => xor (x (Fin.last n)) (φ.eval (fun i : Fin n => x i.castSucc))) r ↔ n + 3 ≤ r) := by
  intro n φ hro r
  exact formulaXor n φ hro r

end PEqualNP.Outside.L_meta_148778

theorem PEqualNP.Outside.L_meta_148778 :
    ∀ (n : ℕ) (φ : PEqualNP.ReadOnceFormula.Formula n), PEqualNP.ReadOnceFormula.ReadOnce φ →
  ∀ r : ℕ,
    (PEqualNP.MetaComplexity.HasCircuitSize n (fun x : Fin n → Bool => φ.eval x) r ↔ n - 1 ≤ r) ∧
    (PEqualNP.MetaComplexity.HasCircuitSize n (fun x : Fin n → Bool => !(φ.eval x)) r ↔ n ≤ r) ∧
    (PEqualNP.MetaComplexity.HasCircuitSize (n + 1)
        (fun x : Fin (n + 1) → Bool => xor (x (Fin.last n)) (φ.eval (fun i : Fin n => x i.castSucc))) r ↔ n + 3 ≤ r) := by
  exact PEqualNP.Outside.L_meta_148778.core
