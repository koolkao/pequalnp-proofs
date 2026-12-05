import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148375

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

theorem splitFacts {n : ℕ} (p v : Fin n) (f : F n) (pb : Bool) (pv : p ≠ v)
    (hv : ∀ x, f (Function.update x v (!(x v))) = f x) :
    (∀ x : X n, f (Function.update (Function.update x v pb) p
        (bin pb (fun x : X n => x p) (fun x : X n => x v) (Function.update x v pb))) = f x) ∧
    (∀ (x : X n) (b : Bool), f (Function.update (Function.update (Function.update x p (!pb)) v b) p
        (bin pb (fun x : X n => x p) (fun x : X n => x v)
          (Function.update (Function.update x p (!pb)) v b))) = f (Function.update x p (!pb))) ∧
    (∀ x : X n, f (Function.update (Function.update (Function.update x p pb) v (!pb)) p
        (bin pb (fun x : X n => x p) (fun x : X n => x v)
          (Function.update (Function.update x p pb) v (!pb)))) = f (Function.update x p (!pb))) := by
  have vp : v ≠ p := fun e => pv e.symm
  refine ⟨?_,?_,?_⟩
  · intro x
    have e : Function.update (Function.update x v pb) p
        (bin pb (fun x : X n => x p) (fun x : X n => x v) (Function.update x v pb)) =
        Function.update x v pb := by
      funext i
      by_cases hi : i = p
      · subst hi
        cases pb <;> simp [bin, Function.update_of_ne pv]
      · simp [Function.update_of_ne hi]
    rw [e]
    exact fixed hv x pb
  · intro x b
    have e : Function.update (Function.update (Function.update x p (!pb)) v b) p
        (bin pb (fun x : X n => x p) (fun x : X n => x v)
          (Function.update (Function.update x p (!pb)) v b)) =
        Function.update (Function.update x p (!pb)) v b := by
      funext i
      by_cases hi : i = p
      · subst hi
        cases pb <;> simp [bin, Function.update_of_ne pv]
      · simp [Function.update_of_ne hi]
    rw [e]
    exact fixed hv _ b
  · intro x
    have e : Function.update (Function.update (Function.update x p pb) v (!pb)) p
        (bin pb (fun x : X n => x p) (fun x : X n => x v)
          (Function.update (Function.update x p pb) v (!pb))) =
        Function.update (Function.update x p (!pb)) v (!pb) := by
      funext i
      by_cases hi : i = p
      · subst hi
        cases pb <;> simp [bin, Function.update_of_ne pv]
      · by_cases hi2 : i = v
        · subst hi2
          simp [Function.update_of_ne hi]
        · simp [Function.update_of_ne hi, Function.update_of_ne hi2]
    rw [e]
    exact fixed hv _ (!pb)

theorem splitCore {n : ℕ} (p v : Fin n) (f : F n) (s : ℕ) (pb : Bool)
    (dep : ∃ x, f (Function.update x p true) ≠ f (Function.update x p false))
    (hv : ∀ x, f (Function.update x v (!(x v))) = f x) :
    HasCircuitSize n (fun x : X n => f (Function.update x p
      (bin pb (fun x : X n => x p) (fun x : X n => x v) x))) (s + 1) ↔ HasCircuitSize n f s := by
  obtain ⟨x0,hx0⟩ := dep
  have pv : p ≠ v := by
    intro e
    subst e
    exact hx0 ((fixed hv x0 true).trans (fixed hv x0 false).symm)
  have dep' : f (Function.update x0 p pb) ≠ f (Function.update x0 p (!pb)) := by
    cases pb
    · exact fun e => hx0 e.symm
    · exact hx0
  obtain ⟨E1,E3,E2⟩ := splitFacts p v f pb pv hv
  have nc : ∃ x x', f x ≠ f x' := ⟨_,_,dep'⟩
  have ncf : ∃ x x', (fun x : X n => f (Function.update x p
      (bin pb (fun x : X n => x p) (fun x : X n => x v) x))) x ≠
      (fun x : X n => f (Function.update x p
      (bin pb (fun x : X n => x p) (fun x : X n => x v) x))) x' := by
    refine ⟨Function.update (Function.update x0 p pb) v pb,
      Function.update (Function.update x0 p pb) v (!pb),?_⟩
    show f _ ≠ f _
    rw [E1, E2]
    exact dep'
  constructor
  · rintro ⟨C,hC,hsz,hev⟩
    apply equivCan f s nc
    apply toCan (S := initial n)
    have hev' : ∀ x : X n, (W C.gates (List.ofFn x)).getD C.output false =
        f (Function.update x p (bin pb (fun x : X n => x p) (fun x : X n => x v) x)) := hev
    have key : ∀ x, f x = (W C.gates (List.ofFn (Function.update x v pb))).getD C.output false := by
      intro x
      rw [hev']
      exact (E1 x).symm
    by_cases h0 : C.gates.countP (fun t => (active t).contains v.val) = 0
    · exfalso
      by_cases ho : C.output = v.val
      · have e : ∀ x : X n, f (Function.update x p
            (bin pb (fun x : X n => x p) (fun x : X n => x v) x)) = x v := fun x => by
          rw [← hev', ho, W_input _ _ _ (by simp), ofFn_getD]
          simp
        have h1 := e (Function.update (Function.update x0 p (!pb)) v true)
        have h2 := e (Function.update (Function.update x0 p (!pb)) v false)
        rw [E3] at h1 h2
        simp at h1 h2
        rw [h1] at h2
        exact Bool.noConfusion h2
      · have e : ∀ (x : X n) (b : Bool), f (Function.update (Function.update x v b) p
            (bin pb (fun x : X n => x p) (fun x : X n => x v) (Function.update x v b))) =
            f (Function.update x p (bin pb (fun x : X n => x p) (fun x : X n => x v) x)) := fun x b => by
          rw [← hev', ← hev']
          exact indY v C.gates x b h0 C.output ho
        have h1 := e (Function.update x0 p pb) pb
        have h2 := e (Function.update x0 p pb) (!pb)
        rw [E1] at h1
        rw [E2] at h2
        exact dep' (h1.trans h2.symm)
    · have hle := List.countP_le_length (p := fun t => (active t).contains v.val) (l := C.gates)
      have hR := simK (α := X n) (fun i => i = v.val) (fun t => (active t).contains v.val)
        (fun t ht => ⟨v.val,by simpa using ht,rfl⟩) C.gates hC
        (fun x => List.ofFn (Function.update x v pb)) n (by simp) (initial n) (fun U => f ∈ U)
        (fun b => Or.inl ⟨b,rfl⟩)
        (by
          intro i
          by_cases hi : i < n
          · by_cases hiy : (⟨i,hi⟩ : Fin n) = v
            · exact Or.inl ⟨pb,funext fun x => by simp [atWire, hi, hiy]⟩
            · exact Or.inr ⟨⟨i,hi⟩,funext fun x => by simp [atWire, hi, Function.update_of_ne hiy]⟩
          · exact Or.inl ⟨false,funext fun x => by simp [atWire, hi]⟩)
        (by
          rintro i rfl
          exact ⟨v.2,pb,funext fun x => by simp [atWire]⟩)
        (fun U _ hU => by
          convert hU C.output using 1
          funext x
          exact key x)
      simp only [Circuit.size] at hsz
      exact extendD (derR hR) (fun _ e => e) (by omega)
  · intro hh
    have d := origDer hh
    obtain ⟨g,dg,eg⟩ := transport (fun a b : X n => a = Function.update b p
        (bin pb (fun x : X n => x p) (fun x : X n => x v) b))
      (T := insert (bin pb (fun x : X n => x p) (fun x : X n => x v)) (initial n)) d (by
        rintro w (⟨b,rfl⟩ | ⟨i,rfl⟩)
        · exact ⟨fun _ => b,Set.mem_insert_of_mem _ (Or.inl ⟨b,rfl⟩),fun _ _ _ => rfl⟩
        · by_cases hi : i = p
          · refine ⟨_,Set.mem_insert _ _,?_⟩
            rintro a b rfl
            simp [hi]
          · refine ⟨fun x => x i,Set.mem_insert_of_mem _ (Or.inr ⟨i,rfl⟩),?_⟩
            rintro a b rfl
            simp [Function.update_of_ne hi])
    have e : g = (fun x : X n => f (Function.update x p
        (bin pb (fun x : X n => x p) (fun x : X n => x v) x))) := by
      funext b
      rw [← eg _ b rfl]
    rw [e] at dg
    have d2 : Der (initial n) (fun x : X n => f (Function.update x p
        (bin pb (fun x : X n => x p) (fun x : X n => x v) x))) (s + 1) :=
      Or.inr ⟨_,Or.inr ⟨pb,_,Or.inr ⟨p,rfl⟩,_,Or.inr ⟨v,rfl⟩,rfl⟩,dg⟩
    exact equivCan _ (s + 1) ncf (toCan d2)

theorem splitLow {n : ℕ} (p v : Fin n) (f : F n) (pb : Bool)
    (dep : ∃ x, f (Function.update x p true) ≠ f (Function.update x p false))
    (hv : ∀ x, f (Function.update x v (!(x v))) = f x) (t : ℕ)
    (h : HasCircuitSize n (fun x : X n => f (Function.update x p
      (bin pb (fun x : X n => x p) (fun x : X n => x v) x))) t) :
    ∃ r, r + 1 ≤ t ∧ HasCircuitSize n f r := by
  cases t with
  | succ r => exact ⟨r,le_refl _,(splitCore p v f r pb dep hv).1 h⟩
  | zero =>
    exfalso
    obtain ⟨x0,hx0⟩ := dep
    have pv : p ≠ v := by
      intro e
      subst e
      exact hx0 ((fixed hv x0 true).trans (fixed hv x0 false).symm)
    have dep' : f (Function.update x0 p pb) ≠ f (Function.update x0 p (!pb)) := by
      cases pb
      · exact fun e => hx0 e.symm
      · exact hx0
    obtain ⟨E1,E3,E2⟩ := splitFacts p v f pb pv hv
    have d : Base (fun x : X n => f (Function.update x p
      (bin pb (fun x : X n => x p) (fun x : X n => x v) x))) := origDer h
    rcases d with ⟨b,hb⟩ | ⟨i,hi⟩
    · have h1 := congrFun hb (Function.update (Function.update x0 p pb) v pb)
      have h2 := congrFun hb (Function.update (Function.update x0 p pb) v (!pb))
      beta_reduce at h1 h2
      rw [E1] at h1
      rw [E2] at h2
      exact dep' (h1.trans h2.symm)
    · by_cases hiv : i = v
      · subst hiv
        have h1 := congrFun hi (Function.update (Function.update x0 p (!pb)) i true)
        have h2 := congrFun hi (Function.update (Function.update x0 p (!pb)) i false)
        beta_reduce at h1 h2
        rw [E3] at h1 h2
        simp at h1 h2
        rw [h1] at h2
        exact Bool.noConfusion h2
      · have h1 := congrFun hi (Function.update (Function.update x0 p pb) v pb)
        have h2 := congrFun hi (Function.update (Function.update x0 p pb) v (!pb))
        beta_reduce at h1 h2
        rw [E1] at h1
        rw [E2] at h2
        rw [Function.update_of_ne hiv] at h1 h2
        exact dep' (h1.trans h2.symm)

theorem splitOr {n : ℕ} (p v : Fin n) (f : F n) (s : ℕ)
    (dep : ∃ x, f (Function.update x p true) ≠ f (Function.update x p false))
    (hv : ∀ x, f (Function.update x v (!(x v))) = f x) :
    HasCircuitSize n (fun x : X n => f (Function.update x p (x p || x v))) (s + 1) ↔
      HasCircuitSize n f s := by
  have h := splitCore p v f s false dep hv
  have e : (fun x : X n => f (Function.update x p
      (bin false (fun x : X n => x p) (fun x : X n => x v) x))) =
      (fun x : X n => f (Function.update x p (x p || x v))) := by
    funext x
    simp [bin]
  rw [e] at h
  exact h

theorem splitOrX {n : ℕ} (p v : Fin n) (f : F n)
    (dep : ∃ x, f (Function.update x p true) ≠ f (Function.update x p false))
    (hv : ∀ x, f (Function.update x v (!(x v))) = f x) (t : ℕ) :
    HasCircuitSize n (fun x : X n => f (Function.update x p (x p || x v))) t ↔
      ∃ r, r + 1 ≤ t ∧ HasCircuitSize n f r := by
  constructor
  · intro h
    have e : (fun x : X n => f (Function.update x p (x p || x v))) =
        (fun x : X n => f (Function.update x p
        (bin false (fun x : X n => x p) (fun x : X n => x v) x))) := by
      funext x
      simp [bin]
    rw [e] at h
    exact splitLow p v f false dep hv t h
  · rintro ⟨r,hle,hf⟩
    exact hcsMono ((splitOr p v f r dep hv).2 hf) hle

theorem splitManyD {n : ℕ} (p : Fin n) (S : Finset (Fin n)) : ∀ (f : F n),
    (∃ x, f (Function.update x p true) ≠ f (Function.update x p false)) →
    (∀ y ∈ S, ∀ x, f (Function.update x y (!(x y))) = f x) →
    ∀ t : ℕ, (HasCircuitSize n (fun x : X n => f (Function.update x p
      (x p || decide (∃ j ∈ S, x j = true)))) t ↔
      ∃ r, r + S.card ≤ t ∧ HasCircuitSize n f r) := by
  induction S using Finset.induction_on with
  | empty =>
    intro f _ _ t
    have e : (fun x : X n => f (Function.update x p
        (x p || decide (∃ j ∈ (∅ : Finset (Fin n)), x j = true)))) = f := by
      funext x
      simp
    rw [e]
    constructor
    · intro h
      exact ⟨t,by simp,h⟩
    · rintro ⟨r,hle,hf⟩
      exact hcsMono hf (by simpa using hle)
  | insert a S ha ih =>
    intro f dep hy t
    have hya : ∀ x, f (Function.update x a (!(x a))) = f x := hy a (Finset.mem_insert_self a S)
    obtain ⟨x0,hx0⟩ := dep
    have pa : p ≠ a := by
      intro e
      subst e
      exact hx0 ((fixed hya x0 true).trans (fixed hya x0 false).symm)
    have ap : a ≠ p := fun e => pa e.symm
    have dep' : ∃ x, (fun x : X n => f (Function.update x p (x p || x a))) (Function.update x p true) ≠
        (fun x : X n => f (Function.update x p (x p || x a))) (Function.update x p false) := by
      refine ⟨Function.update x0 a false,?_⟩
      have e : ∀ b : Bool, f (Function.update (Function.update (Function.update x0 a false) p b) p
          ((Function.update (Function.update x0 a false) p b) p ||
            (Function.update (Function.update x0 a false) p b) a)) = f (Function.update x0 p b) := by
        intro b
        have e1 : Function.update (Function.update (Function.update x0 a false) p b) p
          ((Function.update (Function.update x0 a false) p b) p ||
            (Function.update (Function.update x0 a false) p b) a) =
            Function.update (Function.update x0 p b) a false := by
          funext i
          by_cases hi : i = p
          · subst hi
            simp [Function.update_of_ne pa, Function.update_of_ne ap]
          · by_cases hi2 : i = a
            · subst hi2
              simp [Function.update_of_ne hi]
            · simp [Function.update_of_ne hi, Function.update_of_ne hi2]
        rw [e1]
        exact fixed hya _ false
      show f _ ≠ f _
      rw [e true, e false]
      exact hx0
    have hy' : ∀ y ∈ S, ∀ x, (fun x : X n => f (Function.update x p (x p || x a)))
        (Function.update x y (!(x y))) = (fun x : X n => f (Function.update x p (x p || x a))) x := by
      intro y hyS x
      have hyy : ∀ x, f (Function.update x y (!(x y))) = f x := hy y (Finset.mem_insert_of_mem hyS)
      have ay : a ≠ y := fun e => ha (e ▸ hyS)
      have py : p ≠ y := by
        intro e
        subst e
        exact hx0 ((fixed hyy x0 true).trans (fixed hyy x0 false).symm)
      have e1 : Function.update (Function.update x y (!(x y))) p
          ((Function.update x y (!(x y))) p || (Function.update x y (!(x y))) a) =
          Function.update (Function.update x p (x p || x a)) y (!(x y)) := by
        funext i
        by_cases hi : i = p
        · subst hi
          simp [Function.update_of_ne py, Function.update_of_ne ay]
        · by_cases hi2 : i = y
          · subst hi2
            simp [Function.update_of_ne hi]
          · simp [Function.update_of_ne hi, Function.update_of_ne hi2]
      show f _ = f _
      rw [e1]
      exact fixed hyy _ _
    have h1 := ih (fun x : X n => f (Function.update x p (x p || x a))) dep' hy' t
    have h2 := splitOrX p a f ⟨x0,hx0⟩ hya
    have ef : (fun x : X n => f (Function.update x p
        (x p || decide (∃ j ∈ insert a S, x j = true)))) =
        (fun x : X n => f (Function.update (Function.update x p
          (x p || decide (∃ j ∈ S, x j = true))) p
          ((Function.update x p (x p || decide (∃ j ∈ S, x j = true))) p ||
            (Function.update x p (x p || decide (∃ j ∈ S, x j = true))) a))) := by
      funext x
      congr 1
      funext i
      by_cases hi : i = p
      · subst hi
        cases hxa : x a <;> cases hxp : x i <;> simp [hxa, Function.update_of_ne ap]
      · simp [Function.update_of_ne hi]
    have ec : (insert a S).card = S.card + 1 := Finset.card_insert_of_notMem ha
    rw [ef, ec]
    refine h1.trans ?_
    constructor
    · rintro ⟨r1,hle1,hfa⟩
      obtain ⟨r,hle,hf⟩ := (h2 r1).1 hfa
      exact ⟨r,by omega,hf⟩
    · rintro ⟨r,hle,hf⟩
      exact ⟨r + 1,by omega,(h2 (r + 1)).2 ⟨r,le_refl _,hf⟩⟩

theorem core : ∀ (n : ℕ) (p : Fin n) (S : Finset (Fin n)) (f : (Fin n → Bool) → Bool) (t : ℕ), (∃ x : Fin n → Bool, f (Function.update x p true) ≠ f (Function.update x p false)) → (∀ x x' : Fin n → Bool, (∀ i, i ∉ S → x i = x' i) → f x = f x') → (PEqualNP.MetaComplexity.HasCircuitSize n (fun x : Fin n → Bool => f (Function.update x p (x p || decide (∃ j ∈ S, x j = true)))) t ↔ ∃ r : ℕ, r + S.card ≤ t ∧ PEqualNP.MetaComplexity.HasCircuitSize n f r) := by
  intro n p S f t dep hd
  refine PEqualNP.Outside.L_meta_148375.splitManyD p S f dep (fun y hy x => hd _ _ ?_) t
  intro i hi
  have hne : i ≠ y := by
    intro e
    rw [e] at hi
    exact hi hy
  exact Function.update_of_ne hne _ _

end PEqualNP.Outside.L_meta_148375

theorem PEqualNP.Outside.L_meta_148375 :
    ∀ (n : ℕ) (p : Fin n) (S : Finset (Fin n)) (f : (Fin n → Bool) → Bool) (t : ℕ),
  (∃ x : Fin n → Bool, f (Function.update x p true) ≠ f (Function.update x p false)) →
  (∀ x x' : Fin n → Bool, (∀ i, i ∉ S → x i = x' i) → f x = f x') →
  (PEqualNP.MetaComplexity.HasCircuitSize n (fun x : Fin n → Bool => f (Function.update x p (x p || decide (∃ j ∈ S, x j = true)))) t ↔
    ∃ r : ℕ, r + S.card ≤ t ∧ PEqualNP.MetaComplexity.HasCircuitSize n f r) := by
  exact PEqualNP.Outside.L_meta_148375.core
