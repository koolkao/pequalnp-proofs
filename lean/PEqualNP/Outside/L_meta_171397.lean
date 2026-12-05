import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171397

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

theorem mDup {n : ℕ} {f : F n} {gs : List Gate} {o : ℕ} (h : Mn n f gs o)
    {A B : List Gate} {t : Gate} (hd : gs = A ++ t :: B) (i : ℕ) (hi : i < n + A.length)
    (he : ∀ x, om gs n (n + A.length) x = om gs n i x) : False :=
  h.2.1 A t B hd i (funext fun x => by
    simp only [atWire]
    rw [← omWire hd, he, omPre hd x i hi])

theorem closedOff {n : ℕ} {f : F n} {gs : List Gate} {o : ℕ} (h : Mn n f gs o) (z : Fin n)
    (dep : ∃ v, f (flp z v) ≠ f v) (oz : o ≠ z.val) (S : Finset ℕ)
    (hR : ∀ i, rdw gs n z.val i → i ∈ S)
    (hcl : ∀ i ∈ S, ∀ q, rdw gs n i q → q ∈ S) (ho : o ∉ S) : False := by
  obtain ⟨v,hv⟩ := dep
  apply hv
  rw [← h.2.2.2, ← h.2.2.2]
  refine (soleQ gs z (fun i => i = z.val ∨ i ∈ S) (Or.inl rfl)
    (fun A t B hd hq i hi hqi => ?_) v o (fun e => e.elim oz ho)).symm
  exfalso
  rcases hqi with rfl | hqi
  · exact hq (Or.inr (hR _ ⟨A,t,B,hd,rfl,hi⟩))
  · exact hq (Or.inr (hcl i hqi _ ⟨A,t,B,hd,rfl,hi⟩))

theorem zShape {n : ℕ} {f : F n} {gs : List Gate} {o : ℕ} (h : Mn n f gs o) (z : Fin n) (i : ℕ)
    (hr : rdw gs n z.val i) :
    (∀ v, om gs n i v = !(v z)) ∨
    ∃ A t B a p, gs = A ++ t :: B ∧ i = n + A.length ∧ a ≠ z.val ∧ a < n + A.length ∧
      a ∈ active t ∧ z.val ∈ active t ∧ (∀ j ∈ active t, j = z.val ∨ j = a) ∧
      ∀ v, om gs n i v = bn p (v z) (om gs n a v) := by
  obtain ⟨A,t,B,hd,rfl,hza⟩ := hr
  have hmem : t ∈ gs := by rw [hd]; simp
  rcases shape t (h.1 t hmem).1 (h.1 t hmem).2 z.val hza with ⟨_,hv⟩ | ⟨_,hv⟩ | ⟨p,a,haz,haa,hall,hv⟩
  · exact (mCopyNo h hd z.val hv).elim
  · obtain ⟨_,he⟩ := mNegV h hd z.val hv
    exact Or.inl (fun v => by rw [he, omIn])
  · obtain ⟨_,ha,he⟩ := mBinV h hd p z.val a hv
    exact Or.inr ⟨A,t,B,a,p,hd,rfl,haz,ha,haa,hza,hall,fun v => by rw [he, omIn]⟩

theorem elim3 {n : ℕ} {f : F n} {gs : List Gate} {o : ℕ} (h : Mn n f gs o) (z : Fin n)
    (dep : ∃ v, f (flp z v) ≠ f v)
    (ncb : ∀ b : Bool, ∃ v v', v z = b ∧ v' z = b ∧ f v ≠ f v') :
    (∃ (b : Bool) (Z : Finset ℕ), 3 ≤ Z.card ∧ ∀ i ∈ Z, Good gs n z b i) ∨
    ∃ A t B a p, gs = A ++ t :: B ∧ (∀ i, rdw gs n z.val i → i = n + A.length) ∧ a ≠ z.val ∧
      a < n + A.length ∧ a ∈ active t ∧ z.val ∈ active t ∧
      (∀ j ∈ active t, j = z.val ∨ j = a) ∧
      ∀ v, om gs n (n + A.length) v = bn p (v z) (om gs n a v) := by
  classical
  obtain ⟨R,hR⟩ := rdFin gs n z.val
  have hfree : ∀ b, ∀ i ∈ R, Good gs n z b i := fun b i hi =>
    freeIn gs h.1 z b i ((hR i).1 hi)
  have oz : o ≠ z.val := by
    obtain ⟨w,w',hw1,hw2,hw⟩ := ncb true
    intro ho
    apply hw
    rw [← h.2.2.2, ← h.2.2.2, ho, omIn, omIn, hw1, hw2]
  have oC : ∀ (b c : Bool), (∀ v, om gs n o (Function.update v z b) = c) → False := by
    intro b c hc
    obtain ⟨w,w',hw1,hw2,hw⟩ := ncb b
    apply hw
    rw [← h.2.2.2, ← h.2.2.2, ← selfUpd w z b hw1, ← selfUpd w' z b hw2, hc, hc]
  have rdGood : ∀ (b c : Bool) (i q : ℕ), (∀ v, om gs n i (Function.update v z b) = c) →
      rdw gs n i q → Good gs n z b q := by
    intro b c i q hc hq
    obtain ⟨A',t',B',hd',rfl,ha'⟩ := hq
    have := decLen hd'
    exact ⟨by omega,by omega,freeRead z b h.1 hd' _ ha' c hc⟩
  have grow : ∀ S : Finset ℕ, (∀ i, rdw gs n z.val i → i ∈ S) → o ∉ S →
      ∃ i ∈ S, ∃ q, q ∉ S ∧ rdw gs n i q := by
    intro S hRS ho
    by_contra hno
    push Not at hno
    exact closedOff h z dep oz S hRS (fun i hi q hq => by
      by_contra hqS
      exact hno i hi q hqS hq) ho
  have zc : ∀ i ∈ R, ∃ b c, ∀ v, om gs n i (Function.update v z b) = c := by
    intro i hi
    rcases zShape h z i ((hR i).1 hi) with he | ⟨A,t,B,a,p,hd,rfl,_,_,_,_,_,he⟩
    · exact ⟨true,false,fun v => by rw [he]; simp⟩
    · exact ⟨!p,!p,fun v => by rw [he]; cases p <;> simp [bn]⟩
  rcases Nat.lt_or_ge R.card 3 with hc | hc
  swap
  · exact Or.inl ⟨false,R,hc,hfree false⟩
  have hc3 : R.card = 0 ∨ R.card = 1 ∨ R.card = 2 := by omega
  rcases hc3 with hc0 | hc1 | hc2
  · exfalso
    rw [Finset.card_eq_zero] at hc0
    exact closedOff h z dep oz ∅ (fun i hi => by
      have := (hR i).2 hi
      rw [hc0] at this
      exact this) (fun i hi => by simp at hi) (by simp)
  · obtain ⟨i0,hi0⟩ := Finset.card_eq_one.1 hc1
    have hsole : ∀ i, rdw gs n z.val i → i = i0 := fun i hi => by
      have := (hR i).2 hi
      rw [hi0] at this
      simpa using this
    have hi0R : i0 ∈ R := by rw [hi0]; simp
    rcases zShape h z i0 ((hR i0).1 hi0R) with he0 | ⟨A,t,B,a,p,hd,rfl,haz,ha,haa,hza,hall,he⟩
    · left
      have c0 : ∀ b v, om gs n i0 (Function.update v z b) = !b := fun b v => by rw [he0]; simp
      have ho0 : o ∉ ({i0} : Finset ℕ) := by
        intro ho
        rw [Finset.mem_singleton] at ho
        exact oC true false (fun v => by rw [ho, c0]; rfl)
      obtain ⟨i,hi,i1,hi1,hrd⟩ := grow {i0} (fun i hi => by
        rw [Finset.mem_singleton]; exact hsole i hi) ho0
      rw [Finset.mem_singleton] at hi
      subst hi
      rw [Finset.mem_singleton] at hi1
      obtain ⟨A1,t1,B1,hd1,rfl,ha1⟩ := hrd
      have hmem : t1 ∈ gs := by rw [hd1]; simp
      rcases shape t1 (h.1 t1 hmem).1 (h.1 t1 hmem).2 i ha1 with
        ⟨_,hv⟩ | ⟨_,hv⟩ | ⟨p,a,_,_,_,hv⟩
      · exact (mCopyNo h hd1 i hv).elim
      · exfalso
        obtain ⟨_,he1⟩ := mNegV h hd1 i hv
        have := decLen hd1
        exact mDup h hd1 z.val (by have := z.isLt; omega) (fun x => by
          rw [he1, he0, omIn]; simp)
      · obtain ⟨_,_,he1⟩ := mBinV h hd1 p i a hv
        have c1 : ∀ v, om gs n (n + A1.length) (Function.update v z p) = !p := fun v => by
          rw [he1, c0]; cases p <;> simp [bn]
        have ho1 : o ∉ ({i, n + A1.length} : Finset ℕ) := by
          intro ho
          rw [Finset.mem_insert, Finset.mem_singleton] at ho
          rcases ho with ho | ho
          · exact oC p (!p) (fun v => by rw [ho, c0])
          · exact oC p (!p) (fun v => by rw [ho, c1])
        obtain ⟨j,hj,q,hq,hrq⟩ := grow {i, n + A1.length} (fun j hj => by
          rw [Finset.mem_insert]; exact Or.inl (hsole j hj)) ho1
        have cj : ∀ v, om gs n j (Function.update v z p) = !p := by
          rw [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl
          · exact c0 p
          · exact c1
        refine ⟨p,insert q {i, n + A1.length},?_,fun k hk => ?_⟩
        · rw [Finset.card_insert_of_notMem hq, Finset.card_pair (fun e => hi1 e.symm)]
        · rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl | rfl
          · exact rdGood p (!p) j _ cj hrq
          · exact hfree p _ hi0R
          · exact rdGood p (!p) i _ (c0 p) ⟨A1,t1,B1,hd1,rfl,ha1⟩
    · exact Or.inr ⟨A,t,B,a,p,hd,hsole,haz,ha,haa,hza,hall,he⟩
  · left
    have hoR : o ∉ R := by
      intro ho
      obtain ⟨b,c,hc⟩ := zc o ho
      exact oC b c hc
    obtain ⟨i,hi,q,hq,hrq⟩ := grow R (fun i hi => (hR i).2 hi) hoR
    obtain ⟨b,c,hc⟩ := zc i hi
    refine ⟨b,insert q R,by rw [Finset.card_insert_of_notMem hq]; omega,fun k hk => ?_⟩
    rw [Finset.mem_insert] at hk
    rcases hk with rfl | hk
    · exact rdGood b c i _ hc hrq
    · exact hfree b k hk

def mj {n : ℕ} (g : F n) (x y : Fin n) : F n :=
  fun v => (v x && v y) || ((v x || v y) && g v)

theorem mjSymm {n : ℕ} (g : F n) (x y : Fin n) : mj g y x = mj g x y := by
  funext v
  simp only [mj]
  cases v x <;> cases v y <;> simp

theorem clashLE {n : ℕ} {f : F n} {gs : List Gate} {o : ℕ} (h : Mn n f gs o) (g : F n)
    (x y : Fin n) (hxy : x ≠ y) (nc : ∃ v v', g v ≠ g v') (hgy : ∀ v, g (flp y v) = g v)
    (sx : ∀ v, v y ≠ g v → f (flp x v) ≠ f v) (ox : o ≠ x.val)
    {Ax Bx : List Gate} {tx : Gate} (ax : ℕ) (px : Bool) (hdx : gs = Ax ++ tx :: Bx)
    (hsx : ∀ i, rdw gs n x.val i → i = n + Ax.length) (haxx : ax ≠ x.val)
    (hax : ax < n + Ax.length) (hmx : ax ∈ active tx)
    (hallx : ∀ j ∈ active tx, j = x.val ∨ j = ax)
    (hex : ∀ v, om gs n (n + Ax.length) v = bn px (v x) (om gs n ax v))
    {Ay By : List Gate} {ty : Gate} (hdy : gs = Ay ++ ty :: By)
    (hsy : ∀ i, rdw gs n y.val i → i = n + Ay.length) (hyy : y.val ∈ active ty)
    (hle : Ax.length ≤ Ay.length) : False := by
  have Sx : ∀ v, v y ≠ g v → om gs n ax v = px := fun v hv => by
    by_contra hc
    exact sx v hv (absorb h x px ax hdx hsx haxx hax hex ox v (by cases px <;> simpa using hc))
  have gy : ∀ v b, g (Function.update v y b) = g v := fun v b => fixed (fun w => hgy w) v b
  rcases Nat.lt_or_eq_of_le hle with hlt | heq
  · have hne : ax ≠ y.val := by
      rintro rfl
      have := hsy _ ⟨Ax,tx,Bx,hdx,rfl,hmx⟩
      omega
    have ly := decLen hdy
    obtain ⟨v,hv⟩ := mHit h ax (by omega) (!px)
    have e := before gs y Ay.length hsy v ax hne (by omega)
    by_cases hvy : v y ≠ g v
    · have := Sx v hvy
      rw [hv] at this
      cases px <;> simp at this
    · have hvy' : v y = g v := by
        by_contra hc
        exact hvy hc
      have := Sx (flp y v) (by
        rw [hgy]
        simp only [flp, Function.update_self, hvy']
        cases g v <;> simp)
      rw [← e, hv] at this
      cases px <;> simp at this
  · obtain ⟨rfl,rfl⟩ := sameGate hdx hdy (by omega)
    have hay : ax = y.val := by
      rcases hallx _ hyy with e | e
      · exact absurd (Fin.ext e) hxy.symm
      · exact e.symm
    obtain ⟨⟨u1,h1⟩,⟨u2,h2⟩⟩ := bits nc
    have hu : ∃ u, g u = px := by
      cases px
      · exact ⟨u2,h2⟩
      · exact ⟨u1,h1⟩
    obtain ⟨u,hu⟩ := hu
    have := Sx (Function.update u y (!px)) (by
      rw [gy, hu, Function.update_self]
      cases px <;> simp)
    rw [hay, omIn, Function.update_self] at this
    cases px <;> simp at this

theorem majFree {n : ℕ} (g : F n) (x y : Fin n) (hxy : x ≠ y) (nc : ∃ v v', g v ≠ g v')
    (hgx : ∀ v, g (flp x v) = g v) (hgy : ∀ v, g (flp y v) = g v)
    {gs : List Gate} {o : ℕ} (hM : Mn n (mj g x y) gs o) (b : Bool) (Z : Finset ℕ)
    (hZ3 : 3 ≤ Z.card) (hZ : ∀ i ∈ Z, Good gs n x b i) :
    4 ≤ gs.length ∧ Der (initial n) g (gs.length - 4) := by
  have gx : ∀ v c, g (Function.update v x c) = g v := fun v c => fixed (fun w => hgx w) v c
  have gy : ∀ v c, g (Function.update v y c) = g v := fun v c => fixed (fun w => hgy w) v c
  have hsd := side gs x b hM.1 Z hZ o
  have e : (fun v => om gs n o (Function.update v x b)) = bin (!b) (fun v : X n => v y) g :=
    funext fun v => by
      rw [hM.2.2.2]
      simp only [mj, bin, Function.update_self, Function.update_of_ne hxy.symm, gx]
      cases b <;> simp
  rw [e] at hsd
  obtain ⟨u1,u2,hu⟩ := nc
  have ncb : ∃ v v', v y = (!b) ∧ v' y = (!b) ∧
      bin (!b) (fun v : X n => v y) g v ≠ bin (!b) (fun v : X n => v y) g v' :=
    ⟨Function.update u1 y (!b),Function.update u2 y (!b),by simp,by simp,by
      cases b <;> simpa [bin, gy] using hu⟩
  have ncf : ∃ v v', bin (!b) (fun v : X n => v y) g v ≠ bin (!b) (fun v : X n => v y) g v' := by
    obtain ⟨v,v',_,_,hv⟩ := ncb
    exact ⟨v,v',hv⟩
  have hh := derH ncf (extendD hsd.1 (fun _ e => e) (by omega : gs.length - Z.card ≤ gs.length - 3))
  obtain ⟨⟨w1,h1⟩,⟨w2,h2⟩⟩ := bits ⟨u1,u2,hu⟩
  have dep1 : ∃ v, bin (!b) (fun v : X n => v y) g (flp y v) ≠
      bin (!b) (fun v : X n => v y) g v := by
    cases b
    · refine ⟨w1,?_⟩
      simp only [bin, hgy, h1]
      simp [flp]
    · refine ⟨w2,?_⟩
      simp only [bin, hgy, h2]
      simp [flp]
  obtain ⟨h1',d⟩ := elim1 (bin (!b) (fun v : X n => v y) g) y (!b) (gs.length - 3) dep1 ncb hh
  have e2 : (fun v => bin (!b) (fun v : X n => v y) g (Function.update v y (!b))) = g :=
    funext fun v => by cases b <;> simp [bin, gy]
  rw [e2] at d
  have e3 : gs.length - 3 - 1 = gs.length - 4 := by omega
  rw [e3] at d
  exact ⟨by omega,d⟩

theorem majLow {n : ℕ} (g : F n) (x y : Fin n) (hxy : x ≠ y) (nc : ∃ v v', g v ≠ g v')
    (hgx : ∀ v, g (flp x v) = g v) (hgy : ∀ v, g (flp y v) = g v) (t : ℕ)
    (hH : HasCircuitSize n (mj g x y) t) : 4 ≤ t ∧ Der (initial n) g (t - 4) := by
  have gx : ∀ v c, g (Function.update v x c) = g v := fun v c => fixed (fun w => hgx w) v c
  have gy : ∀ v c, g (Function.update v y c) = g v := fun v c => fixed (fun w => hgy w) v c
  obtain ⟨⟨uT,hT⟩,⟨uF,hF⟩⟩ := bits nc
  have ncbx : ∀ b : Bool, ∃ v v', v x = b ∧ v' x = b ∧ mj g x y v ≠ mj g x y v' := fun b =>
    ⟨Function.update (Function.update uT y true) x b,
      Function.update (Function.update uF y false) x b,by simp,by simp,by
        simp [mj, gx, gy, hT, hF, Function.update_of_ne hxy.symm]⟩
  have ncby : ∀ b : Bool, ∃ v v', v y = b ∧ v' y = b ∧ mj g x y v ≠ mj g x y v' := fun b =>
    ⟨Function.update (Function.update uT x true) y b,
      Function.update (Function.update uF x false) y b,by simp,by simp,by
        simp [mj, gx, gy, hT, hF, Function.update_of_ne hxy]⟩
  have ncf : ∃ v v', mj g x y v ≠ mj g x y v' := by
    obtain ⟨v,v',_,_,hv⟩ := ncbx true
    exact ⟨v,v',hv⟩
  have sx : ∀ v, v y ≠ g v → mj g x y (flp x v) ≠ mj g x y v := fun v hv => by
    simp only [mj, hgx]
    simp only [flp, Function.update_self, Function.update_of_ne hxy.symm]
    revert hv
    cases v x <;> cases v y <;> cases g v <;> simp
  have sy : ∀ v, v x ≠ g v → mj g x y (flp y v) ≠ mj g x y v := fun v hv => by
    simp only [mj, hgy]
    simp only [flp, Function.update_self, Function.update_of_ne hxy]
    revert hv
    cases v x <;> cases v y <;> cases g v <;> simp
  have depx : ∃ v, mj g x y (flp x v) ≠ mj g x y v :=
    ⟨Function.update uT y false,sx _ (by rw [gy, hT]; simp)⟩
  have depy : ∃ v, mj g x y (flp y v) ≠ mj g x y v :=
    ⟨Function.update uT x false,sy _ (by rw [gx, hT]; simp)⟩
  obtain ⟨gs,o,hM,hlen⟩ := mnOf (mj g x y) ncf t hH
  have hM' : Mn n (mj g y x) gs o := by rw [mjSymm]; exact hM
  rcases elim3 hM x depx ncbx with ⟨b,Z,h3,hZ⟩ |
    ⟨Ax,tx,Bx,ax,px,hdx,hsx,haxx,hax,hmx,hxx,hallx,hex⟩
  · obtain ⟨h4,d⟩ := majFree g x y hxy nc hgx hgy hM b Z h3 hZ
    exact ⟨by omega,extendD d (fun _ e => e) (by omega)⟩
  rcases elim3 hM y depy ncby with ⟨b,Z,h3,hZ⟩ |
    ⟨Ay,ty,By,ay,py,hdy,hsy,hayy,hay,hmy,hyy,hally,hey⟩
  · obtain ⟨h4,d⟩ := majFree g y x hxy.symm nc hgy hgx hM' b Z h3 hZ
    exact ⟨by omega,extendD d (fun _ e => e) (by omega)⟩
  exfalso
  have ox : o ≠ x.val := by
    obtain ⟨w,w',hw1,hw2,hw⟩ := ncbx true
    intro ho
    apply hw
    rw [← hM.2.2.2, ← hM.2.2.2, ho, omIn, omIn, hw1, hw2]
  have oy : o ≠ y.val := by
    obtain ⟨w,w',hw1,hw2,hw⟩ := ncby true
    intro ho
    apply hw
    rw [← hM.2.2.2, ← hM.2.2.2, ho, omIn, omIn, hw1, hw2]
  rcases Nat.le_total Ax.length Ay.length with hle | hle
  · exact clashLE hM g x y hxy nc hgy sx ox ax px hdx hsx haxx hax hmx hallx hex hdy hsy hyy hle
  · exact clashLE hM g y x hxy.symm nc hgx sy oy ay py hdy hsy hayy hay hmy hally hey hdx hsx hxx hle

theorem majUp {n : ℕ} (g : F n) (x y : Fin n) (r : ℕ) (d : Der (initial n) g r) :
    Der (initial n) (mj g x y) (r + 4) := by
  have hx : (fun v : X n => v x) ∈ initial n := Or.inr ⟨x,rfl⟩
  have hy : (fun v : X n => v y) ∈ initial n := Or.inr ⟨y,rfl⟩
  have d1 : Der (insert (bin false (fun v : X n => v x) (fun v : X n => v y))
      (insert (bin true (fun v : X n => v x) (fun v : X n => v y)) (initial n))) g r :=
    extendD d (fun _ e => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ e)) (le_refl _)
  have d2 := appendOp d1 true (a := bin false (fun v : X n => v x) (fun v : X n => v y))
    (Set.mem_insert ..)
  have d3 := appendOp d2 false (a := bin true (fun v : X n => v x) (fun v : X n => v y))
    (Set.mem_insert_of_mem _ (Set.mem_insert ..))
  have e : bin false (bin true (fun v : X n => v x) (fun v : X n => v y))
      (bin true (bin false (fun v : X n => v x) (fun v : X n => v y)) g) = mj g x y := by
    funext v
    simp [bin, mj]
  rw [e] at d3
  exact Or.inr ⟨_,Or.inr ⟨true,_,hx,_,hy,rfl⟩,
    Or.inr ⟨_,Or.inr ⟨false,_,Set.mem_insert_of_mem _ hx,_,Set.mem_insert_of_mem _ hy,rfl⟩,d3⟩⟩

theorem majExact {n : ℕ} (g : F n) (x y : Fin n) (hxy : x ≠ y) (nc : ∃ v v', g v ≠ g v')
    (hgx : ∀ v, g (flp x v) = g v) (hgy : ∀ v, g (flp y v) = g v) (t : ℕ) :
    HasCircuitSize n (mj g x y) t ↔ ∃ r, r + 4 ≤ t ∧ HasCircuitSize n g r := by
  constructor
  · intro hH
    obtain ⟨h4,d⟩ := majLow g x y hxy nc hgx hgy t hH
    exact ⟨t - 4,by omega,derH nc d⟩
  · rintro ⟨r,hr,hg⟩
    have gx : ∀ v c, g (Function.update v x c) = g v := fun v c => fixed (fun w => hgx w) v c
    have gy : ∀ v c, g (Function.update v y c) = g v := fun v c => fixed (fun w => hgy w) v c
    obtain ⟨⟨uT,hT⟩,⟨uF,hF⟩⟩ := bits nc
    have ncf : ∃ v v', mj g x y v ≠ mj g x y v' :=
      ⟨Function.update (Function.update uT y true) x true,
        Function.update (Function.update uF y false) x false,by
          simp [mj, gx, gy, hT, hF, Function.update_of_ne hxy.symm]⟩
    exact hcsMono (derH ncf (majUp g x y r (origDer hg))) (by omega)

def car {N : ℕ} (xs ys : ℕ → Fin N) (g : F N) : ℕ → F N
  | 0 => g
  | m + 1 => mj (car xs ys g m) (xs m) (ys m)

def bv {N : ℕ} (v : X N) (xs : ℕ → Fin N) (m : ℕ) : ℕ :=
  ∑ i ∈ Finset.range m, if v (xs i) = true then 2 ^ i else 0

theorem bvLt {N : ℕ} (v : X N) (xs : ℕ → Fin N) (m : ℕ) : bv v xs m < 2 ^ m := by
  induction m with
  | zero => simp [bv]
  | succ m ih =>
    have e : bv v xs (m + 1) = bv v xs m + if v (xs m) = true then 2 ^ m else 0 := by
      simp [bv, Finset.sum_range_succ]
    rw [e, pow_succ]
    split <;> omega

theorem carNum {N : ℕ} (xs ys : ℕ → Fin N) (g : F N) (m : ℕ) (v : X N) :
    car xs ys g m v =
      decide (2 ^ m ≤ bv v xs m + bv v ys m + if g v = true then 1 else 0) := by
  induction m with
  | zero => cases h : g v <;> simp [car, bv, h]
  | succ m ih =>
    have ex : bv v xs (m + 1) = bv v xs m + if v (xs m) = true then 2 ^ m else 0 := by
      simp [bv, Finset.sum_range_succ]
    have ey : bv v ys (m + 1) = bv v ys m + if v (ys m) = true then 2 ^ m else 0 := by
      simp [bv, Finset.sum_range_succ]
    have hx := bvLt v xs m
    have hy := bvLt v ys m
    show mj (car xs ys g m) (xs m) (ys m) v = _
    simp only [mj, ih]
    rw [ex, ey, pow_succ]
    cases hvx : v (xs m) <;> cases hvy : v (ys m) <;> cases hg : g v <;> simp <;> omega

theorem carInd {N : ℕ} (xs ys : ℕ → Fin N) (g : F N) (z : Fin N) (m : ℕ)
    (hz : ∀ i, i < m → xs i ≠ z ∧ ys i ≠ z) (hg : ∀ v, g (flp z v) = g v) (v : X N) :
    car xs ys g m (flp z v) = car xs ys g m v := by
  induction m with
  | zero => exact hg v
  | succ m ih =>
    show mj (car xs ys g m) (xs m) (ys m) (flp z v) = mj (car xs ys g m) (xs m) (ys m) v
    simp only [mj]
    rw [ih (fun i hi => hz i (by omega))]
    simp [flp, Function.update_of_ne (hz m (by omega)).1, Function.update_of_ne (hz m (by omega)).2]

theorem carNC {N : ℕ} (xs ys : ℕ → Fin N) (g : F N) (nc : ∃ v v', g v ≠ g v') (m : ℕ)
    (hm : ∀ i, i < m → xs i ≠ ys i) : ∃ v v', car xs ys g m v ≠ car xs ys g m v' := by
  cases m with
  | zero => exact nc
  | succ m =>
    have hne := hm m (by omega)
    refine ⟨Function.update (Function.update (fun _ => true) (xs m) true) (ys m) true,
      Function.update (Function.update (fun _ => false) (xs m) false) (ys m) false,?_⟩
    show mj _ _ _ _ ≠ mj _ _ _ _
    simp [mj, Function.update_of_ne hne]

theorem carExact {N : ℕ} (xs ys : ℕ → Fin N) (g : F N) (nc : ∃ v v', g v ≠ g v') (m : ℕ)
    (hxy : ∀ i, i < m → xs i ≠ ys i)
    (dist : ∀ i j, j < i → i < m → xs j ≠ xs i ∧ ys j ≠ xs i ∧ xs j ≠ ys i ∧ ys j ≠ ys i)
    (hg : ∀ i, i < m → (∀ v, g (flp (xs i) v) = g v) ∧ ∀ v, g (flp (ys i) v) = g v) (t : ℕ) :
    HasCircuitSize N (car xs ys g m) t ↔ ∃ r, r + 4 * m ≤ t ∧ HasCircuitSize N g r := by
  induction m generalizing t with
  | zero => exact ⟨fun h => ⟨t,by omega,h⟩,fun ⟨r,hr,h⟩ => hcsMono h (by omega)⟩
  | succ m ih =>
    have ih' := ih (fun i hi => hxy i (by omega)) (fun i j hj hi => dist i j hj (by omega))
      (fun i hi => hg i (by omega))
    have h := majExact (car xs ys g m) (xs m) (ys m) (hxy m (by omega))
      (carNC xs ys g nc m (fun i hi => hxy i (by omega)))
      (carInd xs ys g (xs m) m (fun i hi => ⟨(dist m i hi (by omega)).1,(dist m i hi (by omega)).2.1⟩)
        (hg m (by omega)).1)
      (carInd xs ys g (ys m) m (fun i hi => ⟨(dist m i hi (by omega)).2.2.1,(dist m i hi (by omega)).2.2.2⟩)
        (hg m (by omega)).2) t
    show HasCircuitSize N (mj (car xs ys g m) (xs m) (ys m)) t ↔ _
    rw [h]
    constructor
    · rintro ⟨r,hr,hh⟩
      obtain ⟨r',hr',hh'⟩ := (ih' r).1 hh
      exact ⟨r',by omega,hh'⟩
    · rintro ⟨r,hr,hh⟩
      exact ⟨r + 4 * m,by omega,(ih' _).2 ⟨r,le_refl _,hh⟩⟩

theorem carShift {N : ℕ} (xs ys : ℕ → Fin N) (g : F N) (m : ℕ) :
    car xs ys g (m + 1) =
      car (fun i => xs (i + 1)) (fun i => ys (i + 1)) (mj g (xs 0) (ys 0)) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show mj (car xs ys g (m + 1)) (xs (m + 1)) (ys (m + 1)) = _
    rw [ih]
    rfl

theorem andOne {N : ℕ} (x y : Fin N) (hxy : x ≠ y) (r : ℕ) :
    HasCircuitSize N (fun v : X N => v x && v y) r ↔ 1 ≤ r := by
  have ncb : ∃ v v' : X N, v x = true ∧ v' x = true ∧
      (fun v : X N => v x && v y) v ≠ (fun v : X N => v x && v y) v' :=
    ⟨fun _ => true,Function.update (fun _ => true) y false,rfl,
      by simp [Function.update_of_ne hxy],by simp⟩
  have ncf : ∃ v v' : X N, (fun v : X N => v x && v y) v ≠ (fun v : X N => v x && v y) v' := by
    obtain ⟨v,v',_,_,hv⟩ := ncb
    exact ⟨v,v',hv⟩
  constructor
  · intro h
    exact (elim1 (fun v : X N => v x && v y) x true r
      ⟨fun _ => true,by simp [flp, Function.update_of_ne hxy.symm]⟩ ncb h).1
  · intro hr
    have d : Der (initial N) (fun v : X N => v x && v y) 1 :=
      Or.inr ⟨_,Or.inr ⟨true,_,Or.inr ⟨x,rfl⟩,_,Or.inr ⟨y,rfl⟩,rfl⟩,by
        show _ ∈ insert _ _
        have e : (fun v : X N => v x && v y) =
            bin true (fun v : X N => v x) (fun v : X N => v y) := by
          funext v
          simp [bin]
        rw [e]
        exact Set.mem_insert ..⟩
    exact hcsMono (derH ncf d) hr

def cxs (n : ℕ) : ℕ → Fin (n + n + 1) :=
  fun i => if h : i < n then Fin.castAdd 1 (Fin.castAdd n ⟨i,h⟩) else Fin.last (n + n)

def cys (n : ℕ) : ℕ → Fin (n + n + 1) :=
  fun i => if h : i < n then Fin.castAdd 1 (Fin.natAdd n ⟨i,h⟩) else Fin.last (n + n)

theorem carryIn (n t : ℕ) :
    HasCircuitSize (n + n + 1) (fun z : X (n + n + 1) =>
      decide (2 ^ n ≤ (∑ i : Fin n, if z (Fin.castAdd 1 (Fin.castAdd n i)) = true then 2 ^ i.val else 0)
        + (∑ i : Fin n, if z (Fin.castAdd 1 (Fin.natAdd n i)) = true then 2 ^ i.val else 0)
        + (if z (Fin.last (n + n)) = true then 1 else 0))) t ↔ 4 * n ≤ t := by
  have hxv : ∀ i, i < n → (cxs n i).val = i := fun i hi => by simp [cxs, hi]
  have hyv : ∀ i, i < n → (cys n i).val = n + i := fun i hi => by simp [cys, hi]; omega
  have ne : ∀ {a b : Fin (n + n + 1)}, a.val ≠ b.val → a ≠ b := fun h e => h (congrArg Fin.val e)
  have gind : ∀ z : Fin (n + n + 1), z.val ≠ n + n → ∀ v : X (n + n + 1),
      (fun v : X (n + n + 1) => v (Fin.last (n + n))) (flp z v) =
        (fun v : X (n + n + 1) => v (Fin.last (n + n))) v := fun z hz v => by
    have hne : Fin.last (n + n) ≠ z := fun e => hz (by rw [← e]; rfl)
    simp [flp, Function.update_of_ne hne]
  have nc : ∃ v v' : X (n + n + 1), (fun v : X (n + n + 1) => v (Fin.last (n + n))) v ≠
      (fun v : X (n + n + 1) => v (Fin.last (n + n))) v' := ⟨fun _ => true,fun _ => false,by simp⟩
  have key := carExact (cxs n) (cys n) (fun v : X (n + n + 1) => v (Fin.last (n + n))) nc n
    (fun i hi => ne (by rw [hxv i hi, hyv i hi]; omega))
    (fun i j hj hi => ⟨ne (by rw [hxv j (by omega), hxv i hi]; omega),
      ne (by rw [hyv j (by omega), hxv i hi]; omega),
      ne (by rw [hxv j (by omega), hyv i hi]; omega),
      ne (by rw [hyv j (by omega), hyv i hi]; omega)⟩)
    (fun i hi => ⟨gind _ (by rw [hxv i hi]; omega),gind _ (by rw [hyv i hi]; omega)⟩) t
  have e : car (cxs n) (cys n) (fun v : X (n + n + 1) => v (Fin.last (n + n))) n =
      (fun z : X (n + n + 1) =>
      decide (2 ^ n ≤ (∑ i : Fin n, if z (Fin.castAdd 1 (Fin.castAdd n i)) = true then 2 ^ i.val else 0)
        + (∑ i : Fin n, if z (Fin.castAdd 1 (Fin.natAdd n i)) = true then 2 ^ i.val else 0)
        + (if z (Fin.last (n + n)) = true then 1 else 0))) := by
    funext v
    rw [carNum]
    have e1 : bv v (cxs n) n =
        ∑ i : Fin n, if v (Fin.castAdd 1 (Fin.castAdd n i)) = true then 2 ^ i.val else 0 := by
      unfold bv
      rw [Finset.sum_range (fun i => if v (cxs n i) = true then 2 ^ i else 0)]
      exact Finset.sum_congr rfl (fun i _ => by
        rw [show cxs n i.val = Fin.castAdd 1 (Fin.castAdd n i) from by unfold cxs; rw [dite_eq_left i.isLt]])
    have e2 : bv v (cys n) n =
        ∑ i : Fin n, if v (Fin.castAdd 1 (Fin.natAdd n i)) = true then 2 ^ i.val else 0 := by
      unfold bv
      rw [Finset.sum_range (fun i => if v (cys n i) = true then 2 ^ i else 0)]
      exact Finset.sum_congr rfl (fun i _ => by
        rw [show cys n i.val = Fin.castAdd 1 (Fin.natAdd n i) from by unfold cys; rw [dite_eq_left i.isLt]])
    rw [e1, e2]
  rw [e] at key
  rw [key]
  constructor
  · rintro ⟨r,hr,_⟩
    omega
  · intro h
    exact ⟨0,by omega,derH nc (direct (Or.inr ⟨Fin.last (n + n),rfl⟩) 0)⟩

def kxs (m : ℕ) : ℕ → Fin (m + 1 + (m + 1)) :=
  fun i => if h : i < m + 1 then Fin.castAdd (m + 1) ⟨i,h⟩ else ⟨0,by omega⟩

def kys (m : ℕ) : ℕ → Fin (m + 1 + (m + 1)) :=
  fun i => if h : i < m + 1 then Fin.natAdd (m + 1) ⟨i,h⟩ else ⟨0,by omega⟩

theorem carryOut (n t : ℕ) (hn : 1 ≤ n) :
    HasCircuitSize (n + n) (fun z : X (n + n) =>
      decide (2 ^ n ≤ (∑ i : Fin n, if z (Fin.castAdd n i) = true then 2 ^ i.val else 0)
        + (∑ i : Fin n, if z (Fin.natAdd n i) = true then 2 ^ i.val else 0))) t ↔
      4 * n - 3 ≤ t := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1,by omega⟩
  have hxv : ∀ i, i < m + 1 → (kxs m i).val = i := fun i hi => by simp [kxs, hi]
  have hyv : ∀ i, i < m + 1 → (kys m i).val = m + 1 + i := fun i hi => by simp [kys, hi]; omega
  have ne : ∀ {a b : Fin (m + 1 + (m + 1))}, a.val ≠ b.val → a ≠ b :=
    fun h e => h (congrArg Fin.val e)
  have e : (fun z : X (m + 1 + (m + 1)) =>
      decide (2 ^ (m + 1) ≤ (∑ i : Fin (m + 1), if z (Fin.castAdd (m + 1) i) = true then 2 ^ i.val else 0)
        + (∑ i : Fin (m + 1), if z (Fin.natAdd (m + 1) i) = true then 2 ^ i.val else 0))) =
      car (kxs m) (kys m) (fun _ => false) (m + 1) := by
    funext v
    rw [carNum]
    have e1 : bv v (kxs m) (m + 1) =
        ∑ i : Fin (m + 1), if v (Fin.castAdd (m + 1) i) = true then 2 ^ i.val else 0 := by
      unfold bv
      rw [Finset.sum_range (fun i => if v (kxs m i) = true then 2 ^ i else 0)]
      exact Finset.sum_congr rfl (fun i _ => by
        rw [show kxs m i.val = Fin.castAdd (m + 1) i from by unfold kxs; rw [dite_eq_left i.isLt]])
    have e2 : bv v (kys m) (m + 1) =
        ∑ i : Fin (m + 1), if v (Fin.natAdd (m + 1) i) = true then 2 ^ i.val else 0 := by
      unfold bv
      rw [Finset.sum_range (fun i => if v (kys m i) = true then 2 ^ i else 0)]
      exact Finset.sum_congr rfl (fun i _ => by
        rw [show kys m i.val = Fin.natAdd (m + 1) i from by unfold kys; rw [dite_eq_left i.isLt]])
    rw [e1, e2]
    simp
  rw [e, carShift]
  have h01 : kxs m 0 ≠ kys m 0 := ne (by rw [hxv 0 (by omega), hyv 0 (by omega)]; omega)
  have eg : mj (fun _ => false) (kxs m 0) (kys m 0) =
      fun v : X (m + 1 + (m + 1)) => v (kxs m 0) && v (kys m 0) := by
    funext v
    simp [mj]
  have nc : ∃ v v' : X (m + 1 + (m + 1)),
      mj (fun _ => false) (kxs m 0) (kys m 0) v ≠ mj (fun _ => false) (kxs m 0) (kys m 0) v' :=
    ⟨fun _ => true,fun _ => false,by simp [mj]⟩
  have gind : ∀ z : Fin (m + 1 + (m + 1)), kxs m 0 ≠ z → kys m 0 ≠ z →
      ∀ v, mj (fun _ => false) (kxs m 0) (kys m 0) (flp z v) =
        mj (fun _ => false) (kxs m 0) (kys m 0) v := fun z h1 h2 v => by
    simp [mj, flp, Function.update_of_ne h1, Function.update_of_ne h2]
  have key := carExact (fun i => kxs m (i + 1)) (fun i => kys m (i + 1))
    (mj (fun _ => false) (kxs m 0) (kys m 0)) nc m
    (fun i hi => ne (by rw [hxv _ (by omega), hyv _ (by omega)]; omega))
    (fun i j hj hi => ⟨ne (by rw [hxv _ (by omega), hxv _ (by omega)]; omega),
      ne (by rw [hyv _ (by omega), hxv _ (by omega)]; omega),
      ne (by rw [hxv _ (by omega), hyv _ (by omega)]; omega),
      ne (by rw [hyv _ (by omega), hyv _ (by omega)]; omega)⟩)
    (fun i hi => ⟨gind _ (ne (by rw [hxv _ (by omega), hxv _ (by omega)]; omega))
        (ne (by rw [hyv _ (by omega), hxv _ (by omega)]; omega)),
      gind _ (ne (by rw [hxv _ (by omega), hyv _ (by omega)]; omega))
        (ne (by rw [hyv _ (by omega), hyv _ (by omega)]; omega))⟩) t
  rw [key, eg]
  constructor
  · rintro ⟨r,hr,hh⟩
    have := (andOne _ _ h01 r).1 hh
    omega
  · intro h
    exact ⟨1,by omega,(andOne _ _ h01 1).2 (le_refl _)⟩

theorem xne {a b c : Bool} (h : b ≠ c) : xor a b ≠ xor a c := by
  cases a <;> cases b <;> cases c <;> simp at h ⊢

theorem xmajFree {n : ℕ} (g h : F n) (x y : Fin n) (hxy : x ≠ y) (nc : ∃ v v', g v ≠ g v')
    (nx : ∃ v v', xor (h v) (g v) ≠ xor (h v') (g v'))
    (hgx : ∀ v, g (flp x v) = g v) (hgy : ∀ v, g (flp y v) = g v)
    (hhx : ∀ v, h (flp x v) = h v) (hhy : ∀ v, h (flp y v) = h v)
    {gs : List Gate} {o : ℕ} (hM : Mn n (fun v => xor (h v) (mj g x y v)) gs o) (b : Bool)
    (Z : Finset ℕ) (hZ3 : 3 ≤ Z.card) (hZ : ∀ i ∈ Z, Good gs n x b i) :
    4 ≤ gs.length ∧ Der (initial n) (fun v => xor (h v) (g v)) (gs.length - 4) := by
  have gx : ∀ v c, g (Function.update v x c) = g v := fun v c => fixed (fun w => hgx w) v c
  have gy : ∀ v c, g (Function.update v y c) = g v := fun v c => fixed (fun w => hgy w) v c
  have hx : ∀ v c, h (Function.update v x c) = h v := fun v c => fixed (fun w => hhx w) v c
  have hy : ∀ v c, h (Function.update v y c) = h v := fun v c => fixed (fun w => hhy w) v c
  have hsd := side gs x b hM.1 Z hZ o
  have e : (fun v => om gs n o (Function.update v x b)) =
      fun v => xor (h v) (bin (!b) (fun v : X n => v y) g v) :=
    funext fun v => by
      rw [hM.2.2.2]
      simp only [mj, bin, Function.update_self, Function.update_of_ne hxy.symm, gx, hx]
      cases b <;> simp
  rw [e] at hsd
  obtain ⟨u1,u2,hu⟩ := nx
  have ncb : ∃ v v', v y = (!b) ∧ v' y = (!b) ∧
      (fun v => xor (h v) (bin (!b) (fun v : X n => v y) g v)) v ≠
        (fun v => xor (h v) (bin (!b) (fun v : X n => v y) g v)) v' :=
    ⟨Function.update u1 y (!b),Function.update u2 y (!b),by simp,by simp,by
      cases b <;> simpa [bin, gy, hy] using hu⟩
  have ncf : ∃ v v', (fun v => xor (h v) (bin (!b) (fun v : X n => v y) g v)) v ≠
      (fun v => xor (h v) (bin (!b) (fun v : X n => v y) g v)) v' := by
    obtain ⟨v,v',_,_,hv⟩ := ncb
    exact ⟨v,v',hv⟩
  have hh := derH ncf (extendD hsd.1 (fun _ e => e) (by omega : gs.length - Z.card ≤ gs.length - 3))
  obtain ⟨⟨w1,h1⟩,⟨w2,h2⟩⟩ := bits nc
  have dep1 : ∃ v, (fun v => xor (h v) (bin (!b) (fun v : X n => v y) g v)) (flp y v) ≠
      (fun v => xor (h v) (bin (!b) (fun v : X n => v y) g v)) v := by
    cases b
    · refine ⟨w1,?_⟩
      show xor (h (flp y w1)) _ ≠ xor (h w1) _
      rw [hhy]
      apply xne
      simp only [bin, hgy, h1]
      simp [flp]
    · refine ⟨w2,?_⟩
      show xor (h (flp y w2)) _ ≠ xor (h w2) _
      rw [hhy]
      apply xne
      simp only [bin, hgy, h2]
      simp [flp]
  obtain ⟨h1',d⟩ := elim1 (fun v => xor (h v) (bin (!b) (fun v : X n => v y) g v)) y (!b)
    (gs.length - 3) dep1 ncb hh
  have e2 : (fun v => (fun v => xor (h v) (bin (!b) (fun v : X n => v y) g v))
      (Function.update v y (!b))) = fun v => xor (h v) (g v) :=
    funext fun v => by cases b <;> simp [bin, gy, hy]
  rw [e2] at d
  have e3 : gs.length - 3 - 1 = gs.length - 4 := by omega
  rw [e3] at d
  exact ⟨by omega,d⟩

theorem xmajLow {n : ℕ} (g h : F n) (x y : Fin n) (hxy : x ≠ y) (nc : ∃ v v', g v ≠ g v')
    (nx : ∃ v v', xor (h v) (g v) ≠ xor (h v') (g v'))
    (hgx : ∀ v, g (flp x v) = g v) (hgy : ∀ v, g (flp y v) = g v)
    (hhx : ∀ v, h (flp x v) = h v) (hhy : ∀ v, h (flp y v) = h v) (t : ℕ)
    (hH : HasCircuitSize n (fun v => xor (h v) (mj g x y v)) t) :
    4 ≤ t ∧ Der (initial n) (fun v => xor (h v) (g v)) (t - 4) := by
  have gx : ∀ v c, g (Function.update v x c) = g v := fun v c => fixed (fun w => hgx w) v c
  have gy : ∀ v c, g (Function.update v y c) = g v := fun v c => fixed (fun w => hgy w) v c
  obtain ⟨⟨uT,hT⟩,⟨uF,hF⟩⟩ := bits nc
  have sx : ∀ v, v y ≠ g v → (fun v => xor (h v) (mj g x y v)) (flp x v) ≠
      (fun v => xor (h v) (mj g x y v)) v := fun v hv => by
    show xor (h (flp x v)) _ ≠ xor (h v) _
    rw [hhx]
    apply xne
    simp only [mj, hgx]
    simp only [flp, Function.update_self, Function.update_of_ne hxy.symm]
    revert hv
    cases v x <;> cases v y <;> cases g v <;> simp
  have sy : ∀ v, v x ≠ g v → (fun v => xor (h v) (mj g x y v)) (flp y v) ≠
      (fun v => xor (h v) (mj g x y v)) v := fun v hv => by
    show xor (h (flp y v)) _ ≠ xor (h v) _
    rw [hhy]
    apply xne
    simp only [mj, hgy]
    simp only [flp, Function.update_self, Function.update_of_ne hxy]
    revert hv
    cases v x <;> cases v y <;> cases g v <;> simp
  have pick : ∀ b : Bool, ∃ u, g u = !b := fun b => by
    cases b
    · exact ⟨uT,hT⟩
    · exact ⟨uF,hF⟩
  have ncbx : ∀ b : Bool, ∃ v v', v x = b ∧ v' x = b ∧
      (fun v => xor (h v) (mj g x y v)) v ≠ (fun v => xor (h v) (mj g x y v)) v' := fun b => by
    obtain ⟨u,hu⟩ := pick b
    refine ⟨flp y (Function.update u x b),Function.update u x b,?_,by simp,
      sy _ (by rw [gx, hu]; cases b <;> simp)⟩
    simp [flp, Function.update_of_ne hxy]
  have ncby : ∀ b : Bool, ∃ v v', v y = b ∧ v' y = b ∧
      (fun v => xor (h v) (mj g x y v)) v ≠ (fun v => xor (h v) (mj g x y v)) v' := fun b => by
    obtain ⟨u,hu⟩ := pick b
    refine ⟨flp x (Function.update u y b),Function.update u y b,?_,by simp,
      sx _ (by rw [gy, hu]; cases b <;> simp)⟩
    simp [flp, Function.update_of_ne hxy.symm]
  have ncf : ∃ v v', (fun v => xor (h v) (mj g x y v)) v ≠ (fun v => xor (h v) (mj g x y v)) v' := by
    obtain ⟨v,v',_,_,hv⟩ := ncbx true
    exact ⟨v,v',hv⟩
  have depx : ∃ v, (fun v => xor (h v) (mj g x y v)) (flp x v) ≠
      (fun v => xor (h v) (mj g x y v)) v :=
    ⟨Function.update uT y false,sx _ (by rw [gy, hT]; simp)⟩
  have depy : ∃ v, (fun v => xor (h v) (mj g x y v)) (flp y v) ≠
      (fun v => xor (h v) (mj g x y v)) v :=
    ⟨Function.update uT x false,sy _ (by rw [gx, hT]; simp)⟩
  obtain ⟨gs,o,hM,hlen⟩ := mnOf (fun v => xor (h v) (mj g x y v)) ncf t hH
  have hM' : Mn n (fun v => xor (h v) (mj g y x v)) gs o := by rw [mjSymm]; exact hM
  rcases elim3 hM x depx ncbx with ⟨b,Z,h3,hZ⟩ |
    ⟨Ax,tx,Bx,ax,px,hdx,hsx,haxx,hax,hmx,hxx,hallx,hex⟩
  · obtain ⟨h4,d⟩ := xmajFree g h x y hxy nc nx hgx hgy hhx hhy hM b Z h3 hZ
    exact ⟨by omega,extendD d (fun _ e => e) (by omega)⟩
  rcases elim3 hM y depy ncby with ⟨b,Z,h3,hZ⟩ |
    ⟨Ay,ty,By,ay,py,hdy,hsy,hayy,hay,hmy,hyy,hally,hey⟩
  · obtain ⟨h4,d⟩ := xmajFree g h y x hxy.symm nc nx hgy hgx hhy hhx hM' b Z h3 hZ
    exact ⟨by omega,extendD d (fun _ e => e) (by omega)⟩
  exfalso
  have ox : o ≠ x.val := by
    obtain ⟨w,w',hw1,hw2,hw⟩ := ncbx true
    intro ho
    apply hw
    have e1 := hM.2.2.2 w
    have e2 := hM.2.2.2 w'
    rw [ho, omIn] at e1 e2
    rw [← e1, ← e2, hw1, hw2]
  have oy : o ≠ y.val := by
    obtain ⟨w,w',hw1,hw2,hw⟩ := ncby true
    intro ho
    apply hw
    have e1 := hM.2.2.2 w
    have e2 := hM.2.2.2 w'
    rw [ho, omIn] at e1 e2
    rw [← e1, ← e2, hw1, hw2]
  rcases Nat.le_total Ax.length Ay.length with hle | hle
  · exact clashLE hM g x y hxy nc hgy sx ox ax px hdx hsx haxx hax hmx hallx hex hdy hsy hyy hle
  · exact clashLE hM g y x hxy.symm nc hgx sy oy ay py hdy hsy hayy hay hmy hally hey hdx hsx hxx hle

theorem xcarNC {N : ℕ} (xs ys : ℕ → Fin N) (g h : F N)
    (nx : ∃ v v', xor (h v) (g v) ≠ xor (h v') (g v')) (m : ℕ)
    (hm : ∀ i, i < m → xs i ≠ ys i)
    (hh : ∀ i, i < m → (∀ v, h (flp (xs i) v) = h v) ∧ ∀ v, h (flp (ys i) v) = h v) :
    ∃ v v', xor (h v) (car xs ys g m v) ≠ xor (h v') (car xs ys g m v') := by
  cases m with
  | zero => exact nx
  | succ m =>
    have hne := hm m (by omega)
    have hx : ∀ v c, h (Function.update v (xs m) c) = h v :=
      fun v c => fixed (fun w => (hh m (by omega)).1 w) v c
    have hy : ∀ v c, h (Function.update v (ys m) c) = h v :=
      fun v c => fixed (fun w => (hh m (by omega)).2 w) v c
    refine ⟨Function.update (Function.update (fun _ => true) (xs m) true) (ys m) true,
      Function.update (Function.update (fun _ => true) (xs m) false) (ys m) false,?_⟩
    rw [hy, hx, hy, hx]
    apply xne
    show mj _ _ _ _ ≠ mj _ _ _ _
    simp [mj, Function.update_of_ne hne]

theorem xcarLow {N : ℕ} (xs ys : ℕ → Fin N) (g h : F N) (nc : ∃ v v', g v ≠ g v')
    (nx : ∃ v v', xor (h v) (g v) ≠ xor (h v') (g v')) (m : ℕ)
    (hxy : ∀ i, i < m → xs i ≠ ys i)
    (dist : ∀ i j, j < i → i < m → xs j ≠ xs i ∧ ys j ≠ xs i ∧ xs j ≠ ys i ∧ ys j ≠ ys i)
    (hg : ∀ i, i < m → (∀ v, g (flp (xs i) v) = g v) ∧ ∀ v, g (flp (ys i) v) = g v)
    (hh : ∀ i, i < m → (∀ v, h (flp (xs i) v) = h v) ∧ ∀ v, h (flp (ys i) v) = h v) (t : ℕ)
    (hH : HasCircuitSize N (fun v => xor (h v) (car xs ys g m v)) t) :
    4 * m ≤ t ∧ HasCircuitSize N (fun v => xor (h v) (g v)) (t - 4 * m) := by
  induction m generalizing t with
  | zero => exact ⟨by omega,hH⟩
  | succ m ih =>
    have ncm := carNC xs ys g nc m (fun i hi => hxy i (by omega))
    have nxm := xcarNC xs ys g h nx m (fun i hi => hxy i (by omega)) (fun i hi => hh i (by omega))
    obtain ⟨h4,d⟩ := xmajLow (car xs ys g m) h (xs m) (ys m) (hxy m (by omega)) ncm nxm
      (carInd xs ys g (xs m) m (fun i hi => ⟨(dist m i hi (by omega)).1,(dist m i hi (by omega)).2.1⟩)
        (hg m (by omega)).1)
      (carInd xs ys g (ys m) m (fun i hi => ⟨(dist m i hi (by omega)).2.2.1,(dist m i hi (by omega)).2.2.2⟩)
        (hg m (by omega)).2)
      (hh m (by omega)).1 (hh m (by omega)).2 t hH
    obtain ⟨h1,h2⟩ := ih (fun i hi => hxy i (by omega)) (fun i j hj hi => dist i j hj (by omega))
      (fun i hi => hg i (by omega)) (fun i hi => hh i (by omega)) (t - 4) (derH nxm d)
    have e : t - 4 - 4 * m = t - 4 * (m + 1) := by omega
    rw [e] at h2
    exact ⟨by omega,h2⟩

def Mn5 (n : ℕ) (f : F n) (gs : List Gate) (o : ℕ) : Prop :=
  Mn n f gs o ∧ ∀ k, k < gs.length → ¬ Der (initial n) f k

theorem mnOf5 {n : ℕ} (f : F n) (ncf : ∃ x x', f x ≠ f x') (r : ℕ) (hH : HasCircuitSize n f r) :
    ∃ gs o, Mn5 n f gs o ∧ gs.length ≤ r := by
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
  refine ⟨C.gates,C.output,⟨⟨fun t ht => hC t ht,?_,?_,hev⟩,fun k hk d => small f C ncf hmin hfun k hk d⟩,
    by omega⟩
  · intro A t B hd i e
    exact noFree _ C ncf hmin hfun A t B hd (fun _ _ hw => by rw [e]; exact hw i)
  · intro A t B hd c e
    exact noFree _ C ncf hmin hfun A t B hd (fun _ hc _ => by rw [e]; exact hc c)

def u2 {n : ℕ} (v : X n) (x y : Fin n) (a b : Bool) : X n :=
  Function.update (Function.update v x a) y b

def Gam (gs : List Gate) (n : ℕ) (z : Fin n) : Prop :=
  ∃ (G T a e : Bool → ℕ), (∀ i, rdw gs n z.val i ↔ ∃ p, i = G p) ∧ G true ≠ G false ∧
    T true ≠ T false ∧ ∀ p : Bool,
      (∃ A t B, gs = A ++ t :: B ∧ G p = n + A.length ∧ a p ≠ z.val ∧ a p < n + A.length ∧
        a p ∈ active t ∧ (∀ j ∈ active t, j = z.val ∨ j = a p) ∧
        ∀ v, om gs n (G p) v = bn p (v z) (om gs n (a p) v)) ∧
      (∀ q, rdw gs n (G p) q ↔ q = T p) ∧
      ∃ A t B, gs = A ++ t :: B ∧ T p = n + A.length ∧ G p < n + A.length ∧ e p ≠ G p ∧
        e p < n + A.length ∧
        e p ∈ active t ∧ (∀ j ∈ active t, j = G p ∨ j = e p) ∧
        ∀ v, om gs n (T p) v = bn (!p) (om gs n (G p) v) (om gs n (e p) v)

def Alp (gs : List Gate) (n : ℕ) (z : Fin n) : Prop :=
  ∃ A t B, gs = A ++ t :: B ∧ (∀ i, rdw gs n z.val i → i = n + A.length) ∧
    ∀ v, om gs n (n + A.length) v = !(v z)

def Bet (gs : List Gate) (n : ℕ) (z : Fin n) : Prop :=
  ∃ A t B a p, gs = A ++ t :: B ∧ (∀ i, rdw gs n z.val i → i = n + A.length) ∧ a ≠ z.val ∧
    a < n + A.length ∧ a ∈ active t ∧ z.val ∈ active t ∧
    (∀ j ∈ active t, j = z.val ∨ j = a) ∧
    ∀ v, om gs n (n + A.length) v = bn p (v z) (om gs n a v)

def NDp (gs : List Gate) (n : ℕ) (o : ℕ) : Prop :=
  ∀ i, n ≤ i → i < n + gs.length → i ≠ o → ∃ q, rdw gs n i q

theorem gateStepA {α : Type} (w : α → List Bool) (S : Set (Fn α))
    (hc : ∀ b : Bool, (fun _ => b) ∈ S) (g : Gate) (hw : ∀ i ∈ active g, atWire w i ∈ S)
    (hop : g.op ∈ ({GateOp.and, .or, .not} : Set GateOp)) (hlen : g.inputs.length ≤ 2) :
    Op S (fun x => val g (w x)) := by
  obtain ⟨op,ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  change op = _ ∨ op = _ ∨ op = _ at hop
  change ins.length ≤ 2 at hlen
  have same (a : Fn α) (ha : a ∈ S) : Op S a :=
    Or.inr ⟨true,a,ha,a,ha,by funext x; simp [bin]⟩
  rcases ins with _ | ⟨i,_ | ⟨j,_ | ⟨t,l⟩⟩⟩
  · rcases hop with rfl | rfl | rfl <;> apply same <;> exact hc _
  · have hi : atWire w i ∈ S := hw i (by rcases hop with rfl | rfl | rfl <;> simp [active])
    rcases hop with rfl | rfl | rfl
    · apply same; convert hi using 1; funext x; simp [val, GateOp.eval, atWire]
    · apply same; convert hi using 1; funext x; simp [val, GateOp.eval, atWire]
    · exact Or.inl ⟨_,hi,rfl⟩
  · have hi : atWire w i ∈ S := hw i (by rcases hop with rfl | rfl | rfl <;> simp [active])
    rcases hop with rfl | rfl | rfl
    · have hj : atWire w j ∈ S := hw j (by simp [active])
      exact Or.inr ⟨true,_,hi,_,hj,by funext x; simp [val, bin, GateOp.eval, atWire]⟩
    · have hj : atWire w j ∈ S := hw j (by simp [active])
      exact Or.inr ⟨false,_,hi,_,hj,by funext x; simp [val, bin, GateOp.eval, atWire]⟩
    · exact Or.inl ⟨_,hi,rfl⟩
  · simp at hlen

theorem simLive {α : Type} (p : Nat → Bool) (dead : Nat → Prop)
    (gs : List Gate) (hgs : FanInTwo ⟨gs,0⟩)
    (w : α → List Bool) (d : ℕ) (hl : ∀ x, (w x).length = d)
    (S : Set (Fn α)) (P : Set (Fn α) → Prop) (hc : ∀ b : Bool, (fun _ => b) ∈ S)
    (hw : ∀ i, ¬ dead i → atWire w i ∈ S)
    (hp : ∀ i, d ≤ i → i < d + gs.length → p i = true → ¬ dead i → ∀ U : Set (Fn α),
      S ⊆ U → (∀ i', i' < i → ¬ dead i' → atWire (fun x => W gs (w x)) i' ∈ U) →
      atWire (fun x => W gs (w x)) i ∈ U)
    (hr : ∀ A t B, gs = A ++ t :: B → p (d + A.length) = false →
      ¬ dead (d + A.length) ∧ ∀ j ∈ active t, ¬ dead j)
    (hP : ∀ U : Set (Fn α), S ⊆ U → (∀ i, ¬ dead i → atWire (fun x => W gs (w x)) i ∈ U) → P U) :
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
    have hp' : ∀ i, d + 1 ≤ i → i < d + 1 + gs.length → p i = true → ¬ dead i → ∀ U : Set (Fn α),
        S ⊆ U → (∀ i', i' < i → ¬ dead i' → atWire (fun x => W gs (w' x)) i' ∈ U) →
        atWire (fun x => W gs (w' x)) i ∈ U := by
      intro i h1 h2 h3 h4 U hU hi'
      exact hp i (by omega) (by simp; omega) h3 h4 U hU hi'
    have hr' : ∀ A t B, gs = A ++ t :: B → p (d + 1 + A.length) = false →
        ¬ dead (d + 1 + A.length) ∧ ∀ j ∈ active t, ¬ dead j := by
      intro A t B e hpf
      have := hr (g :: A) t B (by simp [e]) (by
        have e2 : d + (g :: A).length = d + 1 + A.length := by simp; omega
        rw [e2]; exact hpf)
      have e2 : d + (g :: A).length = d + 1 + A.length := by simp; omega
      rw [e2] at this
      exact this
    have wires : ∀ T : Set (Fn α), (¬ dead d → v ∈ T) → (∀ i, ¬ dead i → atWire w i ∈ T) →
        (fun _ => false) ∈ T → ∀ i, ¬ dead i → atWire w' i ∈ T := by
      intro T hv hT hcT i hi
      by_cases h1 : i < d
      · convert hT i hi using 1
        funext x
        simp only [atWire, w', getD_snoc, hl x, h1, ite_true]
      · by_cases h2 : i = d
        · subst h2
          convert hv hi using 1
          funext x
          simp [atWire, w', hl x]
        · convert hcT using 1
          funext x
          simp only [atWire, w', getD_snoc, hl x, h1, h2, ite_false]
    by_cases hqg : p d = true
    · have hv : ¬ dead d → v ∈ S := by
        intro hnd
        have := hp d (le_refl d) (by simp) hqg hnd S (fun _ e => e) (by
          intro i' hi' hdi
          convert hw i' hdi using 1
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
      exact ih hgs' w' (d+1) hl' S hc (wires S hv hw (hc false)) hp' hr' hP
    · have hqf : p d = false := by simpa using hqg
      have e : (g :: gs).length - (List.range' d (g :: gs).length).countP p =
          (gs.length - (List.range' (d+1) gs.length).countP p) + 1 := by
        simp [List.range'_succ, hqg]
        omega
      rw [e]
      have hrg := hr [] g gs rfl (by simpa using hqf)
      refine Or.inr ⟨v,gateStepA w S hc g (fun j hj => hw j (hrg.2 j hj)) h.1 h.2,
        ih hgs' w' (d+1) hl' (insert v S) (fun b => Set.mem_insert_of_mem _ (hc b))
          (wires _ (fun _ => Set.mem_insert ..) (fun i hi => Set.mem_insert_of_mem _ (hw i hi))
            (Set.mem_insert_of_mem _ (hc false)))
          (fun i h1 h2 h3 h4 U hU hi' =>
            hp' i h1 h2 h3 h4 U (fun _ e => hU (Set.mem_insert_of_mem _ e)) hi')
          hr'
          (fun U hU hwU => hP U (fun _ e => hU (Set.mem_insert_of_mem _ e)) hwU)⟩

theorem hasReader {n : ℕ} {f : F n} {gs : List Gate} {o : ℕ} (h : Mn5 n f gs o)
    (ncf : ∃ x x', f x ≠ f x') : NDp gs n o := by
  classical
  have _ := ncf
  intro i h1 h2 hio
  by_contra hno
  have hcnt := cntRange (fun j => decide (j = i)) n gs.length {i}
    (fun j hj => by
      rw [Finset.mem_singleton] at hj
      subst hj
      exact ⟨h1,h2,by simp⟩)
  rw [Finset.card_singleton] at hcnt
  have hR := simLive (α := X n) (fun j => decide (j = i)) (fun j => j = i) gs h.1.1
    (fun x => List.ofFn x) n (by simp) (initial n) (fun U => f ∈ U)
    (fun c => Or.inl ⟨c,rfl⟩) (fun j _ => inWires n j)
    (by
      intro j _ _ hp hd
      exact absurd (by simpa using hp) hd)
    (by
      intro A t B hd hp
      have hne : n + A.length ≠ i := by simpa using hp
      refine ⟨hne,fun j hj e => ?_⟩
      subst e
      exact hno ⟨n + A.length,A,t,B,hd,rfl,hj⟩)
    (fun U _ hU => by
      convert hU o (fun e => hio e.symm) using 1
      funext x
      exact (h.1.2.2.2 x).symm)
  have d := derR (leR hR (by omega : gs.length - (List.range' n gs.length).countP
    (fun j => decide (j = i)) ≤ gs.length - 1))
  exact h.2 (gs.length - 1) (by omega) d

theorem notElim {n : ℕ} {f : F n} {gs : List Gate} {o : ℕ} (h : Mn n f gs o) (z : Fin n)
    (hoz : o ≠ z.val) (hal : Alp gs n z) :
    Der (initial n) (fun v => f (flp z v)) (gs.length - 1) := by
  classical
  obtain ⟨A,t,B,hd,hs,he⟩ := hal
  have hlen := decLen hd
  have hcnt := cntRange (fun j => decide (j = n + A.length)) n gs.length {n + A.length}
    (fun j hj => by
      rw [Finset.mem_singleton] at hj
      subst hj
      exact ⟨by omega,by omega,by simp⟩)
  rw [Finset.card_singleton] at hcnt
  have hR := simLive (α := X n) (fun j => decide (j = n + A.length)) (fun j => j = z.val) gs h.1
    (fun x => List.ofFn (flp z x)) n (by simp) (initial n)
    (fun U => (fun v => f (flp z v)) ∈ U)
    (fun c => Or.inl ⟨c,rfl⟩)
    (by
      intro j hj
      by_cases hjn : j < n
      · refine Or.inr ⟨⟨j,hjn⟩,funext fun x => ?_⟩
        simp only [atWire, flp]
        rw [upd x z _ j hj]
        simp [hjn]
      · exact Or.inl ⟨false,funext fun x => by simp [atWire, hjn]⟩)
    (by
      intro j _ _ hp _ U hU _
      have hj : j = n + A.length := by simpa using hp
      subst hj
      have hz : (fun x : X n => x z) ∈ U := hU (Or.inr ⟨z,rfl⟩)
      convert hz using 1
      funext x
      have := he (flp z x)
      simp only [om] at this
      simp only [atWire]
      rw [this]
      simp [flp])
    (by
      intro A' t' B' hd' hp
      have hne : n + A'.length ≠ n + A.length := by simpa using hp
      refine ⟨by have := z.isLt; omega,fun j hj e => ?_⟩
      subst e
      exact hne (hs _ ⟨A',t',B',hd',rfl,hj⟩))
    (fun U _ hU => by
      convert hU o hoz using 1
      funext x
      exact (h.2.2.2 (flp z x)).symm)
  exact derR (leR hR (by omega))

def FreeR (gs : List Gate) (n : ℕ) (ρ : X n → X n) (i : ℕ) : Prop :=
  ∀ U : Set (F n), (∀ c : Bool, (fun _ => c) ∈ U) →
    (∀ i', i' < i → (fun x => om gs n i' (ρ x)) ∈ U) →
    (fun x => om gs n i (ρ x)) ∈ U

def GoodR (gs : List Gate) (n : ℕ) (ρ : X n → X n) (i : ℕ) : Prop :=
  n ≤ i ∧ i < n + gs.length ∧ FreeR gs n ρ i

theorem freeReadR {n : ℕ} {gs A B : List Gate} {t : Gate} (ρ : X n → X n)
    (hgs : FanInTwo ⟨gs,0⟩) (hd : gs = A ++ t :: B) (a : ℕ) (ha : a ∈ active t) (c : Bool)
    (hc : ∀ x : X n, om gs n a (ρ x) = c) : FreeR gs n ρ (n + A.length) := by
  intro U hU hpre
  have ht := hgs t (by rw [hd]; simp)
  have e : (fun x : X n => om gs n (n + A.length) (ρ x)) =
      fun x => val t (W A (List.ofFn (ρ x))) := funext fun x => omWire hd _
  rw [e]
  have hw : ∀ i, atWire (fun x : X n => W A (List.ofFn (ρ x))) i ∈ U := by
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

theorem goodRd {n : ℕ} {gs : List Gate} (ρ : X n → X n) (hgs : FanInTwo ⟨gs,0⟩) (a : ℕ) (c : Bool)
    (hc : ∀ x : X n, om gs n a (ρ x) = c) (q : ℕ) (hq : rdw gs n a q) : GoodR gs n ρ q := by
  obtain ⟨A,t,B,hd,rfl,ha⟩ := hq
  have := decLen hd
  exact ⟨by omega,by omega,freeReadR ρ hgs hd a ha c hc⟩

theorem sideR {n : ℕ} (gs : List Gate) (ρ : X n → X n)
    (hρ : ∀ j : Fin n, (fun x : X n => ρ x j) ∈ initial n) (hgs : FanInTwo ⟨gs,0⟩)
    (Z : Finset ℕ) (hZ : ∀ i ∈ Z, GoodR gs n ρ i) (o : ℕ) :
    Der (initial n) (fun x => om gs n o (ρ x)) (gs.length - Z.card) ∧ Z.card ≤ gs.length := by
  classical
  have hcnt := cntRange (fun i => decide (i ∈ Z)) n gs.length Z
    (fun i hi => ⟨(hZ i hi).1,(hZ i hi).2.1,by simpa using hi⟩)
  have hle : (List.range' n gs.length).countP (fun i => decide (i ∈ Z)) ≤ gs.length := by
    have := List.countP_le_length (p := fun i => decide (i ∈ Z)) (l := List.range' n gs.length)
    simpa using this
  refine ⟨?_,by omega⟩
  have hR := simFree (α := X n) (fun i => decide (i ∈ Z)) gs hgs
    (fun x => List.ofFn (ρ x)) n (by simp) (initial n)
    (fun U => (fun x => om gs n o (ρ x)) ∈ U)
    (fun c => Or.inl ⟨c,rfl⟩)
    (by
      intro i
      by_cases hi : i < n
      · convert hρ ⟨i,hi⟩ using 1
        funext x
        simp [atWire, hi]
      · exact Or.inl ⟨false,funext fun x => by simp [atWire, hi]⟩)
    (by
      intro i _ _ hp U hU hpre
      exact (hZ i (by simpa using hp)).2.2 U hU hpre)
    (fun U _ hU => hU o)
  exact extendD (derR hR) (fun _ e => e) (by omega)

theorem u2z {n : ℕ} (v : X n) (z w : Fin n) (hzw : z ≠ w) (a b : Bool) : u2 v z w a b z = a := by
  simp [u2, Function.update_of_ne hzw]

theorem u2w {n : ℕ} (v : X n) (z w : Fin n) (a b : Bool) : u2 v z w a b w = b := by
  simp [u2]

theorem u2swap {n : ℕ} (v : X n) (z w : Fin n) (hzw : z ≠ w) (a b : Bool) :
    u2 v z w a b = u2 v w z b a := by
  simp only [u2]
  exact Function.update_comm hzw a b v

theorem u2init {n : ℕ} (z w : Fin n) (a b : Bool) (j : Fin n) :
    (fun v : X n => u2 v z w a b j) ∈ initial n := by
  by_cases hw : j = w
  · exact Or.inl ⟨b,funext fun v => by simp [u2, hw]⟩
  · by_cases hz : j = z
    · subst hz
      exact Or.inl ⟨a,funext fun v => by simp [u2, Function.update_of_ne hw]⟩
    · exact Or.inr ⟨j,funext fun v => by simp [u2, Function.update_of_ne hw, Function.update_of_ne hz]⟩

theorem cutX {n : ℕ} (gs : List Gate) (z : Fin n) (Q : ℕ → Prop) (hQz : Q z.val) (v : X n)
    (hQ : ∀ A t B, gs = A ++ t :: B → ¬ Q (n + A.length) →
      (∃ i ∈ active t, Q i ∧ i < n + A.length) →
      om gs n (n + A.length) v = om gs n (n + A.length) (flp z v)) :
    ∀ i, ¬ Q i → om gs n i v = om gs n i (flp z v) := by
  refine sens gs z Q v hQz (fun A t B hd hq hpre => ?_)
  by_cases hx : ∃ i ∈ active t, Q i ∧ i < n + A.length
  · have := hQ A t B hd hq hx
    rw [omWire hd, omWire hd] at this
    exact this
  · refine val_congr t _ _ (fun i hi => ?_)
    by_cases hqi : Q i
    · have hge : n + A.length ≤ i := by
        by_contra hc
        exact hx ⟨i,hi,hqi,by omega⟩
      rw [W_beyond _ _ _ (by simp; omega), W_beyond _ _ _ (by simp; omega)]
    · exact hpre i hqi

theorem updFlp {n : ℕ} {P : X n → Prop} (z : Fin n) (h : ∀ v, P v → P (flp z v)) (v : X n)
    (hv : P v) (a : Bool) : P (Function.update v z a) := by
  by_cases e : v z = a
  · rw [selfUpd v z a e]; exact hv
  · have : a = !(v z) := by cases a <;> cases hh : v z <;> simp_all
    rw [this]
    exact h v hv

theorem mixKey : ∀ (p al be f00 f10 f01 f11 : Bool),
    (bn (!p) (bn p false be) (bn p false al) = bn (!p) (bn p false be) (bn p true al) → f00 = f10) →
    (bn (!p) (bn p true be) (bn p false al) = bn (!p) (bn p true be) (bn p true al) → f01 = f11) →
    ((bn (!p) (bn p false be) (bn p false al) = bn (!p) (bn p true be) (bn p false al) → f00 = f01) ∨
      al = !p) →
    ((bn (!p) (bn p false be) (bn p true al) = bn (!p) (bn p true be) (bn p true al) → f10 = f11) ∨
      al = !p) →
    f10 ≠ f01 → f00 = f11 → False := by
  decide

theorem mixNo {n : ℕ} (f : F n) (z w : Fin n) (hzw : z ≠ w) (p : Bool) (al be tp : F n)
    (Pt : X n → Prop) (v0 : X n) (h0 : Pt v0) (hPz : ∀ v, Pt v → Pt (flp z v))
    (hPw : ∀ v, Pt v → Pt (flp w v))
    (AS : ∀ v, f (u2 v z w true false) ≠ f (u2 v z w false true))
    (DGs : ∀ v, f (u2 v z w false false) = f (u2 v z w true true))
    (halz : ∀ v, Pt v → al (flp z v) = al v) (halw : ∀ v, Pt v → al (flp w v) = al v)
    (hbez : ∀ v, Pt v → be (flp z v) = be v) (hbew : ∀ v, Pt v → be (flp w v) = be v)
    (htp : ∀ v, tp v = bn (!p) (bn p (v w) (be v)) (bn p (v z) (al v)))
    (Kz : ∀ v, Pt v → tp v = tp (flp z v) → f v = f (flp z v))
    (Kw : (∀ v, Pt v → tp v = tp (flp w v) → f v = f (flp w v)) ∨ ∀ v, Pt v → al v = !p) :
    False := by
  have cl : ∀ a b, Pt (u2 v0 z w a b) ∧ al (u2 v0 z w a b) = al v0 ∧ be (u2 v0 z w a b) = be v0 :=
    fun a b => updFlp (P := fun v => Pt v ∧ al v = al v0 ∧ be v = be v0) w
      (fun v hv => ⟨hPw v hv.1,by rw [halw v hv.1]; exact hv.2.1,by rw [hbew v hv.1]; exact hv.2.2⟩) _
      (updFlp (P := fun v => Pt v ∧ al v = al v0 ∧ be v = be v0) z
        (fun v hv => ⟨hPz v hv.1,by rw [halz v hv.1]; exact hv.2.1,by rw [hbez v hv.1]; exact hv.2.2⟩)
        v0 ⟨h0,rfl,rfl⟩ a) b
  have fz : ∀ b, flp z (u2 v0 z w false b) = u2 v0 z w true b := by
    intro b
    have e : u2 v0 z w false b z = false := u2z v0 z w hzw false b
    funext j
    simp only [flp, e]
    by_cases hj : j = z
    · subst hj; simp [u2, Function.update_of_ne hzw]
    · by_cases hw : j = w
      · subst hw; simp [u2, Function.update_of_ne hj]
      · simp [u2, Function.update_of_ne hj, Function.update_of_ne hw]
  have fw : ∀ a, flp w (u2 v0 z w a false) = u2 v0 z w a true := by
    intro a
    have e : u2 v0 z w a false w = false := u2w v0 z w a false
    funext j
    simp only [flp, e]
    by_cases hw : j = w
    · subst hw; simp [u2]
    · simp [u2, Function.update_of_ne hw]
  have tv : ∀ a b, tp (u2 v0 z w a b) = bn (!p) (bn p b (be v0)) (bn p a (al v0)) := fun a b => by
    rw [htp, u2w, u2z _ _ _ hzw, (cl a b).2.1, (cl a b).2.2]
  refine mixKey p (al v0) (be v0) (f (u2 v0 z w false false)) (f (u2 v0 z w true false))
    (f (u2 v0 z w false true)) (f (u2 v0 z w true true)) ?_ ?_ ?_ ?_ (AS v0) (DGs v0)
  · intro h
    have := Kz _ (cl false false).1 (by rw [fz, tv, tv]; exact h)
    rwa [fz] at this
  · intro h
    have := Kz _ (cl false true).1 (by rw [fz, tv, tv]; exact h)
    rwa [fz] at this
  · rcases Kw with K | K
    · left
      intro h
      have := K _ (cl false false).1 (by rw [fw, tv, tv]; exact h)
      rwa [fw] at this
    · exact Or.inr (K v0 h0)
  · rcases Kw with K | K
    · left
      intro h
      have := K _ (cl true false).1 (by rw [fw, tv, tv]; exact h)
      rwa [fw] at this
    · exact Or.inr (K v0 h0)

theorem wShape {n : ℕ} {f : F n} {gs : List Gate} {o : ℕ} (h : Mn n f gs o) (i q : ℕ)
    (hr : rdw gs n i q) :
    ∃ A t B, gs = A ++ t :: B ∧ q = n + A.length ∧ i < n + A.length ∧ i ∈ active t ∧
      (((∀ j ∈ active t, j = i) ∧ ∀ v, om gs n q v = !(om gs n i v)) ∨
        ∃ a p, a ≠ i ∧ a < n + A.length ∧ a ∈ active t ∧ (∀ j ∈ active t, j = i ∨ j = a) ∧
          ∀ v, om gs n q v = bn p (om gs n i v) (om gs n a v)) := by
  obtain ⟨A,t,B,hd,rfl,hia⟩ := hr
  have hmem : t ∈ gs := by rw [hd]; simp
  rcases shape t (h.1 t hmem).1 (h.1 t hmem).2 i hia with ⟨_,hv⟩ | ⟨hall,hv⟩ | ⟨p,a,hai,haa,hall,hv⟩
  · exact (mCopyNo h hd i hv).elim
  · obtain ⟨hlt,he⟩ := mNegV h hd i hv
    exact ⟨A,t,B,hd,rfl,hlt,hia,Or.inl ⟨hall,he⟩⟩
  · obtain ⟨hlt,ha,he⟩ := mBinV h hd p i a hv
    exact ⟨A,t,B,hd,rfl,hlt,hia,Or.inr ⟨a,p,hai,ha,haa,hall,he⟩⟩

theorem noRR {n : ℕ} {f : F n} {gs : List Gate} {o : ℕ} (h : Mn n f gs o) (z : Fin n) (i q : ℕ)
    (hi : rdw gs n z.val i) (hq : rdw gs n z.val q) : ¬ rdw gs n i q := by
  intro hrd
  obtain ⟨A,t,B,hd,rfl,hlt,hia,hsh⟩ := wShape h i _ hrd
  have hz2 : z.val ∈ active t := by
    obtain ⟨A2,t2,B2,hd2,e2,hz2⟩ := hq
    obtain ⟨rfl,rfl⟩ := sameGate hd hd2 (by omega)
    exact hz2
  have hige : n ≤ i := by
    obtain ⟨A1,t1,B1,hd1,e1,_⟩ := hi
    omega
  have hzi : z.val ≠ i := by have := z.isLt; omega
  rcases hsh with ⟨hall,_⟩ | ⟨a,p,hai,ha,haa,hall,he⟩
  · exact hzi (hall _ hz2)
  · have haz : a = z.val := by
      rcases hall _ hz2 with e | e
      · exact absurd e hzi
      · exact e.symm
    subst haz
    rcases zShape h z i hi with he0 | ⟨A',t',B',a',p',hd',rfl,_,ha',_,_,_,he'⟩
    · obtain ⟨x,hx⟩ := mNC h hd (!p)
      apply hx
      rw [he x, he0 x, omIn]
      cases p <;> cases x z <;> simp [bn]
    · by_cases hp : p = p'
      · subst hp
        exact mDup h hd (n + A'.length) hlt (fun x => by
          rw [he x, he' x, omIn]
          cases p <;> cases x z <;> cases om gs n a' x <;> simp [bn])
      · exact mDup h hd z.val (by have := z.isLt; omega) (fun x => by
          rw [he x, he' x, omIn]
          revert hp
          cases p <;> cases p' <;> cases x z <;> cases om gs n a' x <;> simp [bn])

theorem cGood {n : ℕ} {f : F n} {gs : List Gate} {o : ℕ} (h : Mn n f gs o) (z : Fin n)
    (b c : Bool) (i q : ℕ) (hc : ∀ v, om gs n i (Function.update v z b) = c)
    (hq : rdw gs n i q) : Good gs n z b q := by
  obtain ⟨A',t',B',hd',rfl,ha'⟩ := hq
  have := decLen hd'
  exact ⟨by omega,by omega,freeRead z b h.1 hd' _ ha' c hc⟩

theorem oCx {n : ℕ} {f : F n} {gs : List Gate} {o : ℕ} (h : Mn n f gs o) (z : Fin n)
    (ncb : ∀ b : Bool, ∃ v v', v z = b ∧ v' z = b ∧ f v ≠ f v') (b c : Bool)
    (hc : ∀ v, om gs n o (Function.update v z b) = c) : False := by
  obtain ⟨w,w',hw1,hw2,hw⟩ := ncb b
  apply hw
  rw [← h.2.2.2, ← h.2.2.2, ← selfUpd w z b hw1, ← selfUpd w' z b hw2, hc, hc]

def BinD (gs : List Gate) (n : ℕ) (z : Fin n) (i a : ℕ) (p : Bool) : Prop :=
  ∃ A t B, gs = A ++ t :: B ∧ i = n + A.length ∧ a ≠ z.val ∧ a < n + A.length ∧
    a ∈ active t ∧ (∀ j ∈ active t, j = z.val ∨ j = a) ∧
    ∀ v, om gs n i v = bn p (v z) (om gs n a v)

def TD (gs : List Gate) (n : ℕ) (j T e : ℕ) (p : Bool) : Prop :=
  ∃ A t B, gs = A ++ t :: B ∧ T = n + A.length ∧ j < n + A.length ∧ e ≠ j ∧ e < n + A.length ∧
    e ∈ active t ∧ (∀ jj ∈ active t, jj = j ∨ jj = e) ∧
    ∀ v, om gs n T v = bn (!p) (om gs n j v) (om gs n e v)

theorem e4per {n : ℕ} {f : F n} {gs : List Gate} {o : ℕ} (h : Mn n f gs o) (hND : NDp gs n o)
    (z : Fin n) (ncb : ∀ b : Bool, ∃ v v', v z = b ∧ v' z = b ∧ f v ≠ f v')
    (R : Finset ℕ) (hR : ∀ i, i ∈ R ↔ rdw gs n z.val i) (hc2 : R.card = 2)
    (p : Bool) (j j' a a' : ℕ) (hj : j ∈ R) (hpair : ∀ i ∈ R, i = j ∨ i = j')
    (hb : BinD gs n z j a p) (hb' : BinD gs n z j' a' (!p)) :
    (∃ (b : Bool) (Z : Finset ℕ), 4 ≤ Z.card ∧ ∀ i ∈ Z, Good gs n z b i) ∨
      ∃ T e, (∀ q, rdw gs n j q ↔ q = T) ∧ TD gs n j T e p := by
  classical
  have hfree : ∀ b, ∀ i ∈ R, Good gs n z b i := fun b i hi =>
    freeIn gs h.1 z b i ((hR i).1 hi)
  obtain ⟨Aj,tj,Bj,hdj,ej,_,_,_,_,hej⟩ := hb
  obtain ⟨A',t',B',hd',ej',_,_,_,hall',hej'⟩ := hb'
  have cj : ∀ v, om gs n j (Function.update v z (!p)) = !p := fun v => by
    rw [hej]; cases p <;> simp [bn]
  have jo : j ≠ o := fun e => oCx h z ncb (!p) (!p) (fun v => by rw [← e]; exact cj v)
  have jr : n ≤ j ∧ j < n + gs.length := by have := decLen hdj; omega
  obtain ⟨T,hT⟩ := hND j jr.1 jr.2 jo
  have nR : ∀ q, rdw gs n j q → q ∉ R := fun q hq hqR =>
    noRR h z j q ((hR j).1 hj) ((hR q).1 hqR) hq
  have gd : ∀ q, rdw gs n j q → Good gs n z (!p) q := fun q hq =>
    cGood h z (!p) (!p) j q cj hq
  by_cases hs : ∀ q, rdw gs n j q → q = T
  swap
  · push Not at hs
    obtain ⟨q,hq,hqT⟩ := hs
    left
    refine ⟨!p,insert q (insert T R),?_,fun k hk => ?_⟩
    · rw [Finset.card_insert_of_notMem (by simp [hqT, nR q hq]),
        Finset.card_insert_of_notMem (nR T hT), hc2]
    · rw [Finset.mem_insert, Finset.mem_insert] at hk
      rcases hk with rfl | rfl | hk
      · exact gd _ hq
      · exact gd _ hT
      · exact hfree _ k hk
  obtain ⟨A,t,B,hd,rfl,hlt,hia,hsh⟩ := wShape h j _ hT
  have rdj' : rdw gs n (n + A.length) j' →
      ∀ v, om gs n j' v = bn (!p) (v z) (om gs n (n + A.length) v) := by
    intro hrj
    obtain ⟨A2,t2,B2,hd2,e2,hin⟩ := hrj
    obtain ⟨rfl,rfl⟩ := sameGate hd' hd2 (by omega)
    have e : a' = n + A.length := by
      rcases hall' _ hin with e | e
      · have := z.isLt; omega
      · exact e.symm
    intro v
    rw [hej', e]
  have fin : ∀ c' : Bool, (∀ v, om gs n (n + A.length) (Function.update v z (!p)) = c') →
      ¬ rdw gs n (n + A.length) j' →
      ∃ (b : Bool) (Z : Finset ℕ), 4 ≤ Z.card ∧ ∀ i ∈ Z, Good gs n z b i := by
    intro c' hc' hnj
    have To : n + A.length ≠ o := fun e => oCx h z ncb (!p) c' (fun v => by rw [← e]; exact hc' v)
    have := decLen hd
    obtain ⟨u,hu⟩ := hND _ (by omega) (by omega) To
    obtain ⟨Au,tu,Bu,hdu,eu,hltu,_,_⟩ := wShape h _ u hu
    have huR : u ∉ R := by
      intro huR
      rcases hpair u huR with e | e
      · omega
      · exact hnj (e ▸ hu)
    refine ⟨!p,insert u (insert (n + A.length) R),?_,fun k hk => ?_⟩
    · rw [Finset.card_insert_of_notMem (by simp [huR]; omega),
        Finset.card_insert_of_notMem (nR _ hT), hc2]
    · rw [Finset.mem_insert, Finset.mem_insert] at hk
      rcases hk with rfl | rfl | hk
      · exact cGood h z (!p) c' _ _ hc' hu
      · exact gd _ hT
      · exact hfree _ k hk
  rcases hsh with ⟨_,he⟩ | ⟨e,q,hei,hel,hea,hall,he⟩
  · left
    refine fin p (fun v => by rw [he, cj]; simp) (fun hrj => ?_)
    obtain ⟨x,hx⟩ := mNC h hd' p
    apply hx
    rw [← ej', rdj' hrj, he x, hej x]
    cases p <;> cases x z <;> cases om gs n a x <;> simp [bn]
  · by_cases hqp : q = p
    · subst hqp
      left
      refine fin (!q) (fun v => by rw [he, cj]; cases q <;> simp [bn]) (fun hrj => ?_)
      exact mDup h hd' z.val (by have := z.isLt; omega) (fun x => by
        rw [← ej', rdj' hrj, he x, hej x, omIn]
        cases q <;> cases x z <;> cases om gs n a x <;> cases om gs n e x <;> simp [bn])
    · have hq2 : q = !p := by cases q <;> cases p <;> simp_all
      subst hq2
      right
      exact ⟨n + A.length,e,fun q' => ⟨hs q',fun e' => e' ▸ hT⟩,A,t,B,hd,rfl,hlt,hei,hel,hea,hall,he⟩

theorem gamMk {n : ℕ} (gs : List Gate) (z : Fin n) (j1 j2 T1 T2 a1 a2 e1 e2 : ℕ)
    (hrd : ∀ i, rdw gs n z.val i ↔ i = j1 ∨ i = j2) (hne : j1 ≠ j2) (hT : T1 ≠ T2)
    (b1 : BinD gs n z j1 a1 true) (b2 : BinD gs n z j2 a2 false)
    (s1 : ∀ q, rdw gs n j1 q ↔ q = T1) (s2 : ∀ q, rdw gs n j2 q ↔ q = T2)
    (t1 : TD gs n j1 T1 e1 true) (t2 : TD gs n j2 T2 e2 false) : Gam gs n z := by
  refine ⟨fun q => cond q j1 j2,fun q => cond q T1 T2,fun q => cond q a1 a2,
    fun q => cond q e1 e2,fun i => ?_,hne,hT,fun q => ?_⟩
  · rw [hrd]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨true,rfl⟩
      · exact ⟨false,rfl⟩
    · rintro ⟨q,rfl⟩
      cases q
      · exact Or.inr rfl
      · exact Or.inl rfl
  · cases q
    · exact ⟨b2,s2,t2⟩
    · exact ⟨b1,s1,t1⟩

theorem elim4 {n : ℕ} {f : F n} {gs : List Gate} {o : ℕ} (h : Mn n f gs o) (hND : NDp gs n o)
    (z : Fin n) (dep : ∃ v, f (flp z v) ≠ f v)
    (ncb : ∀ b : Bool, ∃ v v', v z = b ∧ v' z = b ∧ f v ≠ f v') :
    (∃ (b : Bool) (Z : Finset ℕ), 4 ≤ Z.card ∧ ∀ i ∈ Z, Good gs n z b i) ∨ Alp gs n z ∨
      Bet gs n z ∨ Gam gs n z := by
  classical
  obtain ⟨R,hR⟩ := rdFin gs n z.val
  have hfree : ∀ b, ∀ i ∈ R, Good gs n z b i := fun b i hi =>
    freeIn gs h.1 z b i ((hR i).1 hi)
  have oz : o ≠ z.val := by
    obtain ⟨w,w',hw1,hw2,hw⟩ := ncb true
    intro ho
    apply hw
    rw [← h.2.2.2, ← h.2.2.2, ho, omIn, omIn, hw1, hw2]
  have zc : ∀ i ∈ R, ∃ b c, ∀ v, om gs n i (Function.update v z b) = c := by
    intro i hi
    rcases zShape h z i ((hR i).1 hi) with he | ⟨A,t,B,a,p,hd,rfl,_,_,_,_,_,he⟩
    · exact ⟨true,false,fun v => by rw [he]; simp⟩
    · exact ⟨!p,!p,fun v => by rw [he]; cases p <;> simp [bn]⟩
  have rng : ∀ i ∈ R, n ≤ i ∧ i < n + gs.length := by
    intro i hi
    obtain ⟨A,t,B,hd,rfl,_⟩ := (hR i).1 hi
    have := decLen hd
    omega
  have rdr : ∀ i ∈ R, ∀ b c, (∀ v, om gs n i (Function.update v z b) = c) →
      ∃ q, rdw gs n i q ∧ q ∉ R := by
    intro i hi b c hc
    obtain ⟨q,hq⟩ := hND i (rng i hi).1 (rng i hi).2
      (fun e => oCx h z ncb b c (fun v => by rw [← e]; exact hc v))
    exact ⟨q,hq,fun hqR => noRR h z i q ((hR i).1 hi) ((hR q).1 hqR) hq⟩
  rcases Nat.lt_or_ge R.card 4 with hc | hc
  swap
  · exact Or.inl ⟨false,R,hc,hfree false⟩
  have hc4 : R.card = 0 ∨ R.card = 1 ∨ R.card = 2 ∨ R.card = 3 := by omega
  rcases hc4 with hc0 | hc1 | hc2 | hc3
  · exfalso
    rw [Finset.card_eq_zero] at hc0
    exact closedOff h z dep oz ∅ (fun i hi => by
      have := (hR i).2 hi
      rw [hc0] at this
      exact this) (fun i hi => by simp at hi) (by simp)
  · obtain ⟨i0,hi0⟩ := Finset.card_eq_one.1 hc1
    have hsole : ∀ i, rdw gs n z.val i → i = i0 := fun i hi => by
      have := (hR i).2 hi
      rw [hi0] at this
      simpa using this
    have hi0R : i0 ∈ R := by rw [hi0]; simp
    rcases zShape h z i0 ((hR i0).1 hi0R) with he0 | ⟨A,t,B,a,p,hd,rfl,haz,ha,haa,hza,hall,he⟩
    · obtain ⟨A,t,B,hd,rfl,_⟩ := (hR i0).1 hi0R
      exact Or.inr (Or.inl ⟨A,t,B,hd,hsole,he0⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨A,t,B,a,p,hd,hsole,haz,ha,haa,hza,hall,he⟩))
  · obtain ⟨i1,i2,hne,hR2⟩ := Finset.card_eq_two.1 hc2
    have h1 : i1 ∈ R := by rw [hR2]; simp
    have h2 : i2 ∈ R := by rw [hR2]; simp
    have hpair : ∀ i ∈ R, i = i1 ∨ i = i2 := by
      intro i hi
      rw [hR2] at hi
      simpa using hi
    have common : ∀ b c1 c2, (∀ v, om gs n i1 (Function.update v z b) = c1) →
        (∀ v, om gs n i2 (Function.update v z b) = c2) →
        ∃ (b : Bool) (Z : Finset ℕ), 4 ≤ Z.card ∧ ∀ i ∈ Z, Good gs n z b i := by
      intro b c1 c2 k1 k2
      obtain ⟨t1,ht1,n1⟩ := rdr i1 h1 b c1 k1
      obtain ⟨t2,ht2,n2⟩ := rdr i2 h2 b c2 k2
      by_cases ht : t1 = t2
      · subst ht
        obtain ⟨A,t,B,hd,rfl,hlt,hia,hsh⟩ := wShape h i1 _ ht1
        have hlt2 : i2 < n + A.length := by
          obtain ⟨_,_,_,_,e,l,_,_⟩ := wShape h i2 _ ht2
          omega
        have hi2a : i2 ∈ active t := by
          obtain ⟨A2,t2,B2,hd2,e2,hin⟩ := ht2
          obtain ⟨rfl,rfl⟩ := sameGate hd hd2 (by omega)
          exact hin
        have kt : ∃ c, ∀ v, om gs n (n + A.length) (Function.update v z b) = c := by
          rcases hsh with ⟨hall,_⟩ | ⟨a,p,hai,_,_,hall,he⟩
          · exact absurd (hall _ hi2a).symm hne
          · have e : a = i2 := by
              rcases hall _ hi2a with e | e
              · exact absurd e.symm hne
              · exact e.symm
            exact ⟨bn p c1 c2,fun v => by rw [he, e, k1, k2]⟩
        obtain ⟨c,kc⟩ := kt
        have To : n + A.length ≠ o := fun e => oCx h z ncb b c (fun v => by rw [← e]; exact kc v)
        have := decLen hd
        obtain ⟨u,hu⟩ := hND _ (by omega) (by omega) To
        obtain ⟨Au,tu,Bu,hdu,eu,hltu,_,_⟩ := wShape h _ u hu
        have huR : u ∉ R := by
          intro huR
          rcases hpair u huR with e | e <;> omega
        refine ⟨b,insert u (insert (n + A.length) R),?_,fun k hk => ?_⟩
        · rw [Finset.card_insert_of_notMem (by simp [huR]; omega),
            Finset.card_insert_of_notMem n1, hc2]
        · rw [Finset.mem_insert, Finset.mem_insert] at hk
          rcases hk with rfl | rfl | hk
          · exact cGood h z b c _ _ kc hu
          · exact cGood h z b c1 _ _ k1 ht1
          · exact hfree _ k hk
      · refine ⟨b,insert t1 (insert t2 R),?_,fun k hk => ?_⟩
        · rw [Finset.card_insert_of_notMem (by simp [ht, n1]),
            Finset.card_insert_of_notMem n2, hc2]
        · rw [Finset.mem_insert, Finset.mem_insert] at hk
          rcases hk with rfl | rfl | hk
          · exact cGood h z b c1 _ _ k1 ht1
          · exact cGood h z b c2 _ _ k2 ht2
          · exact hfree _ k hk
    rcases zShape h z i1 ((hR i1).1 h1) with e1 | ⟨A1,t1,B1,a1,p1,hd1,ei1,haz1,ha1,haa1,_,hall1,he1⟩
    · obtain ⟨b,c,k2⟩ := zc i2 h2
      exact Or.inl (common b (!b) c (fun v => by rw [e1]; simp) k2)
    rcases zShape h z i2 ((hR i2).1 h2) with e2 | ⟨A2,t2,B2,a2,p2,hd2,ei2,haz2,ha2,haa2,_,hall2,he2⟩
    · obtain ⟨b,c,k1⟩ := zc i1 h1
      exact Or.inl (common b c (!b) k1 (fun v => by rw [e2]; simp))
    have k1 : ∀ v, om gs n i1 (Function.update v z (!p1)) = !p1 := fun v => by
      rw [he1]; cases p1 <;> simp [bn]
    have k2 : ∀ v, om gs n i2 (Function.update v z (!p2)) = !p2 := fun v => by
      rw [he2]; cases p2 <;> simp [bn]
    by_cases hp : p1 = p2
    · subst hp
      exact Or.inl (common (!p1) (!p1) (!p1) k1 k2)
    have hp2 : p2 = !p1 := by cases p1 <;> cases p2 <;> simp_all
    subst hp2
    have b1 : BinD gs n z i1 a1 p1 := ⟨A1,t1,B1,hd1,ei1,haz1,ha1,haa1,hall1,he1⟩
    have b2 : BinD gs n z i2 a2 (!p1) := ⟨A2,t2,B2,hd2,ei2,haz2,ha2,haa2,hall2,he2⟩
    have b1' : BinD gs n z i1 a1 (!(!p1)) := by rw [Bool.not_not]; exact b1
    rcases e4per h hND z ncb R hR hc2 p1 i1 i2 a1 a2 h1 hpair b1 b2 with hl | ⟨T1,e1,hs1,hT1⟩
    · exact Or.inl hl
    rcases e4per h hND z ncb R hR hc2 (!p1) i2 i1 a2 a1 h2 (fun i hi => (hpair i hi).symm) b2 b1'
      with hl | ⟨T2,e2,hs2,hT2⟩
    · exact Or.inl hl
    have hT12 : T1 ≠ T2 := by
      intro e
      subst e
      obtain ⟨A,t,B,hd,rfl,_,hei,hel,_,hall,he⟩ := hT1
      have hi2a : i2 ∈ active t := by
        obtain ⟨A3,t3,B3,hd3,e3,hin⟩ := (hs2 (n + A.length)).2 rfl
        obtain ⟨rfl,rfl⟩ := sameGate hd hd3 (by omega)
        exact hin
      have e : e1 = i2 := by
        rcases hall _ hi2a with e | e
        · exact absurd e.symm hne
        · exact e.symm
      subst e
      exact mDup h hd e1 hel (fun x => by
        rw [he x, he1 x, he2 x]
        cases p1 <;> cases x z <;> cases om gs n a1 x <;> cases om gs n a2 x <;> simp [bn])
    have hrd : ∀ i, rdw gs n z.val i ↔ i = i1 ∨ i = i2 := fun i =>
      ⟨fun hi => hpair i ((hR i).2 hi),fun hi => by
        rcases hi with rfl | rfl
        · exact (hR _).1 h1
        · exact (hR _).1 h2⟩
    have hrd' : ∀ i, rdw gs n z.val i ↔ i = i2 ∨ i = i1 := fun i =>
      ⟨fun hi => ((hrd i).1 hi).symm,fun hi => (hrd i).2 hi.symm⟩
    right; right; right
    cases p1
    · exact gamMk gs z i2 i1 T2 T1 a2 a1 e2 e1 hrd' hne.symm hT12.symm b2 b1 hs2 hs1 hT2 hT1
    · exact gamMk gs z i1 i2 T1 T2 a1 a2 e1 e2 hrd hne hT12 b1 b2 hs1 hs2 hT1 hT2
  · obtain ⟨i,hi⟩ := Finset.card_pos.1 (by omega : 0 < R.card)
    obtain ⟨b,c,hc'⟩ := zc i hi
    obtain ⟨q,hq,hqR⟩ := rdr i hi b c hc'
    refine Or.inl ⟨b,insert q R,by rw [Finset.card_insert_of_notMem hqR]; omega,fun k hk => ?_⟩
    rw [Finset.mem_insert] at hk
    rcases hk with rfl | hk
    · exact cGood h z b c _ _ hc' hq
    · exact hfree b k hk

theorem five5 {n : ℕ} {gs : List Gate} (ρ : X n → X n) (a b c d e : ℕ)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (hbc : b ≠ c) (hbd : b ≠ d)
    (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (ga : GoodR gs n ρ a) (gb : GoodR gs n ρ b) (gc : GoodR gs n ρ c) (gd : GoodR gs n ρ d)
    (ge : GoodR gs n ρ e) : ∃ Z : Finset ℕ, 5 ≤ Z.card ∧ ∀ i ∈ Z, GoodR gs n ρ i := by
  classical
  refine ⟨{a,b,c,d,e},?_,?_⟩
  · rw [Finset.card_insert_of_notMem (by simp [hab,hac,had,hae]),
      Finset.card_insert_of_notMem (by simp [hbc,hbd,hbe]),
      Finset.card_insert_of_notMem (by simp [hcd,hce]), Finset.card_pair hde]
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> assumption

theorem gamGam {n : ℕ} {f : F n} {gs : List Gate} {o : ℕ} (hM : Mn n f gs o) (hND : NDp gs n o)
    (x y : Fin n) (hxy : x ≠ y)
    (ocd : ∀ (c k : Bool) (i : ℕ), (∀ v, om gs n i (u2 v x y c c) = k) → o ≠ i)
    (hGx : Gam gs n x) (hGy : Gam gs n y) :
    ∃ (c : Bool) (Z : Finset ℕ), 5 ≤ Z.card ∧ ∀ i ∈ Z, GoodR gs n (fun v => u2 v x y c c) i := by
  classical
  obtain ⟨Gx,Tx,ax,ex,hRx,hGxne,hTxne,hpx⟩ := hGx
  obtain ⟨Gy,Ty,ay,ey,hRy,hGyne,hTyne,hpy⟩ := hGy
  have eqGx : ∀ p v, om gs n (Gx p) v = bn p (v x) (om gs n (ax p) v) := fun p => by
    obtain ⟨_,_,_,_,_,_,_,_,_,h⟩ := (hpx p).1
    exact h
  have eqGy : ∀ p v, om gs n (Gy p) v = bn p (v y) (om gs n (ay p) v) := fun p => by
    obtain ⟨_,_,_,_,_,_,_,_,_,h⟩ := (hpy p).1
    exact h
  have eqTx : ∀ p v, om gs n (Tx p) v = bn (!p) (om gs n (Gx p) v) (om gs n (ex p) v) := fun p => by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,h⟩ := (hpx p).2.2
    exact h
  have ltx : ∀ p, Gx p < Tx p := fun p => by
    obtain ⟨_,_,_,_,hT,hl,_⟩ := (hpx p).2.2
    omega
  have lty : ∀ p, Gy p < Ty p := fun p => by
    obtain ⟨_,_,_,_,hT,hl,_⟩ := (hpy p).2.2
    omega
  have bdx : ∀ p, n ≤ Tx p ∧ Tx p < n + gs.length := fun p => by
    obtain ⟨_,_,_,hd,hT,_⟩ := (hpx p).2.2
    have := decLen hd
    omega
  have rTx : ∀ p, rdw gs n (Gx p) (Tx p) := fun p => ((hpx p).2.1 _).2 rfl
  have rTy : ∀ p, rdw gs n (Gy p) (Ty p) := fun p => ((hpy p).2.1 _).2 rfl
  have rGx : ∀ p, rdw gs n x.val (Gx p) := fun p => (hRx _).2 ⟨p,rfl⟩
  have rGy : ∀ p, rdw gs n y.val (Gy p) := fun p => (hRy _).2 ⟨p,rfl⟩
  have neGx : ∀ p, Gx p ≠ Gx (!p) := by
    intro p
    cases p
    · exact fun e => hGxne e.symm
    · exact hGxne
  have neGy : ∀ p, Gy p ≠ Gy (!p) := by
    intro p
    cases p
    · exact fun e => hGyne e.symm
    · exact hGyne
  have neTx : ∀ p, Tx p ≠ Tx (!p) := by
    intro p
    cases p
    · exact fun e => hTxne e.symm
    · exact hTxne
  have neTy : ∀ p, Ty p ≠ Ty (!p) := by
    intro p
    cases p
    · exact fun e => hTyne e.symm
    · exact hTyne
  have nTxG : ∀ q q', Tx q ≠ Gx q' := fun q q' e =>
    noRR hM x (Gx q) (Tx q) (rGx q) (by rw [e]; exact rGx q') (rTx q)
  have nTyG : ∀ q q', Ty q ≠ Gy q' := fun q q' e =>
    noRR hM y (Gy q) (Ty q) (rGy q) (by rw [e]; exact rGy q') (rTy q)
  have cx : ∀ c v, om gs n x.val (u2 v x y c c) = c := fun c v => by
    rw [omIn, u2z v x y hxy]
  have cy : ∀ c v, om gs n y.val (u2 v x y c c) = c := fun c v => by
    rw [omIn, u2w]
  have goodx : ∀ c q, GoodR gs n (fun v => u2 v x y c c) (Gx q) := fun c q =>
    goodRd _ hM.1 x.val c (cx c) _ (rGx q)
  have goody : ∀ c q, GoodR gs n (fun v => u2 v x y c c) (Gy q) := fun c q =>
    goodRd _ hM.1 y.val c (cy c) _ (rGy q)
  have dGx : ∀ q c v, c = (!q) → om gs n (Gx q) (u2 v x y c c) = c := by
    intro q c v h
    rw [eqGx, u2z v x y hxy, h]
    cases q <;> simp [bn]
  have dGy : ∀ q c v, c = (!q) → om gs n (Gy q) (u2 v x y c c) = c := by
    intro q c v h
    rw [eqGy, u2w, h]
    cases q <;> simp [bn]
  have shFacts : ∀ q, rdw gs n y.val (Gx q) → ax q = y.val ∧ Gx q = Gy q ∧ Tx q = Ty q := by
    intro q hr
    obtain ⟨A,t,B,hd,hG,_,_,_,hall,_⟩ := (hpx q).1
    obtain ⟨A',t',B',hd',e',hy'⟩ := hr
    obtain ⟨rfl,rfl⟩ := sameGate hd hd' (by omega)
    have hax : ax q = y.val := by
      rcases hall _ hy' with e | e
      · exact absurd (Fin.ext e) hxy.symm
      · exact e.symm
    obtain ⟨r,hr⟩ := (hRy _).1 ⟨A,t,B,hd,hG,hy'⟩
    have hrq : r = q ∨ r = !q := by cases r <;> cases q <;> simp
    have hGG : Gx q = Gy q := by
      rcases hrq with rfl | rfl
      · exact hr
      · exfalso
        obtain ⟨v,hvx,hvy⟩ : ∃ v : X n, v x = (!q) ∧ v y = q :=
          ⟨u2 (fun _ => false) x y (!q) q,u2z _ _ _ hxy _ _,u2w _ _ _ _ _⟩
        have e1 := eqGx q v
        rw [hax, omIn, hvx, hvy] at e1
        have e2 := eqGy (!q) v
        rw [← hr, e1, hvy] at e2
        cases q <;> simp [bn] at e2
    refine ⟨hax,hGG,?_⟩
    have := rTx q
    rw [hGG] at this
    exact ((hpy q).2.1 _).1 this
  have shared : ∀ p, rdw gs n y.val (Gx p) →
      ∃ (c : Bool) (Z : Finset ℕ), 5 ≤ Z.card ∧ ∀ i ∈ Z, GoodR gs n (fun v => u2 v x y c c) i := by
    intro p hsh
    obtain ⟨hax,hGG,hTT⟩ := shFacts p hsh
    have shc : ∀ c v, om gs n (Gx p) (u2 v x y c c) = c := by
      intro c v
      rw [eqGx, hax, omIn, u2z v x y hxy, u2w]
      cases p <;> cases c <;> simp [bn]
    have Bc : ∀ v, om gs n (Gx (!p)) (u2 v x y p p) = p := fun v => dGx (!p) p v (by simp)
    have Ec : ∀ v, om gs n (Gy (!p)) (u2 v x y p p) = p := fun v => dGy (!p) p v (by simp)
    have Cc : ∀ v, om gs n (Tx p) (u2 v x y p p) = p := by
      intro v
      rw [eqTx, shc]
      cases p <;> simp [bn]
    have gC : GoodR gs n (fun v => u2 v x y p p) (Tx p) := goodRd _ hM.1 (Gx p) p (shc p) _ (rTx p)
    have gV : GoodR gs n (fun v => u2 v x y p p) (Tx (!p)) :=
      goodRd _ hM.1 (Gx (!p)) p Bc _ (rTx (!p))
    have l1 := ltx p
    have l2 := ltx (!p)
    have l3 := lty (!p)
    by_cases hEB : Gy (!p) = Gx (!p)
    · have hsh2 : rdw gs n y.val (Gx (!p)) := by rw [← hEB]; exact rGy _
      obtain ⟨hax2,_,_⟩ := shFacts (!p) hsh2
      rcases Nat.lt_or_gt_of_ne (neTx p).symm with hlt | hgt
      · have ho : Tx p ≠ o := (ocd p p (Tx p) Cc).symm
        obtain ⟨u,hu⟩ := hND (Tx p) (bdx p).1 (bdx p).2 ho
        obtain ⟨A,t,B,hdu,rfl,hltu,_⟩ := wShape hM _ _ hu
        obtain ⟨Z,h5,hZ⟩ := five5 (gs := gs) (fun v => u2 v x y p p) (Gx p) (Gx (!p)) (Tx p)
          (Tx (!p)) (n + A.length) (neGx p) (by omega) (nTxG _ _).symm (by omega) (nTxG _ _).symm
          (by omega) (by omega) (by omega) (by omega) (by omega) (goodx p p) (goodx p (!p)) gC gV
          (goodRd _ hM.1 (Tx p) p Cc _ hu)
        exact ⟨p,Z,h5,hZ⟩
      · have Bc' : ∀ v, om gs n (Gx (!p)) (u2 v x y (!p) (!p)) = (!p) := by
          intro v
          rw [eqGx, hax2, omIn, u2z v x y hxy, u2w]
          cases p <;> simp [bn]
        have Vc : ∀ v, om gs n (Tx (!p)) (u2 v x y (!p) (!p)) = (!p) := by
          intro v
          rw [eqTx, Bc']
          cases p <;> simp [bn]
        have ho : Tx (!p) ≠ o := (ocd (!p) (!p) (Tx (!p)) Vc).symm
        obtain ⟨u,hu⟩ := hND (Tx (!p)) (bdx _).1 (bdx _).2 ho
        obtain ⟨A,t,B,hdu,rfl,hltu,_⟩ := wShape hM _ _ hu
        obtain ⟨Z,h5,hZ⟩ := five5 (gs := gs) (fun v => u2 v x y (!p) (!p)) (Gx p) (Gx (!p)) (Tx p)
          (Tx (!p)) (n + A.length) (neGx p) (by omega) (nTxG _ _).symm (by omega) (nTxG _ _).symm
          (by omega) (by omega) (by omega) (by omega) (by omega) (goodx (!p) p) (goodx (!p) (!p))
          (goodRd _ hM.1 (Gx p) (!p) (shc (!p)) _ (rTx p))
          (goodRd _ hM.1 (Gx (!p)) (!p) Bc' _ (rTx (!p)))
          (goodRd _ hM.1 (Tx (!p)) (!p) Vc _ hu)
        exact ⟨!p,Z,h5,hZ⟩
    · have hAE : Gx p ≠ Gy (!p) := by rw [hGG]; exact neGy p
      have hCE : Tx p ≠ Gy (!p) := by rw [hTT]; exact nTyG _ _
      rcases Nat.lt_or_gt_of_ne hEB with hlt | hgt
      · obtain ⟨Z,h5,hZ⟩ := five5 (gs := gs) (fun v => u2 v x y p p) (Gx p) (Gx (!p)) (Tx p)
          (Gy (!p)) (Tx (!p)) (neGx p) (by omega) hAE (nTxG _ _).symm (nTxG _ _).symm
          (fun e => hEB e.symm) (by omega) hCE (neTx p) (by omega) (goodx p p) (goodx p (!p)) gC
          (goody p (!p)) gV
        exact ⟨p,Z,h5,hZ⟩
      · have hAT : Gx p ≠ Ty (!p) := by rw [hGG]; exact (nTyG _ _).symm
        have hCT : Tx p ≠ Ty (!p) := by rw [hTT]; exact neTy p
        obtain ⟨Z,h5,hZ⟩ := five5 (gs := gs) (fun v => u2 v x y p p) (Gx p) (Gx (!p)) (Tx p)
          (Gy (!p)) (Ty (!p)) (neGx p) (by omega) hAE hAT (nTxG _ _).symm
          (fun e => hEB e.symm) (by omega) hCE hCT (by omega) (goodx p p) (goodx p (!p)) gC
          (goody p (!p)) (goodRd _ hM.1 (Gy (!p)) p Ec _ (rTy (!p)))
        exact ⟨p,Z,h5,hZ⟩
  by_cases hsh : ∃ p, rdw gs n y.val (Gx p)
  · obtain ⟨p,hp⟩ := hsh
    exact shared p hp
  have nsh : ∀ p q, Gx p ≠ Gy q := fun p q e => hsh ⟨p,by rw [e]; exact rGy q⟩
  have hGx' := hGxne
  have hGy' := hGyne
  have caseX : ∀ p, Gx true ≤ Gx p → Gx false ≤ Gx p → Gy true ≤ Gx p → Gy false ≤ Gx p →
      ∃ (c : Bool) (Z : Finset ℕ), 5 ≤ Z.card ∧ ∀ i ∈ Z, GoodR gs n (fun v => u2 v x y c c) i := by
    intro p h1 h2 h3 h4
    have l := ltx p
    obtain ⟨Z,h5,hZ⟩ := five5 (gs := gs) (fun v => u2 v x y (!p) (!p)) (Gx true) (Gx false)
      (Gy true) (Gy false) (Tx p) hGx' (nsh _ _) (nsh _ _) (by omega) (nsh _ _) (nsh _ _)
      (by omega) hGy' (by omega) (by omega) (goodx _ _) (goodx _ _) (goody _ _) (goody _ _)
      (goodRd _ hM.1 (Gx p) (!p) (fun v => dGx p (!p) v rfl) _ (rTx p))
    exact ⟨!p,Z,h5,hZ⟩
  have caseY : ∀ p, Gx true ≤ Gy p → Gx false ≤ Gy p → Gy true ≤ Gy p → Gy false ≤ Gy p →
      ∃ (c : Bool) (Z : Finset ℕ), 5 ≤ Z.card ∧ ∀ i ∈ Z, GoodR gs n (fun v => u2 v x y c c) i := by
    intro p h1 h2 h3 h4
    have l := lty p
    obtain ⟨Z,h5,hZ⟩ := five5 (gs := gs) (fun v => u2 v x y (!p) (!p)) (Gx true) (Gx false)
      (Gy true) (Gy false) (Ty p) hGx' (nsh _ _) (nsh _ _) (by omega) (nsh _ _) (nsh _ _)
      (by omega) hGy' (by omega) (by omega) (goodx _ _) (goodx _ _) (goody _ _) (goody _ _)
      (goodRd _ hM.1 (Gy p) (!p) (fun v => dGy p (!p) v rfl) _ (rTy p))
    exact ⟨!p,Z,h5,hZ⟩
  obtain ⟨h,hh,hmax⟩ := Finset.exists_max_image ({Gx true, Gx false, Gy true, Gy false} : Finset ℕ)
    id ⟨Gx true,by simp⟩
  have m1 := hmax (Gx true) (by simp)
  have m2 := hmax (Gx false) (by simp)
  have m3 := hmax (Gy true) (by simp)
  have m4 := hmax (Gy false) (by simp)
  simp only [id] at m1 m2 m3 m4
  simp only [Finset.mem_insert, Finset.mem_singleton] at hh
  rcases hh with rfl | rfl | rfl | rfl
  · exact caseX true m1 m2 m3 m4
  · exact caseX false m1 m2 m3 m4
  · exact caseY true m1 m2 m3 m4
  · exact caseY false m1 m2 m3 m4

def pinL (A B : List Gate) (c : Bool) : List Gate :=
  A ++ (⟨(if c then GateOp.and else GateOp.or), []⟩ : Gate) :: B

def gcost (P N : List ℕ) : ℕ := P.length + N.length + (if N = [] then 0 else 1)

def Hd (gs : List Gate) (n : ℕ) (z : Fin n) (g : F n) (q : ℕ) (D : Finset ℕ) (bz : Bool → Bool)
    (Pl Nl : Bool → List ℕ) : Prop :=
  (∀ i ∈ D, n ≤ i ∧ i < q ∧ ∀ r, rdw gs n i r → r ∈ D ∨ r = q) ∧
  (∀ r, rdw gs n z.val r → r ∈ D ∨ r = q) ∧
  (∀ c : Bool, ∀ i ∈ Pl c ++ Nl c, i < q ∧ i ∉ D) ∧
  (∀ (c : Bool) (v : X n), v z = bz c → (∀ i ∈ Pl c, om gs n i v = true) →
    (∀ i ∈ Nl c, om gs n i v = false) → om gs n q v = c) ∧
  (∀ (c : Bool) (v : X n), g v = true →
    (∀ i ∈ Pl c, om gs n i v = true) ∧ (∀ i ∈ Nl c, om gs n i v = false))

def ExcR (gs : List Gate) (n : ℕ) (r q e : ℕ) : Prop :=
  ∃ A t B, gs = A ++ t :: B ∧ q = n + A.length ∧ r < q ∧ e ≠ r ∧ e < q ∧ e ∈ active t ∧
    r ∈ active t ∧ (∀ j ∈ active t, j = r ∨ j = e) ∧
    ∀ v, om gs n q v = (om gs n r v && om gs n e v)

def Exc (gs : List Gate) (n : ℕ) (z : Fin n) : Prop :=
  ∃ A t B a, gs = A ++ t :: B ∧ (∀ i, rdw gs n z.val i → i = n + A.length) ∧ a ≠ z.val ∧
    a < n + A.length ∧ (∀ v, om gs n (n + A.length) v = (v z || om gs n a v)) ∧
    ∃ q1 q2 e1 e2, q1 ≠ q2 ∧ ExcR gs n (n + A.length) q1 e1 ∧ ExcR gs n (n + A.length) q2 e2

theorem pnGet (A B : List Gate) (x y : Gate) (j : ℕ) (hj : j ≠ A.length) :
    (A ++ x :: B)[j]? = (A ++ y :: B)[j]? := by
  by_cases h : j < A.length
  · rw [List.getElem?_append_left h, List.getElem?_append_left h]
  · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
    obtain ⟨k,hk⟩ : ∃ k, j - A.length = k + 1 := ⟨j - A.length - 1, by omega⟩
    rw [hk]
    simp

theorem pnSwap {A B A' B' : List Gate} {x t' : Gate} (y : Gate)
    (h : A ++ x :: B = A' ++ t' :: B') (hl : A'.length ≠ A.length) :
    ∃ A2 B2, A ++ y :: B = A2 ++ t' :: B2 ∧ A2.length = A'.length := by
  have h1 : (A ++ x :: B)[A'.length]? = some t' := by rw [h]; simp
  rw [pnGet A B x y _ hl] at h1
  exact gate_split h1

theorem pnMono {α : Type} {S : Set (Fn α)} {P Q : Set (Fn α) → Prop} {k : ℕ}
    (h : Rch S P k) (hPQ : ∀ U, P U → Q U) : Rch S Q k := by
  induction k generalizing S with
  | zero => exact hPQ S h
  | succ k ih =>
    rcases h with hP | ⟨v,op,tail⟩
    · exact Or.inl (hPQ S hP)
    · exact Or.inr ⟨v,op,ih tail⟩

theorem pnAnd {α : Type} (φ : ℕ → Fn α) (P : List ℕ) : ∀ (U : Set (Fn α)) (h : Fn α), h ∈ U →
    (∀ i ∈ P, φ i ∈ U) →
    Rch U (fun V => (fun x => h x && P.all (fun i => φ i x)) ∈ V) P.length := by
  induction P with
  | nil =>
    intro U h hh _
    have e : (fun x => h x && ([] : List ℕ).all (fun i => φ i x)) = h := by funext x; simp
    show (fun x => h x && ([] : List ℕ).all (fun i => φ i x)) ∈ U
    rw [e]; exact hh
  | cons i P ih =>
    intro U h hh hP
    have e : (fun x => h x && (i :: P).all (fun i => φ i x)) =
        (fun x => bin true h (φ i) x && P.all (fun i => φ i x)) := by
      funext x; simp [bin, Bool.and_assoc]
    rw [e]
    show Rch U _ (P.length + 1)
    exact Or.inr ⟨bin true h (φ i),Or.inr ⟨true,h,hh,φ i,hP i (by simp),rfl⟩,
      ih _ _ (Set.mem_insert ..) (fun j hj => Set.mem_insert_of_mem _ (hP j (by simp [hj])))⟩

theorem pnOr {α : Type} (φ : ℕ → Fn α) (U0 : Set (Fn α)) (N : List ℕ) :
    ∀ (U : Set (Fn α)) (h : Fn α), U0 ⊆ U → h ∈ U → (∀ i ∈ N, φ i ∈ U) →
    Rch U (fun V => U0 ⊆ V ∧ (fun x => h x || N.any (fun i => φ i x)) ∈ V) N.length := by
  induction N with
  | nil =>
    intro U h hU hh _
    have e : (fun x => h x || ([] : List ℕ).any (fun i => φ i x)) = h := by funext x; simp
    show U0 ⊆ U ∧ (fun x => h x || ([] : List ℕ).any (fun i => φ i x)) ∈ U
    rw [e]; exact ⟨hU,hh⟩
  | cons i N ih =>
    intro U h hU hh hN
    have e : (fun x => h x || (i :: N).any (fun i => φ i x)) =
        (fun x => bin false h (φ i) x || N.any (fun i => φ i x)) := by
      funext x; simp [bin, Bool.or_assoc]
    rw [e]
    show Rch U _ (N.length + 1)
    exact Or.inr ⟨bin false h (φ i),Or.inr ⟨false,h,hh,φ i,hN i (by simp),rfl⟩,
      ih _ _ (fun _ m => Set.mem_insert_of_mem _ (hU m)) (Set.mem_insert ..)
        (fun j hj => Set.mem_insert_of_mem _ (hN j (by simp [hj])))⟩

theorem pnGuardR {α : Type} (φ : ℕ → Fn α) (U : Set (Fn α)) (h : Fn α) (P N : List ℕ)
    (hh : h ∈ U) (hP : ∀ i ∈ P, φ i ∈ U) (hN : ∀ i ∈ N, φ i ∈ U) :
    Rch U (fun V => (fun x => h x && P.all (fun i => φ i x) && !(N.any (fun i => φ i x))) ∈ V)
      (gcost P N) := by
  cases N with
  | nil =>
    have e : (fun x => h x && P.all (fun i => φ i x) && !(([] : List ℕ).any (fun i => φ i x))) =
        (fun x => h x && P.all (fun i => φ i x)) := by funext x; simp
    rw [e]
    exact leR (pnAnd φ P U h hh hP) (by simp [gcost])
  | cons j N =>
    refine leR (k := N.length + (P.length + 1 + 1)) (compR ?_) (by simp [gcost]; omega)
    refine pnMono (pnOr φ U N U (φ j) (fun _ m => m) (hN j (by simp))
      (fun i hi => hN i (by simp [hi]))) ?_
    rintro V ⟨hUV,hm⟩
    let m : Fn α := fun x => φ j x || N.any (fun i => φ i x)
    let v : Fn α := fun x => !(m x)
    have e : (fun x => h x && P.all (fun i => φ i x) && !((j :: N).any (fun i => φ i x))) =
        (fun x => bin true h v x && P.all (fun i => φ i x)) := by
      funext x
      simp only [bin, v, m, List.any_cons, ite_true]
      cases h x <;> cases P.all (fun i => φ i x) <;> simp
    rw [e]
    refine Or.inr ⟨v,Or.inl ⟨m,hm,rfl⟩,Or.inr ⟨bin true h v,
      Or.inr ⟨true,h,Set.mem_insert_of_mem _ (hUV hh),v,Set.mem_insert ..,rfl⟩,?_⟩⟩
    exact pnAnd φ P _ _ (Set.mem_insert ..)
      (fun i hi => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (hUV (hP i hi))))

theorem pinFan {A B : List Gate} {t : Gate} (c : Bool) (h : FanInTwo ⟨A ++ t :: B,0⟩) :
    FanInTwo ⟨pinL A B c,0⟩ := by
  intro g hg
  have hg' : g ∈ A ∨ g = (⟨(if c then GateOp.and else GateOp.or), []⟩ : Gate) ∨ g ∈ B := by
    simpa [pinL] using hg
  rcases hg' with h1 | rfl | h1
  · exact h g (by simp [h1])
  · cases c <;> simp
  · exact h g (by simp [h1])

theorem pinAt {n : ℕ} (A B : List Gate) (c : Bool) (v : X n) :
    om (pinL A B c) n (n + A.length) v = c := by
  rw [omWire (gs := pinL A B c) (A := A) (B := B) rfl v]
  cases c <;> simp [val, GateOp.eval]

theorem pinPre {n : ℕ} (A B : List Gate) (t : Gate) (c : Bool) (v : X n) (i : ℕ)
    (hi : i < n + A.length) : om (pinL A B c) n i v = om (A ++ t :: B) n i v := by
  rw [← omPre (gs := pinL A B c) (A := A) (B := B) rfl v i hi,
    omPre (gs := A ++ t :: B) (A := A) (B := B) rfl v i hi]

theorem pinAgree {n : ℕ} (A B : List Gate) (t : Gate) (c : Bool) (v : X n)
    (h : om (A ++ t :: B) n (n + A.length) v = c) (i : ℕ) :
    om (pinL A B c) n i v = om (A ++ t :: B) n i v := by
  have h1 := pinAt (n := n) A B c v
  rw [omWire (gs := pinL A B c) (A := A) (B := B) rfl v] at h1
  rw [omWire (gs := A ++ t :: B) (A := A) (B := B) rfl v] at h
  unfold om pinL
  rw [W_mid, W_mid, h1, h]

theorem pinSplit {A B A' B' : List Gate} {t t' : Gate} (c : Bool)
    (h : A ++ t :: B = A' ++ t' :: B') (hl : A.length < A'.length) :
    ∃ A'' : List Gate, pinL A B c = A'' ++ t' :: B' ∧ A''.length = A'.length := by
  rcases List.append_eq_append_iff.mp h with ⟨a',h1,h2⟩ | ⟨c',h1,_⟩
  · cases a' with
    | nil => simp at h1; subst h1; omega
    | cons u C =>
      have h3 : t = u ∧ B = C ++ t' :: B' := by simpa using h2
      refine ⟨A ++ (⟨(if c then GateOp.and else GateOp.or), []⟩ : Gate) :: C,?_,?_⟩
      · simp [pinL, h3.2]
      · simp [h1]
  · have := congrArg List.length h1
    simp at this
    omega

theorem pnFreeRead {n : ℕ} {gs A B : List Gate} {t : Gate} (ρ : X n → X n) (D : Finset ℕ)
    (hgs : FanInTwo ⟨gs,0⟩) (hd : gs = A ++ t :: B) (a : ℕ) (ha : a ∈ active t) (c : Bool)
    (hc : ∀ x : X n, om gs n a (ρ x) = c) (hnd : ∀ j ∈ active t, j ∉ D) :
    ∀ U : Set (F n), (∀ c : Bool, (fun _ => c) ∈ U) →
      (∀ i', i' < n + A.length → i' ∉ D → (fun x => om gs n i' (ρ x)) ∈ U) →
      (fun x => om gs n (n + A.length) (ρ x)) ∈ U := by
  classical
  intro U hU hpre
  have ht := hgs t (by rw [hd]; simp)
  let w2 : X n → List Bool := fun x => (List.range (n + A.length)).map
    (fun i => if i ∈ D then false else (W A (List.ofFn (ρ x))).getD i false)
  have hw2 : ∀ x i, (w2 x).getD i false =
      if i < n + A.length then (if i ∈ D then false else (W A (List.ofFn (ρ x))).getD i false)
      else false := by
    intro x i
    by_cases hi : i < n + A.length
    · simp [w2, List.getD_eq_getElem?_getD, hi]
    · simp [w2, List.getD_eq_getElem?_getD, hi]
  have e : (fun x : X n => om gs n (n + A.length) (ρ x)) = fun x => val t (w2 x) := by
    funext x
    rw [omWire hd]
    refine val_congr t _ _ (fun j hj => ?_)
    rw [hw2]
    by_cases hi : j < n + A.length
    · simp [hi, hnd j hj]
    · simp only [hi, ite_false]
      exact W_beyond _ _ _ (by simp; omega)
  rw [e]
  have hw : ∀ i, atWire w2 i ∈ U := by
    intro i
    by_cases hi : i < n + A.length
    · by_cases hD : i ∈ D
      · convert hU false using 1
        funext x
        simp only [atWire]
        rw [hw2]; simp [hD]
      · convert hpre i hi hD using 1
        funext x
        simp only [atWire]
        rw [hw2]; simp only [hi, hD, ite_true, ite_false]
        exact omPre hd _ i hi
    · convert hU false using 1
      funext x
      simp only [atWire]
      rw [hw2]; simp [hi]
  by_cases hi : a < n + A.length
  · exact red _ U hU hw t ht.1 ht.2 a ha c (funext fun x => by
      simp only [atWire]
      rw [hw2]
      simp only [hi, hnd a ha, ite_true, ite_false]
      rw [omPre hd _ a hi]
      exact hc x)
  · exact red _ U hU hw t ht.1 ht.2 a ha false (funext fun x => by
      simp only [atWire]
      rw [hw2]; simp [hi])

theorem pinGuard {n : ℕ} {gs A B : List Gate} {t : Gate} (hgs : FanInTwo ⟨gs,0⟩)
    (hd : gs = A ++ t :: B) (z : Fin n) (b c : Bool) (o : ℕ) (D : Finset ℕ)
    (hD : ∀ i ∈ D, n ≤ i ∧ i < n + A.length ∧ ∀ r, rdw gs n i r → r ∈ D ∨ r = n + A.length)
    (hoD : o ∉ D) (Z : Finset ℕ)
    (hZ : ∀ i ∈ Z, n + A.length < i ∧ i < n + gs.length ∧
      ∀ U : Set (F n), (∀ c' : Bool, (fun _ => c') ∈ U) →
        (∀ i', i' < i → i' ∉ D →
          (fun v => om (pinL A B c) n i' (Function.update v z b)) ∈ U) →
        (fun v => om (pinL A B c) n i (Function.update v z b)) ∈ U)
    (P N : List ℕ) (hPN : ∀ i ∈ P ++ N, i < n + A.length ∧ i ∉ D) (f : F n)
    (hf : ∀ v : X n, v z = b → f v = (om (pinL A B c) n o v && (P.all fun i => om gs n i v) &&
      !(N.any fun i => om gs n i v))) :
    Der (initial n) (fun v => f (Function.update v z b))
      (gs.length - (D.card + 1 + Z.card) + gcost P N) ∧ D.card + 1 + Z.card ≤ gs.length := by
  classical
  subst hd
  have hlen : (pinL A B c).length = (A ++ t :: B).length := by simp [pinL]
  let q := n + A.length
  let T : Finset ℕ := Z ∪ insert q D
  have hqD : q ∉ D := fun h => by have := (hD q h).2.1; omega
  have hdis : Disjoint Z (insert q D) := by
    rw [Finset.disjoint_left]
    intro i hi hi2
    have h1 := (hZ i hi).1
    rcases Finset.mem_insert.mp hi2 with h2 | h2
    · omega
    · have := (hD i h2).2.1; omega
  have hcard : T.card = D.card + 1 + Z.card := by
    rw [Finset.card_union_of_disjoint hdis, Finset.card_insert_of_notMem hqD]; omega
  let p : ℕ → Bool := fun i => decide (i ∈ T)
  have hcnt := cntRange p n (pinL A B c).length T (fun i hi => by
    refine ⟨?_,?_,by simpa [p] using hi⟩
    · rcases Finset.mem_union.mp hi with h1 | h1
      · have := (hZ i h1).1; omega
      · rcases Finset.mem_insert.mp h1 with h2 | h2
        · omega
        · exact (hD i h2).1
    · rw [hlen]
      rcases Finset.mem_union.mp hi with h1 | h1
      · exact (hZ i h1).2.1
      · rcases Finset.mem_insert.mp h1 with h2 | h2
        · simp; omega
        · have := (hD i h2).2.1; simp; omega)
  have hle : (List.range' n (pinL A B c).length).countP p ≤ (pinL A B c).length := by
    have := List.countP_le_length (p := p) (l := List.range' n (pinL A B c).length)
    simpa using this
  refine ⟨?_,by omega⟩
  let φ : ℕ → F n := fun i v => om (pinL A B c) n i (Function.update v z b)
  have hR := simLive (α := X n) p (fun i => i ∈ D) (pinL A B c) (pinFan c hgs)
    (fun x => List.ofFn (Function.update x z b)) n (by simp) (initial n)
    (fun U => φ o ∈ U ∧ ∀ i ∈ P ++ N, φ i ∈ U)
    (fun c' => Or.inl ⟨c',rfl⟩)
    (by
      intro i _
      by_cases hi : i < n
      · by_cases hz : i = z.val
        · subst hz
          refine Or.inl ⟨b,funext fun x => ?_⟩
          simp only [atWire]
          rw [ofFn_getD]
          simp
        · refine Or.inr ⟨⟨i,hi⟩,funext fun x => ?_⟩
          simp only [atWire]
          rw [upd x z b i hz]
          simp [hi]
      · exact Or.inl ⟨false,funext fun x => by simp [atWire, hi]⟩)
    (by
      intro i _ _ hp hnd U hU hpre
      have hiT : i ∈ T := by simpa [p] using hp
      rcases Finset.mem_union.mp hiT with h1 | h1
      · exact (hZ i h1).2.2 U (fun c' => hU (Or.inl ⟨c',rfl⟩)) (fun i' h1' h2' => hpre i' h1' h2')
      · rcases Finset.mem_insert.mp h1 with h2 | h2
        · subst h2
          convert hU (Or.inl ⟨c,rfl⟩ : (fun _ : X n => c) ∈ initial n) using 1
          funext x
          exact pinAt A B c _
        · exact absurd h2 hnd)
    (by
      intro A' t' B' hd' hp
      have hnT : n + A'.length ∉ T := by simpa [p] using hp
      have hne : A'.length ≠ A.length := fun e => hnT (by
        refine Finset.mem_union_right _ (Finset.mem_insert.mpr (Or.inl ?_))
        show n + A'.length = n + A.length
        omega)
      refine ⟨fun h => hnT (Finset.mem_union_right _ (Finset.mem_insert_of_mem h)),fun j hj h => ?_⟩
      obtain ⟨A2,B2,e2,l2⟩ := pnSwap t (show A ++ _ :: B = A' ++ t' :: B' from hd') hne
      rcases (hD j h).2.2 (n + A'.length) ⟨A2,t',B2,e2,by omega,hj⟩ with h3 | h3
      · exact hnT (Finset.mem_union_right _ (Finset.mem_insert_of_mem h3))
      · omega)
    (fun U _ hU => ⟨hU o hoD,fun i hi => hU i (hPN i hi).2⟩)
  have hR2 := compR (pnMono hR (fun U hU => pnGuardR φ U (φ o) P N hU.1
    (fun i hi => hU.2 i (by simp [hi])) (fun i hi => hU.2 i (by simp [hi]))))
  have hD2 := derR hR2
  have key : ∀ (x : X n) (L : List ℕ), (∀ i ∈ L, i < n + A.length) →
      (L.all (fun i => φ i x) = L.all (fun i => om (A ++ t :: B) n i (Function.update x z b))) ∧
      (L.any (fun i => φ i x) = L.any (fun i => om (A ++ t :: B) n i (Function.update x z b))) := by
    intro x L
    induction L with
    | nil => intro _; simp
    | cons a L ih =>
      intro h
      have h1 := ih (fun i hi => h i (by simp [hi]))
      have h2 : φ a x = om (A ++ t :: B) n a (Function.update x z b) :=
        pinPre A B t c _ a (h a (by simp))
      simp only [List.all_cons, List.any_cons, h1.1, h1.2, h2, and_self]
  have e : (fun v => f (Function.update v z b)) =
      fun x => φ o x && P.all (fun i => φ i x) && !(N.any (fun i => φ i x)) := by
    funext x
    rw [hf (Function.update x z b) (by simp),
      (key x P (fun i hi => (hPN i (by simp [hi])).1)).1,
      (key x N (fun i hi => (hPN i (by simp [hi])).1)).2]
  rw [e]
  exact extendD hD2 (fun _ m => m) (by omega)

theorem phA {n : ℕ} (gs : List Gate) (z : Fin n) (S : ℕ → Prop) (hSz : S z.val) (q' : ℕ)
    (hS : ∀ i, S i → ∀ r, rdw gs n i r → S r ∨ r = q') (v : X n) :
    ∀ i, i < q' → ¬ S i → om gs n i v = om gs n i (flp z v) := by
  intro i hi hSi
  refine cutX gs z (fun j => S j ∨ q' ≤ j) (Or.inl hSz) v ?_ i (by
    intro h
    rcases h with h | h
    · exact hSi h
    · omega)
  intro A t B hd hq hx
  exfalso
  obtain ⟨j,hj,hQj,hlt⟩ := hx
  rcases hQj with h | h
  · rcases hS j h _ ⟨A,t,B,hd,rfl,hj⟩ with h1 | h1
    · exact hq (Or.inl h1)
    · exact hq (Or.inr (by omega))
  · exact hq (Or.inr (by omega))

theorem phB {n : ℕ} (gs : List Gate) (z : Fin n) (S : ℕ → Prop) (hSz : S z.val) (q' : ℕ)
    (hS : ∀ i, S i → ∀ r, rdw gs n i r → S r ∨ r = q') (v : X n)
    (he : om gs n q' v = om gs n q' (flp z v)) :
    ∀ i, ¬ S i → om gs n i v = om gs n i (flp z v) := by
  refine cutX gs z S hSz v ?_
  intro A t B hd hq hx
  obtain ⟨j,hj,hQj,hlt⟩ := hx
  rcases hS j hQj _ ⟨A,t,B,hd,rfl,hj⟩ with h1 | h1
  · exact (hq h1).elim
  · rw [h1]; exact he

theorem phNeutral {n : ℕ} {f g : F n} {gs : List Gate} {o : ℕ} (hM : Mn n f gs o) (z : Fin n)
    (sens : ∀ v, g v = true → f (flp z v) ≠ f v)
    (S : ℕ → Prop) (hSz : S z.val) (q' : ℕ)
    (hS : ∀ i, S i → ∀ r, rdw gs n i r → S r ∨ r = q') (hSo : ¬ S o) (w s : ℕ) (p : Bool)
    (hs : s < q') (hSs : ¬ S s)
    (hq : ∀ v, om gs n q' v = bn p (om gs n w v) (om gs n s v)) (v : X n) (hg : g v = true) :
    om gs n s v = p := by
  by_contra h
  have e := phA gs z S hSz q' hS v s hs hSs
  have e2 : om gs n q' v = om gs n q' (flp z v) := by
    rw [hq, hq, ← e]
    revert h
    cases p <;> cases om gs n s v <;> simp [bn]
  have e3 := phB gs z S hSz q' hS v e2 o hSo
  rw [hM.2.2.2, hM.2.2.2] at e3
  exact sens v hg e3.symm

theorem phNotOut {n : ℕ} {f g : F n} {gs : List Gate} {o : ℕ} (hM : Mn n f gs o) (z : Fin n)
    (ncg : ∀ b : Bool, ∃ v v', v z = b ∧ v' z = b ∧ g v = true ∧ g v' = true ∧ f v ≠ f v')
    (q' : ℕ) (bzt : Bool) (P N : List ℕ)
    (h4 : ∀ v : X n, v z = bzt → (∀ i ∈ P, om gs n i v = true) → (∀ i ∈ N, om gs n i v = false) →
      om gs n q' v = true)
    (h5 : ∀ v : X n, g v = true → (∀ i ∈ P, om gs n i v = true) ∧ (∀ i ∈ N, om gs n i v = false)) :
    o ≠ q' := by
  intro e
  obtain ⟨v,v',hv,hv',hg,hg',hne⟩ := ncg bzt
  have a := h4 v hv (h5 v hg).1 (h5 v hg).2
  have a' := h4 v' hv' (h5 v' hg').1 (h5 v' hg').2
  rw [← e, hM.2.2.2] at a a'
  exact hne (by rw [a, a'])

theorem phOutIn {n : ℕ} {f g : F n} {gs : List Gate} {o : ℕ} (hM : Mn n f gs o) (z : Fin n)
    (ncg : ∀ b : Bool, ∃ v v', v z = b ∧ v' z = b ∧ g v = true ∧ g v' = true ∧ f v ≠ f v') :
    o ≠ z.val := by
  intro e
  obtain ⟨v,v',hv,hv',_,_,hne⟩ := ncg true
  rw [← hM.2.2.2, ← hM.2.2.2, e, omIn, omIn, hv, hv'] at hne
  exact hne rfl

theorem phCostP (s : ℕ) (P N : List ℕ) : gcost (s :: P) N = gcost P N + 1 := by
  simp [gcost]; omega

theorem phCostN0 (s : ℕ) (P N : List ℕ) (h : N = []) : gcost P (s :: N) = gcost P N + 2 := by
  subst h; simp [gcost]

theorem phCostN1 (s : ℕ) (P N : List ℕ) (h : N ≠ []) : gcost P (s :: N) = gcost P N + 1 := by
  simp [gcost, h]; omega

def phSt (gs : List Gate) (n : ℕ) (z : Fin n) (g : F n) (o q k : ℕ) : Prop :=
  ∃ (D : Finset ℕ) (bz : Bool → Bool) (Pl Nl : Bool → List ℕ),
    D.card + 1 = k ∧ Hd gs n z g q D bz Pl Nl ∧ o ∉ D ∧ o ≠ q ∧ n ≤ q ∧ q < n + gs.length ∧
    gcost (Pl true) (Nl true) ≤ k ∧
    (gcost (Pl true) (Nl true) + 1 ≤ k ∨ gcost (Pl false) (Nl false) + 1 ≤ k) ∧
    (Nl false = [] → gcost (Pl false) (Nl false) + 1 ≤ k) ∧
    gcost (Pl false) (Nl false) ≤ k + 1 ∧
    (gcost (Pl false) (Nl false) ≤ k ∨ (gcost (Pl true) (Nl true) = 0 ∧ 2 ≤ k) ∨
      (gcost (Pl true) (Nl true) = 0 ∧ k = 1 ∧ ∃ a, (∀ i, rdw gs n z.val i → i = q) ∧
        a ≠ z.val ∧ a < q ∧ ∀ v, om gs n q v = (v z || om gs n a v)))

theorem phInit {n : ℕ} {f g : F n} {gs : List Gate} {o : ℕ} (hM : Mn n f gs o) (z : Fin n)
    (sens : ∀ v, g v = true → f (flp z v) ≠ f v)
    (ncg : ∀ b : Bool, ∃ v v', v z = b ∧ v' z = b ∧ g v = true ∧ g v' = true ∧ f v ≠ f v')
    (hsole : Alp gs n z ∨ Bet gs n z) : ∃ q, phSt gs n z g o q 1 := by
  have hoz := phOutIn hM z ncg
  rcases hsole with ⟨A,t,B,hd,hsol,hv⟩ | ⟨A,t,B,a,p,hd,hsol,haz,ha,_,_,_,hv⟩
  · have h4 : ∀ (c : Bool) (v : X n), v z = !c → (∀ i ∈ ([] : List ℕ), om gs n i v = true) →
        (∀ i ∈ ([] : List ℕ), om gs n i v = false) → om gs n (n + A.length) v = c := by
      intro c v hz _ _
      rw [hv, hz]; simp
    have h5 : ∀ (c : Bool) (v : X n), g v = true → (∀ i ∈ ([] : List ℕ), om gs n i v = true) ∧
        (∀ i ∈ ([] : List ℕ), om gs n i v = false) := by
      intro c v _; simp
    refine ⟨n + A.length,∅,fun c => !c,fun _ => [],fun _ => [],by simp,
      ⟨by simp,fun r hr => Or.inr (hsol r hr),by simp,h4,h5⟩,by simp,
      phNotOut hM z ncg _ _ [] [] (h4 true) (h5 true),by omega,by have := decLen hd; omega,
      by simp [gcost],by simp [gcost],by simp [gcost],by simp [gcost],by simp [gcost]⟩
  · have hS : ∀ i, i = z.val → ∀ r, rdw gs n i r → r = z.val ∨ r = n + A.length := by
      intro i hi r hr
      subst hi
      exact Or.inr (hsol r hr)
    have hv' : ∀ v, om gs n (n + A.length) v = bn p (om gs n z.val v) (om gs n a v) := by
      intro v; rw [hv, omIn]
    have hneu := phNeutral hM z sens (fun i => i = z.val) rfl (n + A.length) hS hoz z.val a p ha haz hv'
    cases p with
    | true =>
      let Pl : Bool → List ℕ := fun c => if c then [a] else []
      have h4 : ∀ (c : Bool) (v : X n), v z = c → (∀ i ∈ Pl c, om gs n i v = true) →
          (∀ i ∈ ([] : List ℕ), om gs n i v = false) → om gs n (n + A.length) v = c := by
        intro c v hz hP _
        rw [hv, hz]
        cases c
        · simp [bn]
        · have := hP a (by simp [Pl])
          simp [bn, this]
      have h5 : ∀ (c : Bool) (v : X n), g v = true → (∀ i ∈ Pl c, om gs n i v = true) ∧
          (∀ i ∈ ([] : List ℕ), om gs n i v = false) := by
        intro c v hg
        refine ⟨fun i hi => ?_,by simp⟩
        cases c
        · simp [Pl] at hi
        · have : i = a := by simpa [Pl] using hi
          rw [this]; exact hneu v hg
      refine ⟨n + A.length,∅,fun c => c,Pl,fun _ => [],by simp,
        ⟨by simp,fun r hr => Or.inr (hsol r hr),?_,h4,h5⟩,by simp,
        phNotOut hM z ncg _ _ _ [] (h4 true) (h5 true),by omega,by have := decLen hd; omega,
        by simp [gcost, Pl],by simp [gcost, Pl],by simp [gcost, Pl],by simp [gcost, Pl],
        by simp [gcost, Pl]⟩
      intro c i hi
      cases c
      · simp [Pl] at hi
      · have : i = a := by simpa [Pl] using hi
        rw [this]; exact ⟨ha,by simp⟩
    | false =>
      let Nl : Bool → List ℕ := fun c => if c then [] else [a]
      have h4 : ∀ (c : Bool) (v : X n), v z = c → (∀ i ∈ ([] : List ℕ), om gs n i v = true) →
          (∀ i ∈ Nl c, om gs n i v = false) → om gs n (n + A.length) v = c := by
        intro c v hz _ hN
        rw [hv, hz]
        cases c
        · have := hN a (by simp [Nl])
          simp [bn, this]
        · simp [bn]
      have h5 : ∀ (c : Bool) (v : X n), g v = true → (∀ i ∈ ([] : List ℕ), om gs n i v = true) ∧
          (∀ i ∈ Nl c, om gs n i v = false) := by
        intro c v hg
        refine ⟨by simp,fun i hi => ?_⟩
        cases c
        · have : i = a := by simpa [Nl] using hi
          rw [this]; exact hneu v hg
        · simp [Nl] at hi
      refine ⟨n + A.length,∅,fun c => c,fun _ => [],Nl,by simp,
        ⟨by simp,fun r hr => Or.inr (hsol r hr),?_,h4,h5⟩,by simp,
        phNotOut hM z ncg _ _ [] _ (h4 true) (h5 true),by omega,by have := decLen hd; omega,
        by simp [gcost, Nl],by simp [gcost, Nl],by simp [gcost, Nl],by simp [gcost, Nl],
        Or.inr (Or.inr ⟨by simp [gcost, Nl],rfl,a,hsol,haz,ha,fun v => by rw [hv]; simp [bn]⟩)⟩
      intro c i hi
      cases c
      · have : i = a := by simpa [Nl] using hi
        rw [this]; exact ⟨ha,by simp⟩
      · simp [Nl] at hi

theorem phStep {n : ℕ} {f g : F n} {gs : List Gate} {o : ℕ} (hM : Mn n f gs o) (hND : NDp gs n o)
    (z : Fin n)
    (sens : ∀ v, g v = true → f (flp z v) ≠ f v)
    (ncg : ∀ b : Bool, ∃ v v', v z = b ∧ v' z = b ∧ g v = true ∧ g v' = true ∧ f v ≠ f v')
    (q k : ℕ) (hst : phSt gs n z g o q k)
    (hone : ∀ r1 r2, rdw gs n q r1 → rdw gs n q r2 → r1 = r2) :
    ∃ q', q < q' ∧ phSt gs n z g o q' (k + 1) := by
  classical
  have hoz := phOutIn hM z ncg
  obtain ⟨D,bz,Pl,Nl,hk,⟨h1,h2,h3,h4,h5⟩,hoD,hoq,hnq,hql,i1,i2,i5,i6,i3⟩ := hst
  obtain ⟨q',hr⟩ := hND q hnq hql (fun e => hoq e.symm)
  obtain ⟨A,t,B,hd,rfl,hlt,hqa,hsh⟩ := wShape hM q _ hr
  have hqD : q ∉ D := fun h => by have := (h1 q h).2.1; omega
  have hcard : (insert q D).card + 1 = k + 1 := by rw [Finset.card_insert_of_notMem hqD]; omega
  have hlen := decLen hd
  have H1 : ∀ i ∈ insert q D, n ≤ i ∧ i < n + A.length ∧
      ∀ r, rdw gs n i r → r ∈ insert q D ∨ r = n + A.length := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact ⟨hnq,hlt,fun r hr' => Or.inr (hone r _ hr' hr)⟩
    · obtain ⟨a1,a2,a3⟩ := h1 i hi
      refine ⟨a1,by omega,fun r hr' => Or.inl ?_⟩
      rcases a3 r hr' with h | h
      · exact Finset.mem_insert_of_mem h
      · rw [h]; exact Finset.mem_insert_self _ _
  have H2 : ∀ r, rdw gs n z.val r → r ∈ insert q D ∨ r = n + A.length := by
    intro r hr'
    rcases h2 r hr' with h | h
    · exact Or.inl (Finset.mem_insert_of_mem h)
    · rw [h]; exact Or.inl (Finset.mem_insert_self _ _)
  have hoD' : o ∉ insert q D := fun h => by
    rcases Finset.mem_insert.mp h with h | h
    · exact hoq h
    · exact hoD h
  have H3old : ∀ c : Bool, ∀ i ∈ Pl c ++ Nl c, i < n + A.length ∧ i ∉ insert q D := by
    intro c i hi
    obtain ⟨a1,a2⟩ := h3 c i hi
    refine ⟨by omega,fun h => ?_⟩
    rcases Finset.mem_insert.mp h with h | h
    · omega
    · exact a2 h
  rcases hsh with ⟨_,hv⟩ | ⟨s,p,hsq,hs,hsa,_,hv⟩
  · have h4' : ∀ (c : Bool) (v : X n), v z = bz (!c) → (∀ i ∈ Pl (!c), om gs n i v = true) →
        (∀ i ∈ Nl (!c), om gs n i v = false) → om gs n (n + A.length) v = c := by
      intro c v hz hP hN
      rw [hv, h4 (!c) v hz hP hN]; simp
    have h5' : ∀ (c : Bool) (v : X n), g v = true → (∀ i ∈ Pl (!c), om gs n i v = true) ∧
        (∀ i ∈ Nl (!c), om gs n i v = false) := fun c v hg => h5 (!c) v hg
    refine ⟨n + A.length,hlt,insert q D,fun c => bz (!c),fun c => Pl (!c),fun c => Nl (!c),hcard,
      ⟨H1,H2,fun c => H3old (!c),h4',h5'⟩,hoD',
      phNotOut hM z ncg _ _ _ _ (h4' true) (h5' true),by omega,by omega,?_,?_,?_,?_,?_⟩
    all_goals simp only [Bool.not_true, Bool.not_false]
    · omega
    · rcases i2 with h | h
      · exact Or.inr (by omega)
      · exact Or.inl (by omega)
    · intro _; omega
    · omega
    · exact Or.inl (by omega)
  · have hrs : rdw gs n s (n + A.length) := ⟨A,t,B,hd,rfl,hsa⟩
    have hsD : s ∉ D := fun h => by
      rcases (h1 s h).2.2 _ hrs with h' | h'
      · have := (h1 _ h').2.1; omega
      · omega
    have hsz : s ≠ z.val := fun h => by
      rcases h2 _ (h ▸ hrs) with h' | h'
      · have := (h1 _ h').2.1; omega
      · omega
    have hsD' : s ∉ insert q D := fun h => by
      rcases Finset.mem_insert.mp h with h | h
      · exact hsq h
      · exact hsD h
    have hS : ∀ i, (i ∈ D ∨ i = z.val ∨ i = q) → ∀ r, rdw gs n i r →
        (r ∈ D ∨ r = z.val ∨ r = q) ∨ r = n + A.length := by
      intro i hi r hr'
      rcases hi with hi | hi | hi
      · rcases (h1 i hi).2.2 r hr' with h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr (Or.inr h))
      · subst hi
        rcases h2 r hr' with h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr (Or.inr h))
      · subst hi
        exact Or.inr (hone r _ hr' hr)
    have hneu := phNeutral hM z sens (fun i => i ∈ D ∨ i = z.val ∨ i = q) (Or.inr (Or.inl rfl))
      (n + A.length) hS (by
        intro h
        rcases h with h | h | h
        · exact hoD h
        · exact hoz h
        · exact hoq h) q s p hs (by
        intro h
        rcases h with h | h | h
        · exact hsD h
        · exact hsz h
        · exact hsq h) hv
    cases p with
    | true =>
      let Pl' : Bool → List ℕ := fun c => if c then s :: Pl true else Pl false
      have h4' : ∀ (c : Bool) (v : X n), v z = bz c → (∀ i ∈ Pl' c, om gs n i v = true) →
          (∀ i ∈ Nl c, om gs n i v = false) → om gs n (n + A.length) v = c := by
        intro c v hz hP hN
        rw [hv]
        cases c
        · rw [h4 false v hz (fun i hi => hP i (by simpa [Pl'] using hi)) hN]; simp [bn]
        · rw [h4 true v hz (fun i hi => hP i (by simp [Pl', hi])) hN, hP s (by simp [Pl'])]
          simp [bn]
      have h5' : ∀ (c : Bool) (v : X n), g v = true → (∀ i ∈ Pl' c, om gs n i v = true) ∧
          (∀ i ∈ Nl c, om gs n i v = false) := by
        intro c v hg
        refine ⟨fun i hi => ?_,(h5 c v hg).2⟩
        cases c
        · exact (h5 false v hg).1 i (by simpa [Pl'] using hi)
        · have : i = s ∨ i ∈ Pl true := by simpa [Pl'] using hi
          rcases this with rfl | h
          · exact hneu v hg
          · exact (h5 true v hg).1 i h
      have H3 : ∀ c : Bool, ∀ i ∈ Pl' c ++ Nl c, i < n + A.length ∧ i ∉ insert q D := by
        intro c i hi
        cases c
        · exact H3old false i (by simpa [Pl'] using hi)
        · have : i = s ∨ i ∈ Pl true ++ Nl true := by simpa [Pl', or_assoc] using hi
          rcases this with rfl | h
          · exact ⟨hs,hsD'⟩
          · exact H3old true i h
      have eT : gcost (Pl' true) (Nl true) = gcost (Pl true) (Nl true) + 1 := phCostP _ _ _
      have eF : gcost (Pl' false) (Nl false) = gcost (Pl false) (Nl false) := rfl
      refine ⟨n + A.length,hlt,insert q D,bz,Pl',Nl,hcard,⟨H1,H2,H3,h4',h5'⟩,hoD',
        phNotOut hM z ncg _ _ _ _ (h4' true) (h5' true),by omega,by omega,?_,?_,?_,?_,?_⟩
      · omega
      · rcases i2 with h | h
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
      · intro h; have := i5 h; omega
      · omega
      · exact Or.inl (by omega)
    | false =>
      let Nl' : Bool → List ℕ := fun c => if c then Nl true else s :: Nl false
      have h4' : ∀ (c : Bool) (v : X n), v z = bz c → (∀ i ∈ Pl c, om gs n i v = true) →
          (∀ i ∈ Nl' c, om gs n i v = false) → om gs n (n + A.length) v = c := by
        intro c v hz hP hN
        rw [hv]
        cases c
        · rw [h4 false v hz hP (fun i hi => hN i (by simp [Nl', hi])), hN s (by simp [Nl'])]
          simp [bn]
        · rw [h4 true v hz hP (fun i hi => hN i (by simpa [Nl'] using hi))]; simp [bn]
      have h5' : ∀ (c : Bool) (v : X n), g v = true → (∀ i ∈ Pl c, om gs n i v = true) ∧
          (∀ i ∈ Nl' c, om gs n i v = false) := by
        intro c v hg
        refine ⟨(h5 c v hg).1,fun i hi => ?_⟩
        cases c
        · have : i = s ∨ i ∈ Nl false := by simpa [Nl'] using hi
          rcases this with rfl | h
          · exact hneu v hg
          · exact (h5 false v hg).2 i h
        · exact (h5 true v hg).2 i (by simpa [Nl'] using hi)
      have H3 : ∀ c : Bool, ∀ i ∈ Pl c ++ Nl' c, i < n + A.length ∧ i ∉ insert q D := by
        intro c i hi
        cases c
        · have : i = s ∨ i ∈ Pl false ++ Nl false := by
            have : i ∈ Pl false ∨ i = s ∨ i ∈ Nl false := by simpa [Nl'] using hi
            rcases this with h | h | h
            · exact Or.inr (List.mem_append_left _ h)
            · exact Or.inl h
            · exact Or.inr (List.mem_append_right _ h)
          rcases this with rfl | h
          · exact ⟨hs,hsD'⟩
          · exact H3old false i h
        · exact H3old true i (by simpa [Nl'] using hi)
      have eT : gcost (Pl true) (Nl' true) = gcost (Pl true) (Nl true) := rfl
      have eN : Nl' false = s :: Nl false := rfl
      have eF : (Nl false = [] ∧ gcost (Pl false) (Nl' false) = gcost (Pl false) (Nl false) + 2) ∨
          (Nl false ≠ [] ∧ gcost (Pl false) (Nl' false) = gcost (Pl false) (Nl false) + 1) := by
        by_cases h : Nl false = []
        · exact Or.inl ⟨h,phCostN0 _ _ _ h⟩
        · exact Or.inr ⟨h,phCostN1 _ _ _ h⟩
      refine ⟨n + A.length,hlt,insert q D,bz,Pl,Nl',hcard,⟨H1,H2,H3,h4',h5'⟩,hoD',
        phNotOut hM z ncg _ _ _ _ (h4' true) (h5' true),by omega,by omega,?_,?_,?_,?_,?_⟩
      · omega
      · rcases i2 with h | h
        · exact Or.inl (by omega)
        · exact Or.inl (by omega)
      · intro h; rw [eN] at h; simp at h
      · rcases eF with ⟨h,e⟩ | ⟨h,e⟩
        · have := i5 h; omega
        · omega
      · rcases i3 with h | ⟨h,h'⟩ | ⟨h,h',_⟩
        · rcases eF with ⟨h0,e⟩ | ⟨h0,e⟩
          · have := i5 h0; exact Or.inl (by omega)
          · exact Or.inl (by omega)
        · exact Or.inr (Or.inl ⟨by omega,by omega⟩)
        · exact Or.inr (Or.inl ⟨by omega,by omega⟩)

theorem phLoop {n : ℕ} {f g : F n} {gs : List Gate} {o : ℕ} (hM : Mn n f gs o) (hND : NDp gs n o)
    (z : Fin n)
    (sens : ∀ v, g v = true → f (flp z v) ≠ f v)
    (ncg : ∀ b : Bool, ∃ v v', v z = b ∧ v' z = b ∧ g v = true ∧ g v' = true ∧ f v ≠ f v') :
    ∀ m q k, n + gs.length - q ≤ m → phSt gs n z g o q k →
    ∃ (A : List Gate) (t : Gate) (B : List Gate) (k : ℕ) (D : Finset ℕ) (bz : Bool → Bool)
      (Pl Nl : Bool → List ℕ) (q1 q2 : ℕ),
      gs = A ++ t :: B ∧ D.card + 1 = k ∧ Hd gs n z g (n + A.length) D bz Pl Nl ∧
      o ∉ D ∧ o ≠ n + A.length ∧
      q1 ≠ q2 ∧ rdw gs n (n + A.length) q1 ∧ rdw gs n (n + A.length) q2 ∧
      gcost (Pl true) (Nl true) ≤ k ∧
      (gcost (Pl true) (Nl true) + 1 ≤ k ∨ gcost (Pl false) (Nl false) + 1 ≤ k) ∧
      (gcost (Pl false) (Nl false) ≤ k ∨ (gcost (Pl true) (Nl true) = 0 ∧ 2 ≤ k) ∨
        ∃ a, (∀ i, rdw gs n z.val i → i = n + A.length) ∧ a ≠ z.val ∧ a < n + A.length ∧
          ∀ v, om gs n (n + A.length) v = (v z || om gs n a v)) := by
  intro m
  induction m with
  | zero =>
    intro q k hm hst
    obtain ⟨_,_,_,_,_,_,_,_,_,hql,_⟩ := hst
    omega
  | succ m ih =>
    intro q k hm hst
    by_cases h2 : ∃ q1 q2, q1 ≠ q2 ∧ rdw gs n q q1 ∧ rdw gs n q q2
    · obtain ⟨q1,q2,hne,hr1,hr2⟩ := h2
      obtain ⟨D,bz,Pl,Nl,hk,hH,hoD,hoq,hnq,hql,i1,i2,_,_,i3⟩ := hst
      obtain ⟨A,t,B,hd,rfl⟩ := gateAt gs q hnq hql
      refine ⟨A,t,B,k,D,bz,Pl,Nl,q1,q2,hd,hk,hH,hoD,hoq,hne,hr1,hr2,i1,i2,?_⟩
      rcases i3 with h | h | ⟨_,_,h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · have hone : ∀ r1 r2, rdw gs n q r1 → rdw gs n q r2 → r1 = r2 := by
        intro r1 r2 a b
        by_contra hne
        exact h2 ⟨r1,r2,hne,a,b⟩
      obtain ⟨q',hlt,hst'⟩ := phStep hM hND z sens ncg q k hst hone
      exact ih q' (k + 1) (by omega) hst'

theorem pathSplit {n : ℕ} {f g : F n} {gs : List Gate} {o : ℕ} (hM : Mn n f gs o) (hND : NDp gs n o)
    (z : Fin n)
    (sens : ∀ v, g v = true → f (flp z v) ≠ f v)
    (ncg : ∀ b : Bool, ∃ v v', v z = b ∧ v' z = b ∧ g v = true ∧ g v' = true ∧ f v ≠ f v')
    (hsole : Alp gs n z ∨ Bet gs n z) :
    ∃ (A : List Gate) (t : Gate) (B : List Gate) (k : ℕ) (D : Finset ℕ) (bz : Bool → Bool)
      (Pl Nl : Bool → List ℕ) (q1 q2 : ℕ),
      gs = A ++ t :: B ∧ D.card + 1 = k ∧ Hd gs n z g (n + A.length) D bz Pl Nl ∧
      o ∉ D ∧ o ≠ n + A.length ∧
      q1 ≠ q2 ∧ rdw gs n (n + A.length) q1 ∧ rdw gs n (n + A.length) q2 ∧
      gcost (Pl true) (Nl true) ≤ k ∧
      (gcost (Pl true) (Nl true) + 1 ≤ k ∨ gcost (Pl false) (Nl false) + 1 ≤ k) ∧
      (gcost (Pl false) (Nl false) ≤ k ∨ (gcost (Pl true) (Nl true) = 0 ∧ 2 ≤ k) ∨
        ∃ a, (∀ i, rdw gs n z.val i → i = n + A.length) ∧ a ≠ z.val ∧ a < n + A.length ∧
          ∀ v, om gs n (n + A.length) v = (v z || om gs n a v)) := by
  obtain ⟨q,hst⟩ := phInit hM z sens ncg hsole
  exact phLoop hM hND z sens ncg _ q 1 (le_refl _) hst

theorem sfKind {n : ℕ} {f : F n} {gs : List Gate} {o : ℕ} (h : Mn n f gs o) (i q : ℕ)
    (hr : rdw gs n i q) :
    ∃ A1 t1 B1, gs = A1 ++ t1 :: B1 ∧ q = n + A1.length ∧ i < q ∧ i ∈ active t1 ∧
      (((∀ j, rdw gs n j q → j = i) ∧ ∀ wl : List Bool, val t1 wl = !wl.getD i false) ∨
        ∃ p a, a ≠ i ∧ a < q ∧ a ∈ active t1 ∧ (∀ j ∈ active t1, j = i ∨ j = a) ∧
          (∀ j, rdw gs n j q → j = i ∨ j = a) ∧
          ∀ wl : List Bool, val t1 wl = bn p (wl.getD i false) (wl.getD a false)) := by
  obtain ⟨A,t,B,hd,rfl,hia⟩ := hr
  have hmem : t ∈ gs := by rw [hd]; simp
  have hact : ∀ j, rdw gs n j (n + A.length) → j ∈ active t := by
    rintro j ⟨A2,t2,B2,hd2,e2,hj⟩
    obtain ⟨rfl,rfl⟩ := sameGate hd hd2 (by omega)
    exact hj
  rcases shape t (h.1 t hmem).1 (h.1 t hmem).2 i hia with ⟨_,hv⟩ | ⟨hall,hv⟩ | ⟨p,a,hai,haa,hall,hv⟩
  · exact (mCopyNo h hd i hv).elim
  · exact ⟨A,t,B,hd,rfl,(mNegV h hd i hv).1,hia,Or.inl ⟨fun j hj => hall j (hact j hj),hv⟩⟩
  · obtain ⟨hlt,ha,_⟩ := mBinV h hd p i a hv
    exact ⟨A,t,B,hd,rfl,hlt,hia,Or.inr ⟨p,a,hai,ha,haa,hall,fun j hj => hall j (hact j hj),hv⟩⟩

theorem sfRR {n : ℕ} {f : F n} {gs : List Gate} {o : ℕ} (h : Mn n f gs o) (w i q : ℕ)
    (hi : rdw gs n w i) (hq : rdw gs n w q) : ¬ rdw gs n i q := by
  intro hrd
  obtain ⟨A,t,B,hd,rfl,hlt,_,hsh⟩ := sfKind h i _ hrd
  obtain ⟨A',t',B',hd',rfl,hlt',_,hsh'⟩ := sfKind h w _ hi
  rcases hsh with ⟨hall,_⟩ | ⟨p,a,hai,ha,_,_,hall,hv⟩
  · have := hall w hq
    omega
  · have haw : a = w := by
      rcases hall w hq with e | e
      · omega
      · exact e.symm
    subst haw
    have he : ∀ x : X n, om gs n (n + A.length) x =
        bn p (om gs n (n + A'.length) x) (om gs n a x) := fun x => by
      rw [omWire hd, hv, omPre hd x _ hlt, omPre hd x a ha]
    rcases hsh' with ⟨_,hv'⟩ | ⟨p',a',_,ha',_,_,_,hv'⟩
    · have he' : ∀ x : X n, om gs n (n + A'.length) x = !om gs n a x := fun x => by
        rw [omWire hd', hv', omPre hd' x a hlt']
      obtain ⟨x,hx⟩ := mNC h hd (!p)
      apply hx
      rw [he x, he' x]
      cases p <;> cases om gs n a x <;> simp [bn]
    · have he' : ∀ x : X n, om gs n (n + A'.length) x =
          bn p' (om gs n a x) (om gs n a' x) := fun x => by
        rw [omWire hd', hv', omPre hd' x a hlt', omPre hd' x a' ha']
      by_cases hp : p = p'
      · subst hp
        exact mDup h hd (n + A'.length) hlt (fun x => by
          rw [he x, he' x]
          cases p <;> cases om gs n a x <;> cases om gs n a' x <;> simp [bn])
      · exact mDup h hd a ha (fun x => by
          rw [he x, he' x]
          revert hp
          cases p <;> cases p' <;> cases om gs n a x <;> cases om gs n a' x <;> simp [bn])

def sfG (L : List Gate) (n : ℕ) (ρ : X n → X n) (D : Finset ℕ) (len : ℕ) (i : ℕ) : Prop :=
  i < n + len ∧ ∀ U : Set (F n), (∀ c' : Bool, (fun _ => c') ∈ U) →
    (∀ i', i' < i → i' ∉ D → (fun v => om L n i' (ρ v)) ∈ U) →
    (fun v => om L n i (ρ v)) ∈ U

theorem sfRd {n : ℕ} {A B : List Gate} {t : Gate} (c : Bool) (i q : ℕ)
    (hr : rdw (A ++ t :: B) n i q) (hq : n + A.length < q) : rdw (pinL A B c) n i q := by
  obtain ⟨A1,t1,B1,hd1,rfl,hia⟩ := hr
  obtain ⟨A2,h2,hl⟩ := pinSplit c hd1 (by omega)
  exact ⟨A2,t1,B1,h2,by omega,hia⟩

theorem sfPinKind {n : ℕ} {f : F n} {A B : List Gate} {t : Gate} {o : ℕ}
    (h : Mn n f (A ++ t :: B) o) (i q : ℕ) (hr : rdw (A ++ t :: B) n i q)
    (hq : n + A.length < q) :
    ∃ A1 t1 B1, A ++ t :: B = A1 ++ t1 :: B1 ∧ q = n + A1.length ∧ i < q ∧ i ∈ active t1 ∧
      (((∀ j, rdw (A ++ t :: B) n j q → j = i) ∧
          ∀ (c : Bool) (v : X n), om (pinL A B c) n q v = !om (pinL A B c) n i v) ∨
        ∃ p a, a ≠ i ∧ a < q ∧ a ∈ active t1 ∧ (∀ j ∈ active t1, j = i ∨ j = a) ∧
          (∀ j, rdw (A ++ t :: B) n j q → j = i ∨ j = a) ∧
          (∀ (c : Bool) (v : X n), om (pinL A B c) n q v =
            bn p (om (pinL A B c) n i v) (om (pinL A B c) n a v)) ∧
          ∀ v : X n, om (A ++ t :: B) n q v =
            bn p (om (A ++ t :: B) n i v) (om (A ++ t :: B) n a v)) := by
  obtain ⟨A1,t1,B1,hd1,rfl,hlt,hia,hsh⟩ := sfKind h i _ hr
  refine ⟨A1,t1,B1,hd1,rfl,hlt,hia,?_⟩
  rcases hsh with ⟨hall,hv⟩ | ⟨p,a,hai,ha,haa,hall,hall2,hv⟩
  · refine Or.inl ⟨hall,fun c v => ?_⟩
    obtain ⟨A2,h2,hl⟩ := pinSplit c hd1 (by omega)
    rw [← hl, omWire h2, hv, omPre h2 v i (by omega)]
  · refine Or.inr ⟨p,a,hai,ha,haa,hall,hall2,fun c v => ?_,fun v => ?_⟩
    · obtain ⟨A2,h2,hl⟩ := pinSplit c hd1 (by omega)
      rw [← hl, omWire h2, hv, omPre h2 v i (by omega), omPre h2 v a (by omega)]
    · rw [omWire hd1, hv, omPre hd1 v i hlt, omPre hd1 v a ha]

theorem soleFour {n : ℕ} {f g : F n} {gs : List Gate} {o : ℕ} (hM : Mn n f gs o) (hND : NDp gs n o)
    (z : Fin n)
    (hfg : ∀ v, f v = true → g v = true)
    (sens : ∀ v, g v = true → f (flp z v) ≠ f v)
    (ncg : ∀ b : Bool, ∃ v v', v z = b ∧ v' z = b ∧ g v = true ∧ g v' = true ∧ f v ≠ f v')
    (hsole : Alp gs n z ∨ Bet gs n z) :
    (∃ b : Bool, 4 ≤ gs.length ∧
      Der (initial n) (fun v => f (Function.update v z b)) (gs.length - 4)) ∨ Exc gs n z := by
  classical
  obtain ⟨A,t,B,k,D,bz,Pl,Nl,q1,q2,hd,hk,hH,hoD,hoq,h12,hr1,hr2,ar1,ar2,ar3⟩ :=
    pathSplit hM hND z sens ncg hsole
  subst hd
  obtain ⟨hH1,hH2,hH3,hH4,hH5⟩ := hH
  have hfan : ∀ c, FanInTwo ⟨pinL A B c,0⟩ := fun c => pinFan c hM.1
  have hupd : ∀ (b : Bool) (v : X n), v z = b → Function.update v z b = v := by
    intro b v hv
    rw [← hv]
    exact Function.update_eq_self z v
  have hag : ∀ (c : Bool) (v : X n), v z = bz c → g v = true →
      ∀ i, om (pinL A B c) n i v = om (A ++ t :: B) n i v := by
    intro c v hv hg i
    exact pinAgree A B t c v (hH4 c v hv (hH5 c v hg).1 (hH5 c v hg).2) i
  have hno : ∀ (c c0 : Bool) (i : ℕ),
      (∀ v, om (pinL A B c) n i (Function.update v z (bz c)) = c0) → i ≠ o := by
    intro c c0 i hc hio
    obtain ⟨v,v',hv,hv',hg,hg',hne⟩ := ncg (bz c)
    apply hne
    have e1 := hc v
    have e2 := hc v'
    rw [hupd _ _ hv, hag c v hv hg, hio, hM.2.2.2] at e1
    rw [hupd _ _ hv', hag c v' hv' hg', hio, hM.2.2.2] at e2
    rw [e1,e2]
  have hgood : ∀ (c c0 : Bool) (i u : ℕ),
      (∀ v, om (pinL A B c) n i (Function.update v z (bz c)) = c0) →
      rdw (A ++ t :: B) n i u → n + A.length < u →
      sfG (pinL A B c) n (fun v => Function.update v z (bz c)) D (A ++ t :: B).length u := by
    intro c c0 i u hc hr hu
    obtain ⟨A1,t1,B1,hd1,rfl,hia⟩ := hr
    obtain ⟨A2,h2,hl⟩ := pinSplit c hd1 (by omega)
    have := decLen hd1
    refine ⟨by omega,?_⟩
    rw [← hl]
    refine pnFreeRead _ D (hfan c) h2 i hia c0 hc (fun j hj hjD => ?_)
    rcases (hH1 j hjD).2.2 (n + A1.length) ⟨A1,t1,B1,hd1,rfl,hj⟩ with e | e
    · have := (hH1 _ e).2.1
      omega
    · omega
  have hnx : ∀ (c c0 : Bool) (w i : ℕ), rdw (A ++ t :: B) n w i →
      (∀ v, om (pinL A B c) n i (Function.update v z (bz c)) = c0) →
      ∃ u, rdw (A ++ t :: B) n i u ∧ i < u := by
    intro c c0 w i hw hc
    obtain ⟨A1,t1,B1,hd1,rfl,_⟩ := hw
    have := decLen hd1
    obtain ⟨u,hu⟩ := hND (n + A1.length) (by omega) (by omega) (hno c c0 _ hc)
    obtain ⟨_,_,_,_,_,hlt,_⟩ := sfKind hM _ _ hu
    exact ⟨u,hu,hlt⟩
  have hfin : ∀ (c : Bool) (Z : Finset ℕ),
      (∀ i ∈ Z, n + A.length < i ∧
        sfG (pinL A B c) n (fun v => Function.update v z (bz c)) D (A ++ t :: B).length i) →
      gcost (Pl c) (Nl c) + 4 ≤ D.card + 1 + Z.card →
      (∃ b : Bool, 4 ≤ (A ++ t :: B).length ∧
        Der (initial n) (fun v => f (Function.update v z b)) ((A ++ t :: B).length - 4)) := by
    intro c Z hZ hnum
    obtain ⟨hder,hle⟩ := pinGuard hM.1 rfl z (bz c) c o D hH1 hoD Z
      (fun i hi => ⟨(hZ i hi).1,(hZ i hi).2.1,(hZ i hi).2.2⟩) (Pl c) (Nl c) (hH3 c) f (by
      intro v hv
      by_cases hT : (∀ i ∈ Pl c, om (A ++ t :: B) n i v = true) ∧
          (∀ i ∈ Nl c, om (A ++ t :: B) n i v = false)
      · have e := pinAgree A B t c v (hH4 c v hv hT.1 hT.2) o
        rw [e, hM.2.2.2]
        have h1 : ((Pl c).all fun i => om (A ++ t :: B) n i v) = true := List.all_eq_true.mpr hT.1
        have h2 : ((Nl c).any fun i => om (A ++ t :: B) n i v) = false := by
          rw [List.any_eq_false]
          intro i hi
          simp [hT.2 i hi]
        rw [h1,h2]
        simp
      · have hf0 : f v = false := by
          by_contra hne
          exact hT (hH5 c v (hfg v (by simpa using hne)))
        rw [hf0]
        symm
        by_contra hne
        apply hT
        simp only [Bool.not_eq_false, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
          List.any_eq_false] at hne
        exact ⟨hne.1.2, fun i hi => by simpa using hne.2 i hi⟩)
    exact ⟨bz c, by omega, extendD hder (fun _ e => e) (by omega)⟩
  have hpin : ∀ (c : Bool) (v : X n),
      om (pinL A B c) n (n + A.length) (Function.update v z (bz c)) = c := fun c v => pinAt A B c _
  obtain ⟨_,_,_,_,_,hl1,_⟩ := sfKind hM _ _ hr1
  obtain ⟨_,_,_,_,_,hl2,_⟩ := sfKind hM _ _ hr2
  have three : ∀ (c c0 : Bool) (qa qb : ℕ), rdw (A ++ t :: B) n (n + A.length) qa →
      rdw (A ++ t :: B) n (n + A.length) qb → qa ≠ qb → n + A.length < qa → n + A.length < qb →
      (∀ v, om (pinL A B c) n qa (Function.update v z (bz c)) = c0) →
      ∃ Z : Finset ℕ, 3 ≤ Z.card ∧ ∀ i ∈ Z, n + A.length < i ∧
        sfG (pinL A B c) n (fun v => Function.update v z (bz c)) D (A ++ t :: B).length i := by
    intro c c0 qa qb ha hb hab la lb hc
    obtain ⟨u,hu,hlt⟩ := hnx c c0 _ qa ha hc
    have hub : u ≠ qb := fun e => sfRR hM _ qa qb ha hb (e ▸ hu)
    refine ⟨{qa,qb,u},?_,?_⟩
    · rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_pair (Ne.symm hub)]
    · intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · exact ⟨la,hgood c c _ _ (hpin c) ha la⟩
      · exact ⟨lb,hgood c c _ _ (hpin c) hb lb⟩
      · exact ⟨by omega,hgood c c0 _ _ hc hu (by omega)⟩
  have four : ∀ (c c1 c2 : Bool),
      (∀ v, om (pinL A B c) n q1 (Function.update v z (bz c)) = c1) →
      (∀ v, om (pinL A B c) n q2 (Function.update v z (bz c)) = c2) →
      ∃ Z : Finset ℕ, 4 ≤ Z.card ∧ ∀ i ∈ Z, n + A.length < i ∧
        sfG (pinL A B c) n (fun v => Function.update v z (bz c)) D (A ++ t :: B).length i := by
    intro c c1 c2 hc1 hc2
    obtain ⟨u1,hu1,hlt1⟩ := hnx c c1 _ q1 hr1 hc1
    obtain ⟨u2,hu2,hlt2⟩ := hnx c c2 _ q2 hr2 hc2
    have h1b : u1 ≠ q2 := fun e => sfRR hM _ q1 q2 hr1 hr2 (e ▸ hu1)
    have h2a : u2 ≠ q1 := fun e => sfRR hM _ q2 q1 hr2 hr1 (e ▸ hu2)
    by_cases hu : u1 = u2
    · subst hu
      obtain ⟨A1,t1,B1,hd1,rfl,_,_,hsh⟩ := sfPinKind hM q1 u1 hu1 (by omega)
      have hcu : ∃ c3 : Bool, ∀ v, om (pinL A B c) n (n + A1.length) (Function.update v z (bz c)) = c3 := by
        rcases hsh with ⟨hall,_⟩ | ⟨p,a,_,_,_,_,hall,he,_⟩
        · exact absurd (hall q2 hu2) (Ne.symm h12)
        · have haq : a = q2 := by
            rcases hall q2 hu2 with e | e
            · exact absurd e (Ne.symm h12)
            · exact e.symm
          subst haq
          exact ⟨bn p c1 c2,fun v => by rw [he, hc1, hc2]⟩
      obtain ⟨c3,hc3⟩ := hcu
      obtain ⟨u',hu',hlt'⟩ := hnx c c3 _ _ hu1 hc3
      refine ⟨{q1,q2,n + A1.length,u'},?_,?_⟩
      · rw [Finset.card_insert_of_notMem (by simp; omega),
          Finset.card_insert_of_notMem (by simp; omega), Finset.card_pair (by omega)]
      · intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl | rfl
        · exact ⟨hl1,hgood c c _ _ (hpin c) hr1 hl1⟩
        · exact ⟨hl2,hgood c c _ _ (hpin c) hr2 hl2⟩
        · exact ⟨by omega,hgood c c1 _ _ hc1 hu1 (by omega)⟩
        · exact ⟨by omega,hgood c c3 _ _ hc3 hu' (by omega)⟩
    · refine ⟨{q1,q2,u1,u2},?_,?_⟩
      · rw [Finset.card_insert_of_notMem (by simp [h12, Nat.ne_of_lt hlt1, Ne.symm h2a]),
          Finset.card_insert_of_notMem (by simp [Ne.symm h1b, Nat.ne_of_lt hlt2]),
          Finset.card_pair hu]
      · intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl | rfl
        · exact ⟨hl1,hgood c c _ _ (hpin c) hr1 hl1⟩
        · exact ⟨hl2,hgood c c _ _ (hpin c) hr2 hl2⟩
        · exact ⟨by omega,hgood c c1 _ _ hc1 hu1 (by omega)⟩
        · exact ⟨by omega,hgood c c2 _ _ hc2 hu2 (by omega)⟩
  have both3 : (∀ c : Bool, ∃ Z : Finset ℕ, 3 ≤ Z.card ∧ ∀ i ∈ Z, n + A.length < i ∧
        sfG (pinL A B c) n (fun v => Function.update v z (bz c)) D (A ++ t :: B).length i) →
      (∃ b : Bool, 4 ≤ (A ++ t :: B).length ∧
        Der (initial n) (fun v => f (Function.update v z b)) ((A ++ t :: B).length - 4)) := by
    intro h3
    rcases ar2 with h | h
    · obtain ⟨Z,hZc,hZ⟩ := h3 true
      exact hfin true Z hZ (by omega)
    · obtain ⟨Z,hZc,hZ⟩ := h3 false
      exact hfin false Z hZ (by omega)
  obtain ⟨A1,t1,B1,hd1,e1,_,ha1,K1⟩ := sfPinKind hM _ q1 hr1 hl1
  obtain ⟨A2,t2,B2,hd2,e2,_,ha2,K2⟩ := sfPinKind hM _ q2 hr2 hl2
  rcases K1 with ⟨_,hn1⟩ | ⟨p1,a1,hai1,hal1,haa1,hall1,_,hp1,hg1⟩
  · exact Or.inl (both3 fun c => three c (!c) q1 q2 hr1 hr2 h12 hl1 hl2
      (fun v => by rw [hn1, hpin]))
  rcases K2 with ⟨_,hn2⟩ | ⟨p2,a2,hai2,hal2,haa2,hall2,_,hp2,hg2⟩
  · exact Or.inl (both3 fun c => three c (!c) q2 q1 hr2 hr1 (Ne.symm h12) hl2 hl1
      (fun v => by rw [hn2, hpin]))
  have hc1 : ∀ c : Bool, p1 = !c → ∀ v, om (pinL A B c) n q1 (Function.update v z (bz c)) = c := by
    intro c hp v
    rw [hp1, hpin, hp]
    cases c <;> simp [bn]
  have hc2 : ∀ c : Bool, p2 = !c → ∀ v, om (pinL A B c) n q2 (Function.update v z (bz c)) = c := by
    intro c hp v
    rw [hp2, hpin, hp]
    cases c <;> simp [bn]
  by_cases hpp : p1 = p2
  · subst hpp
    cases p1 with
    | false =>
      obtain ⟨Z,hZc,hZ⟩ := four true true true (hc1 true rfl) (hc2 true rfl)
      exact Or.inl (hfin true Z hZ (by omega))
    | true =>
      rcases ar3 with h | ⟨h0,h2⟩ | ⟨a,hz,haz,halt,hom⟩
      · obtain ⟨Z,hZc,hZ⟩ := four false false false (hc1 false rfl) (hc2 false rfl)
        exact Or.inl (hfin false Z hZ (by omega))
      · refine Or.inl (hfin true {q1,q2} ?_ ?_)
        · intro i hi
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl
          · exact ⟨hl1,hgood true true _ _ (hpin true) hr1 hl1⟩
          · exact ⟨hl2,hgood true true _ _ (hpin true) hr2 hl2⟩
        · rw [Finset.card_pair h12]
          omega
      · refine Or.inr ⟨A,t,B,a,rfl,hz,haz,halt,hom,q1,q2,a1,a2,h12,?_,?_⟩
        · exact ⟨A1,t1,B1,hd1,e1,hl1,hai1,hal1,haa1,ha1,hall1,fun v => by
            rw [hg1 v]; simp [bn]⟩
        · exact ⟨A2,t2,B2,hd2,e2,hl2,hai2,hal2,haa2,ha2,hall2,fun v => by
            rw [hg2 v]; simp [bn]⟩
  · refine Or.inl (both3 fun c => ?_)
    by_cases h1 : p1 = !c
    · exact three c c q1 q2 hr1 hr2 h12 hl1 hl2 (hc1 c h1)
    · have h2 : p2 = !c := by
        revert hpp h1
        cases p1 <;> cases p2 <;> cases c <;> simp
      exact three c c q2 q1 hr2 hr1 (Ne.symm h12) hl2 hl1 (hc2 c h2)

theorem u2gz {n : ℕ} (v0 : X n) (z w : Fin n) (hzw : z ≠ w) (b : Bool) :
    flp z (u2 v0 z w false b) = u2 v0 z w true b := by
  have e : u2 v0 z w false b z = false := u2z v0 z w hzw false b
  funext j
  simp only [flp, e]
  by_cases hj : j = z
  · subst hj; simp [u2, Function.update_of_ne hzw]
  · by_cases hw : j = w
    · subst hw; simp [u2, Function.update_of_ne hj]
    · simp [u2, Function.update_of_ne hj, Function.update_of_ne hw]

theorem u2gw {n : ℕ} (v0 : X n) (z w : Fin n) (a : Bool) :
    flp w (u2 v0 z w a false) = u2 v0 z w a true := by
  have e : u2 v0 z w a false w = false := u2w v0 z w a false
  funext j
  simp only [flp, e]
  by_cases hw : j = w
  · subst hw; simp [u2]
  · simp [u2, Function.update_of_ne hw]

theorem freeK {n : ℕ} {gs : List Gate} (ρ : X n → X n) (i : ℕ) (c : Bool)
    (hc : ∀ x : X n, om gs n i (ρ x) = c) : FreeR gs n ρ i := by
  intro U hU _
  have e : (fun x : X n => om gs n i (ρ x)) = fun _ => c := funext hc
  rw [e]
  exact hU c

theorem flp2 {n : ℕ} (z : Fin n) (v : X n) : flp z (flp z v) = v := by
  funext j
  by_cases hj : j = z
  · subst hj; simp [flp]
  · simp [flp, Function.update_of_ne hj]

theorem excKey {n : ℕ} {f : F n} {gs : List Gate} {o : ℕ} (hM : Mn n f gs o) (x y : Fin n)
    (hxy : x ≠ y) (OD : ∃ v, f (u2 v x y false true) ≠ f (u2 v x y true true)) (ox : o ≠ x.val)
    {A B : List Gate} {t : Gate} (a : ℕ) (hd : gs = A ++ t :: B)
    (hs : ∀ i, rdw gs n x.val i → i = n + A.length) (hax : a ≠ x.val) (ha : a < n + A.length)
    (he : ∀ v, om gs n (n + A.length) v = (v x || om gs n a v))
    (hr : ∀ v : X n, v y = true → om gs n (n + A.length) v = true) : False := by
  obtain ⟨v0,h0⟩ := OD
  have hv : om gs n a (u2 v0 x y false true) = true := by
    have := hr (u2 v0 x y false true) (u2w _ _ _ _ _)
    rw [he, u2z v0 x y hxy] at this
    simpa using this
  have := absorb hM x false a hd hs hax ha (fun v => by rw [he]; simp [bn]) ox _
    (by simpa using hv)
  rw [u2gz v0 x y hxy] at this
  exact h0 this.symm

theorem excRd {n : ℕ} {f : F n} {gs : List Gate} {o : ℕ} (hM : Mn n f gs o) (z : Fin n)
    {A B : List Gate} {t : Gate} (a : ℕ) (hd : gs = A ++ t :: B)
    (hs : ∀ i, rdw gs n z.val i → i = n + A.length)
    (he : ∀ v, om gs n (n + A.length) v = (v z || om gs n a v)) : z.val ∈ active t := by
  by_contra hna
  have ld := decLen hd
  obtain ⟨v0,h0⟩ := mHit hM (n + A.length) (by omega) false
  have hne : ¬ (n + A.length = z.val) := by have := z.isLt; omega
  have key := cutX gs z (fun i => i = z.val) rfl v0 (fun A' t' B' hd' _ hx => by
    obtain ⟨i,hi,rfl,_⟩ := hx
    have h1 := hs _ ⟨A',t',B',hd',rfl,hi⟩
    obtain ⟨_,ht⟩ := sameGate hd hd' (by omega)
    rw [← ht] at hi
    exact absurd hi hna) (n + A.length) hne
  have h1 : v0 z = false := by
    have h2 := h0
    rw [he, Bool.or_eq_false_iff] at h2
    exact h2.1
  rw [h0, he] at key
  simp [flp, h1] at key

theorem excRdw {n : ℕ} {gs : List Gate} {r q e : ℕ} (h : ExcR gs n r q e) : rdw gs n r q := by
  obtain ⟨A,t,B,hd,hq,_,_,_,_,hr,_⟩ := h
  exact ⟨A,t,B,hd,hq,hr⟩

theorem excLt {n : ℕ} {gs : List Gate} {r q e : ℕ} (h : ExcR gs n r q e) : r < q := by
  obtain ⟨A,t,B,hd,hq,hl,_⟩ := h
  exact hl

theorem excEq {n : ℕ} {gs : List Gate} {r q e : ℕ} (h : ExcR gs n r q e) :
    ∀ v, om gs n q v = (om gs n r v && om gs n e v) := by
  obtain ⟨A,t,B,hd,hq,_,_,_,_,_,_,he⟩ := h
  exact he

theorem excOther {n : ℕ} {gs : List Gate} {r r' q e e' : ℕ} (h : ExcR gs n r q e)
    (h' : ExcR gs n r' q e') (hrr : r ≠ r') : e = r' := by
  obtain ⟨A,t,B,hd,hq,_,_,_,_,_,hall,_⟩ := h
  obtain ⟨A',t',B',hd',hq',_,_,_,_,hr',_,_⟩ := h'
  obtain ⟨_,ht⟩ := sameGate hd hd' (by omega)
  rw [← ht] at hr'
  rcases hall _ hr' with e1 | e1
  · exact absurd e1.symm hrr
  · exact e1.symm

theorem excDup {n : ℕ} {f : F n} {gs : List Gate} {o : ℕ} (hM : Mn n f gs o) {r q1 q2 e : ℕ}
    (h1 : ExcR gs n r q1 e) (h2 : ExcR gs n r q2 e) (hq : q1 ≠ q2) : False := by
  have key : ∀ {p1 p2 : ℕ}, ExcR gs n r p1 e → ExcR gs n r p2 e → p1 < p2 → False := by
    intro p1 p2 k1 k2 hlt
    have e1 := excEq k1
    obtain ⟨A,t,B,hd,rfl,_,_,_,_,_,_,he⟩ := k2
    exact mDup hM hd p1 hlt (fun v => by rw [he, e1])
  rcases Nat.lt_or_gt_of_ne hq with h | h
  · exact key h1 h2 h
  · exact key h2 h1 h

theorem excExc {n : ℕ} {f : F n} {gs : List Gate} {o : ℕ} (hM : Mn n f gs o) (x y : Fin n)
    (hxy : x ≠ y)
    (ODx : ∃ v, f (u2 v x y false true) ≠ f (u2 v x y true true))
    (ODy : ∃ v, f (u2 v y x false true) ≠ f (u2 v y x true true))
    (ox : o ≠ x.val) (oy : o ≠ y.val) (hEx : Exc gs n x) (hEy : Exc gs n y) :
    ∃ Z : Finset ℕ, 5 ≤ Z.card ∧ ∀ i ∈ Z, GoodR gs n (fun v => u2 v x y true true) i := by
  obtain ⟨A,t,B,a,hd,hs,hax,ha,he,q1,q2,e1,e2,hq,hR1,hR2⟩ := hEx
  obtain ⟨A',t',B',a',hd',hs',hay,ha',he',p1,p2,d1,d2,hp,hS1,hS2⟩ := hEy
  have ld := decLen hd
  have ld' := decLen hd'
  have cr : ∀ v, om gs n (n + A.length) (u2 v x y true true) = true := fun v => by
    rw [he, u2z v x y hxy]; rfl
  have cr' : ∀ v, om gs n (n + A'.length) (u2 v x y true true) = true := fun v => by
    rw [he', u2w]; rfl
  have gr : GoodR gs n (fun v => u2 v x y true true) (n + A.length) :=
    ⟨by omega,by omega,freeK _ _ true cr⟩
  have gr' : GoodR gs n (fun v => u2 v x y true true) (n + A'.length) :=
    ⟨by omega,by omega,freeK _ _ true cr'⟩
  have gq : ∀ q e, ExcR gs n (n + A.length) q e → GoodR gs n (fun v => u2 v x y true true) q :=
    fun q e h => goodRd _ hM.1 _ true cr _ (excRdw h)
  have gp : ∀ q e, ExcR gs n (n + A'.length) q e → GoodR gs n (fun v => u2 v x y true true) q :=
    fun q e h => goodRd _ hM.1 _ true cr' _ (excRdw h)
  have hrr : A.length ≠ A'.length := by
    intro hl
    refine excKey hM x y hxy ODx ox a hd hs hax ha he (fun v hv => ?_)
    rw [hl, he', hv]; rfl
  have nq : ∀ q e, ExcR gs n (n + A.length) q e → q ≠ n + A'.length := by
    intro q e h hqe
    refine excKey hM x y hxy ODx ox a hd hs hax ha he (fun v hv => ?_)
    have h1 := excEq h v
    rw [hqe, he', hv] at h1
    simp at h1
    exact h1.1
  have np : ∀ q e, ExcR gs n (n + A'.length) q e → q ≠ n + A.length := by
    intro q e h hqe
    refine excKey hM y x hxy.symm ODy oy a' hd' hs' hay ha' he' (fun v hv => ?_)
    have h1 := excEq h v
    rw [hqe, he, hv] at h1
    simp at h1
    exact h1.1
  have l1 := excLt hR1
  have l2 := excLt hR2
  have m1 := excLt hS1
  have m2 := excLt hS2
  have n1 := nq _ _ hR1
  have n2 := nq _ _ hR2
  have k1 := np _ _ hS1
  have k2 := np _ _ hS2
  by_cases c1 : p1 = q1 ∨ p1 = q2
  · by_cases c2 : p2 = q1 ∨ p2 = q2
    · exfalso
      have hne : n + A.length ≠ n + A'.length := by omega
      have both : ∃ d d', ExcR gs n (n + A'.length) q1 d ∧ ExcR gs n (n + A'.length) q2 d' := by
        rcases c1 with c1 | c1 <;> rcases c2 with c2 | c2
        · exact absurd (c1.trans c2.symm) hp
        · exact ⟨d1,d2,c1 ▸ hS1,c2 ▸ hS2⟩
        · exact ⟨d2,d1,c2 ▸ hS2,c1 ▸ hS1⟩
        · exact absurd (c1.trans c2.symm) hp
      obtain ⟨d,d',hd1,hd2⟩ := both
      have x1 := excOther hR1 hd1 hne
      have x2 := excOther hR2 hd2 hne
      rw [x1] at hR1
      rw [x2] at hR2
      exact excDup hM hR1 hR2 hq
    · rw [not_or] at c2
      exact five5 (gs := gs) _ (n + A.length) (n + A'.length) q1 q2 p2 (by omega) (by omega)
        (by omega) k2.symm n1.symm n2.symm (by omega) hq (Ne.symm c2.1) (Ne.symm c2.2) gr gr'
        (gq _ _ hR1) (gq _ _ hR2) (gp _ _ hS2)
  · rw [not_or] at c1
    exact five5 (gs := gs) _ (n + A.length) (n + A'.length) q1 q2 p1 (by omega) (by omega)
      (by omega) k1.symm n1.symm n2.symm (by omega) hq (Ne.symm c1.1) (Ne.symm c1.2) gr gr'
      (gq _ _ hR1) (gq _ _ hR2) (gp _ _ hS1)

theorem excGam {n : ℕ} {f : F n} {gs : List Gate} {o : ℕ} (hM : Mn n f gs o) (z w : Fin n)
    (hzw : z ≠ w) (OD : ∃ v, f (u2 v z w false true) ≠ f (u2 v z w true true)) (oz : o ≠ z.val)
    (hE : Exc gs n z) (hG : Gam gs n w) :
    ∃ Z : Finset ℕ, 5 ≤ Z.card ∧ ∀ i ∈ Z, GoodR gs n (fun v => u2 v z w true true) i := by
  obtain ⟨A,t,B,a,hd,hs,haz,ha,he,q1,q2,e1,e2,hq,hR1,hR2⟩ := hE
  obtain ⟨G,T,ag,eg,hR,hGne,hTne,hp⟩ := hG
  have ld := decLen hd
  have eqG : ∀ p v, om gs n (G p) v = bn p (v w) (om gs n (ag p) v) := fun p => by
    obtain ⟨_,_,_,_,_,_,_,_,_,h⟩ := (hp p).1
    exact h
  have ltT : ∀ p, G p < T p := fun p => by
    obtain ⟨_,_,_,_,hT,hl,_⟩ := (hp p).2.2
    omega
  have geG : ∀ p, n ≤ G p := fun p => by
    obtain ⟨_,_,_,_,hGp,_⟩ := (hp p).1
    omega
  have ltG : ∀ p, ag p < G p := fun p => by
    obtain ⟨_,_,_,_,hGp,_,hl,_⟩ := (hp p).1
    omega
  have rT : ∀ p, rdw gs n (G p) (T p) := fun p => ((hp p).2.1 _).2 rfl
  have rG : ∀ p, rdw gs n w.val (G p) := fun p => (hR _).2 ⟨p,rfl⟩
  have nTG : ∀ q q', T q ≠ G q' := fun q q' e =>
    noRR hM w (G q) (T q) (rG q) (by rw [e]; exact rG q') (rT q)
  have cz : ∀ v, om gs n (n + A.length) (u2 v z w true true) = true := fun v => by
    rw [he, u2z v z w hzw]; rfl
  have cw : ∀ v, om gs n w.val (u2 v z w true true) = true := fun v => by
    rw [omIn, u2w]
  have gr : GoodR gs n (fun v => u2 v z w true true) (n + A.length) :=
    ⟨by omega,by omega,freeK _ _ true cz⟩
  have gG : ∀ p, GoodR gs n (fun v => u2 v z w true true) (G p) := fun p =>
    goodRd _ hM.1 w.val true cw _ (rG p)
  have cGf : ∀ v, om gs n (G false) (u2 v z w true true) = true := fun v => by
    rw [eqG, u2w]; simp [bn]
  have gTf : GoodR gs n (fun v => u2 v z w true true) (T false) :=
    goodRd _ hM.1 (G false) true cGf _ (rT false)
  have hzt : z.val ∈ active t := excRd hM z a hd hs he
  have rGf : n + A.length ≠ G false := by
    intro e
    refine excKey hM z w hzw OD oz a hd hs haz ha he (fun v hv => ?_)
    rw [e, eqG, hv]; simp [bn]
  have rGt : n + A.length ≠ G true := by
    intro e
    have h1 := he (u2 (fun _ => false) z w true false)
    rw [e, eqG, u2z _ z w hzw, u2w] at h1
    simp [bn] at h1
  have rTf : n + A.length ≠ T false := by
    intro e
    obtain ⟨A2,t2,B2,hd2,hT,hGlt,hene,helt,heact,hall2,heq2⟩ := (hp false).2.2
    obtain ⟨_,ht⟩ := sameGate hd hd2 (by omega)
    have hz2 : z.val ∈ active t2 := ht ▸ hzt
    have hzn := z.isLt
    have hgn := geG false
    rcases hall2 _ hz2 with h | h
    · omega
    · refine mDup hM hd z.val (by omega) (fun v => ?_)
      have h1 := he v
      have h2 := heq2 v
      rw [← e, ← h, omIn] at h2
      rw [omIn]
      cases hvz : v z
      · rw [h2, hvz]; simp [bn]
      · rw [h1, hvz]; rfl
  have gq : ∀ q e, ExcR gs n (n + A.length) q e → GoodR gs n (fun v => u2 v z w true true) q :=
    fun q e h => goodRd _ hM.1 _ true cz _ (excRdw h)
  have nqGf : ∀ q e, ExcR gs n (n + A.length) q e → q ≠ G false := by
    intro q e h hqe
    refine excKey hM z w hzw OD oz a hd hs haz ha he (fun v hv => ?_)
    have h1 := excEq h v
    rw [hqe, eqG, hv] at h1
    simp [bn] at h1
    exact h1.1
  have l1 := excLt hR1
  have l2 := excLt hR2
  have fin1 : ∀ q e, ExcR gs n (n + A.length) q e → ¬ (q = G true ∨ q = T false) →
      ∃ Z : Finset ℕ, 5 ≤ Z.card ∧ ∀ i ∈ Z, GoodR gs n (fun v => u2 v z w true true) i := by
    intro q e h c
    rw [not_or] at c
    have l := excLt h
    exact five5 (gs := gs) _ (n + A.length) (G true) (G false) (T false) q rGt rGf rTf (by omega)
      hGne (nTG false true).symm (Ne.symm c.1) (nTG false false).symm (nqGf q e h).symm (Ne.symm c.2)
      gr (gG true) (gG false) gTf (gq q e h)
  by_cases c1 : q1 = G true ∨ q1 = T false
  · by_cases c2 : q2 = G true ∨ q2 = T false
    · have hex : ∃ e, ExcR gs n (n + A.length) (G true) e := by
        rcases c1 with c1 | c1
        · exact ⟨e1,c1 ▸ hR1⟩
        · rcases c2 with c2 | c2
          · exact ⟨e2,c2 ▸ hR2⟩
          · exact absurd (c1.trans c2.symm) hq
      obtain ⟨e,hE⟩ := hex
      have har : ag true = n + A.length := by
        obtain ⟨A1,t1,B1,h1,hGp,_,_,_,hall,_⟩ := (hp true).1
        obtain ⟨A3,t3,B3,h3,hq3,_,_,_,_,hr3,_,_⟩ := hE
        obtain ⟨_,ht⟩ := sameGate h1 h3 (by omega)
        rw [← ht] at hr3
        have hwn := w.isLt
        rcases hall _ hr3 with h | h
        · omega
        · exact h.symm
      have cGt : ∀ v, om gs n (G true) (u2 v z w true true) = true := fun v => by
        rw [eqG, u2w, har, cz]; simp [bn]
      have gTt : GoodR gs n (fun v => u2 v z w true true) (T true) :=
        goodRd _ hM.1 (G true) true cGt _ (rT true)
      have a1 := ltG true
      have a2 := ltT true
      exact five5 (gs := gs) _ (n + A.length) (G true) (G false) (T false) (T true) rGt rGf rTf
        (by omega) hGne (nTG false true).symm (nTG true true).symm (nTG false false).symm
        (nTG true false).symm hTne.symm gr (gG true) (gG false) gTf gTt
    · exact fin1 q2 e2 hR2 c2
  · exact fin1 q1 e1 hR1 c1

theorem eqStage5 {n : ℕ} (f g : F n) (x y : Fin n) (hxy : x ≠ y) (nc : ∃ v v', g v ≠ g v')
    (DG : ∀ (c : Bool) (v : X n), f (u2 v x y c c) = g v)
    (hfg : ∀ v, f v = true → g v = true)
    (sensx : ∀ v, g v = true → f (flp x v) ≠ f v)
    (sensy : ∀ v, g v = true → f (flp y v) ≠ f v)
    (ncgx : ∀ b : Bool, ∃ v v', v x = b ∧ v' x = b ∧ g v = true ∧ g v' = true ∧ f v ≠ f v')
    (ncgy : ∀ b : Bool, ∃ v v', v y = b ∧ v' y = b ∧ g v = true ∧ g v' = true ∧ f v ≠ f v')
    (SRx : ∀ (b : Bool) (k : ℕ), Der (initial n) (fun v => f (Function.update v x b)) k →
      1 ≤ k ∧ Der (initial n) g (k - 1))
    (SRy : ∀ (b : Bool) (k : ℕ), Der (initial n) (fun v => f (Function.update v y b)) k →
      1 ≤ k ∧ Der (initial n) g (k - 1))
    (t : ℕ) (hH : HasCircuitSize n f t) : 5 ≤ t ∧ Der (initial n) g (t - 5) := by
  obtain ⟨v1,hv1⟩ : ∃ v, g v = true := by
    obtain ⟨v,v',h⟩ := nc
    cases hv : g v
    · cases hv' : g v'
      · rw [hv, hv'] at h; exact absurd rfl h
      · exact ⟨v',hv'⟩
    · exact ⟨v,hv⟩
  have hf1 : f (u2 v1 x y true true) = true := by rw [DG, hv1]
  have hg1 := hfg _ hf1
  have depx : ∃ v, f (flp x v) ≠ f v := ⟨_,sensx _ hg1⟩
  have depy : ∃ v, f (flp y v) ≠ f v := ⟨_,sensy _ hg1⟩
  have ncbx : ∀ b : Bool, ∃ v v', v x = b ∧ v' x = b ∧ f v ≠ f v' := fun b => by
    obtain ⟨v,v',h1,h2,_,_,h⟩ := ncgx b
    exact ⟨v,v',h1,h2,h⟩
  have ncby : ∀ b : Bool, ∃ v v', v y = b ∧ v' y = b ∧ f v ≠ f v' := fun b => by
    obtain ⟨v,v',h1,h2,_,_,h⟩ := ncgy b
    exact ⟨v,v',h1,h2,h⟩
  have ODx : ∃ v, f (u2 v x y false true) ≠ f (u2 v x y true true) := by
    refine ⟨v1,?_⟩
    have h := sensx _ hg1
    rw [← u2gz v1 x y hxy true, flp2] at h
    rw [u2gz v1 x y hxy true] at h
    exact h
  have ODy : ∃ v, f (u2 v y x false true) ≠ f (u2 v y x true true) := by
    refine ⟨v1,?_⟩
    have h := sensy _ hg1
    rw [← u2gw v1 x y true, flp2] at h
    rw [u2gw v1 x y true] at h
    rw [u2swap v1 y x hxy.symm, u2swap v1 y x hxy.symm]
    exact h
  have ncf : ∃ v v', f v ≠ f v' := by
    obtain ⟨v,v',_,_,hv⟩ := ncbx true
    exact ⟨v,v',hv⟩
  obtain ⟨gs,o,hM5,hlen⟩ := mnOf5 f ncf t hH
  have hM := hM5.1
  have hND := hasReader hM5 ncf
  have ox : o ≠ x.val := by
    obtain ⟨w,w',hw1,hw2,hw⟩ := ncbx true
    intro ho
    apply hw
    rw [← hM.2.2.2, ← hM.2.2.2, ho, omIn, omIn, hw1, hw2]
  have oy : o ≠ y.val := by
    obtain ⟨w,w',hw1,hw2,hw⟩ := ncby true
    intro ho
    apply hw
    rw [← hM.2.2.2, ← hM.2.2.2, ho, omIn, omIn, hw1, hw2]
  suffices hs : 5 ≤ gs.length ∧ Der (initial n) g (gs.length - 5) from
    ⟨by omega,extendD hs.2 (fun _ e => e) (by omega)⟩
  have cls : ∀ (z : Fin n),
      (∀ (b : Bool) (k : ℕ), Der (initial n) (fun v => f (Function.update v z b)) k →
        1 ≤ k ∧ Der (initial n) g (k - 1)) →
      (∀ v, g v = true → f (flp z v) ≠ f v) →
      (∀ b : Bool, ∃ v v', v z = b ∧ v' z = b ∧ g v = true ∧ g v' = true ∧ f v ≠ f v') →
      (∃ v, f (flp z v) ≠ f v) → (∀ b : Bool, ∃ v v', v z = b ∧ v' z = b ∧ f v ≠ f v') →
      (5 ≤ gs.length ∧ Der (initial n) g (gs.length - 5)) ∨ Exc gs n z ∨ Gam gs n z := by
    intro z SR sens ncg dep ncb
    have fromDer : ∀ b : Bool, 4 ≤ gs.length →
        Der (initial n) (fun v => f (Function.update v z b)) (gs.length - 4) →
        5 ≤ gs.length ∧ Der (initial n) g (gs.length - 5) := by
      intro b h4 d
      obtain ⟨h1,d'⟩ := SR b (gs.length - 4) d
      have e3 : gs.length - 4 - 1 = gs.length - 5 := by omega
      rw [e3] at d'
      exact ⟨by omega,d'⟩
    have sole : Alp gs n z ∨ Bet gs n z →
        (5 ≤ gs.length ∧ Der (initial n) g (gs.length - 5)) ∨ Exc gs n z ∨ Gam gs n z := by
      intro h
      rcases soleFour hM hND z hfg sens ncg h with ⟨b,h4,d⟩ | hE
      · exact Or.inl (fromDer b h4 d)
      · exact Or.inr (Or.inl hE)
    rcases elim4 hM hND z dep ncb with ⟨b,Z,h4,hZ⟩ | hA | hB | hG
    · have hsd := side gs z b hM.1 Z hZ o
      have e : (fun v => om gs n o (Function.update v z b)) = fun v => f (Function.update v z b) :=
        funext fun v => hM.2.2.2 _
      rw [e] at hsd
      exact Or.inl (fromDer b (by omega) (extendD hsd.1 (fun _ e => e) (by omega)))
    · exact sole (Or.inl hA)
    · exact sole (Or.inr hB)
    · exact Or.inr (Or.inr hG)
  have five : (∃ (c : Bool) (Z : Finset ℕ), 5 ≤ Z.card ∧
      ∀ i ∈ Z, GoodR gs n (fun v => u2 v x y c c) i) →
      5 ≤ gs.length ∧ Der (initial n) g (gs.length - 5) := by
    rintro ⟨c,Z,h5,hZ⟩
    have hsd := sideR gs (fun v => u2 v x y c c) (u2init x y c c) hM.1 Z hZ o
    have e : (fun v => om gs n o (u2 v x y c c)) = g := funext fun v => by
      rw [hM.2.2.2, DG]
    rw [e] at hsd
    exact ⟨by omega,extendD hsd.1 (fun _ e => e) (by omega)⟩
  have ocd : ∀ (c k : Bool) (i : ℕ), (∀ v, om gs n i (u2 v x y c c) = k) → o ≠ i := by
    intro c k i hc ho
    obtain ⟨v,v',hv⟩ := nc
    apply hv
    rw [← DG c v, ← DG c v', ← hM.2.2.2, ← hM.2.2.2, ho, hc, hc]
  have sw : (fun v : X n => u2 v y x true true) = fun v => u2 v x y true true :=
    funext fun v => u2swap v y x hxy.symm true true
  rcases cls x SRx sensx ncgx depx ncbx with h | hEx | hGx
  · exact h
  · rcases cls y SRy sensy ncgy depy ncby with h | hEy | hGy
    · exact h
    · obtain ⟨Z,h5,hZ⟩ := excExc hM x y hxy ODx ODy ox oy hEx hEy
      exact five ⟨true,Z,h5,hZ⟩
    · obtain ⟨Z,h5,hZ⟩ := excGam hM x y hxy ODx ox hEx hGy
      exact five ⟨true,Z,h5,hZ⟩
  · rcases cls y SRy sensy ncgy depy ncby with h | hEy | hGy
    · exact h
    · obtain ⟨Z,h5,hZ⟩ := excGam hM y x hxy.symm ODy oy hEy hGx
      rw [sw] at hZ
      exact five ⟨true,Z,h5,hZ⟩
    · exact five (gamGam hM hND x y hxy ocd hGx hGy)

def eqf {n : ℕ} (g : F n) (x y : Fin n) : F n :=
  fun v => g v && (v x == v y)

theorem eqLow {n : ℕ} (g : F n) (x y : Fin n) (hxy : x ≠ y) (nc : ∃ v v', g v ≠ g v')
    (hgx : ∀ v, g (flp x v) = g v) (hgy : ∀ v, g (flp y v) = g v) (t : ℕ)
    (hH : HasCircuitSize n (eqf g x y) t) : 5 ≤ t ∧ Der (initial n) g (t - 5) := by
  have gx : ∀ v c, g (Function.update v x c) = g v := fun v c => fixed (fun w => hgx w) v c
  have gy : ∀ v c, g (Function.update v y c) = g v := fun v c => fixed (fun w => hgy w) v c
  obtain ⟨⟨uT,hT⟩,⟨uF,hF⟩⟩ := bits nc
  refine eqStage5 (eqf g x y) g x y hxy nc ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t hH
  · intro c v
    simp only [eqf, u2, Function.update_self, Function.update_of_ne hxy, gx, gy]
    simp
  · intro v h
    simp only [eqf, Bool.and_eq_true] at h
    exact h.1
  · intro v hv
    simp only [eqf, hgx, hv]
    simp only [flp, Function.update_self, Function.update_of_ne hxy.symm]
    cases v x <;> cases v y <;> simp
  · intro v hv
    simp only [eqf, hgy, hv]
    simp only [flp, Function.update_self, Function.update_of_ne hxy]
    cases v x <;> cases v y <;> simp
  · intro b
    refine ⟨Function.update (Function.update uT x b) y b,
      Function.update (Function.update uT x b) y (!b),?_,?_,?_,?_,?_⟩
    · simp [Function.update_of_ne hxy]
    · simp [Function.update_of_ne hxy]
    · rw [gy, gx]; exact hT
    · rw [gy, gx]; exact hT
    · simp [eqf, gx, gy, hT, Function.update_of_ne hxy]
  · intro b
    refine ⟨Function.update (Function.update uT y b) x b,
      Function.update (Function.update uT y b) x (!b),?_,?_,?_,?_,?_⟩
    · simp [Function.update_of_ne hxy.symm]
    · simp [Function.update_of_ne hxy.symm]
    · rw [gx, gy]; exact hT
    · rw [gx, gy]; exact hT
    · simp [eqf, gx, gy, hT, Function.update_of_ne hxy.symm]
  · intro b k d
    have ncb : ∃ v v', v y = b ∧ v' y = b ∧
        (fun v => eqf g x y (Function.update v x b)) v ≠
          (fun v => eqf g x y (Function.update v x b)) v' :=
      ⟨Function.update uT y b,Function.update uF y b,by simp,by simp,by
        simp only [eqf, gx, gy, hT, hF, Function.update_self, Function.update_of_ne hxy.symm]
        simp⟩
    have ncf : ∃ v v', (fun v => eqf g x y (Function.update v x b)) v ≠
        (fun v => eqf g x y (Function.update v x b)) v' := by
      obtain ⟨v,v',_,_,hv⟩ := ncb
      exact ⟨v,v',hv⟩
    have dep : ∃ v, (fun v => eqf g x y (Function.update v x b)) (flp y v) ≠
        (fun v => eqf g x y (Function.update v x b)) v := by
      refine ⟨uT,?_⟩
      simp only [eqf, gx, hgy, hT]
      simp only [flp, Function.update_self, Function.update_of_ne hxy.symm]
      cases b <;> cases uT y <;> simp
    obtain ⟨h1,d'⟩ := elim1 (fun v => eqf g x y (Function.update v x b)) y b k dep ncb (derH ncf d)
    have e2 : (fun v => (fun v => eqf g x y (Function.update v x b)) (Function.update v y b)) = g :=
      funext fun v => by
        simp only [eqf, gx, gy, Function.update_self, Function.update_of_ne hxy.symm]
        simp
    rw [e2] at d'
    exact ⟨h1,d'⟩
  · intro b k d
    have ncb : ∃ v v', v x = b ∧ v' x = b ∧
        (fun v => eqf g x y (Function.update v y b)) v ≠
          (fun v => eqf g x y (Function.update v y b)) v' :=
      ⟨Function.update uT x b,Function.update uF x b,by simp,by simp,by
        simp only [eqf, gx, gy, hT, hF, Function.update_self, Function.update_of_ne hxy]
        simp⟩
    have ncf : ∃ v v', (fun v => eqf g x y (Function.update v y b)) v ≠
        (fun v => eqf g x y (Function.update v y b)) v' := by
      obtain ⟨v,v',_,_,hv⟩ := ncb
      exact ⟨v,v',hv⟩
    have dep : ∃ v, (fun v => eqf g x y (Function.update v y b)) (flp x v) ≠
        (fun v => eqf g x y (Function.update v y b)) v := by
      refine ⟨uT,?_⟩
      simp only [eqf, gy, hgx, hT]
      simp only [flp, Function.update_self, Function.update_of_ne hxy]
      cases b <;> cases uT x <;> simp
    obtain ⟨h1,d'⟩ := elim1 (fun v => eqf g x y (Function.update v y b)) x b k dep ncb (derH ncf d)
    have e2 : (fun v => (fun v => eqf g x y (Function.update v y b)) (Function.update v x b)) = g :=
      funext fun v => by
        simp only [eqf, gx, gy, Function.update_self, Function.update_of_ne hxy]
        simp
    rw [e2] at d'
    exact ⟨h1,d'⟩

theorem xnorDer {n : ℕ} (S : Set (F n)) (x y : Fin n) (hx : (fun v : X n => v x) ∈ S)
    (hy : (fun v : X n => v y) ∈ S) (f : F n) (k : ℕ)
    (d : Der (insert (fun v : X n => v x == v y)
      (insert (fun v : X n => !(bin false (fun v : X n => v x) (fun v : X n => v y) v))
        (insert (bin false (fun v : X n => v x) (fun v : X n => v y))
          (insert (bin true (fun v : X n => v x) (fun v : X n => v y)) S)))) f k) :
    Der S f (k + 4) := by
  have e : (fun v : X n => v x == v y) =
      bin false (bin true (fun v : X n => v x) (fun v : X n => v y))
        (fun v : X n => !(bin false (fun v : X n => v x) (fun v : X n => v y) v)) := by
    funext v
    cases hvx : v x <;> cases hvy : v y <;> simp [bin, hvx, hvy]
  rw [e] at d
  exact Or.inr ⟨_,Or.inr ⟨true,_,hx,_,hy,rfl⟩,
    Or.inr ⟨_,Or.inr ⟨false,_,Set.mem_insert_of_mem _ hx,_,Set.mem_insert_of_mem _ hy,rfl⟩,
      Or.inr ⟨_,Or.inl ⟨_,Set.mem_insert ..,rfl⟩,
        Or.inr ⟨_,Or.inr ⟨false,_,Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert ..)),
          _,Set.mem_insert ..,rfl⟩,d⟩⟩⟩⟩

theorem eqUp {n : ℕ} (g : F n) (x y : Fin n) (r : ℕ) (d : Der (initial n) g r) :
    Der (initial n) (eqf g x y) (r + 5) := by
  have hx : (fun v : X n => v x) ∈ initial n := Or.inr ⟨x,rfl⟩
  have hy : (fun v : X n => v y) ∈ initial n := Or.inr ⟨y,rfl⟩
  refine xnorDer (initial n) x y hx hy _ (r + 1) ?_
  have d1 := extendD d (T := insert (fun v : X n => v x == v y)
      (insert (fun v : X n => !(bin false (fun v : X n => v x) (fun v : X n => v y) v))
        (insert (bin false (fun v : X n => v x) (fun v : X n => v y))
          (insert (bin true (fun v : X n => v x) (fun v : X n => v y)) (initial n)))))
    (fun _ e => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ e)))) (le_refl _)
  have d2 := appendOp d1 true (a := fun v : X n => v x == v y) (Set.mem_insert ..)
  have e : bin true (fun v : X n => v x == v y) g = eqf g x y := by
    funext v
    simp [bin, eqf, Bool.and_comm]
  rw [e] at d2
  exact d2

theorem eqNCf {n : ℕ} (g : F n) (x y : Fin n) (hxy : x ≠ y) (nc : ∃ v v', g v ≠ g v')
    (hgx : ∀ v, g (flp x v) = g v) (hgy : ∀ v, g (flp y v) = g v) :
    ∃ v v', eqf g x y v ≠ eqf g x y v' := by
  have gx : ∀ v c, g (Function.update v x c) = g v := fun v c => fixed (fun w => hgx w) v c
  have gy : ∀ v c, g (Function.update v y c) = g v := fun v c => fixed (fun w => hgy w) v c
  obtain ⟨⟨uT,hT⟩,_⟩ := bits nc
  exact ⟨Function.update (Function.update uT x true) y true,
    Function.update (Function.update uT x true) y false,by
      simp [eqf, gx, gy, hT, Function.update_of_ne hxy]⟩

theorem eqExact {n : ℕ} (g : F n) (x y : Fin n) (hxy : x ≠ y) (nc : ∃ v v', g v ≠ g v')
    (hgx : ∀ v, g (flp x v) = g v) (hgy : ∀ v, g (flp y v) = g v) (t : ℕ) :
    HasCircuitSize n (eqf g x y) t ↔ ∃ r, r + 5 ≤ t ∧ HasCircuitSize n g r := by
  constructor
  · intro hH
    obtain ⟨h5,d⟩ := eqLow g x y hxy nc hgx hgy t hH
    exact ⟨t - 5,by omega,derH nc d⟩
  · rintro ⟨r,hr,hg⟩
    exact hcsMono (derH (eqNCf g x y hxy nc hgx hgy) (eqUp g x y r (origDer hg))) (by omega)

theorem four4 {n : ℕ} {gs : List Gate} (a b c d : ℕ) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (ha : n ≤ a ∧ a < n + gs.length)
    (hb : n ≤ b ∧ b < n + gs.length) (hc : n ≤ c ∧ c < n + gs.length)
    (hd : n ≤ d ∧ d < n + gs.length) : 4 ≤ gs.length := by
  classical
  have hs : ({a,b,c,d} : Finset ℕ) ⊆ Finset.Ico n (n + gs.length) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_Ico]
    rcases hi with rfl | rfl | rfl | rfl <;> assumption
  have h4 : ({a,b,c,d} : Finset ℕ).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hab,hac,had]),
      Finset.card_insert_of_notMem (by simp [hbc,hbd]), Finset.card_pair hcd]
  have := Finset.card_le_card hs
  rw [h4, Nat.card_Ico] at this
  omega

theorem xnorLow {n : ℕ} (f : F n) (x y : Fin n) (hxy : x ≠ y) (hf : ∀ v, f v = (v x == v y))
    (r : ℕ) (hH : HasCircuitSize n f r) : 4 ≤ r := by
  have sens : ∀ v, (fun _ : X n => true) v = true → f (flp x v) ≠ f v := by
    intro v _
    rw [hf, hf]
    simp only [flp, Function.update_self, Function.update_of_ne hxy.symm]
    cases v x <;> cases v y <;> simp
  have ncg : ∀ b : Bool, ∃ v v', v x = b ∧ v' x = b ∧ (fun _ : X n => true) v = true ∧
      (fun _ : X n => true) v' = true ∧ f v ≠ f v' := fun b =>
    ⟨Function.update (Function.update (fun _ => true) x b) y true,
      Function.update (Function.update (fun _ => true) x b) y false,
      by simp [Function.update_of_ne hxy],by simp [Function.update_of_ne hxy],rfl,rfl,by
        rw [hf, hf]
        simp [Function.update_of_ne hxy]⟩
  have dep : ∃ v, f (flp x v) ≠ f v := ⟨fun _ => true,sens _ rfl⟩
  have ncb : ∀ b : Bool, ∃ v v', v x = b ∧ v' x = b ∧ f v ≠ f v' := fun b => by
    obtain ⟨v,v',h1,h2,_,_,h⟩ := ncg b
    exact ⟨v,v',h1,h2,h⟩
  have ncf : ∃ v v', f v ≠ f v' := by
    obtain ⟨v,v',_,_,hv⟩ := ncb true
    exact ⟨v,v',hv⟩
  obtain ⟨gs,o,hM5,hlen⟩ := mnOf5 f ncf r hH
  have hM := hM5.1
  have hND := hasReader hM5 ncf
  have ox : o ≠ x.val := by
    obtain ⟨w,w',hw1,hw2,hw⟩ := ncb true
    intro ho
    apply hw
    rw [← hM.2.2.2, ← hM.2.2.2, ho, omIn, omIn, hw1, hw2]
  suffices hs : 4 ≤ gs.length by omega
  have sole : Alp gs n x ∨ Bet gs n x → 4 ≤ gs.length := by
    intro h
    rcases soleFour (g := fun _ => true) hM hND x (fun _ _ => rfl) sens ncg h with ⟨b,h4,_⟩ | hE
    · exact h4
    · exfalso
      obtain ⟨A,t,B,a,hd,hs,hax,ha,he,_⟩ := hE
      have ld := decLen hd
      obtain ⟨v0,h0⟩ := mHit hM a (by omega) true
      exact sens v0 rfl (absorb hM x false a hd hs hax ha (fun v => by rw [he]; simp [bn]) ox v0
        (by simpa using h0))
  rcases elim4 hM hND x dep ncb with ⟨b,Z,h4,hZ⟩ | hA | hB | hG
  · have := (side gs x b hM.1 Z hZ o).2
    omega
  · exact sole (Or.inl hA)
  · exact sole (Or.inr hB)
  · obtain ⟨G,T,ag,eg,hR,hGne,hTne,hp⟩ := hG
    have bG : ∀ p, n ≤ G p ∧ G p < T p ∧ T p < n + gs.length := fun p => by
      obtain ⟨_,_,_,_,hGp,_⟩ := (hp p).1
      obtain ⟨_,_,_,hd,hT,hl,_⟩ := (hp p).2.2
      have := decLen hd
      omega
    have rT : ∀ p, rdw gs n (G p) (T p) := fun p => ((hp p).2.1 _).2 rfl
    have rG : ∀ p, rdw gs n x.val (G p) := fun p => (hR _).2 ⟨p,rfl⟩
    have nTG : ∀ q q', T q ≠ G q' := fun q q' e =>
      noRR hM x (G q) (T q) (rG q) (by rw [e]; exact rG q') (rT q)
    have b1 := bG true
    have b2 := bG false
    exact four4 (n := n) (gs := gs) (G true) (G false) (T true) (T false) hGne (nTG true true).symm
      (nTG false true).symm (nTG true false).symm (nTG false false).symm hTne
      ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ ⟨by omega,by omega⟩

theorem xnorFour {n : ℕ} (x y : Fin n) (hxy : x ≠ y) (r : ℕ) :
    HasCircuitSize n (fun v : X n => v x == v y) r ↔ 4 ≤ r := by
  have ncf : ∃ v v' : X n, (fun v : X n => v x == v y) v ≠ (fun v : X n => v x == v y) v' :=
    ⟨fun _ => true,Function.update (fun _ => true) x false,by
      simp [Function.update_of_ne hxy.symm]⟩
  constructor
  · exact xnorLow _ x y hxy (fun _ => rfl) r
  · intro hr
    have d : Der (initial n) (fun v : X n => v x == v y) (0 + 4) :=
      xnorDer (initial n) x y (Or.inr ⟨x,rfl⟩) (Or.inr ⟨y,rfl⟩) _ 0 (Set.mem_insert ..)
    exact hcsMono (derH ncf d) (by omega)

def eqc {N : ℕ} (xs ys : ℕ → Fin N) (g : F N) : ℕ → F N
  | 0 => g
  | m + 1 => eqf (eqc xs ys g m) (xs m) (ys m)

theorem eqcNum {N : ℕ} (xs ys : ℕ → Fin N) (g : F N) (m : ℕ) (v : X N) :
    eqc xs ys g m v = (g v && decide (bv v xs m = bv v ys m)) := by
  induction m with
  | zero => simp [eqc, bv]
  | succ m ih =>
    have ex : bv v xs (m + 1) = bv v xs m + if v (xs m) = true then 2 ^ m else 0 := by
      simp [bv, Finset.sum_range_succ]
    have ey : bv v ys (m + 1) = bv v ys m + if v (ys m) = true then 2 ^ m else 0 := by
      simp [bv, Finset.sum_range_succ]
    have hx := bvLt v xs m
    have hy := bvLt v ys m
    show eqf (eqc xs ys g m) (xs m) (ys m) v = _
    simp only [eqf, ih]
    rw [ex, ey]
    cases hvx : v (xs m) <;> cases hvy : v (ys m) <;> cases hg : g v <;> simp <;> omega

theorem eqcInd {N : ℕ} (xs ys : ℕ → Fin N) (g : F N) (z : Fin N) (m : ℕ)
    (hz : ∀ i, i < m → xs i ≠ z ∧ ys i ≠ z) (hg : ∀ v, g (flp z v) = g v) (v : X N) :
    eqc xs ys g m (flp z v) = eqc xs ys g m v := by
  induction m with
  | zero => exact hg v
  | succ m ih =>
    show eqf (eqc xs ys g m) (xs m) (ys m) (flp z v) = eqf (eqc xs ys g m) (xs m) (ys m) v
    simp only [eqf]
    rw [ih (fun i hi => hz i (by omega))]
    simp [flp, Function.update_of_ne (hz m (by omega)).1, Function.update_of_ne (hz m (by omega)).2]

theorem eqcExact {N : ℕ} (xs ys : ℕ → Fin N) (g : F N) (nc : ∃ v v', g v ≠ g v') (m : ℕ)
    (hxy : ∀ i, i < m → xs i ≠ ys i)
    (dist : ∀ i j, j < i → i < m → xs j ≠ xs i ∧ ys j ≠ xs i ∧ xs j ≠ ys i ∧ ys j ≠ ys i)
    (hg : ∀ i, i < m → (∀ v, g (flp (xs i) v) = g v) ∧ ∀ v, g (flp (ys i) v) = g v) :
    (∃ v v', eqc xs ys g m v ≠ eqc xs ys g m v') ∧ ∀ t : ℕ,
      (HasCircuitSize N (eqc xs ys g m) t ↔ ∃ r, r + 5 * m ≤ t ∧ HasCircuitSize N g r) := by
  induction m with
  | zero => exact ⟨nc,fun t => ⟨fun h => ⟨t,by omega,h⟩,fun ⟨r,hr,h⟩ => hcsMono h (by omega)⟩⟩
  | succ m ih =>
    obtain ⟨ncm,ih'⟩ := ih (fun i hi => hxy i (by omega)) (fun i j hj hi => dist i j hj (by omega))
      (fun i hi => hg i (by omega))
    have i1 := eqcInd xs ys g (xs m) m
      (fun i hi => ⟨(dist m i hi (by omega)).1,(dist m i hi (by omega)).2.1⟩) (hg m (by omega)).1
    have i2 := eqcInd xs ys g (ys m) m
      (fun i hi => ⟨(dist m i hi (by omega)).2.2.1,(dist m i hi (by omega)).2.2.2⟩)
      (hg m (by omega)).2
    refine ⟨eqNCf _ _ _ (hxy m (by omega)) ncm i1 i2,fun t => ?_⟩
    have h := eqExact (eqc xs ys g m) (xs m) (ys m) (hxy m (by omega)) ncm i1 i2 t
    show HasCircuitSize N (eqf (eqc xs ys g m) (xs m) (ys m)) t ↔ _
    rw [h]
    constructor
    · rintro ⟨r,hr,hh⟩
      obtain ⟨r',hr',hh'⟩ := (ih' r).1 hh
      exact ⟨r',by omega,hh'⟩
    · rintro ⟨r,hr,hh⟩
      exact ⟨r + 5 * m,by omega,(ih' _).2 ⟨r,le_refl _,hh⟩⟩

theorem eqcShift {N : ℕ} (xs ys : ℕ → Fin N) (g : F N) (m : ℕ) :
    eqc xs ys g (m + 1) =
      eqc (fun i => xs (i + 1)) (fun i => ys (i + 1)) (eqf g (xs 0) (ys 0)) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show eqf (eqc xs ys g (m + 1)) (xs (m + 1)) (ys (m + 1)) = _
    rw [ih]
    rfl

theorem eqBase {N : ℕ} (x y : Fin N) :
    eqf (fun _ => true) x y = fun v : X N => v x == v y := by
  funext v
  simp [eqf]

theorem eqChain (m : ℕ) (t : ℕ) :
    HasCircuitSize (m + 1 + (m + 1)) (eqc (kxs m) (kys m) (fun _ => true) (m + 1)) t ↔
      5 * (m + 1) - 1 ≤ t := by
  have hxv : ∀ i, i < m + 1 → (kxs m i).val = i := fun i hi => by simp [kxs, hi]
  have hyv : ∀ i, i < m + 1 → (kys m i).val = m + 1 + i := fun i hi => by simp [kys, hi]; omega
  have ne : ∀ {a c : Fin (m + 1 + (m + 1))}, a.val ≠ c.val → a ≠ c :=
    fun h e => h (congrArg Fin.val e)
  rw [eqcShift, eqBase]
  have h01 : kxs m 0 ≠ kys m 0 := ne (by rw [hxv 0 (by omega), hyv 0 (by omega)]; omega)
  have nc : ∃ v v' : X (m + 1 + (m + 1)),
      (fun v : X (m + 1 + (m + 1)) => v (kxs m 0) == v (kys m 0)) v ≠
        (fun v : X (m + 1 + (m + 1)) => v (kxs m 0) == v (kys m 0)) v' :=
    ⟨fun _ => true,Function.update (fun _ => true) (kxs m 0) false,by
      simp [Function.update_of_ne h01.symm]⟩
  have gind : ∀ z : Fin (m + 1 + (m + 1)), kxs m 0 ≠ z → kys m 0 ≠ z →
      ∀ v, (fun v : X (m + 1 + (m + 1)) => v (kxs m 0) == v (kys m 0)) (flp z v) =
        (fun v : X (m + 1 + (m + 1)) => v (kxs m 0) == v (kys m 0)) v := fun z h1 h2 v => by
    simp [flp, Function.update_of_ne h1, Function.update_of_ne h2]
  have key := (eqcExact (fun i => kxs m (i + 1)) (fun i => kys m (i + 1))
    (fun v : X (m + 1 + (m + 1)) => v (kxs m 0) == v (kys m 0)) nc m
    (fun i hi => ne (by rw [hxv _ (by omega), hyv _ (by omega)]; omega))
    (fun i j hj hi => ⟨ne (by rw [hxv _ (by omega), hxv _ (by omega)]; omega),
      ne (by rw [hyv _ (by omega), hxv _ (by omega)]; omega),
      ne (by rw [hxv _ (by omega), hyv _ (by omega)]; omega),
      ne (by rw [hyv _ (by omega), hyv _ (by omega)]; omega)⟩)
    (fun i hi => ⟨gind _ (ne (by rw [hxv _ (by omega), hxv _ (by omega)]; omega))
        (ne (by rw [hyv _ (by omega), hxv _ (by omega)]; omega)),
      gind _ (ne (by rw [hxv _ (by omega), hyv _ (by omega)]; omega))
        (ne (by rw [hyv _ (by omega), hyv _ (by omega)]; omega))⟩)).2 t
  rw [key]
  constructor
  · rintro ⟨r,hr,hh⟩
    have := (xnorFour _ _ h01 r).1 hh
    omega
  · intro h
    exact ⟨4,by omega,(xnorFour _ _ h01 4).2 (le_refl _)⟩

theorem kNumE (m : ℕ) (v : X (m + 1 + (m + 1))) :
    eqc (kxs m) (kys m) (fun _ => true) (m + 1) v =
      decide ((∑ i : Fin (m + 1), if v (Fin.castAdd (m + 1) i) = true then 2 ^ i.val else 0) =
        (∑ i : Fin (m + 1), if v (Fin.natAdd (m + 1) i) = true then 2 ^ i.val else 0)) := by
  rw [eqcNum]
  have e1 : bv v (kxs m) (m + 1) =
      ∑ i : Fin (m + 1), if v (Fin.castAdd (m + 1) i) = true then 2 ^ i.val else 0 := by
    unfold bv
    rw [Finset.sum_range (fun i => if v (kxs m i) = true then 2 ^ i else 0)]
    exact Finset.sum_congr rfl (fun i _ => by
      rw [show kxs m i.val = Fin.castAdd (m + 1) i from by unfold kxs; rw [dite_eq_left i.isLt]])
  have e2 : bv v (kys m) (m + 1) =
      ∑ i : Fin (m + 1), if v (Fin.natAdd (m + 1) i) = true then 2 ^ i.val else 0 := by
    unfold bv
    rw [Finset.sum_range (fun i => if v (kys m i) = true then 2 ^ i else 0)]
    exact Finset.sum_congr rfl (fun i _ => by
      rw [show kys m i.val = Fin.natAdd (m + 1) i from by unfold kys; rw [dite_eq_left i.isLt]])
  rw [e1, e2]
  simp

theorem compEQ (n t : ℕ) (hn : 1 ≤ n) :
    HasCircuitSize (n + n) (fun z : X (n + n) =>
      decide ((∑ i : Fin n, if z (Fin.castAdd n i) = true then 2 ^ i.val else 0) =
        (∑ i : Fin n, if z (Fin.natAdd n i) = true then 2 ^ i.val else 0))) t ↔
      5 * n - 1 ≤ t := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1,by omega⟩
  have e : (fun z : X (m + 1 + (m + 1)) =>
      decide ((∑ i : Fin (m + 1), if z (Fin.castAdd (m + 1) i) = true then 2 ^ i.val else 0) =
        (∑ i : Fin (m + 1), if z (Fin.natAdd (m + 1) i) = true then 2 ^ i.val else 0))) =
      eqc (kxs m) (kys m) (fun _ => true) (m + 1) := by
    funext v
    rw [kNumE]
  rw [e]
  exact eqChain m t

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

def xrf {n : ℕ} (g : F n) (x y : Fin n) : F n := fun v => g v && xor (v x) (v y)

theorem negIn {n k : ℕ} (f : F n) (z : Fin n) (d : Der (initial n) f k) :
    Der (initial n) (fun v => f (flp z v)) (k + 1) := by
  obtain ⟨g',hd,he⟩ := transport (fun (x y : X n) => x = flp z y)
    (T := insert (fun v : X n => !(v z)) (initial n)) d (by
      rintro v (⟨b,rfl⟩ | ⟨j,rfl⟩)
      · exact ⟨fun _ => b,Set.mem_insert_of_mem _ (Or.inl ⟨b,rfl⟩),fun _ _ _ => rfl⟩
      · by_cases hj : j = z
        · subst hj
          exact ⟨fun v => !(v j),Set.mem_insert ..,fun x y e => by rw [e]; simp [flp]⟩
        · exact ⟨fun v => v j,Set.mem_insert_of_mem _ (Or.inr ⟨j,rfl⟩),fun x y e => by
            rw [e]; simp [flp, Function.update_of_ne hj]⟩)
  have e : g' = fun v => f (flp z v) := funext fun y => (he _ y rfl).symm
  rw [e] at hd
  exact Or.inr ⟨fun v : X n => !(v z),Or.inl ⟨fun v : X n => v z,Or.inr ⟨z,rfl⟩,rfl⟩,hd⟩

theorem xrLow {n : ℕ} (g : F n) (x y : Fin n) (hxy : x ≠ y) (nc : ∃ v v', g v ≠ g v')
    (hgx : ∀ v, g (flp x v) = g v) (hgy : ∀ v, g (flp y v) = g v) (t : ℕ)
    (hH : HasCircuitSize n (xrf g x y) t) : 4 ≤ t ∧ Der (initial n) g (t - 4) := by
  have d := negIn _ x (origDer hH)
  have e : (fun v => xrf g x y (flp x v)) = eqf g x y := funext fun v => by
    simp only [xrf, eqf, hgx]
    simp only [flp, Function.update_self, Function.update_of_ne hxy.symm]
    cases v x <;> cases v y <;> simp
  rw [e] at d
  obtain ⟨h5,d'⟩ := eqLow g x y hxy nc hgx hgy (t + 1) (derH (eqNCf g x y hxy nc hgx hgy) d)
  rw [show t + 1 - 5 = t - 4 by omega] at d'
  exact ⟨by omega,d'⟩

theorem xr4 {α : Type} (U : Set (Fn α)) (a b : Fn α) (ha : a ∈ U) (hb : b ∈ U) (f : Fn α) (k : ℕ)
    (d : Der (insert (bin true (bin false a b) (fun v => !(bin true a b v)))
      (insert (fun v => !(bin true a b v)) (insert (bin true a b) (insert (bin false a b) U)))) f k) :
    Der U f (k + 4) :=
  Or.inr ⟨bin false a b,Or.inr ⟨false,_,ha,_,hb,rfl⟩,
    Or.inr ⟨bin true a b,Or.inr ⟨true,_,Or.inr ha,_,Or.inr hb,rfl⟩,
      Or.inr ⟨fun v => !(bin true a b v),Or.inl ⟨_,Or.inl rfl,rfl⟩,
        Or.inr ⟨bin true (bin false a b) (fun v => !(bin true a b v)),
          Or.inr ⟨true,_,Or.inr (Or.inr (Or.inl rfl)),_,Or.inl rfl,rfl⟩,d⟩⟩⟩⟩

theorem xrE {n : ℕ} (x y : Fin n) : (fun v : X n => xor (v x) (v y)) =
    bin true (bin false (fun v : X n => v x) (fun v : X n => v y))
      (fun v => !(bin true (fun v : X n => v x) (fun v : X n => v y) v)) := by
  funext v
  cases hvx : v x <;> cases hvy : v y <;> simp [bin, hvx, hvy]

theorem xrUp {n : ℕ} (g : F n) (x y : Fin n) (r : ℕ) (d : Der (initial n) g r) :
    Der (initial n) (xrf g x y) (r + 5) := by
  have hx : (fun v : X n => v x) ∈ initial n := Or.inr ⟨x,rfl⟩
  have hy : (fun v : X n => v y) ∈ initial n := Or.inr ⟨y,rfl⟩
  refine xr4 (initial n) _ _ hx hy _ (r + 1) ?_
  have d1 := extendD d (T := insert (bin true (bin false (fun v : X n => v x) (fun v : X n => v y))
      (fun v => !(bin true (fun v : X n => v x) (fun v : X n => v y) v)))
      (insert (fun v => !(bin true (fun v : X n => v x) (fun v : X n => v y) v))
        (insert (bin true (fun v : X n => v x) (fun v : X n => v y))
          (insert (bin false (fun v : X n => v x) (fun v : X n => v y)) (initial n)))))
    (fun _ e => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ e)))) (le_refl _)
  have d2 := appendOp d1 true (Set.mem_insert ..)
  have e : bin true (bin true (bin false (fun v : X n => v x) (fun v : X n => v y))
      (fun v => !(bin true (fun v : X n => v x) (fun v : X n => v y) v))) g = xrf g x y := by
    rw [← xrE]
    funext v
    simp [bin, xrf, Bool.and_comm]
  rw [e] at d2
  exact d2

theorem xrNCf {n : ℕ} (g : F n) (x y : Fin n) (hxy : x ≠ y) (nc : ∃ v v', g v ≠ g v')
    (hgx : ∀ v, g (flp x v) = g v) (hgy : ∀ v, g (flp y v) = g v) :
    ∃ v v', xrf g x y v ≠ xrf g x y v' := by
  have gx : ∀ v c, g (Function.update v x c) = g v := fun v c => fixed (fun w => hgx w) v c
  have gy : ∀ v c, g (Function.update v y c) = g v := fun v c => fixed (fun w => hgy w) v c
  obtain ⟨⟨uT,hT⟩,_⟩ := bits nc
  exact ⟨Function.update (Function.update uT x true) y false,
    Function.update (Function.update uT x true) y true,by
      simp [xrf, gx, gy, hT, Function.update_of_ne hxy]⟩

theorem xorLow0 {n : ℕ} (f : F n) (x y : Fin n) (hxy : x ≠ y) (hf : ∀ v, f v = xor (v x) (v y))
    (r : ℕ) (hH : HasCircuitSize n f r) : 4 ≤ r := by
  have sens : ∀ v, (fun _ : X n => true) v = true → f (flp x v) ≠ f v := by
    intro v _
    rw [hf, hf]
    simp only [flp, Function.update_self, Function.update_of_ne hxy.symm]
    cases v x <;> cases v y <;> simp
  have ncg : ∀ b : Bool, ∃ v v', v x = b ∧ v' x = b ∧ (fun _ : X n => true) v = true ∧
      (fun _ : X n => true) v' = true ∧ f v ≠ f v' := fun b =>
    ⟨Function.update (Function.update (fun _ => true) x b) y true,
      Function.update (Function.update (fun _ => true) x b) y false,
      by simp [Function.update_of_ne hxy],by simp [Function.update_of_ne hxy],rfl,rfl,by
        rw [hf, hf]
        simp [Function.update_of_ne hxy]⟩
  have dep : ∃ v, f (flp x v) ≠ f v := ⟨fun _ => true,sens _ rfl⟩
  have ncb : ∀ b : Bool, ∃ v v', v x = b ∧ v' x = b ∧ f v ≠ f v' := fun b => by
    obtain ⟨v,v',h1,h2,_,_,h⟩ := ncg b
    exact ⟨v,v',h1,h2,h⟩
  have ncf : ∃ v v', f v ≠ f v' := by
    obtain ⟨v,v',_,_,hv⟩ := ncb true
    exact ⟨v,v',hv⟩
  obtain ⟨gs,o,hM5,hlen⟩ := mnOf5 f ncf r hH
  have hM := hM5.1
  have hND := hasReader hM5 ncf
  have ox : o ≠ x.val := by
    obtain ⟨w,w',hw1,hw2,hw⟩ := ncb true
    intro ho
    apply hw
    rw [← hM.2.2.2, ← hM.2.2.2, ho, omIn, omIn, hw1, hw2]
  suffices hs : 4 ≤ gs.length by omega
  have sole : Alp gs n x ∨ Bet gs n x → 4 ≤ gs.length := by
    intro h
    rcases soleFour (g := fun _ => true) hM hND x (fun _ _ => rfl) sens ncg h with ⟨b,h4,_⟩ | hE
    · exact h4
    · exfalso
      obtain ⟨A,t,B,a,hd,hs,hax,ha,he,_⟩ := hE
      have ld := decLen hd
      obtain ⟨v0,h0⟩ := mHit hM a (by omega) true
      exact sens v0 rfl (absorb hM x false a hd hs hax ha (fun v => by rw [he]; simp [bn]) ox v0
        (by simpa using h0))
  rcases elim4 hM hND x dep ncb with ⟨b,Z,h4,hZ⟩ | hA | hB | hG
  · have := (side gs x b hM.1 Z hZ o).2
    omega
  · exact sole (Or.inl hA)
  · exact sole (Or.inr hB)
  · obtain ⟨G,T,ag,eg,hR,hGne,hTne,hp⟩ := hG
    have bG : ∀ p, n ≤ G p ∧ G p < T p ∧ T p < n + gs.length := fun p => by
      obtain ⟨_,_,_,_,hGp,_⟩ := (hp p).1
      obtain ⟨_,_,_,hd,hT,hl,_⟩ := (hp p).2.2
      have := decLen hd
      omega
    have rT : ∀ p, rdw gs n (G p) (T p) := fun p => ((hp p).2.1 _).2 rfl
    have rG : ∀ p, rdw gs n x.val (G p) := fun p => (hR _).2 ⟨p,rfl⟩
    have nTG : ∀ q q', T q ≠ G q' := fun q q' e =>
      noRR hM x (G q) (T q) (rG q) (by rw [e]; exact rG q') (rT q)
    have b1 := bG true
    have b2 := bG false
    exact four4 (n := n) (gs := gs) (G true) (G false) (T true) (T false) hGne (nTG true true).symm
      (nTG false true).symm (nTG true false).symm (nTG false false).symm hTne
      ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ ⟨by omega,by omega⟩

theorem xorFour {n : ℕ} (x y : Fin n) (hxy : x ≠ y) (r : ℕ) :
    HasCircuitSize n (fun v : X n => xor (v x) (v y)) r ↔ 4 ≤ r := by
  have ncf : ∃ v v' : X n, (fun v : X n => xor (v x) (v y)) v ≠ (fun v : X n => xor (v x) (v y)) v' :=
    ⟨fun _ => true,Function.update (fun _ => true) x false,by
      simp [Function.update_of_ne hxy.symm]⟩
  constructor
  · exact xorLow0 _ x y hxy (fun _ => rfl) r
  · intro hr
    have d : Der (initial n) (fun v : X n => xor (v x) (v y)) (0 + 4) := by
      rw [xrE]
      exact xr4 (initial n) _ _ (Or.inr ⟨x,rfl⟩) (Or.inr ⟨y,rfl⟩) _ 0 (Set.mem_insert ..)
    exact hcsMono (derH ncf d) (by omega)

def mkf {N : ℕ} (L : List (Fin N × Fin N × Bool)) : F N :=
  fun v => decide (∀ e ∈ L, xor (v e.1) (v e.2.1) = e.2.2)

def Dst {N : ℕ} (L : List (Fin N × Fin N × Bool)) : Prop :=
  (L.map (fun e => e.1) ++ L.map (fun e => e.2.1)).Nodup

theorem mkCons {N : ℕ} (e : Fin N × Fin N × Bool) (L : List (Fin N × Fin N × Bool)) (v : X N) :
    mkf (e :: L) v = (mkf L v && decide (xor (v e.1) (v e.2.1) = e.2.2)) := by
  simp only [mkf, List.forall_mem_cons]
  rw [Bool.decide_and, Bool.and_comm]

theorem mkInd {N : ℕ} (L : List (Fin N × Fin N × Bool)) (z : Fin N)
    (hz : ∀ e ∈ L, e.1 ≠ z ∧ e.2.1 ≠ z) (v : X N) : mkf L (flp z v) = mkf L v := by
  have h : ∀ e ∈ L, xor (flp z v e.1) (flp z v e.2.1) = xor (v e.1) (v e.2.1) := fun e he => by
    simp [flp, Function.update_of_ne (hz e he).1, Function.update_of_ne (hz e he).2]
  simp only [mkf]
  exact decide_eq_decide.2 ⟨fun H e he => by rw [← h e he]; exact H e he,
    fun H e he => by rw [h e he]; exact H e he⟩

theorem mkUpd {N : ℕ} (L : List (Fin N × Fin N × Bool)) (z : Fin N)
    (hz : ∀ e ∈ L, e.1 ≠ z ∧ e.2.1 ≠ z) (v : X N) (b : Bool) :
    mkf L (Function.update v z b) = mkf L v :=
  fixed (g := mkf L) (fun w => mkInd L z hz w) v b

theorem mkDst {N : ℕ} (e : Fin N × Fin N × Bool) (L : List (Fin N × Fin N × Bool))
    (h : Dst (e :: L)) :
    Dst L ∧ e.1 ≠ e.2.1 ∧ (∀ e' ∈ L, e'.1 ≠ e.1 ∧ e'.2.1 ≠ e.1) ∧
      ∀ e' ∈ L, e'.1 ≠ e.2.1 ∧ e'.2.1 ≠ e.2.1 := by
  rw [Dst, List.map_cons, List.map_cons, List.cons_append, List.nodup_cons, List.nodup_middle,
    List.nodup_cons] at h
  obtain ⟨h1,h2,h3⟩ := h
  refine ⟨h3,?_,?_,?_⟩
  · intro hh
    exact h1 (List.mem_append_right _ (by rw [hh]; exact List.mem_cons_self ..))
  · intro e' he'
    exact ⟨fun hh => h1 (List.mem_append_left _ (List.mem_map.2 ⟨e',he',hh⟩)),
      fun hh => h1 (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨e',he',hh⟩)))⟩
  · intro e' he'
    exact ⟨fun hh => h2 (List.mem_append_left _ (List.mem_map.2 ⟨e',he',hh⟩)),
      fun hh => h2 (List.mem_append_right _ (List.mem_map.2 ⟨e',he',hh⟩))⟩

theorem mkSat {N : ℕ} (L : List (Fin N × Fin N × Bool)) (hd : Dst L) : ∃ v, mkf L v = true := by
  induction L with
  | nil => exact ⟨fun _ => false,by simp [mkf]⟩
  | cons e L ih =>
    obtain ⟨hd',hne,h1,_⟩ := mkDst e L hd
    obtain ⟨v,hv⟩ := ih hd'
    refine ⟨Function.update v e.1 (xor (v e.2.1) e.2.2),?_⟩
    rw [mkCons, mkUpd L e.1 h1, hv, Function.update_self, Function.update_of_ne hne.symm]
    cases v e.2.1 <;> cases e.2.2 <;> simp

theorem mkNC {N : ℕ} (L : List (Fin N × Fin N × Bool)) (hL : L ≠ []) (hd : Dst L) :
    ∃ v v', mkf L v ≠ mkf L v' := by
  obtain ⟨v,hv⟩ := mkSat L hd
  cases L with
  | nil => exact absurd rfl hL
  | cons e L =>
    obtain ⟨_,hne,h1,_⟩ := mkDst e L hd
    refine ⟨v,flp e.1 v,?_⟩
    rw [hv]
    rw [mkCons] at hv
    rw [mkCons, mkInd L e.1 h1]
    simp only [flp, Function.update_self, Function.update_of_ne hne.symm]
    revert hv
    cases mkf L v <;> cases v e.1 <;> cases v e.2.1 <;> cases e.2.2 <;> simp

theorem mkXr {N : ℕ} (e : Fin N × Fin N × Bool) (L : List (Fin N × Fin N × Bool))
    (he : e.2.2 = true) : mkf (e :: L) = xrf (mkf L) e.1 e.2.1 := by
  funext v
  rw [mkCons, he]
  simp only [xrf]
  cases v e.1 <;> cases v e.2.1 <;> simp

theorem ctLow {N : ℕ} (L : List (Fin N × Fin N × Bool)) (hL : L ≠ []) (hd : Dst L)
    (ht : ∀ e ∈ L, e.2.2 = true) (t : ℕ) (hH : HasCircuitSize N (mkf L) t) : 4 * L.length ≤ t := by
  induction L generalizing t with
  | nil => exact absurd rfl hL
  | cons e L ih =>
    obtain ⟨hd',hne,h1,h2⟩ := mkDst e L hd
    have he : e.2.2 = true := ht e (List.mem_cons_self ..)
    rw [mkXr e L he] at hH
    by_cases hn : L = []
    · subst hn
      have e1 : xrf (mkf ([] : List (Fin N × Fin N × Bool))) e.1 e.2.1 =
          fun v : X N => xor (v e.1) (v e.2.1) := by
        funext v
        simp [xrf, mkf]
      rw [e1] at hH
      have := (xorFour e.1 e.2.1 hne t).1 hH
      simpa using this
    · have nc := mkNC L hn hd'
      obtain ⟨h4,d⟩ := xrLow (mkf L) e.1 e.2.1 hne nc (fun v => mkInd L e.1 h1 v)
        (fun v => mkInd L e.2.1 h2 v) t hH
      have := ih hn hd' (fun e' he' => ht e' (List.mem_cons_of_mem _ he')) (t - 4) (derH nc d)
      simp only [List.length_cons]
      omega

def ctP {N : ℕ} : List (Fin N × Fin N × Bool) → F N
  | [] => fun _ => true
  | e :: L => fun v => (v e.1 || v e.2.1) && ctP L v

def ctQ {N : ℕ} : List (Fin N × Fin N × Bool) → F N
  | [] => fun _ => false
  | e :: L => fun v => (v e.1 && v e.2.1) || ctQ L v

theorem ctPQ {N : ℕ} (L : List (Fin N × Fin N × Bool)) (ht : ∀ e ∈ L, e.2.2 = true) (v : X N) :
    mkf L v = (ctP L v && !(ctQ L v)) := by
  induction L with
  | nil => simp [mkf, ctP, ctQ]
  | cons e L ih =>
    have he : e.2.2 = true := ht e (List.mem_cons_self ..)
    rw [mkCons, ih (fun e' he' => ht e' (List.mem_cons_of_mem _ he')), he]
    simp only [ctP, ctQ]
    cases v e.1 <;> cases v e.2.1 <;> cases ctP L v <;> cases ctQ L v <;> simp

theorem ctDer {N : ℕ} (L : List (Fin N × Fin N × Bool)) (hL : L ≠ []) (S : Set (F N))
    (hS : ∀ i : Fin N, (fun v : X N => v i) ∈ S) (f' : F N) (j : ℕ)
    (hn : ∀ U : Set (F N), S ⊆ U → ctP L ∈ U → ctQ L ∈ U → Der U f' j) :
    Der S f' (4 * L.length - 2 + j) := by
  induction L generalizing f' j with
  | nil => exact absurd rfl hL
  | cons e L ih =>
    by_cases hl : L = []
    · subst hl
      have e1 : 4 * [e].length - 2 + j = j + 1 + 1 := by
        simp only [List.length_cons, List.length_nil]
        omega
      rw [e1]
      have eP : ctP [e] = bin false (fun v : X N => v e.1) (fun v : X N => v e.2.1) := by
        funext v
        simp [ctP, bin]
      have eQ : ctQ [e] = bin true (fun v : X N => v e.1) (fun v : X N => v e.2.1) := by
        funext v
        simp [ctQ, bin]
      refine Or.inr ⟨_,Or.inr ⟨false,_,hS e.1,_,hS e.2.1,rfl⟩,
        Or.inr ⟨_,Or.inr ⟨true,_,Set.mem_insert_of_mem _ (hS e.1),_,
          Set.mem_insert_of_mem _ (hS e.2.1),rfl⟩,?_⟩⟩
      refine hn _ (fun _ h => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ h)) ?_ ?_
      · rw [eP]
        exact Set.mem_insert_of_mem _ (Set.mem_insert ..)
      · rw [eQ]
        exact Set.mem_insert ..
    · have hlen : 1 ≤ L.length := by
        cases L with
        | nil => exact absurd rfl hl
        | cons _ _ => simp
      have e1 : 4 * (e :: L).length - 2 + j = 4 * L.length - 2 + (j + 1 + 1 + 1 + 1) := by
        simp only [List.length_cons]
        omega
      rw [e1]
      refine ih hl _ _ (fun U hU hP hQ => ?_)
      have hx : (fun v : X N => v e.1) ∈ U := hU (hS e.1)
      have hy : (fun v : X N => v e.2.1) ∈ U := hU (hS e.2.1)
      have eP : ctP (e :: L) =
          bin true (bin false (fun v : X N => v e.1) (fun v : X N => v e.2.1)) (ctP L) := by
        funext v
        simp [ctP, bin]
      have eQ : ctQ (e :: L) =
          bin false (bin true (fun v : X N => v e.1) (fun v : X N => v e.2.1)) (ctQ L) := by
        funext v
        simp [ctQ, bin]
      refine Or.inr ⟨_,Or.inr ⟨false,_,hx,_,hy,rfl⟩,
        Or.inr ⟨_,Or.inr ⟨true,_,Set.mem_insert ..,_,Set.mem_insert_of_mem _ hP,rfl⟩,
          Or.inr ⟨_,Or.inr ⟨true,_,Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hx),_,
            Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hy),rfl⟩,
            Or.inr ⟨_,Or.inr ⟨false,_,Set.mem_insert ..,_,
              Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hQ)),
              rfl⟩,?_⟩⟩⟩⟩
      refine hn _ (fun _ h => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (hU h))))) ?_ ?_
      · rw [eP]
        exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert ..))
      · rw [eQ]
        exact Set.mem_insert ..

theorem ctUp {N : ℕ} (L : List (Fin N × Fin N × Bool)) (hL : L ≠ [])
    (ht : ∀ e ∈ L, e.2.2 = true) : Der (initial N) (mkf L) (4 * L.length) := by
  have hlen : 1 ≤ L.length := by
    cases L with
    | nil => exact absurd rfl hL
    | cons _ _ => simp
  have e1 : 4 * L.length = 4 * L.length - 2 + (0 + 1 + 1) := by omega
  rw [e1]
  refine ctDer L hL (initial N) (fun i => Or.inr ⟨i,rfl⟩) _ _ (fun U _ hP hQ => ?_)
  have e2 : mkf L = bin true (ctP L) (fun v => !(ctQ L v)) := by
    funext v
    rw [ctPQ L ht v]
    simp [bin]
  rw [e2]
  exact Or.inr ⟨_,Or.inl ⟨_,hQ,rfl⟩,
    Or.inr ⟨_,Or.inr ⟨true,_,Set.mem_insert_of_mem _ hP,_,Set.mem_insert ..,rfl⟩,
      Set.mem_insert ..⟩⟩

theorem ctExact {N : ℕ} (L : List (Fin N × Fin N × Bool)) (hL : L ≠ []) (hd : Dst L)
    (ht : ∀ e ∈ L, e.2.2 = true) (t : ℕ) : HasCircuitSize N (mkf L) t ↔ 4 * L.length ≤ t :=
  ⟨fun h => ctLow L hL hd ht t h,
    fun h => hcsMono (derH (mkNC L hL hd) (ctUp L hL ht)) h⟩

theorem msPair {N : ℕ} {L : List (Fin N × Fin N × Bool)} (hd : Dst L)
    {a b : Fin N × Fin N × Bool} (ha : a ∈ L) (hb : b ∈ L) :
    a.1 ≠ b.2.1 ∧ (a ≠ b → a.1 ≠ b.1 ∧ a.2.1 ≠ b.2.1) := by
  have h1 := List.Nodup.of_append_left hd
  have h2 := List.Nodup.of_append_right hd
  have h3 := List.disjoint_of_nodup_append hd
  refine ⟨fun e => ?_,fun hab => ⟨fun e => ?_,fun e => ?_⟩⟩
  · exact h3 (List.mem_map.2 ⟨a,ha,rfl⟩) (List.mem_map.2 ⟨b,hb,e.symm⟩)
  · exact hab (List.inj_on_of_nodup_map h1 ha hb e)
  · exact hab (List.inj_on_of_nodup_map h2 ha hb e)

theorem msErase {N : ℕ} {L : List (Fin N × Fin N × Bool)} (hd : Dst L)
    (e : Fin N × Fin N × Bool) : Dst (L.erase e) :=
  List.Nodup.sublist (List.Sublist.append ((List.erase_sublist).map _) ((List.erase_sublist).map _)) hd

theorem msAux {N : ℕ} : ∀ (m : ℕ) (L : List (Fin N × Fin N × Bool)), L.length = m → L ≠ [] → Dst L →
    ∀ t : ℕ, (HasCircuitSize N (mkf L) t ↔
      4 * L.length + (L.filter (fun e => !e.2.2)).length -
        (if ∀ e ∈ L, e.2.2 = false then 1 else 0) ≤ t) := by
  intro m
  induction m with
  | zero =>
    intro L hn hL
    exact absurd (List.length_eq_zero_iff.mp hn) hL
  | succ m ih =>
    intro L hn hL hd t
    by_cases hall : ∀ e ∈ L, e.2.2 = true
    · have h0 : L.filter (fun e => !e.2.2) = [] := by
        rw [List.filter_eq_nil_iff]
        intro e he
        simp [hall e he]
      have hne : ¬ ∀ e ∈ L, e.2.2 = false := by
        intro h
        obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil L hL
        have h1 := hall e he
        have h2 := h e he
        rw [h1] at h2
        cases h2
      rw [ctExact L hL hd hall t, h0, ite_eq_right hne]
      simp
    · have hex : ∃ e ∈ L, e.2.2 = false := by
        by_contra hc
        apply hall
        intro e he
        cases hv : e.2.2
        · exact absurd ⟨e,he,hv⟩ hc
        · rfl
      obtain ⟨e,he,hef⟩ := hex
      have hnd : L.Nodup := List.Nodup.of_map _ (List.Nodup.of_append_left hd)
      have hmem : ∀ a, a ∈ L.erase e ↔ a ≠ e ∧ a ∈ L := fun a => hnd.mem_erase_iff
      have hperm : L.Perm (e :: L.erase e) := List.perm_cons_erase he
      have hlen : L.length = (L.erase e).length + 1 := by
        rw [hperm.length_eq]
        rfl
      have hF : (L.filter (fun e => !e.2.2)).length =
          ((L.erase e).filter (fun e => !e.2.2)).length + 1 := by
        rw [(hperm.filter _).length_eq, List.filter_cons_of_pos (by simp [hef])]
        rfl
      have hAll : (∀ a ∈ L, a.2.2 = false) ↔ ∀ a ∈ L.erase e, a.2.2 = false := by
        constructor
        · intro h a ha
          exact h a ((hmem a).1 ha).2
        · intro h a ha
          by_cases hae : a = e
          · rw [hae]
            exact hef
          · exact h a ((hmem a).2 ⟨hae,ha⟩)
      have hxy : e.1 ≠ e.2.1 := (msPair hd he he).1
      have hfun : mkf L = eqf (mkf (L.erase e)) e.1 e.2.1 := by
        funext v
        simp only [mkf, eqf]
        rw [Bool.eq_iff_iff]
        simp only [decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
        constructor
        · intro h
          refine ⟨fun a ha => h a ((hmem a).1 ha).2,?_⟩
          have h1 := h e he
          rw [hef] at h1
          revert h1
          cases v e.1 <;> cases v e.2.1 <;> simp
        · rintro ⟨h1,h2⟩ a ha
          by_cases hae : a = e
          · rw [hae, hef, h2]
            simp
          · exact h1 a ((hmem a).2 ⟨hae,ha⟩)
      rw [hfun]
      by_cases hL' : L.erase e = []
      · have hg : mkf (L.erase e) = fun _ => true := by
          funext v
          simp [mkf, hL']
        have hc : ∀ a ∈ L, a.2.2 = false := hAll.2 (by rw [hL']; intro a ha; cases ha)
        rw [hg, eqBase, xnorFour _ _ hxy t, ite_eq_left hc, hlen, hF, hL']
        simp
      · have hd' : Dst (L.erase e) := msErase hd e
        have hz : ∀ a ∈ L.erase e, (a.1 ≠ e.1 ∧ a.2.1 ≠ e.1) ∧ (a.1 ≠ e.2.1 ∧ a.2.1 ≠ e.2.1) := by
          intro a ha
          obtain ⟨hae,haL⟩ := (hmem a).1 ha
          have p1 := msPair hd haL he
          have p2 := msPair hd he haL
          exact ⟨⟨(p1.2 hae).1,fun h => p2.1 h.symm⟩,⟨p1.1,(p1.2 hae).2⟩⟩
        have key := eqExact (mkf (L.erase e)) e.1 e.2.1 hxy (mkNC _ hL' hd')
          (mkInd _ e.1 (fun a ha => (hz a ha).1)) (mkInd _ e.2.1 (fun a ha => (hz a ha).2)) t
        rw [key]
        have hm : (L.erase e).length = m := by omega
        have ih' := fun r => ih (L.erase e) hm hL' hd' r
        have hpos : (L.erase e).length ≠ 0 := fun h => hL' (List.length_eq_zero_iff.mp h)
        rw [hlen, hF]
        by_cases hc : ∀ a ∈ L.erase e, a.2.2 = false
        · rw [ite_eq_left (hAll.2 hc)]
          simp only [ite_eq_left hc] at ih'
          constructor
          · rintro ⟨r,hr,hh⟩
            have := (ih' r).1 hh
            omega
          · intro h
            exact ⟨_,by omega,(ih' _).2 (le_refl _)⟩
        · rw [ite_eq_right (fun h => hc (hAll.1 h))]
          simp only [ite_eq_right hc] at ih'
          constructor
          · rintro ⟨r,hr,hh⟩
            have := (ih' r).1 hh
            omega
          · intro h
            exact ⟨_,by omega,(ih' _).2 (le_refl _)⟩

theorem mkExact {N : ℕ} (L : List (Fin N × Fin N × Bool)) (hL : L ≠ []) (hd : Dst L) (t : ℕ) :
    HasCircuitSize N (mkf L) t ↔
      4 * L.length + (L.filter (fun e => !e.2.2)).length -
        (if ∀ e ∈ L, e.2.2 = false then 1 else 0) ≤ t :=
  msAux L.length L rfl hL hd t

def msL (n : ℕ) (c : Fin n → Bool) : List (Fin (n + n) × Fin (n + n) × Bool) :=
  List.ofFn (fun i : Fin n => (Fin.castAdd n i, Fin.natAdd n i, c i))

theorem msDst (n : ℕ) (c : Fin n → Bool) : Dst (msL n c) := by
  unfold Dst msL
  rw [List.map_ofFn, List.map_ofFn]
  refine List.Nodup.append ?_ ?_ ?_
  · rw [List.nodup_ofFn]
    intro i j h
    exact Fin.castAdd_injective n n h
  · rw [List.nodup_ofFn]
    intro i j h
    exact Fin.natAdd_injective n n h
  · intro a h1 h2
    rw [List.mem_ofFn] at h1 h2
    obtain ⟨i,rfl⟩ := h1
    obtain ⟨j,hj⟩ := h2
    have := congrArg Fin.val hj
    simp at this
    omega

theorem msCnt (n : ℕ) (c : Fin n → Bool) :
    ((msL n c).filter (fun e => !e.2.2)).length =
      (Finset.univ.filter (fun i : Fin n => c i = false)).card := by
  unfold msL
  rw [List.ofFn_eq_map, List.filter_map, List.length_map, Finset.card_def, Finset.filter_val,
    Fin.univ_def]
  simp [Function.comp_def]

theorem maskAll (n t : ℕ) (c : Fin n → Bool) (hn : 1 ≤ n) :
    HasCircuitSize (n + n) (fun z : X (n + n) =>
      decide (∀ i : Fin n, xor (z (Fin.castAdd n i)) (z (Fin.natAdd n i)) = c i)) t ↔
      4 * n + (Finset.univ.filter (fun i : Fin n => c i = false)).card -
        (if ∀ i : Fin n, c i = false then 1 else 0) ≤ t := by
  have hL : msL n c ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [msL] at this
    omega
  have e : (fun z : X (n + n) =>
      decide (∀ i : Fin n, xor (z (Fin.castAdd n i)) (z (Fin.natAdd n i)) = c i)) = mkf (msL n c) := by
    funext z
    simp only [mkf, msL]
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, List.forall_mem_ofFn_iff]
  have hA : (∀ e ∈ msL n c, e.2.2 = false) ↔ ∀ i : Fin n, c i = false := by
    simp only [msL, List.forall_mem_ofFn_iff]
  rw [e, mkExact _ hL (msDst n c) t, msCnt]
  have hlen : (msL n c).length = n := by simp [msL]
  rw [hlen]
  by_cases h : ∀ i : Fin n, c i = false
  · rw [ite_eq_left h, ite_eq_left (hA.2 h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (hA.1 h'))]

theorem msLt : ∀ (n : ℕ) (a : Fin n → Bool),
    (∑ i : Fin n, if a i = true then 2 ^ i.val else 0) < 2 ^ n := by
  intro n
  induction n with
  | zero => intro a; simp
  | succ n ih =>
    intro a
    rw [Fin.sum_univ_castSucc]
    have := ih (fun i => a i.castSucc)
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [pow_succ]
    split_ifs <;> omega

theorem msSum : ∀ (n : ℕ) (a b : Fin n → Bool),
    ((∑ i : Fin n, if a i = true then 2 ^ i.val else 0) +
      (∑ i : Fin n, if b i = true then 2 ^ i.val else 0) + 1 = 2 ^ n) ↔
      ∀ i : Fin n, xor (a i) (b i) = true := by
  intro n
  induction n with
  | zero => intro a b; simp
  | succ n ih =>
    intro a b
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.forall_fin_succ',
      ← ih (fun i => a i.castSucc) (fun i => b i.castSucc)]
    have h1 := msLt n (fun i => a i.castSucc)
    have h2 := msLt n (fun i => b i.castSucc)
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [pow_succ]
    cases a (Fin.last n) <;> cases b (Fin.last n) <;> simp <;> omega

theorem complTest (n t : ℕ) (hn : 1 ≤ n) :
    HasCircuitSize (n + n) (fun z : X (n + n) =>
      decide ((∑ i : Fin n, if z (Fin.castAdd n i) = true then 2 ^ i.val else 0) +
        (∑ i : Fin n, if z (Fin.natAdd n i) = true then 2 ^ i.val else 0) + 1 = 2 ^ n)) t ↔
      4 * n ≤ t := by
  have e : (fun z : X (n + n) =>
      decide ((∑ i : Fin n, if z (Fin.castAdd n i) = true then 2 ^ i.val else 0) +
        (∑ i : Fin n, if z (Fin.natAdd n i) = true then 2 ^ i.val else 0) + 1 = 2 ^ n)) =
      fun z : X (n + n) =>
        decide (∀ i : Fin n, xor (z (Fin.castAdd n i)) (z (Fin.natAdd n i)) = (fun _ => true) i) := by
    funext z
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    exact msSum n (fun i => z (Fin.castAdd n i)) (fun i => z (Fin.natAdd n i))
  rw [e, maskAll n t (fun _ => true) hn]
  have h0 : (Finset.univ.filter (fun i : Fin n => (fun _ : Fin n => true) i = false)).card = 0 := by
    simp
  have hne : ¬ ∀ i : Fin n, (fun _ : Fin n => true) i = false := by
    intro h
    have := h ⟨0,by omega⟩
    cases this
  rw [h0, ite_eq_right hne]
  simp

def imf {n : ℕ} (g : F n) (x y : Fin n) : F n := fun v => g v && (!(v x) || v y)

theorem im3 {n : ℕ} {gs : List Gate} (ρ : X n → X n) (a b c : ℕ) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (ga : GoodR gs n ρ a) (gb : GoodR gs n ρ b) (gc : GoodR gs n ρ c) :
    ∃ Z : Finset ℕ, 3 ≤ Z.card ∧ ∀ i ∈ Z, GoodR gs n ρ i := by
  classical
  refine ⟨{a,b,c},?_,?_⟩
  · rw [Finset.card_insert_of_notMem (by simp [hab,hac]), Finset.card_pair hbc]
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> assumption

theorem imLow {n : ℕ} (g : F n) (x y : Fin n) (hxy : x ≠ y) (nc : ∃ v v', g v ≠ g v')
    (hgx : ∀ v, g (flp x v) = g v) (hgy : ∀ v, g (flp y v) = g v) (t : ℕ)
    (hH : HasCircuitSize n (imf g x y) t) : 3 ≤ t ∧ Der (initial n) g (t - 3) := by
  classical
  have gx : ∀ v c, g (Function.update v x c) = g v := fun v c => fixed (fun w => hgx w) v c
  have gy : ∀ v c, g (Function.update v y c) = g v := fun v c => fixed (fun w => hgy w) v c
  obtain ⟨⟨uT,hT⟩,⟨uF,hF⟩⟩ := bits nc
  have depx : ∃ v, imf g x y (flp x v) ≠ imf g x y v := by
    refine ⟨Function.update uT y false,?_⟩
    simp only [imf, hgx, gy, hT]
    simp only [flp, Function.update_self, Function.update_of_ne hxy.symm]
    cases uT x <;> simp
  have depy : ∃ v, imf g x y (flp y v) ≠ imf g x y v := by
    refine ⟨Function.update uT x true,?_⟩
    simp only [imf, hgy, gx, hT]
    simp only [flp, Function.update_self, Function.update_of_ne hxy]
    cases uT y <;> simp
  have ncbx : ∃ v v', v x = true ∧ v' x = true ∧ imf g x y v ≠ imf g x y v' :=
    ⟨Function.update (Function.update uT y true) x true,
      Function.update (Function.update uT y false) x true,by simp,by simp,by
        simp [imf, gx, gy, hT, Function.update_of_ne hxy.symm]⟩
  have ncby : ∃ v v', v y = false ∧ v' y = false ∧ imf g x y v ≠ imf g x y v' :=
    ⟨Function.update (Function.update uT x false) y false,
      Function.update (Function.update uT x true) y false,by simp,by simp,by
        simp [imf, gx, gy, hT, Function.update_of_ne hxy]⟩
  have ncf : ∃ v v', imf g x y v ≠ imf g x y v' := by
    obtain ⟨v,v',_,_,hv⟩ := ncbx
    exact ⟨v,v',hv⟩
  have SRx : ∀ k : ℕ, Der (initial n) (fun v => imf g x y (Function.update v x true)) k →
      1 ≤ k ∧ Der (initial n) g (k - 1) := by
    intro k d
    have ncb : ∃ v v', v y = true ∧ v' y = true ∧
        (fun v => imf g x y (Function.update v x true)) v ≠
          (fun v => imf g x y (Function.update v x true)) v' :=
      ⟨Function.update uT y true,Function.update uF y true,by simp,by simp,by
        simp [imf, gx, gy, hT, hF, Function.update_of_ne hxy.symm]⟩
    have ncf' : ∃ v v', (fun v => imf g x y (Function.update v x true)) v ≠
        (fun v => imf g x y (Function.update v x true)) v' := by
      obtain ⟨v,v',_,_,hv⟩ := ncb
      exact ⟨v,v',hv⟩
    have dep : ∃ v, (fun v => imf g x y (Function.update v x true)) (flp y v) ≠
        (fun v => imf g x y (Function.update v x true)) v := by
      refine ⟨uT,?_⟩
      simp only [imf, gx, hgy, hT]
      simp only [flp, Function.update_self, Function.update_of_ne hxy.symm]
      cases uT y <;> simp
    obtain ⟨h1,d'⟩ := elim1 (fun v => imf g x y (Function.update v x true)) y true k dep ncb
      (derH ncf' d)
    have e2 : (fun v => (fun v => imf g x y (Function.update v x true)) (Function.update v y true)) =
        g := funext fun v => by
      simp [imf, gx, gy, Function.update_of_ne hxy.symm]
    rw [e2] at d'
    exact ⟨h1,d'⟩
  have SRy : ∀ k : ℕ, Der (initial n) (fun v => imf g x y (Function.update v y false)) k →
      1 ≤ k ∧ Der (initial n) g (k - 1) := by
    intro k d
    have ncb : ∃ v v', v x = false ∧ v' x = false ∧
        (fun v => imf g x y (Function.update v y false)) v ≠
          (fun v => imf g x y (Function.update v y false)) v' :=
      ⟨Function.update uT x false,Function.update uF x false,by simp,by simp,by
        simp [imf, gx, gy, hT, hF, Function.update_of_ne hxy]⟩
    have ncf' : ∃ v v', (fun v => imf g x y (Function.update v y false)) v ≠
        (fun v => imf g x y (Function.update v y false)) v' := by
      obtain ⟨v,v',_,_,hv⟩ := ncb
      exact ⟨v,v',hv⟩
    have dep : ∃ v, (fun v => imf g x y (Function.update v y false)) (flp x v) ≠
        (fun v => imf g x y (Function.update v y false)) v := by
      refine ⟨uT,?_⟩
      simp only [imf, gy, hgx, hT]
      simp only [flp, Function.update_self, Function.update_of_ne hxy]
      cases uT x <;> simp
    obtain ⟨h1,d'⟩ := elim1 (fun v => imf g x y (Function.update v y false)) x false k dep ncb
      (derH ncf' d)
    have e2 : (fun v => (fun v => imf g x y (Function.update v y false)) (Function.update v x false)) =
        g := funext fun v => by
      simp [imf, gx, gy, Function.update_of_ne hxy]
    rw [e2] at d'
    exact ⟨h1,d'⟩
  obtain ⟨gs,o,hM5,hlen⟩ := mnOf5 (imf g x y) ncf t hH
  have hM := hM5.1
  have hND := hasReader hM5 ncf
  suffices hs : 3 ≤ gs.length ∧ Der (initial n) g (gs.length - 3) from
    ⟨by omega,extendD hs.2 (fun _ e => e) (by omega)⟩
  have oy : o ≠ y.val := by
    obtain ⟨w,w',hw1,hw2,hw⟩ := ncby
    intro ho
    apply hw
    rw [← hM.2.2.2, ← hM.2.2.2, ho, omIn, omIn, hw1, hw2]
  have single : ∀ (z : Fin n) (b : Bool) (Z : Finset ℕ),
      (∀ k : ℕ, Der (initial n) (fun v => imf g x y (Function.update v z b)) k →
        1 ≤ k ∧ Der (initial n) g (k - 1)) →
      2 ≤ Z.card → (∀ i ∈ Z, Good gs n z b i) →
      3 ≤ gs.length ∧ Der (initial n) g (gs.length - 3) := by
    intro z b Z SR h2 hZ
    have hsd := side gs z b hM.1 Z hZ o
    have e : (fun v => om gs n o (Function.update v z b)) =
        fun v => imf g x y (Function.update v z b) := funext fun v => hM.2.2.2 _
    rw [e] at hsd
    obtain ⟨h1,d⟩ := SR (gs.length - 2) (extendD hsd.1 (fun _ e => e) (by omega))
    have e3 : gs.length - 2 - 1 = gs.length - 3 := by omega
    rw [e3] at d
    exact ⟨by omega,d⟩
  rcases elim2 hM x true depx ncbx with ⟨Z,h2,hZ⟩ | ⟨Ax,tx,Bx,a,hdx,hsx,haxx,hax,hmx,hex⟩
  · exact single x true Z SRx h2 hZ
  rcases elim2 hM y false depy ncby with ⟨Z,h2,hZ⟩ | ⟨Ay,ty,By,a',hdy,hsy,hayy,hay,hmy,hey⟩
  · exact single y false Z SRy h2 hZ
  have lx := decLen hdx
  have ly := decLen hdy
  have DG : ∀ v, imf g x y (u2 v x y false false) = g v := fun v => by
    simp [imf, u2, gx, gy, Function.update_of_ne hxy]
  have ocd : ∀ (k : Bool) (i : ℕ), (∀ v, om gs n i (u2 v x y false false) = k) → o ≠ i := by
    intro k i hc ho
    obtain ⟨v,v',hv⟩ := nc
    apply hv
    rw [← DG v, ← DG v', ← hM.2.2.2, ← hM.2.2.2, ho, hc, hc]
  have hr0 : ∀ v, om gs n (n + Ax.length) (u2 v x y false false) = false := fun v => by
    rw [hex, u2z v x y hxy]
    simp [bn]
  have hqe : ∀ v, om gs n (n + Ay.length) (u2 v x y false false) =
      om gs n a' (u2 v x y false false) := fun v => by
    rw [hey, u2w]
    simp [bn]
  have hne : n + Ax.length ≠ n + Ay.length := by
    intro e
    have h1 := hex (Function.update (Function.update uT x false) y true)
    have h2 := hey (Function.update (Function.update uT x false) y true)
    rw [e, h2] at h1
    simp [bn, Function.update_of_ne hxy] at h1
  have gr : GoodR gs n (fun v => u2 v x y false false) (n + Ax.length) :=
    ⟨by omega,by omega,fun U hU _ => by
      have e : (fun v => om gs n (n + Ax.length) (u2 v x y false false)) = fun _ => false :=
        funext hr0
      rw [e]
      exact hU false⟩
  have gq : GoodR gs n (fun v => u2 v x y false false) (n + Ay.length) :=
    ⟨by omega,by omega,fun U _ hpre => by
      have e : (fun v => om gs n (n + Ay.length) (u2 v x y false false)) =
          fun v => om gs n a' (u2 v x y false false) := funext hqe
      rw [e]
      exact hpre a' hay⟩
  have fin3 : (∃ Z : Finset ℕ, 3 ≤ Z.card ∧ ∀ i ∈ Z, GoodR gs n (fun v => u2 v x y false false) i) →
      3 ≤ gs.length ∧ Der (initial n) g (gs.length - 3) := by
    rintro ⟨Z,h3,hZ⟩
    have hsd := sideR gs (fun v => u2 v x y false false) (u2init x y false false) hM.1 Z hZ o
    have e : (fun v => om gs n o (u2 v x y false false)) = g := funext fun v => by
      rw [hM.2.2.2, DG]
    rw [e] at hsd
    exact ⟨by omega,extendD hsd.1 (fun _ e => e) (by omega)⟩
  have or0 : o ≠ n + Ax.length := ocd false _ hr0
  obtain ⟨s,hs⟩ := hND (n + Ax.length) (by omega) (by omega) (Ne.symm or0)
  have gsG : GoodR gs n (fun v => u2 v x y false false) s :=
    goodRd _ hM.1 _ false hr0 s hs
  obtain ⟨As,ts,Bs,hds,es,hlts,hias,_⟩ := wShape hM _ s hs
  by_cases hsq : s = n + Ay.length
  · have hrdy : rdw gs n y.val (n + Ay.length) := by
      by_contra hno
      refine closedOff hM y depy oy ∅ (fun i hi => ?_) (by simp) (by simp)
      have := hsy i hi
      rw [this] at hi
      exact absurd hi hno
    have hq0 : ∀ v, om gs n (n + Ay.length) (u2 v x y false false) = false := by
      rcases zShape hM y _ hrdy with he0 | ⟨A2,t2,B2,a2,p,hd2,e2,_,_,_,_,hall,he2⟩
      · exfalso
        have h1 := he0 (Function.update uT y true)
        rw [hey] at h1
        simp [bn] at h1
      · obtain ⟨rfl,rfl⟩ := sameGate hd2 hds (by omega)
        have hra : n + Ax.length = a2 := by
          rcases hall _ hias with e | e
          · have := y.isLt
            omega
          · exact e
        intro v
        rw [he2, ← hra, hr0, u2w]
        cases p <;> simp [bn]
    have oq0 : o ≠ n + Ay.length := ocd false _ hq0
    obtain ⟨s',hs'⟩ := hND (n + Ay.length) (by omega) (by omega) (Ne.symm oq0)
    have gs'G : GoodR gs n (fun v => u2 v x y false false) s' :=
      goodRd _ hM.1 _ false hq0 s' hs'
    obtain ⟨As',ts',Bs',hds',es',hlts',_,_⟩ := wShape hM _ s' hs'
    exact fin3 (im3 _ (n + Ax.length) (n + Ay.length) s' hne (by omega) (by omega) gr gq gs'G)
  · exact fin3 (im3 _ (n + Ax.length) (n + Ay.length) s hne (by omega) (Ne.symm hsq) gr gq gsG)

theorem imUp {n : ℕ} (g : F n) (x y : Fin n) (r : ℕ) (d : Der (initial n) g r) :
    Der (initial n) (imf g x y) (r + 3) := by
  have hx : (fun v : X n => v x) ∈ initial n := Or.inr ⟨x,rfl⟩
  have hy : (fun v : X n => v y) ∈ initial n := Or.inr ⟨y,rfl⟩
  have d1 : Der (insert (bin false (fun v : X n => !(v x)) (fun v : X n => v y))
      (insert (fun v : X n => !(v x)) (initial n))) g r :=
    extendD d (fun _ e => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ e)) (le_refl _)
  have d2 := appendOp d1 true (a := bin false (fun v : X n => !(v x)) (fun v : X n => v y))
    (Set.mem_insert ..)
  have e : bin true (bin false (fun v : X n => !(v x)) (fun v : X n => v y)) g = imf g x y := by
    funext v
    simp [bin, imf, Bool.and_comm]
  rw [e] at d2
  exact Or.inr ⟨fun v : X n => !(v x),Or.inl ⟨_,hx,rfl⟩,
    Or.inr ⟨_,Or.inr ⟨false,_,Set.mem_insert ..,_,Set.mem_insert_of_mem _ hy,rfl⟩,d2⟩⟩

theorem imNCf {n : ℕ} (g : F n) (x y : Fin n) (nc : ∃ v v', g v ≠ g v')
    (hgx : ∀ v, g (flp x v) = g v) : ∃ v v', imf g x y v ≠ imf g x y v' := by
  have gx : ∀ v c, g (Function.update v x c) = g v := fun v c => fixed (fun w => hgx w) v c
  obtain ⟨⟨uT,hT⟩,⟨uF,hF⟩⟩ := bits nc
  exact ⟨Function.update uT x false,Function.update uF x false,by simp [imf, gx, hT, hF]⟩

theorem imExact {n : ℕ} (g : F n) (x y : Fin n) (hxy : x ≠ y) (nc : ∃ v v', g v ≠ g v')
    (hgx : ∀ v, g (flp x v) = g v) (hgy : ∀ v, g (flp y v) = g v) (t : ℕ) :
    HasCircuitSize n (imf g x y) t ↔ ∃ r, r + 3 ≤ t ∧ HasCircuitSize n g r := by
  constructor
  · intro hH
    obtain ⟨h3,d⟩ := imLow g x y hxy nc hgx hgy t hH
    exact ⟨t - 3,by omega,derH nc d⟩
  · rintro ⟨r,hr,hg⟩
    exact hcsMono (derH (imNCf g x y nc hgx) (imUp g x y r (origDer hg))) (by omega)


theorem rlNeg {N : ℕ} (c : Fin N) : (fun v : X N => !(v c)) ∉ initial N := by
  intro hb
  rcases hb with ⟨b,hb⟩ | ⟨i,hi⟩
  · have h1 := congrFun hb (fun _ => true)
    have h2 := congrFun hb (fun _ => false)
    cases b <;> simp at h1 h2
  · have h1 := congrFun hi (fun _ => true)
    simp at h1

theorem rlLit {N : ℕ} (x y : Fin N) (hxy : x ≠ y) (r : ℕ) :
    HasCircuitSize N (fun v : X N => !(v x) || v y) r ↔ 2 ≤ r := by
  have ncb : ∃ v v' : X N, v y = false ∧ v' y = false ∧
      (fun v : X N => !(v x) || v y) v ≠ (fun v : X N => !(v x) || v y) v' :=
    ⟨Function.update (fun _ => true) y false,Function.update (fun _ => false) y false,by simp,
      by simp,by simp [Function.update_of_ne hxy]⟩
  have ncf : ∃ v v' : X N, (fun v : X N => !(v x) || v y) v ≠
      (fun v : X N => !(v x) || v y) v' := by
    obtain ⟨v,v',_,_,hv⟩ := ncb
    exact ⟨v,v',hv⟩
  constructor
  · intro h
    obtain ⟨h1,d⟩ := elim1 (fun v : X N => !(v x) || v y) y false r
      ⟨Function.update (fun _ => false) x true,by
        simp [flp, Function.update_of_ne hxy, Function.update_of_ne hxy.symm]⟩ ncb h
    have e : (fun v : X N => (fun v : X N => !(v x) || v y) (Function.update v y false)) =
        fun v => !(v x) := by
      funext v
      simp [Function.update_of_ne hxy]
    rw [e] at d
    cases hr : r - 1 with
    | zero =>
      rw [hr] at d
      exact (rlNeg x d).elim
    | succ k => omega
  · intro hr
    have e : (fun v : X N => !(v x) || v y) =
        bin false (fun v : X N => !(v x)) (fun v : X N => v y) := by
      funext v
      simp [bin]
    have d : Der (initial N) (fun v : X N => !(v x) || v y) 2 :=
      Or.inr ⟨fun v : X N => !(v x),Or.inl ⟨_,Or.inr ⟨x,rfl⟩,rfl⟩,
        Or.inr ⟨_,Or.inr ⟨false,_,Set.mem_insert ..,_,Set.mem_insert_of_mem _ (Or.inr ⟨y,rfl⟩),rfl⟩,by
          show _ ∈ insert _ _
          rw [e]
          exact Set.mem_insert ..⟩⟩
    exact hcsMono (derH ncf d) hr

def rlb (k : Fin 4) (a b : Bool) : Bool :=
  if k = 0 then a == b else if k = 1 then xor a b else if k = 2 then (!a || b) else (a || !b)

def rkf {N : ℕ} (L : List (Fin N × Fin N × Fin 4)) : F N :=
  fun v => decide (∀ e ∈ L, rlb e.2.2 (v e.1) (v e.2.1) = true)

def RDst {N : ℕ} (L : List (Fin N × Fin N × Fin 4)) : Prop :=
  (L.map (fun e => e.1) ++ L.map (fun e => e.2.1)).Nodup

theorem rlPair {N : ℕ} {L : List (Fin N × Fin N × Fin 4)} (hd : RDst L)
    {a b : Fin N × Fin N × Fin 4} (ha : a ∈ L) (hb : b ∈ L) :
    a.1 ≠ b.2.1 ∧ (a ≠ b → a.1 ≠ b.1 ∧ a.2.1 ≠ b.2.1) := by
  have h1 := List.Nodup.of_append_left hd
  have h2 := List.Nodup.of_append_right hd
  have h3 := List.disjoint_of_nodup_append hd
  refine ⟨fun e => ?_,fun hab => ⟨fun e => ?_,fun e => ?_⟩⟩
  · exact h3 (List.mem_map.2 ⟨a,ha,rfl⟩) (List.mem_map.2 ⟨b,hb,e.symm⟩)
  · exact hab (List.inj_on_of_nodup_map h1 ha hb e)
  · exact hab (List.inj_on_of_nodup_map h2 ha hb e)

theorem rlErase {N : ℕ} {L : List (Fin N × Fin N × Fin 4)} (hd : RDst L)
    (e : Fin N × Fin N × Fin 4) : RDst (L.erase e) :=
  List.Nodup.sublist (List.Sublist.append ((List.erase_sublist).map _) ((List.erase_sublist).map _)) hd

theorem rlInd {N : ℕ} (L : List (Fin N × Fin N × Fin 4)) (z : Fin N)
    (hz : ∀ e ∈ L, e.1 ≠ z ∧ e.2.1 ≠ z) (v : X N) : rkf L (flp z v) = rkf L v := by
  have h : ∀ e ∈ L, rlb e.2.2 (flp z v e.1) (flp z v e.2.1) = rlb e.2.2 (v e.1) (v e.2.1) :=
    fun e he => by
      simp [flp, Function.update_of_ne (hz e he).1, Function.update_of_ne (hz e he).2]
  simp only [rkf]
  exact decide_eq_decide.2 ⟨fun H e he => by rw [← h e he]; exact H e he,
    fun H e he => by rw [h e he]; exact H e he⟩

theorem rlTab : ∀ k : Fin 4, rlb k (decide (k = 1)) false = true := by decide

theorem rlBad : ∀ k : Fin 4, ∃ a b : Bool, rlb k a b = false := by decide

theorem rlSat {N : ℕ} (L : List (Fin N × Fin N × Fin 4)) (hd : RDst L) :
    ∃ v, rkf L v = true := by
  classical
  refine ⟨fun j => decide (∃ e ∈ L, e.1 = j ∧ e.2.2 = 1),?_⟩
  simp only [rkf, decide_eq_true_eq]
  intro e he
  have h1 : decide (∃ e' ∈ L, e'.1 = e.1 ∧ e'.2.2 = 1) = decide (e.2.2 = 1) := by
    apply decide_eq_decide.2
    constructor
    · rintro ⟨e',he',h,hk⟩
      by_cases hee : e' = e
      · rw [← hee]
        exact hk
      · exact absurd h ((rlPair hd he' he).2 hee).1
    · intro hk
      exact ⟨e,he,rfl,hk⟩
  have h2 : decide (∃ e' ∈ L, e'.1 = e.2.1 ∧ e'.2.2 = 1) = false := by
    apply decide_eq_false
    rintro ⟨e',he',h,_⟩
    exact (rlPair hd he' he).1 h
  rw [h1, h2]
  exact rlTab e.2.2

theorem rlNC {N : ℕ} (L : List (Fin N × Fin N × Fin 4)) (hL : L ≠ []) (hd : RDst L) :
    ∃ v v', rkf L v ≠ rkf L v' := by
  obtain ⟨v,hv⟩ := rlSat L hd
  obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil L hL
  obtain ⟨a,b,hab⟩ := rlBad e.2.2
  have hxy : e.1 ≠ e.2.1 := (rlPair hd he he).1
  refine ⟨v,Function.update (Function.update v e.1 a) e.2.1 b,?_⟩
  rw [hv]
  intro h
  have h' := h.symm
  simp only [rkf, decide_eq_true_eq] at h'
  have := h' e he
  rw [Function.update_self, Function.update_of_ne hxy, Function.update_self, hab] at this
  cases this

theorem rlStep {N : ℕ} (L : List (Fin N × Fin N × Fin 4)) (hd : RDst L)
    (e : Fin N × Fin N × Fin 4) (he : e ∈ L) (p q : Fin N)
    (hp : (p = e.1 ∧ q = e.2.1) ∨ (p = e.2.1 ∧ q = e.1))
    (hf : ∀ a b : Bool, rlb e.2.2 a b = if p = e.1 then (!a || b) else (!b || a)) (t : ℕ) :
    HasCircuitSize N (rkf L) t ↔
      if L.erase e = [] then 2 ≤ t else ∃ r, r + 3 ≤ t ∧ HasCircuitSize N (rkf (L.erase e)) r := by
  have hnd : L.Nodup := List.Nodup.of_map _ (List.Nodup.of_append_left hd)
  have hmem : ∀ a, a ∈ L.erase e ↔ a ≠ e ∧ a ∈ L := fun a => hnd.mem_erase_iff
  have hxy : e.1 ≠ e.2.1 := (rlPair hd he he).1
  have hpq : p ≠ q := by
    rcases hp with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · rw [h1, h2]; exact hxy
    · rw [h1, h2]; exact hxy.symm
  have hent : ∀ v : X N, rlb e.2.2 (v e.1) (v e.2.1) = (!(v p) || v q) := by
    intro v
    rw [hf]
    rcases hp with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · rw [ite_eq_left h1, h1, h2]
    · rw [ite_eq_right (fun h => hxy (h.symm.trans h1)), h1, h2]
  have hfun : rkf L = imf (rkf (L.erase e)) p q := by
    funext v
    simp only [rkf, imf]
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, Bool.and_eq_true]
    constructor
    · intro h
      exact ⟨fun a ha => h a ((hmem a).1 ha).2,by rw [← hent]; exact h e he⟩
    · rintro ⟨h1,h2⟩ a ha
      by_cases hae : a = e
      · rw [hae, hent]
        exact h2
      · exact h1 a ((hmem a).2 ⟨hae,ha⟩)
  rw [hfun]
  by_cases hL' : L.erase e = []
  · rw [ite_eq_left hL']
    have hg : imf (rkf (L.erase e)) p q = fun v : X N => !(v p) || v q := by
      funext v
      simp [imf, rkf, hL']
    rw [hg]
    exact rlLit p q hpq t
  · rw [ite_eq_right hL']
    have hd' : RDst (L.erase e) := rlErase hd e
    have hz : ∀ a ∈ L.erase e, (a.1 ≠ e.1 ∧ a.2.1 ≠ e.1) ∧ (a.1 ≠ e.2.1 ∧ a.2.1 ≠ e.2.1) := by
      intro a ha
      obtain ⟨hae,haL⟩ := (hmem a).1 ha
      have p1 := rlPair hd haL he
      have p2 := rlPair hd he haL
      exact ⟨⟨(p1.2 hae).1,fun h => p2.1 h.symm⟩,⟨p1.1,(p1.2 hae).2⟩⟩
    have hzp : ∀ a ∈ L.erase e, a.1 ≠ p ∧ a.2.1 ≠ p := by
      intro a ha
      rcases hp with ⟨h1,_⟩ | ⟨h1,_⟩
      · rw [h1]; exact (hz a ha).1
      · rw [h1]; exact (hz a ha).2
    have hzq : ∀ a ∈ L.erase e, a.1 ≠ q ∧ a.2.1 ≠ q := by
      intro a ha
      rcases hp with ⟨_,h2⟩ | ⟨_,h2⟩
      · rw [h2]; exact (hz a ha).2
      · rw [h2]; exact (hz a ha).1
    exact imExact (rkf (L.erase e)) p q hpq (rlNC _ hL' hd')
      (rlInd _ p hzp) (rlInd _ q hzq) t

theorem rlCnt {N : ℕ} (L : List (Fin N × Fin N × Fin 4))
    (h : ∀ e ∈ L, e.2.2 = 0 ∨ e.2.2 = 1) :
    L.length = (L.filter (fun e => decide (e.2.2 = 0))).length +
      (L.filter (fun e => decide (e.2.2 = 1))).length := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    have ih' := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    rcases h e (List.mem_cons_self ..) with he | he
    · simp only [List.filter_cons, he, List.length_cons]
      simp
      omega
    · simp only [List.filter_cons, he, List.length_cons]
      simp
      omega

theorem rlT2 : ∀ (k : Fin 4) (a b : Bool), k = 2 → rlb k a b = if True then (!a || b) else (!b || a) := by
  decide

theorem rlT3 : ∀ (k : Fin 4) (a b : Bool), k ≠ 0 → k ≠ 1 → k ≠ 2 → rlb k a b = (!b || a) := by
  decide

theorem rlT01 : ∀ (k : Fin 4) (a b : Bool), k = 0 ∨ k = 1 →
    (rlb k a b = true ↔ xor a b = decide (k = 1)) := by
  decide

theorem rlAux {N : ℕ} : ∀ (m : ℕ) (L : List (Fin N × Fin N × Fin 4)), L.length = m → L ≠ [] →
    RDst L → ∀ t : ℕ, (HasCircuitSize N (rkf L) t ↔
      3 * L.length + 2 * (L.filter (fun e => decide (e.2.2 = 0))).length +
        (L.filter (fun e => decide (e.2.2 = 1))).length -
        (if ∀ e ∈ L, e.2.2 ≠ 1 then 1 else 0) ≤ t) := by
  intro m
  induction m with
  | zero =>
    intro L hn hL
    exact absurd (List.length_eq_zero_iff.mp hn) hL
  | succ m ih =>
    intro L hn hL hd t
    by_cases h01 : ∀ e ∈ L, e.2.2 = 0 ∨ e.2.2 = 1
    · have hfun : rkf L = mkf (L.map (fun e => (e.1, e.2.1, decide (e.2.2 = 1)))) := by
        funext v
        simp only [rkf, mkf]
        rw [Bool.eq_iff_iff]
        simp only [decide_eq_true_eq, List.forall_mem_map]
        constructor
        · intro h e he
          exact (rlT01 e.2.2 _ _ (h01 e he)).1 (h e he)
        · intro h e he
          exact (rlT01 e.2.2 _ _ (h01 e he)).2 (h e he)
      have hD : Dst (L.map (fun e => (e.1, e.2.1, decide (e.2.2 = 1)))) := by
        unfold Dst
        rw [List.map_map, List.map_map]
        exact hd
      have hne : L.map (fun e => (e.1, e.2.1, decide (e.2.2 = 1))) ≠ [] := by
        intro h
        exact hL (List.map_eq_nil_iff.mp h)
      have hF : ((L.map (fun e => (e.1, e.2.1, decide (e.2.2 = 1)))).filter
          (fun e => !e.2.2)).length = (L.filter (fun e => decide (e.2.2 = 0))).length := by
        rw [List.filter_map, List.length_map]
        congr 1
        apply List.filter_congr
        intro e he
        rcases h01 e he with h | h <;> simp [h]
      have hA : (∀ e ∈ L.map (fun e => (e.1, e.2.1, decide (e.2.2 = 1))), e.2.2 = false) ↔
          ∀ e ∈ L, e.2.2 ≠ 1 := by
        simp only [List.forall_mem_map, decide_eq_false_iff_not]
      have hc := rlCnt L h01
      rw [hfun, mkExact _ hne hD t, hF, List.length_map]
      by_cases hc1 : ∀ e ∈ L, e.2.2 ≠ 1
      · rw [ite_eq_left hc1, ite_eq_left (hA.2 hc1)]
        omega
      · rw [ite_eq_right hc1, ite_eq_right (fun h => hc1 (hA.1 h))]
        omega
    · have hex : ∃ e ∈ L, e.2.2 ≠ 0 ∧ e.2.2 ≠ 1 := by
        by_contra hc
        apply h01
        intro e he
        by_contra hh
        exact hc ⟨e,he,fun h => hh (Or.inl h),fun h => hh (Or.inr h)⟩
      obtain ⟨e,he,he0,he1⟩ := hex
      have hnd : L.Nodup := List.Nodup.of_map _ (List.Nodup.of_append_left hd)
      have hmem : ∀ a, a ∈ L.erase e ↔ a ≠ e ∧ a ∈ L := fun a => hnd.mem_erase_iff
      have hperm : L.Perm (e :: L.erase e) := List.perm_cons_erase he
      have hlen : L.length = (L.erase e).length + 1 := by
        rw [hperm.length_eq]
        rfl
      have hF0 : (L.filter (fun e => decide (e.2.2 = 0))).length =
          ((L.erase e).filter (fun e => decide (e.2.2 = 0))).length := by
        rw [(hperm.filter _).length_eq, List.filter_cons_of_neg (by simp [he0])]
      have hF1 : (L.filter (fun e => decide (e.2.2 = 1))).length =
          ((L.erase e).filter (fun e => decide (e.2.2 = 1))).length := by
        rw [(hperm.filter _).length_eq, List.filter_cons_of_neg (by simp [he1])]
      have hAll : (∀ a ∈ L, a.2.2 ≠ 1) ↔ ∀ a ∈ L.erase e, a.2.2 ≠ 1 := by
        constructor
        · intro h a ha
          exact h a ((hmem a).1 ha).2
        · intro h a ha
          by_cases hae : a = e
          · rw [hae]
            exact he1
          · exact h a ((hmem a).2 ⟨hae,ha⟩)
      have key : HasCircuitSize N (rkf L) t ↔
          if L.erase e = [] then 2 ≤ t
          else ∃ r, r + 3 ≤ t ∧ HasCircuitSize N (rkf (L.erase e)) r := by
        by_cases h2 : e.2.2 = 2
        · exact rlStep L hd e he e.1 e.2.1 (Or.inl ⟨rfl,rfl⟩) (fun a b => by
            rw [ite_eq_left rfl]
            have := rlT2 e.2.2 a b h2
            simpa using this) t
        · have hxy : e.1 ≠ e.2.1 := (rlPair hd he he).1
          exact rlStep L hd e he e.2.1 e.1 (Or.inr ⟨rfl,rfl⟩) (fun a b => by
            rw [ite_eq_right hxy.symm]
            exact rlT3 e.2.2 a b he0 he1 h2) t
      rw [key, hlen, hF0, hF1]
      by_cases hL' : L.erase e = []
      · rw [ite_eq_left hL']
        have hc : ∀ a ∈ L, a.2.2 ≠ 1 := hAll.2 (by rw [hL']; intro a ha; cases ha)
        rw [ite_eq_left hc, hL']
        simp
      · rw [ite_eq_right hL']
        have hd' : RDst (L.erase e) := rlErase hd e
        have hm : (L.erase e).length = m := by omega
        have ih' := fun r => ih (L.erase e) hm hL' hd' r
        have hpos : (L.erase e).length ≠ 0 := fun h => hL' (List.length_eq_zero_iff.mp h)
        by_cases hc : ∀ a ∈ L.erase e, a.2.2 ≠ 1
        · rw [ite_eq_left (hAll.2 hc)]
          simp only [ite_eq_left hc] at ih'
          constructor
          · rintro ⟨r,hr,hh⟩
            have := (ih' r).1 hh
            omega
          · intro h
            exact ⟨_,by omega,(ih' _).2 (le_refl _)⟩
        · rw [ite_eq_right (fun h => hc (hAll.1 h))]
          simp only [ite_eq_right hc] at ih'
          constructor
          · rintro ⟨r,hr,hh⟩
            have := (ih' r).1 hh
            omega
          · intro h
            exact ⟨_,by omega,(ih' _).2 (le_refl _)⟩

theorem relExact {N : ℕ} (L : List (Fin N × Fin N × Fin 4)) (hL : L ≠ []) (hd : RDst L) (t : ℕ) :
    HasCircuitSize N (rkf L) t ↔
      3 * L.length + 2 * (L.filter (fun e => decide (e.2.2 = 0))).length +
        (L.filter (fun e => decide (e.2.2 = 1))).length -
        (if ∀ e ∈ L, e.2.2 ≠ 1 then 1 else 0) ≤ t :=
  rlAux L.length L rfl hL hd t

def rlL (n : ℕ) (ρ : Fin n → Fin 4) : List (Fin (n + n) × Fin (n + n) × Fin 4) :=
  List.ofFn (fun i : Fin n => (Fin.castAdd n i, Fin.natAdd n i, ρ i))

theorem rlDst (n : ℕ) (ρ : Fin n → Fin 4) : RDst (rlL n ρ) := by
  unfold RDst rlL
  rw [List.map_ofFn, List.map_ofFn]
  refine List.Nodup.append ?_ ?_ ?_
  · rw [List.nodup_ofFn]
    intro i j h
    exact Fin.castAdd_injective n n h
  · rw [List.nodup_ofFn]
    intro i j h
    exact Fin.natAdd_injective n n h
  · intro a h1 h2
    rw [List.mem_ofFn] at h1 h2
    obtain ⟨i,rfl⟩ := h1
    obtain ⟨j,hj⟩ := h2
    have := congrArg Fin.val hj
    simp at this
    omega

theorem rlCard (n : ℕ) (ρ : Fin n → Fin 4) (k : Fin 4) :
    ((rlL n ρ).filter (fun e => decide (e.2.2 = k))).length =
      (Finset.univ.filter (fun i : Fin n => ρ i = k)).card := by
  unfold rlL
  rw [List.ofFn_eq_map, List.filter_map, List.length_map, Finset.card_def, Finset.filter_val,
    Fin.univ_def]
  simp [Function.comp_def]

theorem rlProp : ∀ (k : Fin 4) (a b : Bool),
    (if k = 0 then a = b else if k = 1 then a ≠ b else if k = 2 then (a = true → b = true)
      else (b = true → a = true)) ↔ rlb k a b = true := by
  decide

theorem relAll (n t : ℕ) (ρ : Fin n → Fin 4) (hn : 1 ≤ n) :
    HasCircuitSize (n + n) (fun z : X (n + n) =>
      decide (∀ i : Fin n, if ρ i = 0 then z (Fin.castAdd n i) = z (Fin.natAdd n i)
        else if ρ i = 1 then z (Fin.castAdd n i) ≠ z (Fin.natAdd n i)
        else if ρ i = 2 then (z (Fin.castAdd n i) = true → z (Fin.natAdd n i) = true)
        else (z (Fin.natAdd n i) = true → z (Fin.castAdd n i) = true))) t ↔
      3 * n + 2 * (Finset.univ.filter (fun i : Fin n => ρ i = 0)).card +
        (Finset.univ.filter (fun i : Fin n => ρ i = 1)).card -
        (if ∀ i : Fin n, ρ i ≠ 1 then 1 else 0) ≤ t := by
  have hL : rlL n ρ ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [rlL] at this
    omega
  have e : (fun z : X (n + n) =>
      decide (∀ i : Fin n, if ρ i = 0 then z (Fin.castAdd n i) = z (Fin.natAdd n i)
        else if ρ i = 1 then z (Fin.castAdd n i) ≠ z (Fin.natAdd n i)
        else if ρ i = 2 then (z (Fin.castAdd n i) = true → z (Fin.natAdd n i) = true)
        else (z (Fin.natAdd n i) = true → z (Fin.castAdd n i) = true))) = rkf (rlL n ρ) := by
    funext z
    simp only [rkf, rlL]
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, List.forall_mem_ofFn_iff]
    exact forall_congr' fun i => rlProp (ρ i) _ _
  have hA : (∀ e ∈ rlL n ρ, e.2.2 ≠ 1) ↔ ∀ i : Fin n, ρ i ≠ 1 := by
    simp only [rlL, List.forall_mem_ofFn_iff]
  rw [e, relExact _ hL (rlDst n ρ) t, rlCard, rlCard]
  have hlen : (rlL n ρ).length = n := by simp [rlL]
  rw [hlen]
  by_cases h : ∀ i : Fin n, ρ i ≠ 1
  · rw [ite_eq_left h, ite_eq_left (hA.2 h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (hA.1 h'))]

theorem core : ∀ (n t : ℕ) (ρ : Fin n → Fin 4), 1 ≤ n → (PEqualNP.MetaComplexity.HasCircuitSize (n + n) (fun z : Fin (n + n) → Bool => decide (∀ i : Fin n, if ρ i = 0 then z (Fin.castAdd n i) = z (Fin.natAdd n i) else if ρ i = 1 then z (Fin.castAdd n i) ≠ z (Fin.natAdd n i) else if ρ i = 2 then (z (Fin.castAdd n i) = true → z (Fin.natAdd n i) = true) else (z (Fin.natAdd n i) = true → z (Fin.castAdd n i) = true))) t ↔ 3 * n + 2 * (Finset.univ.filter (fun i : Fin n => ρ i = 0)).card + (Finset.univ.filter (fun i : Fin n => ρ i = 1)).card - (if ∀ i : Fin n, ρ i ≠ 1 then 1 else 0) ≤ t) := by
  intro n t ρ hn
  exact relAll n t ρ hn

end PEqualNP.Outside.L_meta_171397

theorem PEqualNP.Outside.L_meta_171397 :
    ∀ (n s : ℕ) (rel : Fin n → Fin 4), 1 ≤ n →
  (PEqualNP.MetaComplexity.HasCircuitSize (n + n)
    (fun z : Fin (n + n) → Bool =>
      decide (∀ i : Fin n,
        let a : Bool := z (Fin.castAdd n i)
        let b : Bool := z (Fin.natAdd n i)
        if rel i = 0 then a = b
        else if rel i = 1 then a ≠ b
        else if rel i = 2 then (a = true → b = true)
        else (b = true → a = true))) s ↔
  3 * n + 2 * (Finset.univ.filter (fun i : Fin n => rel i = 0)).card
      + (Finset.univ.filter (fun i : Fin n => rel i = 1)).card
      - (if ∀ i : Fin n, rel i ≠ 1 then 1 else 0) ≤ s) := by
  intro n s rel hn
  exact PEqualNP.Outside.L_meta_171397.core n s rel hn
