import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147760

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


def initial (n : Nat) : Set (Fn (X n)) := {v | Base v}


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


theorem monoR {α : Type} {S T : Set (Fn α)} {P Q : Set (Fn α) → Prop} {k l}
    (h : Rch S P k) (st : S ⊆ T) (kl : k ≤ l) (pq : ∀ U U', P U → U ⊆ U' → Q U') :
    Rch T Q l := by
  induction k generalizing S T l with
  | zero =>
    cases l with
    | zero => exact pq _ _ h st
    | succ l => exact Or.inl (pq _ _ h st)
  | succ k ih =>
    cases l with
    | zero => omega
    | succ l =>
      rcases h with hP | ⟨v,op,tail⟩
      · exact Or.inl (pq _ _ hP st)
      · exact Or.inr ⟨v,op_mono st op,ih tail (Set.insert_subset_insert st) (by omega)⟩


theorem closeR {α : Type} {S : Set (Fn α)} {φ : Fn α → Prop} {k}
    (h : Rch S (fun U => ∃ x, Op U x ∧ φ x) k) : ∃ x, φ x ∧ Der S x (k+1) := by
  induction k generalizing S with
  | zero =>
    obtain ⟨x,op,hx⟩ := h
    exact ⟨x,hx,Or.inr ⟨x,op,Set.mem_insert ..⟩⟩
  | succ k ih =>
    rcases h with ⟨x,op,hx⟩ | ⟨v,op,tail⟩
    · exact ⟨x,hx,Or.inr ⟨x,op,Or.inl (Set.mem_insert ..)⟩⟩
    · obtain ⟨x,hx,d⟩ := ih tail
      exact ⟨x,hx,Or.inr ⟨v,op,d⟩⟩


theorem constFalse {α : Type} {g : Fn α} (nc : ∃ x y, g x ≠ g y) (h : ∀ z, g z = false) : False := by
  obtain ⟨x,y,d⟩ := nc
  exact d (by rw [h x,h y])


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

theorem outLast {n : ℕ} (f : F n) (C : Circuit) (ncf : ∃ x x', f x ≠ f x')
    (hmin : IsMinimalCircuit n C) (hfun : circuitFun n C = f) (pre : List Gate) (gj : Gate)
    (T : List Gate) (hs : C.gates = pre ++ gj :: T) (hout : C.output = n + pre.length) : T = [] := by
  rcases T with _ | ⟨t,T⟩
  · rfl
  exfalso
  have hFT : ∀ t ∈ C.gates, t.op ∈ ({GateOp.and, .or, .not} : Set GateOp) ∧ t.inputs.length ≤ 2 :=
    fun t ht => hmin.1 t ht
  have FP : FanInTwo ⟨pre ++ [gj],0⟩ := fun t ht => hFT t (by rw [hs]; simp at ht ⊢; tauto)
  have hev : ∀ x : X n, (W C.gates (List.ofFn x)).getD C.output false = f x :=
    fun x => congrFun hfun x
  have r : Rch (initial n) (fun U => f ∈ U) (pre ++ [gj]).length :=
    runR (pre ++ [gj]) FP (fun x : X n => List.ofFn x) n (by simp) (initial n) _
      (fun b => Or.inl ⟨b,rfl⟩) (inWires n)
      (fun U _ hwU => by
        convert hwU C.output using 1
        funext x
        simp only [atWire]
        have e : pre ++ gj :: t :: T = (pre ++ [gj]) ++ t :: T := by simp
        rw [← hev x, hs, hout, e, W_getD_prefix _ _ _ _ (by simp)])
  have d := derR r
  exact small f C ncf hmin hfun _ (by rw [hs]; simp) d

theorem stepGate {n : ℕ} (f : F n) (C : Circuit) (ncf : ∃ x x', f x ≠ f x')
    (hmin : IsMinimalCircuit n C) (hfun : circuitFun n C = f) (pre : List Gate) (gj : Gate)
    (T : List Gate) (j : ℕ) (hpre : pre.length = j) (hsplit : C.gates = pre ++ gj :: T)
    (hzero : ∀ x : X n, (W T (W pre (List.ofFn x) ++ [false])).getD C.output false = false)
    (hout : C.output ≠ n + j) :
    C.gates.zipIdx.countP (fun p : Gate × ℕ => decide ((n + j) < n + p.2) &&
      (active p.1).contains (n + j)) = 1 ∧
    ∃ T1 gk T2 v, T = T1 ++ gk :: T2 ∧
      (gk = ⟨GateOp.and,[n + j,v]⟩ ∨ gk = ⟨GateOp.and,[v,n + j]⟩) ∧
      ∀ x : X n, (W T2 (W (pre ++ gj :: T1) (List.ofFn x) ++ [false])).getD C.output false = false := by
  have hev : ∀ x : X n, (W C.gates (List.ofFn x)).getD C.output false = f x :=
    fun x => congrFun hfun x
  have notFalse : (∀ x, f x = false) → False := fun h => constFalse ncf h
  have small : ∀ k, k < C.gates.length → Der (initial n) f k → False :=
    fun k hk d => small f C ncf hmin hfun k hk d
  have consts : ∀ b : Bool, (fun _ : X n => b) ∈ initial n := fun b => Or.inl ⟨b,rfl⟩
  have hlenC : C.gates.length = j + 1 + T.length := by rw [hsplit]; simp [hpre]; omega
  have hFT : ∀ t ∈ C.gates, t.op ∈ ({GateOp.and, .or, .not} : Set GateOp) ∧ t.inputs.length ≤ 2 :=
    fun t ht => hmin.1 t ht
  let L : X n → List Bool := fun x => W pre (List.ofFn x)
  have hL : ∀ x, (L x).length = n + j := fun x => by simp [L, W_length, hpre]
  let e : F n := fun x => val gj (L x)
  let Fo : X n → Bool → Bool := fun x c => (W T (L x ++ [c])).getD C.output false
  have hfo : ∀ x, f x = Fo x (e x) := by
    intro x
    rw [← hev x, hsplit, W_mid]
  have hzero : ∀ x, Fo x false = false := hzero
  have hfac : ∀ x, f x = (e x && Fo x true) := by
    intro x
    rw [hfo x]
    cases e x
    · simp [hzero]
    · simp
  -- stage 0: the first j + 1 gates
  have stage0 : ∀ P : Set (Fn (X n)) → Prop,
      (∀ U0 : Set (Fn (X n)), (∀ b : Bool, (fun _ => b) ∈ U0) → (∀ i, atWire L i ∈ U0) → e ∈ U0 → P U0) →
      Rch (initial n) P (j + 1) := by
    intro P H
    have hR := simK (α := X n) (fun _ => False) (fun _ => false) (by simp)
      (pre ++ [gj]) (fun t ht => hFT t (by rw [hsplit]; simp at ht ⊢; tauto))
      List.ofFn n (by simp) (initial n) P consts
      (by
        intro i
        by_cases hi : i < n
        · exact Or.inr ⟨⟨i,hi⟩,funext (fun x => by simp [atWire,hi])⟩
        · exact Or.inl ⟨false,funext (fun x => by simp [atWire,hi])⟩)
      (by simp)
      (fun U hU hwU => by
        have cU : ∀ b : Bool, (fun _ => b) ∈ U := fun b => hU (consts b)
        refine H U cU (fun i => ?_) ?_
        · by_cases hi : i < n + j
          · convert hwU i using 1
            funext x
            simp only [atWire, L]
            rw [W_getD_prefix _ _ _ _ (by simpa [hpre] using hi)]
          · convert cU false using 1
            funext x
            simp only [atWire, L]
            exact W_beyond _ _ _ (by simp [hpre]; omega)
        · convert hwU (n + j) using 1
          funext x
          simp only [atWire, e, L]
          rw [W_snoc, getD_snoc]
          simp [W_length, hpre])
    have ec : (pre ++ [gj]).length - (pre ++ [gj]).countP (fun _ => false) = j + 1 := by simp [hpre]
    rw [ec] at hR
    exact hR
  have engine : ∀ k2, j + 1 + k2 + 1 < C.gates.length →
      (∀ U0 : Set (Fn (X n)), (∀ b : Bool, (fun _ => b) ∈ U0) → (∀ i, atWire L i ∈ U0) → e ∈ U0 →
        Rch U0 (fun U => e ∈ U ∧ (fun x => Fo x true) ∈ U) k2) → False := by
    intro k2 hk H
    have r1 := compR (stage0 _ H)
    have r2 : Rch (initial n) (fun U => ∃ v, Op U v ∧ v = f) (j + 1 + k2) :=
      monoR r1 (fun _ h => h) (le_refl _) (fun U U' hU s =>
        ⟨bin true e (fun x => Fo x true),Or.inr ⟨true,e,s hU.1,_,s hU.2,rfl⟩,
          funext fun x => by simp [bin, hfac x]⟩)
    obtain ⟨v,rfl,d⟩ := closeR r2
    exact small _ hk d
  -- the readers of wire n + j
  let qe : Gate → Bool := fun t => (active t).contains (n + j)
  have qeH : ∀ t, qe t = true → ∃ i ∈ active t, i = n + j := fun t ht => ⟨n + j,by simpa [qe] using ht,rfl⟩
  have FT_T : FanInTwo ⟨T,0⟩ := fun t ht => hFT t (by rw [hsplit]; simp; tauto)
  have hcount := countSplit (fun i => decide (n + j < n + i)) qe (pre ++ [gj]) T
    (by intro i hi; simp [hpre] at hi; simp; omega) (by intro i hi; simp [hpre] at hi; simp; omega)
  have hsplit' : C.gates = (pre ++ [gj]) ++ T := by rw [hsplit]; simp
  rw [← hsplit'] at hcount
  have hm2 : T.countP qe < 2 := by
    by_contra hc2
    have := List.countP_le_length (p := qe) (l := T)
    refine engine (T.length - T.countP qe) (by omega) (fun U0 cU wU eU => ?_)
    exact stageK (fun i => i = n + j) qe qeH T FT_T L (n + j) hL true U0 _ cU wU
      (by rintro i rfl; exact Or.inl rfl) (fun U hU hwU => ⟨hU eU,hwU C.output⟩)
  have hm0 : T.countP qe ≠ 0 := by
    intro h0
    have nR := noRead T (n + j) h0
    apply notFalse
    intro x
    have s := indK (fun i => i = n + j) T (L x ++ [true]) (L x ++ [false]) (by simp)
      (by rintro i rfl; simp [hL]) (fun i hi => by
        rw [getD_snoc, getD_snoc, hL]
        split_ifs
        · rfl
        · rfl)
      (fun t ht i hi => nR t ht i hi) C.output hout
    rw [hfac x]
    show (e x && (W T (L x ++ [true])).getD C.output false) = false
    rw [s]
    show (e x && Fo x false) = false
    simp [hzero]
  have hm1 : T.countP qe = 1 := by omega
  obtain ⟨T1,gk,T2,hT,hk,c1,c2⟩ := split1 qe T hm1
  have hgkT : gk ∈ T := by rw [hT]; simp
  have hgkC : gk ∈ C.gates := by rw [hsplit]; simp [hgkT]
  have hread : n + j ∈ active gk := by simpa [qe] using hk
  by_cases good : ∃ v, gk = ⟨GateOp.and,[n + j,v]⟩ ∨ gk = ⟨GateOp.and,[v,n + j]⟩
  · obtain ⟨v,hv⟩ := good
    refine ⟨hcount.trans hm1,T1,gk,T2,v,hT,hv,?_⟩
    intro x
    have nR1 := noRead T1 (n + j) c1
    have nR2 := noRead T2 (n + j) c2
    have hz : (W T2 (W T1 (L x ++ [false]) ++ [val gk (W T1 (L x ++ [false]))])).getD C.output false
        = false := by
      have := hzero x
      simp only [Fo] at this
      rw [hT, W_mid] at this
      exact this
    have hA0 : (W T1 (L x ++ [false])).length = n + j + 1 + T1.length := by simp [W_length, hL]
    have hA1 : (W T1 (L x ++ [e x])).length = n + j + 1 + T1.length := by simp [W_length, hL]
    have hvk : val gk (W T1 (L x ++ [false])) = false := by
      have h0 : (W T1 (L x ++ [false])).getD (n + j) false = false := by
        rw [W_input _ _ _ (by simp [hL]), getD_snoc]
        simp [hL]
      have h0' : (W T1 (L x ++ [false]))[n + j]?.getD false = false := by
        simpa [List.getD_eq_getElem?_getD] using h0
      rcases hv with rfl | rfl <;> simp [val, GateOp.eval, h0']
    rw [hvk] at hz
    have s1 := indK (fun i => i = n + j) T1 (L x ++ [e x]) (L x ++ [false]) (by simp)
      (by rintro i rfl; simp [hL]) (fun i hi => by
        rw [getD_snoc, getD_snoc, hL]
        split_ifs
        · rfl
        · rfl)
      (fun t ht i hi => nR1 t ht i hi)
    have s2 := indK (fun i => i = n + j) T2 (W T1 (L x ++ [e x]) ++ [false])
      (W T1 (L x ++ [false]) ++ [false])
      (by simp [hA0, hA1]) (by rintro i rfl; simp [hA1]; omega)
      (fun i hi => by
        rw [getD_snoc, getD_snoc, hA0, hA1]
        split_ifs
        · exact s1 i hi
        · rfl
        · rfl)
      (fun t ht i hi => nR2 t ht i hi) C.output hout
    show (W T2 (W (pre ++ gj :: T1) (List.ofFn x) ++ [false])).getD C.output false = false
    rw [W_mid]
    exact s2.trans hz
  · exfalso
    obtain ⟨cK,hcK⟩ := constRead gk (hFT gk hgkC).1 (hFT gk hgkC).2 (n + j) hread good
    let M : X n → List Bool := fun x => W T1 (L x ++ [true])
    have hM : ∀ x, (M x).length = n + j + 1 + T1.length := fun x => by simp [M, W_length, hL]
    have hMe : ∀ x, (M x).getD (n + j) false = true := fun x => by
      show (W T1 (L x ++ [true])).getD (n + j) false = true
      rw [W_input _ _ _ (by simp [hL]), getD_snoc]
      simp [hL]
    have hWT : ∀ x, W T (L x ++ [true]) = W T2 (M x ++ [cK]) := fun x => by
      rw [hT, W_mid, hcK _ (hMe x)]
    have FT1 : FanInTwo ⟨T1,0⟩ := fun t ht => FT_T t (by rw [hT]; simp; tauto)
    have FT2 : FanInTwo ⟨T2,0⟩ := fun t ht => FT_T t (by rw [hT]; simp; tauto)
    have nR1 := noRead T1 (n + j) c1
    have nR2 := noRead T2 (n + j) c2
    have hTl : T.length = T1.length + 1 + T2.length := by rw [hT]; simp; omega
    by_cases hoK : C.output = n + j + 1 + T1.length
    · have hG : ∀ x, Fo x true = cK := fun x => by
        show (W T (L x ++ [true])).getD C.output false = cK
        rw [hWT, hoK, W_input _ _ _ (by simp [hM]), getD_snoc]
        simp [hM]
      cases cK
      · exact notFalse fun x => by rw [hfac x, hG]; simp
      · have ef : e = f := funext fun x => by rw [hfac x, hG]; simp
        have d : Der (initial n) e (j + 1) := derR (stage0 (fun U => e ∈ U) (fun U0 _ _ he => he))
        rw [ef] at d
        exact small _ (by omega) d
    · let qK : Gate → Bool := fun t => (active t).contains (n + j + 1 + T1.length)
      by_cases hmK : T2.countP qK = 0
      · have nRK := noRead T2 _ hmK
        apply notFalse
        intro x
        have s1 := indK (fun i => i = n + j) T1 (L x ++ [true]) (L x ++ [false]) (by simp)
          (by rintro i rfl; simp [hL]) (fun i hi => by
            rw [getD_snoc, getD_snoc, hL]
            split_ifs
            · rfl
            · rfl)
          (fun t ht i hi => nR1 t ht i hi)
        have hM0 : (W T1 (L x ++ [false])).length = n + j + 1 + T1.length := by simp [W_length, hL]
        have s2 := indK (fun i => i = n + j ∨ i = n + j + 1 + T1.length) T2
          (M x ++ [val gk (M x)])
          (W T1 (L x ++ [false]) ++ [val gk (W T1 (L x ++ [false]))])
          (by simp [hM, hM0])
          (by
            rintro i (rfl | rfl)
            · simp [hM]; omega
            · simp [hM])
          (fun i hi => by
            rw [getD_snoc, getD_snoc, hM, hM0]
            split_ifs with h1 h2
            · exact s1 i (fun e => hi (Or.inl e))
            · exact (hi (Or.inr h2)).elim
            · rfl)
          (fun t ht i hi => by
            rintro (rfl | rfl)
            · exact nR2 t ht _ hi rfl
            · exact nRK t ht _ hi rfl)
          C.output (by
            rintro (h | h)
            · exact hout h
            · exact hoK h)
        rw [hfac x]
        show (e x && (W T (L x ++ [true])).getD C.output false) = false
        rw [hT, W_mid]
        show (e x && (W T2 (M x ++ [val gk (M x)])).getD C.output false) = false
        rw [s2]
        have hz := hzero x
        simp only [Fo] at hz
        rw [hT, W_mid] at hz
        rw [hz]
        simp
      · have hle2 := List.countP_le_length (p := qK) (l := T2)
        have hc1 : T1.length - T1.countP qe = T1.length := by omega
        refine engine (T1.length + (T2.length - T2.countP qK)) (by omega) (fun U0 cU wU eU => ?_)
        apply compR
        have r1 := stageK (fun i => i = n + j) qe qeH T1 FT1 L (n + j) hL true U0
          (fun U => Rch U (fun U' => e ∈ U' ∧ (fun x => Fo x true) ∈ U') (T2.length - T2.countP qK))
          cU wU (by rintro i rfl; exact Or.inl rfl)
          (fun U hU hwU =>
            stageK (fun i => i = n + j ∨ i = n + j + 1 + T1.length) qK
              (fun t ht => ⟨_,by simpa [qK] using ht,Or.inr rfl⟩)
              T2 FT2 M (n + j + 1 + T1.length) hM cK U _ (fun b => hU (cU b)) hwU
              (by
                rintro i (rfl | rfl)
                · exact Or.inr ⟨by omega,true,funext fun x => hMe x⟩
                · exact Or.inl rfl)
              (fun U' hU' hwU' => ⟨hU' (hU eU),by
                convert hwU' C.output using 1
                funext x
                show (W T (L x ++ [true])).getD C.output false = _
                rw [hWT]
                rfl⟩))
        rw [hc1] at r1
        exact r1

theorem stepIn {n : ℕ} (f : F n) (C : Circuit) (ncf : ∃ x x', f x ≠ f x')
    (hmin : IsMinimalCircuit n C) (hfun : circuitFun n C = f) (y : Fin n)
    (hz : ∀ x : X n, f (Function.update x y false) = false)
    (hny : (∀ x : X n, f x = x y) → False) :
    C.gates.zipIdx.countP (fun p : Gate × ℕ => decide (y.val < n + p.2) &&
      (active p.1).contains y.val) = 1 ∧
    ∃ T1 gk T2 v, C.gates = T1 ++ gk :: T2 ∧
      (gk = ⟨GateOp.and,[y.val,v]⟩ ∨ gk = ⟨GateOp.and,[v,y.val]⟩) ∧
      ∀ x : X n, (W T2 (W T1 (List.ofFn x) ++ [false])).getD C.output false = false := by
  have hev : ∀ x : X n, (W C.gates (List.ofFn x)).getD C.output false = f x :=
    fun x => congrFun hfun x
  have notFalse : (∀ x, f x = false) → False := fun h => constFalse ncf h
  have consts : ∀ b : Bool, (fun _ : X n => b) ∈ initial n := fun b => Or.inl ⟨b,rfl⟩
  have hFT : ∀ t ∈ C.gates, t.op ∈ ({GateOp.and, .or, .not} : Set GateOp) ∧ t.inputs.length ≤ 2 :=
    fun t ht => hmin.1 t ht
  have hfac : ∀ x, f x = (x y && f (Function.update x y true)) := by
    intro x
    cases hx : x y
    · have e : Function.update x y false = x := by rw [← hx]; exact Function.update_eq_self y x
      have h := hz x
      rw [e] at h
      simp [h]
    · have e : Function.update x y true = x := by rw [← hx]; exact Function.update_eq_self y x
      simp [e]
  have houty : C.output ≠ y.val := by
    intro ho
    apply hny
    intro x
    rw [← hev x, ho, W_input _ _ _ (by simp), ofFn_getD]
    simp
  have engine : ∀ k2, k2 + 1 < C.gates.length →
      Rch (initial n) (fun U => (fun x => f (Function.update x y true)) ∈ U) k2 → False := by
    intro k2 hk hR
    have d := appendOp (derR hR) true (a := fun x : X n => x y) (Or.inr ⟨y,rfl⟩)
    have ef : bin true (fun x : X n => x y) (fun x => f (Function.update x y true)) = f := by
      funext x
      rw [hfac x]
      simp [bin]
    rw [ef] at d
    exact small f C ncf hmin hfun _ hk d
  let qy : Gate → Bool := fun t => (active t).contains y.val
  have qyH : ∀ t, qy t = true → ∃ i ∈ active t, i = y.val :=
    fun t ht => ⟨y.val,by simpa [qy] using ht,rfl⟩
  have wy : ∀ i, atWire (fun x : X n => List.ofFn (Function.update x y true)) i ∈ initial n := by
    intro i
    by_cases hi : i < n
    · by_cases hiy : (⟨i,hi⟩ : Fin n) = y
      · exact Or.inl ⟨true,funext fun x => by simp [atWire, hi, hiy]⟩
      · exact Or.inr ⟨⟨i,hi⟩,funext fun x => by simp [atWire, hi, Function.update_of_ne hiy]⟩
    · exact Or.inl ⟨false,funext fun x => by simp [atWire, hi]⟩
  have ky : ∀ i, i = y.val → i < n ∧ ∃ b : Bool,
      atWire (fun x : X n => List.ofFn (Function.update x y true)) i = fun _ => b := by
    rintro i rfl
    exact ⟨y.2,true,funext fun x => by simp [atWire]⟩
  have hcount := countSplit (fun i => decide (y.val < n + i)) qy [] C.gates (by simp)
    (by intro i _; have := y.2; simp; omega)
  rw [List.nil_append] at hcount
  have hle := List.countP_le_length (p := qy) (l := C.gates)
  have hm2 : C.gates.countP qy < 2 := by
    by_contra hc2
    refine engine (C.gates.length - C.gates.countP qy) (by omega) ?_
    exact simK (α := X n) (fun i => i = y.val) qy qyH C.gates (fun t ht => hmin.1 t ht)
      (fun x => List.ofFn (Function.update x y true)) n (by simp) (initial n) _ consts wy ky
      (fun U _ hU => by
        convert hU C.output using 1
        funext x
        exact (hev _).symm)
  have indy : ∀ (gs : List Gate) (x : X n) (b : Bool), gs.countP qy = 0 → ∀ i, i ≠ y.val →
      (W gs (List.ofFn (Function.update x y b))).getD i false = (W gs (List.ofFn x)).getD i false := by
    intro gs x b h0 i hi
    exact indK (fun i => i = y.val) gs _ _ (by simp) (by rintro i rfl; simp)
      (fun i hi => upd x y b i hi) (fun t ht i hi => noRead gs y.val h0 t ht i hi) i hi
  have hm0 : C.gates.countP qy ≠ 0 := by
    intro h0
    apply notFalse
    intro x
    rw [← hev x, ← indy C.gates x false h0 C.output houty, hev]
    exact hz x
  have hm1 : C.gates.countP qy = 1 := by omega
  obtain ⟨T1,gk,T2,hT,hk,c1,c2⟩ := split1 qy C.gates hm1
  have hgkC : gk ∈ C.gates := by rw [hT]; simp
  have hread : y.val ∈ active gk := by simpa [qy] using hk
  have hlenC : C.gates.length = T1.length + 1 + T2.length := by rw [hT]; simp; omega
  by_cases good : ∃ v, gk = ⟨GateOp.and,[y.val,v]⟩ ∨ gk = ⟨GateOp.and,[v,y.val]⟩
  · obtain ⟨v,hv⟩ := good
    refine ⟨hcount.trans hm1,T1,gk,T2,v,hT,hv,?_⟩
    intro x
    have h1 := hev (Function.update x y false)
    rw [hz, hT, W_mid] at h1
    have hvk : val gk (W T1 (List.ofFn (Function.update x y false))) = false := by
      have h0 : (W T1 (List.ofFn (Function.update x y false))).getD y.val false = false := by
        rw [W_input _ _ _ (by simp), ofFn_getD]
        simp
      have h0' : (W T1 (List.ofFn (Function.update x y false)))[y.val]?.getD false = false := by
        simpa [List.getD_eq_getElem?_getD] using h0
      rcases hv with rfl | rfl <;> simp [val, GateOp.eval, h0']
    rw [hvk] at h1
    have s2 := indK (fun i => i = y.val) T2 (W T1 (List.ofFn x) ++ [false])
      (W T1 (List.ofFn (Function.update x y false)) ++ [false])
      (by simp [W_length]) (by rintro i rfl; have := y.2; simp [W_length]; omega)
      (fun i hi => by
        rw [getD_snoc, getD_snoc, W_length, W_length]
        simp only [List.length_ofFn]
        split_ifs
        · exact (indy T1 x false c1 i hi).symm
        · rfl
        · rfl)
      (fun t ht i hi => noRead T2 y.val c2 t ht i hi) C.output houty
    exact s2.trans h1
  · exfalso
    obtain ⟨cK,hcK⟩ := constRead gk (hFT gk hgkC).1 (hFT gk hgkC).2 y.val hread good
    let M : X n → List Bool := fun x => W T1 (List.ofFn (Function.update x y true))
    have hM : ∀ x, (M x).length = n + T1.length := fun x => by simp [M, W_length]
    have hMe : ∀ x, (M x).getD y.val false = true := fun x => by
      show (W T1 (List.ofFn (Function.update x y true))).getD y.val false = true
      rw [W_input _ _ _ (by simp), ofFn_getD]
      simp
    have hWT : ∀ x, W C.gates (List.ofFn (Function.update x y true)) = W T2 (M x ++ [cK]) :=
      fun x => by rw [hT, W_mid, hcK _ (hMe x)]
    have FT1 : FanInTwo ⟨T1,0⟩ := fun t ht => hFT t (by rw [hT]; simp; tauto)
    have FT2 : FanInTwo ⟨T2,0⟩ := fun t ht => hFT t (by rw [hT]; simp; tauto)
    by_cases hoK : C.output = n + T1.length
    · have hG : ∀ x, f (Function.update x y true) = cK := fun x => by
        rw [← hev, hWT, hoK, W_input _ _ _ (by simp [hM]), getD_snoc]
        simp [hM]
      cases cK
      · exact notFalse fun x => by rw [hfac x, hG]; simp
      · exact hny fun x => by rw [hfac x, hG]; simp
    · let qK : Gate → Bool := fun t => (active t).contains (n + T1.length)
      by_cases hmK : T2.countP qK = 0
      · have nRK := noRead T2 _ hmK
        apply notFalse
        intro x
        have h1 := hev (Function.update x y false)
        rw [hz, hT, W_mid] at h1
        have h2 := hev (Function.update x y true)
        rw [hT, W_mid] at h2
        have s1 : ∀ i, i ≠ y.val →
            (W T1 (List.ofFn (Function.update x y true))).getD i false =
              (W T1 (List.ofFn (Function.update x y false))).getD i false :=
          fun i hi => (indy T1 x true c1 i hi).trans (indy T1 x false c1 i hi).symm
        have s2 := indK (fun i => i = y.val ∨ i = n + T1.length) T2
          (W T1 (List.ofFn (Function.update x y true)) ++
            [val gk (W T1 (List.ofFn (Function.update x y true)))])
          (W T1 (List.ofFn (Function.update x y false)) ++
            [val gk (W T1 (List.ofFn (Function.update x y false)))])
          (by simp [W_length])
          (by
            rintro i (rfl | rfl)
            · have := y.2
              simp [W_length]
              omega
            · simp [W_length])
          (fun i hi => by
            rw [getD_snoc, getD_snoc, W_length, W_length]
            simp only [List.length_ofFn]
            split_ifs with h1 h2
            · exact s1 i (fun e => hi (Or.inl e))
            · exact (hi (Or.inr h2)).elim
            · rfl)
          (fun t ht i hi => by
            rintro (rfl | rfl)
            · exact noRead T2 y.val c2 t ht _ hi rfl
            · exact nRK t ht _ hi rfl)
          C.output (by
            rintro (h | h)
            · exact houty h
            · exact hoK h)
        rw [hfac x, ← h2, s2, h1]
        simp
      · have hle2 := List.countP_le_length (p := qK) (l := T2)
        refine engine (T1.length + (T2.length - T2.countP qK)) (by omega) ?_
        apply compR
        have r1 := simK (α := X n) (fun i => i = y.val) qy qyH T1 FT1
          (fun x => List.ofFn (Function.update x y true)) n (by simp) (initial n)
          (fun U => Rch U (fun U' => (fun x => f (Function.update x y true)) ∈ U')
            (T2.length - T2.countP qK))
          consts wy ky
          (fun U hU hwU =>
            stageK (fun i => i = y.val ∨ i = n + T1.length) qK
              (fun t ht => ⟨_,by simpa [qK] using ht,Or.inr rfl⟩)
              T2 FT2 M (n + T1.length) hM cK U _ (fun b => hU (consts b)) hwU
              (by
                rintro i (rfl | rfl)
                · exact Or.inr ⟨by have := y.2; omega,true,funext fun x => hMe x⟩
                · exact Or.inl rfl)
              (fun U' _ hwU' => by
                convert hwU' C.output using 1
                funext x
                show f (Function.update x y true) = _
                rw [← hev, hWT]
                rfl))
        have hc1 : T1.length - T1.countP qy = T1.length := by omega
        rw [hc1] at r1
        exact r1

theorem andFacts {n : ℕ} (f : F n) (C : Circuit) (ncf : ∃ x x', f x ≠ f x')
    (hmin : IsMinimalCircuit n C) (hfun : circuitFun n C = f) (A : List Gate) (gk : Gate)
    (B : List Gate) (hs : C.gates = A ++ gk :: B) (w v : ℕ)
    (hgk : gk = ⟨GateOp.and,[w,v]⟩ ∨ gk = ⟨GateOp.and,[v,w]⟩) : v ≠ w ∧ v < n + A.length := by
  constructor
  · rintro rfl
    refine noFree f C ncf hmin hfun A gk B hs (fun U _ hw => ?_)
    convert hw v using 1
    funext x
    rcases hgk with rfl | rfl <;> simp [val, GateOp.eval, atWire]
  · by_contra hv
    refine noFree f C ncf hmin hfun A gk B hs (fun U hc _ => ?_)
    convert hc false using 1
    funext x
    have h0 : (W A (List.ofFn x))[v]?.getD false = false := by
      have := W_beyond A (List.ofFn x) v (by simp; omega)
      simpa [List.getD_eq_getElem?_getD] using this
    rcases hgk with rfl | rfl <;> simp [val, GateOp.eval, h0]

abbrev Link (n : ℕ) (C : Circuit) (w w' u : ℕ) : Prop :=
  ∃ j : ℕ, w' = n + j ∧ w < n + j ∧ u < n + j ∧ u ≠ w ∧
    (C.gates[j]? = some ⟨GateOp.and,[w,u]⟩ ∨ C.gates[j]? = some ⟨GateOp.and,[u,w]⟩) ∧
    C.gates.zipIdx.countP (fun p : Gate × ℕ => decide (w < n + p.2) && (active p.1).contains w) = 1

def pre0 (a : ℕ) (c : ℕ → ℕ) : ℕ → ℕ
  | 0 => a
  | i + 1 => c i

theorem chainFrom {n : ℕ} (f : F n) (C : Circuit) (ncf : ∃ x x', f x ≠ f x')
    (hmin : IsMinimalCircuit n C) (hfun : circuitFun n C = f) :
    ∀ (m : ℕ) (pre : List Gate) (gj : Gate) (T : List Gate), T.length = m →
    C.gates = pre ++ gj :: T →
    (∀ x : X n, (W T (W pre (List.ofFn x) ++ [false])).getD C.output false = false) →
    ∃ (k : ℕ) (c u : ℕ → ℕ), c 0 = n + pre.length ∧ c k = C.output ∧
      C.output + 1 = n + C.gates.length ∧ ∀ i < k, Link n C (c i) (c (i + 1)) (u i) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro pre gj T hm hs hz
    by_cases hout : C.output = n + pre.length
    · have hT := outLast f C ncf hmin hfun pre gj T hs hout
      have hl : C.gates.length = pre.length + 1 := by rw [hs, hT]; simp
      exact ⟨0,fun _ => n + pre.length,fun _ => 0,rfl,hout.symm,by omega,fun i hi => by omega⟩
    · obtain ⟨hc,T1,gk,T2,v,hT,hgk,hz'⟩ :=
        stepGate f C ncf hmin hfun pre gj T pre.length rfl hs hz hout
      have hs' : C.gates = (pre ++ gj :: T1) ++ gk :: T2 := by rw [hs, hT]; simp
      obtain ⟨hvw,hvl⟩ := andFacts f C ncf hmin hfun _ gk T2 hs' (n + pre.length) v hgk
      obtain ⟨k,c,u,h0,hk,hlast,hlink⟩ :=
        ih T2.length (by rw [← hm, hT]; simp; omega) (pre ++ gj :: T1) gk T2 rfl hs' hz'
      refine ⟨k + 1,pre0 (n + pre.length) c,pre0 v u,rfl,hk,hlast,?_⟩
      intro i hi
      rcases i with _ | i
      · show Link n C (n + pre.length) (c 0) v
        refine ⟨(pre ++ gj :: T1).length,h0,by simp,hvl,hvw,?_,hc⟩
        have := idx_gate hs'
        rcases hgk with rfl | rfl
        · exact Or.inl this
        · exact Or.inr this
      · show Link n C (c i) (c (i + 1)) (u i)
        exact hlink i (by omega)

theorem chainTop {n : ℕ} (f : F n) (C : Circuit) (ncf : ∃ x x', f x ≠ f x')
    (hmin : IsMinimalCircuit n C) (hfun : circuitFun n C = f) (y : Fin n)
    (hz : ∀ x : X n, f (Function.update x y false) = false)
    (hny : (∀ x : X n, f x = x y) → False) :
    ∃ (k : ℕ) (c u : ℕ → ℕ), 0 < k ∧ c 0 = y.val ∧ c k = C.output ∧
      C.output + 1 = n + C.gates.length ∧ ∀ i < k, Link n C (c i) (c (i + 1)) (u i) := by
  obtain ⟨hc,T1,gk,T2,v,hT,hgk,hz'⟩ := stepIn f C ncf hmin hfun y hz hny
  obtain ⟨hvw,hvl⟩ := andFacts f C ncf hmin hfun T1 gk T2 hT y.val v hgk
  obtain ⟨k,c,u,h0,hk,hlast,hlink⟩ := chainFrom f C ncf hmin hfun T2.length T1 gk T2 rfl hT hz'
  refine ⟨k + 1,pre0 y.val c,pre0 v u,by omega,rfl,hk,hlast,?_⟩
  intro i hi
  rcases i with _ | i
  · show Link n C y.val (c 0) v
    refine ⟨T1.length,h0,by have := y.2; omega,hvl,hvw,?_,hc⟩
    have := idx_gate hT
    rcases hgk with rfl | rfl
    · exact Or.inl this
    · exact Or.inr this
  · show Link n C (c i) (c (i + 1)) (u i)
    exact hlink i (by omega)

theorem countUnique {α : Type} (p : α → Bool) (l : List α) (h : l.countP p = 1) (a b : α)
    (ha : a ∈ l) (hb : b ∈ l) (pa : p a = true) (pb : p b = true) : a = b := by
  induction l with
  | nil => simp at ha
  | cons t l ih =>
    by_cases ht : p t = true
    · have h0 : l.countP p = 0 := by simpa [List.countP_cons, ht] using h
      have hn := List.countP_eq_zero.1 h0
      rcases List.mem_cons.1 ha with ea | ha'
      · rcases List.mem_cons.1 hb with eb | hb'
        · rw [ea, eb]
        · exact absurd pb (hn b hb')
      · exact absurd pa (hn a ha')
    · have h1 : l.countP p = 1 := by simpa [List.countP_cons, ht] using h
      rcases List.mem_cons.1 ha with ea | ha'
      · exact absurd (ea ▸ pa) ht
      · rcases List.mem_cons.1 hb with eb | hb'
        · exact absurd (eb ▸ pb) ht
        · exact ih h1 ha' hb'

theorem gateVal (gs : List Gate) (j : ℕ) (g : Gate) (h : gs[j]? = some g) (xs : List Bool) :
    ∃ wl : List Bool, (W gs xs).getD (xs.length + j) false = val g wl ∧
      ∀ i < xs.length + j, (W gs xs).getD i false = wl.getD i false := by
  obtain ⟨A,B,he,hl⟩ := gate_split h
  subst hl
  refine ⟨W A xs,?_,fun i hi => by rw [he, W_getD_prefix _ _ _ _ hi]⟩
  have e : gs = (A ++ [g]) ++ B := by rw [he]; simp
  rw [e, W_getD_prefix _ _ _ _ (by simp), W_last]
  rfl

theorem linkVal (gs : List Gate) (j w u d : ℕ) (xs : List Bool) (hd : xs.length = d)
    (hw : w < d + j) (hu : u < d + j)
    (h : gs[j]? = some ⟨GateOp.and,[w,u]⟩ ∨ gs[j]? = some ⟨GateOp.and,[u,w]⟩) :
    (W gs xs).getD (d + j) false = ((W gs xs).getD w false && (W gs xs).getD u false) := by
  subst hd
  rcases h with h | h
  · obtain ⟨wl,e1,e2⟩ := gateVal gs j _ h xs
    rw [e1, e2 w hw, e2 u hu]
    simp [val, GateOp.eval, List.getD_eq_getElem?_getD]
  · obtain ⟨wl,e1,e2⟩ := gateVal gs j _ h xs
    rw [e1, e2 w hw, e2 u hu]
    simp [val, GateOp.eval, List.getD_eq_getElem?_getD, Bool.and_comm]

theorem indC (κ : Nat → Prop) (gs : List Gate) (x z : List Bool) (hlen : x.length = z.length)
    (hin : ∀ i, ¬ κ i → x.getD i false = z.getD i false)
    (hg : ∀ p g, gs[p]? = some g → κ (x.length + p) ∨ ∀ i ∈ active g, i < x.length + p → ¬ κ i) :
    ∀ i, ¬ κ i → (W gs x).getD i false = (W gs z).getD i false := by
  induction gs generalizing x z with
  | nil => exact hin
  | cons g gs ih =>
    have hv : ¬ κ x.length → val g x = val g z := by
      intro hk
      rcases hg 0 g (by simp) with h | h
      · exact absurd (by simpa using h) hk
      · apply val_congr
        intro i hi
        by_cases hlt : i < x.length
        · exact hin i (h i hi (by omega))
        · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    rw [W_cons, W_cons]
    apply ih
    · simp [hlen]
    · intro i hi
      rw [getD_snoc, getD_snoc, ← hlen]
      by_cases h1 : i < x.length
      · simp only [h1, ite_true]
        exact hin i hi
      · by_cases h2 : i = x.length
        · subst h2
          simp only [Nat.lt_irrefl, ite_true, ite_false]
          exact hv hi
        · simp only [h1, h2, ite_false]
    · intro p t ht
      have e : (x ++ [val g x]).length + p = x.length + (p + 1) := by simp; omega
      rw [e]
      exact hg (p + 1) t (by simpa using ht)

theorem semantics {n : ℕ} (y : Fin n) (g : F n) (C : Circuit)
    (hy : ∀ x, g (Function.update x y (!(x y))) = g x)
    (hfun : circuitFun n C = fun x => x y && g x)
    (k : ℕ) (c u : ℕ → ℕ) (h0 : c 0 = y.val) (hk : c k = C.output)
    (hlast : C.output + 1 = n + C.gates.length)
    (hlink : ∀ i < k, Link n C (c i) (c (i + 1)) (u i)) :
    (∀ i < k, ∀ (x : X n) (b : Bool),
      (W C.gates (List.ofFn (Function.update x y b))).getD (u i) false =
        (W C.gates (List.ofFn x)).getD (u i) false) ∧
    ∀ x : X n, (g x = true ↔ ∀ i < k, (W C.gates (List.ofFn x)).getD (u i) false = true) := by
  have hev : ∀ x : X n, (W C.gates (List.ofFn x)).getD C.output false = (x y && g x) :=
    fun x => congrFun hfun x
  have hstep : ∀ i < k, c i < c (i + 1) := fun i hi => by
    obtain ⟨j,e,hlt,_⟩ := hlink i hi
    omega
  have hmono : ∀ b ≤ k, ∀ a < b, c a < c b := by
    intro b
    induction b with
    | zero => intro _ a ha; omega
    | succ b ih =>
      intro hb a ha
      have h1 := hstep b (by omega)
      by_cases e : a = b
      · rw [e]; exact h1
      · have := ih (by omega) a (by omega)
        omega
  have hval : ∀ (x : X n) (i : ℕ), i ≤ k →
      ((W C.gates (List.ofFn x)).getD (c i) false = true ↔
        x y = true ∧ ∀ m < i, (W C.gates (List.ofFn x)).getD (u m) false = true) := by
    intro x i
    induction i with
    | zero =>
      intro _
      rw [h0, W_input _ _ _ (by simp), ofFn_getD]
      simp
    | succ i ih =>
      intro hi
      obtain ⟨j,e,hlt,hult,_,hgate,_⟩ := hlink i (by omega)
      have hv := linkVal C.gates j (c i) (u i) n (List.ofFn x) (by simp) hlt hult hgate
      rw [e, hv, Bool.and_eq_true, ih (by omega)]
      constructor
      · rintro ⟨⟨h1,h2⟩,h3⟩
        refine ⟨h1,fun m hm => ?_⟩
        by_cases e : m = i
        · rw [e]; exact h3
        · exact h2 m (by omega)
      · rintro ⟨h1,h2⟩
        exact ⟨⟨h1,fun m hm => h2 m (by omega)⟩,h2 i (by omega)⟩
  have hκ : ∀ p t, C.gates[p]? = some t →
      (∃ m ≤ k, n + p = c m) ∨ ∀ i ∈ active t, i < n + p → ¬ ∃ m ≤ k, i = c m := by
    intro p t ht
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨hn1,hn2⟩ := hcon
    apply hn2
    rintro i hi hlt ⟨m,hm,e⟩
    rw [e] at hi hlt
    by_cases hmk : m = k
    · obtain ⟨A,B,he,hl⟩ := gate_split ht
      have hlen : C.gates.length = p + 1 + B.length := by rw [he]; simp; omega
      have : c m = C.output := by rw [hmk]; exact hk
      omega
    · obtain ⟨j,ej,hlt',_,_,hgate,hcnt⟩ := hlink m (by omega)
      have hmem1 : (t, p) ∈ C.gates.zipIdx := List.mem_zipIdx_iff_getElem?.2 ht
      have hmem2 : ∃ gj, (gj, j) ∈ C.gates.zipIdx ∧ c m ∈ active gj := by
        rcases hgate with h | h
        · exact ⟨_,List.mem_zipIdx_iff_getElem?.2 h,by simp [active]⟩
        · exact ⟨_,List.mem_zipIdx_iff_getElem?.2 h,by simp [active]⟩
      obtain ⟨gj,hm2,hr2⟩ := hmem2
      have := countUnique _ _ hcnt (t, p) (gj, j) hmem1 hm2 (by simp [hlt, hi]) (by simp [hlt', hr2])
      have epj : p = j := congrArg Prod.snd this
      exact hn1 ⟨m + 1,by omega,by rw [ej, epj]⟩
  have hnot : ∀ i < k, ¬ ∃ m ≤ k, u i = c m := by
    rintro i hi ⟨m,hm,e⟩
    obtain ⟨j,ej,hlt,hult,hne,hgate,hcnt⟩ := hlink i hi
    rcases Nat.lt_trichotomy m i with h | h | h
    · obtain ⟨j',ej',hlt',_,_,hgate',hcnt'⟩ := hlink m (by omega)
      have hmemj : ∃ gj, (gj, j) ∈ C.gates.zipIdx ∧ c m ∈ active gj := by
        rcases hgate with h | h
        · exact ⟨_,List.mem_zipIdx_iff_getElem?.2 h,by simp [active, e]⟩
        · exact ⟨_,List.mem_zipIdx_iff_getElem?.2 h,by simp [active, e]⟩
      have hmemj' : ∃ gj, (gj, j') ∈ C.gates.zipIdx ∧ c m ∈ active gj := by
        rcases hgate' with h | h
        · exact ⟨_,List.mem_zipIdx_iff_getElem?.2 h,by simp [active]⟩
        · exact ⟨_,List.mem_zipIdx_iff_getElem?.2 h,by simp [active]⟩
      obtain ⟨g1,a1,b1⟩ := hmemj
      obtain ⟨g2,a2,b2⟩ := hmemj'
      have hh : c m < n + j := by omega
      have := countUnique _ _ hcnt' (g1, j) (g2, j') a1 a2 (by simp [b1, hh]) (by simp [b2, hlt'])
      have ejj : j = j' := congrArg Prod.snd this
      have h1 := hmono (i + 1) (by omega) (m + 1) (by omega)
      omega
    · rw [h] at e
      exact hne e
    · have hle : c (i + 1) ≤ c m := by
        by_cases e2 : m = i + 1
        · rw [e2]
        · exact Nat.le_of_lt (hmono m hm (i + 1) (by omega))
      omega
  have hind : ∀ (x : X n) (b : Bool) (i : ℕ), (¬ ∃ m ≤ k, i = c m) →
      (W C.gates (List.ofFn (Function.update x y b))).getD i false =
        (W C.gates (List.ofFn x)).getD i false := by
    intro x b
    apply indC (fun i => ∃ m ≤ k, i = c m) C.gates _ _ (by simp)
    · intro i hi
      exact upd x y b i (fun e => hi ⟨0,by omega,by rw [h0, e]⟩)
    · intro p t ht
      have e : (List.ofFn (Function.update x y b)).length = n := by simp
      rw [e]
      exact hκ p t ht
  refine ⟨fun i hi x b => hind x b (u i) (hnot i hi),fun x => ?_⟩
  have hx1 := hev (Function.update x y true)
  rw [← hk] at hx1
  have hg1 : g (Function.update x y true) = g x := fixed hy x true
  simp only [Function.update_self, Bool.true_and, hg1] at hx1
  rw [← hx1, hval _ k (le_refl k)]
  simp only [Function.update_self, true_and]
  constructor
  · intro h i hi
    rw [← hind x true (u i) (hnot i hi)]
    exact h i hi
  · intro h i hi
    rw [hind x true (u i) (hnot i hi)]
    exact h i hi

theorem chainThm {n : ℕ} (y : Fin n) (g : F n) (C : Circuit) (nc : ∃ x x', g x ≠ g x')
    (hy : ∀ x, g (Function.update x y (!(x y))) = g x) (hmin : IsMinimalCircuit n C)
    (hfun : circuitFun n C = fun x => x y && g x) :
    ∃ (k : ℕ) (c u : ℕ → ℕ), 0 < k ∧ c 0 = y.val ∧ c k = C.output ∧
      C.output + 1 = n + C.gates.length ∧
      (∀ i : ℕ, i < k → ∃ j : ℕ, c (i + 1) = n + j ∧ c i < n + j ∧ u i < n + j ∧ u i ≠ c i ∧
        (C.gates[j]? = some ⟨GateOp.and,[c i,u i]⟩ ∨ C.gates[j]? = some ⟨GateOp.and,[u i,c i]⟩) ∧
        C.gates.zipIdx.countP (fun p : Gate × ℕ => decide (c i < n + p.2) &&
          (active p.1).contains (c i)) = 1 ∧
        ∀ (x : X n) (b : Bool), (W C.gates (List.ofFn (Function.update x y b))).getD (u i) false =
          (W C.gates (List.ofFn x)).getD (u i) false) ∧
      ∀ x : X n, (g x = true ↔ ∀ i : ℕ, i < k → (W C.gates (List.ofFn x)).getD (u i) false = true) := by
  have ncf : ∃ x x', (fun x : X n => x y && g x) x ≠ (fun x : X n => x y && g x) x' := by
    obtain ⟨⟨x1,h1⟩,_⟩ := bits nc
    exact ⟨Function.update x1 y true,Function.update x1 y false,by simp [fixed hy, h1]⟩
  have hny : (∀ x : X n, (fun x : X n => x y && g x) x = x y) → False := by
    intro h
    obtain ⟨_,⟨x0,h0⟩⟩ := bits nc
    have := h (Function.update x0 y true)
    simp [fixed hy, h0] at this
  obtain ⟨k,c,u,hk0,h0,hk,hlast,hlink⟩ :=
    chainTop (fun x : X n => x y && g x) C ncf hmin hfun y (fun x => by simp) hny
  obtain ⟨s1,s2⟩ := semantics y g C hy hfun k c u h0 hk hlast hlink
  refine ⟨k,c,u,hk0,h0,hk,hlast,fun i hi => ?_,s2⟩
  obtain ⟨j,e,hlt,hult,hne,hgate,hcnt⟩ := hlink i hi
  exact ⟨j,e,hlt,hult,hne,hgate,hcnt,s1 i hi⟩

theorem linkMono {n : ℕ} {C : Circuit} {k : ℕ} {c u : ℕ → ℕ}
    (hlink : ∀ i < k, Link n C (c i) (c (i + 1)) (u i)) : ∀ b ≤ k, ∀ a < b, c a < c b := by
  have hstep : ∀ i < k, c i < c (i + 1) := fun i hi => by
    obtain ⟨j,e,hlt,_⟩ := hlink i hi
    omega
  intro b
  induction b with
  | zero => intro _ a ha; omega
  | succ b ih =>
    intro hb a ha
    have h1 := hstep b (by omega)
    by_cases e : a = b
    · rw [e]; exact h1
    · have := ih (by omega) a (by omega)
      omega

theorem linkNotSide {n : ℕ} {C : Circuit} {k : ℕ} {c u : ℕ → ℕ}
    (hlink : ∀ i < k, Link n C (c i) (c (i + 1)) (u i)) : ∀ i < k, ¬ ∃ m ≤ k, u i = c m := by
  have hmono := linkMono hlink
  rintro i hi ⟨m,hm,e⟩
  obtain ⟨j,ej,hlt,hult,hne,hgate,hcnt⟩ := hlink i hi
  rcases Nat.lt_trichotomy m i with h | h | h
  · obtain ⟨j',ej',hlt',_,_,hgate',hcnt'⟩ := hlink m (by omega)
    have hmemj : ∃ gj, (gj, j) ∈ C.gates.zipIdx ∧ c m ∈ active gj := by
      rcases hgate with h | h
      · exact ⟨_,List.mem_zipIdx_iff_getElem?.2 h,by simp [active, e]⟩
      · exact ⟨_,List.mem_zipIdx_iff_getElem?.2 h,by simp [active, e]⟩
    have hmemj' : ∃ gj, (gj, j') ∈ C.gates.zipIdx ∧ c m ∈ active gj := by
      rcases hgate' with h | h
      · exact ⟨_,List.mem_zipIdx_iff_getElem?.2 h,by simp [active]⟩
      · exact ⟨_,List.mem_zipIdx_iff_getElem?.2 h,by simp [active]⟩
    obtain ⟨g1,a1,b1⟩ := hmemj
    obtain ⟨g2,a2,b2⟩ := hmemj'
    have hh : c m < n + j := by omega
    have := countUnique _ _ hcnt' (g1, j) (g2, j') a1 a2 (by simp [b1, hh]) (by simp [b2, hlt'])
    have ejj : j = j' := congrArg Prod.snd this
    have h1 := hmono (i + 1) (by omega) (m + 1) (by omega)
    omega
  · rw [h] at e
    exact hne e
  · have hle : c (i + 1) ≤ c m := by
      by_cases e2 : m = i + 1
      · rw [e2]
      · exact Nat.le_of_lt (hmono m hm (i + 1) (by omega))
    omega

theorem noForward {N : ℕ} (f : F N) (C : Circuit) (ncf : ∃ x x', f x ≠ f x')
    (hmin : IsMinimalCircuit N C) (hfun : circuitFun N C = f) (j : ℕ) (g : Gate)
    (hg : C.gates[j]? = some g) (i : ℕ) (hi : i ∈ active g) : i < N + j := by
  by_contra hlt
  obtain ⟨A,B,he,hl⟩ := gate_split hg
  subst hl
  have hFT := hmin.1 g (by rw [he]; simp)
  refine noFree f C ncf hmin hfun A g B he (fun U hc hw => ?_)
  exact red (fun x : X N => W A (List.ofFn x)) U hc hw g hFT.1 hFT.2 i hi false
    (funext fun x => W_beyond A (List.ofFn x) i (by simp; omega))

theorem rdActive (g : Gate) (a : ℕ) :
    ((g.op = GateOp.not ∧ g.inputs.head? = some a) ∨ (g.op ≠ GateOp.not ∧ a ∈ g.inputs)) ↔
      a ∈ active g := by
  obtain ⟨op,ins⟩ := g
  cases op
  · simp [active]
  · simp [active]
  · cases ins with
    | nil => simp [active]
    | cons b l => simp [active, eq_comm]
  · simp [active]
  · simp [active]

theorem getOf {α : Type} (l : List α) (j : ℕ) (G : α) (hG : l[j]? = some G) (h : j < l.length) :
    l.get ⟨j,h⟩ = G := by
  rw [List.getElem?_eq_getElem h] at hG
  exact Option.some.inj hG

theorem ltOf {α : Type} (l : List α) (j : ℕ) (G : α) (hG : l[j]? = some G) : j < l.length := by
  by_contra h
  rw [List.getElem?_eq_none (by omega)] at hG
  cases hG

theorem core : ∀ (n : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) (H : (Fin n → Bool) → Bool), PEqualNP.MetaComplexity.IsMinimalCircuit (n + 1) C → (∃ y y' : Fin n → Bool, H y ≠ H y') → (∀ x : Fin (n + 1) → Bool, PEqualNP.MetaComplexity.circuitFun (n + 1) C x = (x (Fin.last n) && H (fun i : Fin n => x i.castSucc))) → ∃ (k : ℕ) (c : Fin (k + 1) → Fin C.gates.length), StrictMono c ∧ (c (Fin.last k)).val + 1 = C.gates.length ∧ C.output = n + 1 + (c (Fin.last k)).val ∧ (∀ i : Fin (k + 1), (C.gates.get (c i)).op = PEqualNP.CircuitLowerBounds.GateOp.and ∧ (C.gates.get (c i)).inputs.length = 2) ∧ n ∈ (C.gates.get (c 0)).inputs ∧ (∀ i : Fin k, n + 1 + (c i.castSucc).val ∈ (C.gates.get (c i.succ)).inputs) ∧ (∀ j : Fin C.gates.length, ((C.gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not ∧ (C.gates.get j).inputs.head? = some n ∨ (C.gates.get j).op ≠ PEqualNP.CircuitLowerBounds.GateOp.not ∧ n ∈ (C.gates.get j).inputs) → j = c 0) ∧ (∀ (i : Fin k) (j : Fin C.gates.length), ((C.gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not ∧ (C.gates.get j).inputs.head? = some (n + 1 + (c i.castSucc).val) ∨ (C.gates.get j).op ≠ PEqualNP.CircuitLowerBounds.GateOp.not ∧ (n + 1 + (c i.castSucc).val) ∈ (C.gates.get j).inputs) → j = c i.succ) ∧ (∀ j : Fin C.gates.length, Relation.TransGen (fun a b : ℕ => ∃ j : Fin C.gates.length, b = n + 1 + j.val ∧ ((C.gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not ∧ (C.gates.get j).inputs.head? = some a ∨ (C.gates.get j).op ≠ PEqualNP.CircuitLowerBounds.GateOp.not ∧ a ∈ (C.gates.get j).inputs)) n (n + 1 + j.val) ↔ ∃ i : Fin (k + 1), c i = j) ∧ (∃ w ∈ (C.gates.get (c 0)).inputs, w ≠ n ∧ w < n + 1 + (c 0).val ∧ ¬ Relation.TransGen (fun a b : ℕ => ∃ j : Fin C.gates.length, b = n + 1 + j.val ∧ ((C.gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not ∧ (C.gates.get j).inputs.head? = some a ∨ (C.gates.get j).op ≠ PEqualNP.CircuitLowerBounds.GateOp.not ∧ a ∈ (C.gates.get j).inputs)) n w) ∧ (∀ i : Fin k, ∃ w ∈ (C.gates.get (c i.succ)).inputs, w ≠ n + 1 + (c i.castSucc).val ∧ w ≠ n ∧ w < n + 1 + (c i.succ).val ∧ ¬ Relation.TransGen (fun a b : ℕ => ∃ j : Fin C.gates.length, b = n + 1 + j.val ∧ ((C.gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not ∧ (C.gates.get j).inputs.head? = some a ∨ (C.gates.get j).op ≠ PEqualNP.CircuitLowerBounds.GateOp.not ∧ a ∈ (C.gates.get j).inputs)) n w) := by
  intro n C H hmin hH hfn
  have nc : ∃ x x', (fun x : X (n + 1) => H (fun i : Fin n => x i.castSucc)) x ≠
      (fun x : X (n + 1) => H (fun i : Fin n => x i.castSucc)) x' := by
    obtain ⟨y,y',h⟩ := hH
    refine ⟨Fin.snoc y false,Fin.snoc y' false,?_⟩
    simpa using h
  have hy : ∀ x : X (n + 1), (fun x : X (n + 1) => H (fun i : Fin n => x i.castSucc))
      (Function.update x (Fin.last n) (!(x (Fin.last n)))) =
      (fun x : X (n + 1) => H (fun i : Fin n => x i.castSucc)) x := by
    intro x
    show H _ = H _
    congr 1
    funext i
    exact Function.update_of_ne (Fin.castSucc_lt_last i).ne _ _
  have hfun : circuitFun (n + 1) C =
      fun x : X (n + 1) => x (Fin.last n) && H (fun i : Fin n => x i.castSucc) := funext hfn
  obtain ⟨⟨x1,h1⟩,⟨x0,hx0⟩⟩ := bits nc
  have ncf : ∃ x x', (fun x : X (n + 1) => x (Fin.last n) && H (fun i : Fin n => x i.castSucc)) x ≠
      (fun x : X (n + 1) => x (Fin.last n) && H (fun i : Fin n => x i.castSucc)) x' := by
    refine ⟨Function.update x1 (Fin.last n) true,Function.update x1 (Fin.last n) false,?_⟩
    have := fixed (g := fun x : X (n + 1) => H (fun i : Fin n => x i.castSucc)) (p := Fin.last n) hy x1 true
    beta_reduce at this
    simp [h1]
  have hny : (∀ x : X (n + 1), (fun x : X (n + 1) => x (Fin.last n) &&
      H (fun i : Fin n => x i.castSucc)) x = x (Fin.last n)) → False := by
    intro h
    have h2 := h (Function.update x0 (Fin.last n) true)
    have := fixed (g := fun x : X (n + 1) => H (fun i : Fin n => x i.castSucc)) (p := Fin.last n) hy x0 true
    beta_reduce at this
    simp [hx0] at h2
  obtain ⟨k',c',u',hk0,h0,hk,hlast,hlink⟩ :=
    chainTop (fun x : X (n + 1) => x (Fin.last n) && H (fun i : Fin n => x i.castSucc)) C ncf hmin hfun
      (Fin.last n) (fun x => by simp) hny
  obtain ⟨k,rfl⟩ : ∃ k, k' = k + 1 := ⟨k' - 1,by omega⟩
  have h0' : c' 0 = n := by simpa using h0
  have hmono := linkMono hlink
  have hside := linkNotSide hlink
  -- the gate of chain step m
  have hgate : ∀ m, m < k + 1 → ∃ j G, c' (m + 1) = n + 1 + j ∧ j < C.gates.length ∧
      C.gates[j]? = some G ∧ (G = ⟨GateOp.and,[c' m,u' m]⟩ ∨ G = ⟨GateOp.and,[u' m,c' m]⟩) ∧
      c' m < n + 1 + j ∧ u' m < n + 1 + j ∧ u' m ≠ c' m ∧
      C.gates.zipIdx.countP (fun p : Gate × ℕ => decide (c' m < n + 1 + p.2) &&
        (active p.1).contains (c' m)) = 1 := by
    intro m hm
    obtain ⟨j,e,hlt,hult,hne,hg,hcnt⟩ := hlink m hm
    rcases hg with hg | hg
    · exact ⟨j,_,e,ltOf _ _ _ hg,hg,Or.inl rfl,hlt,hult,hne,hcnt⟩
    · exact ⟨j,_,e,ltOf _ _ _ hg,hg,Or.inr rfl,hlt,hult,hne,hcnt⟩
  have hjlt : ∀ m, m < k + 1 → c' (m + 1) - (n + 1) < C.gates.length := by
    intro m hm
    obtain ⟨j,G,e,hj,_⟩ := hgate m hm
    omega
  let cc : Fin (k + 1) → Fin C.gates.length := fun i => ⟨c' (i.val + 1) - (n + 1),hjlt i.val i.2⟩
  have hcc : ∀ m (hm : m < k + 1), c' (m + 1) = n + 1 + (cc ⟨m,hm⟩).val := by
    intro m hm
    obtain ⟨j,G,e,hj,_⟩ := hgate m hm
    show c' (m + 1) = n + 1 + (c' (m + 1) - (n + 1))
    omega
  have hG : ∀ m (hm : m < k + 1), (C.gates.get (cc ⟨m,hm⟩) = ⟨GateOp.and,[c' m,u' m]⟩ ∨
      C.gates.get (cc ⟨m,hm⟩) = ⟨GateOp.and,[u' m,c' m]⟩) := by
    intro m hm
    obtain ⟨j,G,e,hj,hg,hor,_⟩ := hgate m hm
    have ej : (cc ⟨m,hm⟩).val = j := by
      show c' (m + 1) - (n + 1) = j
      omega
    have hg' : C.gates[(cc ⟨m,hm⟩).val]? = some G := by rw [ej]; exact hg
    have := getOf C.gates _ G hg' (cc ⟨m,hm⟩).2
    rcases hor with rfl | rfl
    · exact Or.inl this
    · exact Or.inr this
  have hlastc : (cc ⟨k,by omega⟩).val + 1 = C.gates.length := by
    have := hcc k (by omega)
    omega
  have fwdRead : ∀ (j : Fin C.gates.length) (a : ℕ), a ∈ active (C.gates.get j) → a < n + 1 + j.val :=
    fun j a ha => noForward _ C ncf hmin hfun j.val (C.gates.get j)
      (List.getElem?_eq_getElem j.2) a ha
  have rdU : ∀ (m : ℕ) (hm : m < k + 1) (j : Fin C.gates.length),
      ((C.gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not ∧ (C.gates.get j).inputs.head? = some (c' m) ∨ (C.gates.get j).op ≠ PEqualNP.CircuitLowerBounds.GateOp.not ∧ (c' m) ∈ (C.gates.get j).inputs) → j = cc ⟨m,hm⟩ := by
    intro m hm j hr
    have ha := (rdActive (C.gates.get j) (c' m)).1 hr
    have hlt := fwdRead j _ ha
    obtain ⟨j0,G,e,hj,hg,hor,hlt0,_,_,hcnt⟩ := hgate m hm
    have m1 : (C.gates.get j, j.val) ∈ C.gates.zipIdx :=
      List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem j.2)
    have m2 : (G, j0) ∈ C.gates.zipIdx := List.mem_zipIdx_iff_getElem?.2 hg
    have r2 : c' m ∈ active G := by rcases hor with rfl | rfl <;> simp [active]
    have := countUnique _ _ hcnt (C.gates.get j, j.val) (G, j0) m1 m2 (by simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem]; exact ⟨hlt,ha⟩)
      (by simp [hlt0, r2])
    have ej : j.val = j0 := congrArg Prod.snd this
    apply Fin.ext
    show j.val = c' (m + 1) - (n + 1)
    omega
  have fwd : ∀ b, Relation.TransGen (fun a b : ℕ => ∃ j : Fin C.gates.length, b = n + 1 + j.val ∧ ((C.gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not ∧ (C.gates.get j).inputs.head? = some a ∨ (C.gates.get j).op ≠ PEqualNP.CircuitLowerBounds.GateOp.not ∧ a ∈ (C.gates.get j).inputs)) n b → ∃ i : Fin (k + 1), b = n + 1 + (cc i).val := by
    intro b hb
    induction hb with
    | single h =>
      obtain ⟨j,rfl,hr⟩ := h
      rw [← h0'] at hr
      exact ⟨⟨0,by omega⟩,by rw [rdU 0 (by omega) j hr]⟩
    | tail _ h ih =>
      obtain ⟨i,rfl⟩ := ih
      obtain ⟨j,rfl,hr⟩ := h
      by_cases hi : i.val + 1 < k + 1
      · rw [← hcc i.val i.2] at hr
        exact ⟨⟨i.val + 1,hi⟩,by rw [rdU (i.val + 1) hi j hr]⟩
      · exfalso
        have ha := (rdActive (C.gates.get j) _).1 hr
        have hlt := fwdRead j _ ha
        have ei : i = ⟨k,by omega⟩ := Fin.ext (by have := i.2; show i.val = k; omega)
        rw [ei] at hlt
        have := j.2
        omega
  have bwd : ∀ m (hm : m < k + 1), Relation.TransGen (fun a b : ℕ => ∃ j : Fin C.gates.length, b = n + 1 + j.val ∧ ((C.gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not ∧ (C.gates.get j).inputs.head? = some a ∨ (C.gates.get j).op ≠ PEqualNP.CircuitLowerBounds.GateOp.not ∧ a ∈ (C.gates.get j).inputs)) n (n + 1 + (cc ⟨m,hm⟩).val) := by
    intro m
    induction m with
    | zero =>
      intro hm
      refine Relation.TransGen.single ⟨cc ⟨0,hm⟩,rfl,Or.inr ?_⟩
      rcases hG 0 hm with e | e <;> rw [e] <;> simp [h0']
    | succ m ih =>
      intro hm
      refine Relation.TransGen.tail (ih (by omega)) ⟨cc ⟨m + 1,hm⟩,rfl,Or.inr ?_⟩
      have := hcc m (by omega)
      rcases hG (m + 1) hm with e | e <;> rw [e] <;> simp [this]
  refine ⟨k,cc,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro a b hab
    have hab' : a.val < b.val := hab
    have := hmono (b.val + 1) (by have := b.2; omega) (a.val + 1) (by omega)
    have ea := hcc a.val a.2
    have eb := hcc b.val b.2
    show (cc a).val < (cc b).val
    have e1 : cc a = cc ⟨a.val,a.2⟩ := rfl
    have e2 : cc b = cc ⟨b.val,b.2⟩ := rfl
    rw [e1, e2]
    omega
  · exact hlastc
  · have := hcc k (by omega)
    have e : (Fin.last k : Fin (k + 1)) = ⟨k,by omega⟩ := rfl
    rw [e]
    omega
  · intro i
    rcases hG i.val i.2 with e | e
    · have e' : C.gates.get (cc i) = _ := e
      rw [e']
      exact ⟨rfl,rfl⟩
    · have e' : C.gates.get (cc i) = _ := e
      rw [e']
      exact ⟨rfl,rfl⟩
  · rcases hG 0 (by omega) with e | e
    · have e' : C.gates.get (cc 0) = _ := e
      rw [e']
      simp [h0']
    · have e' : C.gates.get (cc 0) = _ := e
      rw [e']
      simp [h0']
  · intro i
    have hc1 := hcc i.val (by have := i.2; omega)
    rcases hG (i.val + 1) (by have := i.2; omega) with e | e
    · have e' : C.gates.get (cc i.succ) = _ := e
      have e2 : (cc i.castSucc).val = (cc ⟨i.val,by have := i.2; omega⟩).val := rfl
      rw [e', e2, ← hc1]
      simp
    · have e' : C.gates.get (cc i.succ) = _ := e
      have e2 : (cc i.castSucc).val = (cc ⟨i.val,by have := i.2; omega⟩).val := rfl
      rw [e', e2, ← hc1]
      simp
  · intro j hr
    rw [← h0'] at hr
    exact rdU 0 (by omega) j hr
  · intro i j hr
    have hc1 := hcc i.val (by have := i.2; omega)
    have e2 : (cc i.castSucc).val = (cc ⟨i.val,by have := i.2; omega⟩).val := rfl
    rw [e2, ← hc1] at hr
    exact rdU (i.val + 1) (by have := i.2; omega) j hr
  · intro j
    constructor
    · intro h
      obtain ⟨i,e⟩ := fwd _ h
      exact ⟨i,Fin.ext (by omega)⟩
    · rintro ⟨i,rfl⟩
      exact bwd i.val i.2
  · obtain ⟨j0,G,e,hj,hg,hor,hlt0,hult,hne,hcnt⟩ := hgate 0 (by omega)
    have hc1 := hcc 0 (by omega)
    refine ⟨u' 0,?_,by rw [← h0']; exact hne,?_,?_⟩
    · rcases hG 0 (by omega) with e | e
      · have e' : C.gates.get (cc 0) = _ := e
        rw [e']
        simp
      · have e' : C.gates.get (cc 0) = _ := e
        rw [e']
        simp
    · have e2 : (cc 0).val = (cc ⟨0,by omega⟩).val := rfl
      rw [e2]
      omega
    · intro h
      obtain ⟨i,e⟩ := fwd _ h
      exact hside 0 (by omega) ⟨i.val + 1,by have := i.2; omega,by rw [hcc i.val i.2]; exact e⟩
  · intro i
    have hi := i.2
    obtain ⟨j0,G,e,hj,hg,hor,hlt0,hult,hne,hcnt⟩ := hgate (i.val + 1) (by omega)
    have hc0 := hcc i.val (by omega)
    have hc1 := hcc (i.val + 1) (by omega)
    have e2 : (cc i.castSucc).val = (cc ⟨i.val,by omega⟩).val := rfl
    have e3 : (cc i.succ).val = (cc ⟨i.val + 1,by omega⟩).val := rfl
    refine ⟨u' (i.val + 1),?_,?_,?_,?_,?_⟩
    · rcases hG (i.val + 1) (by omega) with e | e
      · have e' : C.gates.get (cc i.succ) = _ := e
        rw [e']
        simp
      · have e' : C.gates.get (cc i.succ) = _ := e
        rw [e']
        simp
    · rw [e2, ← hc0]
      exact hne
    · intro e
      exact hside (i.val + 1) (by omega) ⟨0,by omega,by rw [h0']; exact e⟩
    · rw [e3]
      omega
    · intro h
      obtain ⟨i',e⟩ := fwd _ h
      exact hside (i.val + 1) (by omega) ⟨i'.val + 1,by have := i'.2; omega,by rw [hcc i'.val i'.2]; exact e⟩

end PEqualNP.Outside.L_meta_147760

theorem PEqualNP.Outside.L_meta_147760 :
    ∀ (n : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) (H : (Fin n → Bool) → Bool), PEqualNP.MetaComplexity.IsMinimalCircuit (n + 1) C → (∃ y y' : Fin n → Bool, H y ≠ H y') → (∀ x : Fin (n + 1) → Bool, PEqualNP.MetaComplexity.circuitFun (n + 1) C x = (x (Fin.last n) && H (fun i : Fin n => x i.castSucc))) → ∃ (k : ℕ) (c : Fin (k + 1) → Fin C.gates.length), StrictMono c ∧ (c (Fin.last k)).val + 1 = C.gates.length ∧ C.output = n + 1 + (c (Fin.last k)).val ∧ (∀ i : Fin (k + 1), (C.gates.get (c i)).op = PEqualNP.CircuitLowerBounds.GateOp.and ∧ (C.gates.get (c i)).inputs.length = 2) ∧ n ∈ (C.gates.get (c 0)).inputs ∧ (∀ i : Fin k, n + 1 + (c i.castSucc).val ∈ (C.gates.get (c i.succ)).inputs) ∧ (∀ j : Fin C.gates.length, ((C.gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not ∧ (C.gates.get j).inputs.head? = some n ∨ (C.gates.get j).op ≠ PEqualNP.CircuitLowerBounds.GateOp.not ∧ n ∈ (C.gates.get j).inputs) → j = c 0) ∧ (∀ (i : Fin k) (j : Fin C.gates.length), ((C.gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not ∧ (C.gates.get j).inputs.head? = some (n + 1 + (c i.castSucc).val) ∨ (C.gates.get j).op ≠ PEqualNP.CircuitLowerBounds.GateOp.not ∧ (n + 1 + (c i.castSucc).val) ∈ (C.gates.get j).inputs) → j = c i.succ) ∧ (∀ j : Fin C.gates.length, Relation.TransGen (fun a b : ℕ => ∃ j : Fin C.gates.length, b = n + 1 + j.val ∧ ((C.gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not ∧ (C.gates.get j).inputs.head? = some a ∨ (C.gates.get j).op ≠ PEqualNP.CircuitLowerBounds.GateOp.not ∧ a ∈ (C.gates.get j).inputs)) n (n + 1 + j.val) ↔ ∃ i : Fin (k + 1), c i = j) ∧ (∃ w ∈ (C.gates.get (c 0)).inputs, w ≠ n ∧ w < n + 1 + (c 0).val ∧ ¬ Relation.TransGen (fun a b : ℕ => ∃ j : Fin C.gates.length, b = n + 1 + j.val ∧ ((C.gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not ∧ (C.gates.get j).inputs.head? = some a ∨ (C.gates.get j).op ≠ PEqualNP.CircuitLowerBounds.GateOp.not ∧ a ∈ (C.gates.get j).inputs)) n w) ∧ (∀ i : Fin k, ∃ w ∈ (C.gates.get (c i.succ)).inputs, w ≠ n + 1 + (c i.castSucc).val ∧ w ≠ n ∧ w < n + 1 + (c i.succ).val ∧ ¬ Relation.TransGen (fun a b : ℕ => ∃ j : Fin C.gates.length, b = n + 1 + j.val ∧ ((C.gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not ∧ (C.gates.get j).inputs.head? = some a ∨ (C.gates.get j).op ≠ PEqualNP.CircuitLowerBounds.GateOp.not ∧ a ∈ (C.gates.get j).inputs)) n w) := by
  intro n C H hmin hH hfn
  exact PEqualNP.Outside.L_meta_147760.core n C H hmin hH hfn
