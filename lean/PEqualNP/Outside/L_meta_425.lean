import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_425_aux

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

theorem wrap {n s : ℕ} (p q : Fin n) (g : (Fin n → Bool) → Bool)
    (a b : GateOp) (ha : a = .and ∨ a = .or) (hb : b = .and ∨ b = .or)
    (h : HasCircuitSize n g s) :
    HasCircuitSize n (fun x => b.eval [!(x p), a.eval [x q, g x]]) (s+3) := by
  obtain ⟨C,hC,hs,he⟩ := h
  let k := n+C.size
  let g₁ := Gate.mk a [q.val,C.output]
  let g₂ := Gate.mk .not [p.val]
  let g₃ := Gate.mk b [k+1,k]
  let A := C.gates ++ [g₁]
  let B := A ++ [g₂]
  refine ⟨⟨B++[g₃],k+2⟩,?_,?_,?_⟩
  · intro t ht
    change t ∈ ((C.gates ++ [g₁]) ++ [g₂]) ++ [g₃] at ht
    simp only [List.mem_append,List.mem_singleton] at ht
    rcases ht with ((ht | rfl) | rfl) | rfl
    · exact hC t ht
    · rcases ha with rfl | rfl <;> simp [g₁]
    · simp [g₂]
    · rcases hb with rfl | rfl <;> simp [g₃]
  · change (B++[g₃]).length ≤ s+3
    simpa [B,A,Circuit.size] using Nat.add_le_add_right hs 3
  · intro x
    let l := List.ofFn x
    have hl : l.length = n := List.length_ofFn
    have hq : (W C.gates l).getD q.val false = x q := by
      rw [W_input _ _ _ (by rw [hl]; exact q.isLt), ofFn_getD]; simp
    have hp : (W A l).getD p.val false = x p := by
      rw [W_input _ _ _ (by rw [hl]; exact p.isLt), ofFn_getD]; simp
    have h1 := W_last C.gates g₁ l
    have h2 := W_last A g₂ l
    have h3 := W_last B g₃ l
    have he_x : (W C.gates l).getD C.output false = g x := he x
    simp only [hl, A, B, List.length_append, List.length_singleton] at h1 h2 h3
    change (W A l).getD k false = _ at h1
    change (W B l).getD (k+1) false = _ at h2
    have h3' : (W (B++[g₃]) l).getD (k+2) false = g₃.op.eval (g₃.inputs.map fun i => (W B l).getD i false) := by
      convert h3 using 2; simp [k,Circuit.size,Nat.add_assoc]
    change (W (B++[g₃]) l).getD (k+2) false = _
    rw [h3']
    have hBA : (W B l).getD k false = (W A l).getD k false :=
      W_getD_prefix _ _ _ _ (by simp [k,A,hl,Circuit.size])
    change b.eval [(W B l).getD (k+1) false,(W B l).getD k false] = _
    rw [h2,hBA,h1]
    change b.eval [!((W A l).getD p.val false), a.eval [(W C.gates l).getD q.val false,(W C.gates l).getD C.output false]] = _
    rw [hp,hq,he_x]

theorem upper {n s : ℕ} (p q : Fin n) (g : (Fin n → Bool) → Bool)
    (h : HasCircuitSize n g s) :
    HasCircuitSize n (fun x => (!(x p)) && (x q || g x)) (s+3) := by
  simpa [GateOp.eval] using wrap p q g .or .and (Or.inr rfl) (Or.inl rfl) h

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

def imageF {α β : Type} (r : β → α) (S : Set (Fn α)) : Set (Fn β) := (fun v => v ∘ r) '' S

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

theorem depends {α} {S : Set (Fn α)} {f k} (h : Der S f k) {x y} (a : ∀ v ∈ S, v x = v y) : f x = f y := by
  induction k generalizing S with
  | zero => exact a _ h
  | succ k ih =>
    rcases h with hf | ⟨v,op,ht⟩
    · exact a _ hf
    · apply ih ht
      rintro w (rfl | hw)
      · rcases op with ⟨u,hu,rfl⟩ | ⟨p,u,hu,t,ht',rfl⟩
        · simp [a _ hu]
        · simp only [bin,a _ hu,a _ ht']
      · exact a _ hw

theorem projectD {α β} (r : β → α) {S T f k} (h : Der S f k)
    (m : imageF r S ⊆ T) : Der T (f ∘ r) k := by
  obtain ⟨g,hg,e⟩ := transport (fun x y => x = r y) h (T := T) (by
    intro v hv
    exact ⟨_,m ⟨v,hv,rfl⟩,by rintro x y rfl; rfl⟩)
  exact (show f ∘ r = g from funext (fun y => e _ y rfl)) ▸ hg

theorem blend {α} (p c : Bool) (v : Fn α) :
    bin p (fun _ => c) v = v ∨ ∃ b, bin p (fun _ => c) v = fun _ => b := by
  cases p <;> cases c
  · left; funext x; simp [bin]
  · right; exact ⟨true,by funext x; simp [bin]⟩
  · right; exact ⟨false,by funext x; simp [bin]⟩
  · left; funext x; simp [bin]

theorem swapBin {α} (p : Bool) (a b : Fn α) : bin p a b = bin p b a := by
  funext x
  cases p <;> simp [bin,Bool.and_comm,Bool.or_comm]

theorem categorize {α β} (r : β → α) (S E : Set (Fn α)) (cs : ∀ b : Bool, (fun _ => b) ∈ S)
    (ce : ∀ e ∈ E, ∃ b, e ∘ r = fun _ => b) {v} (hv : Op (S ∪ E) v) :
    Op S v ∨ (v ∘ r ∈ imageF r S ∧ ((∃ b, v ∘ r = fun _ => b) ∨ ∃ e ∈ E, Op (insert e S) v)) := by
  have con (b : Bool) : (fun _ : β => b) ∈ imageF r S := ⟨_,cs b,rfl⟩
  have mixed (p : Bool) (a b : Fn α) (ha : a ∈ E) (hb : b ∈ S) :
      bin p a b ∘ r ∈ imageF r S ∧ ∃ e ∈ E, Op (insert e S) (bin p a b) := by
    refine ⟨?_,a,ha,Or.inr ⟨p,a,Set.mem_insert ..,b,Set.mem_insert_of_mem _ hb,rfl⟩⟩
    obtain ⟨c,hc⟩ := ce a ha
    change bin p (a ∘ r) (b ∘ r) ∈ _
    rw [hc]
    rcases blend p c (b ∘ r) with eq | ⟨d,eq⟩ <;> rw [eq]
    exact ⟨b,hb,rfl⟩
    exact con d
  rcases hv with ⟨a,(ha | ha),rfl⟩ | ⟨p,a,(ha | ha),b,(hb | hb),rfl⟩
  · exact Or.inl (Or.inl ⟨_,ha,rfl⟩)
  · obtain ⟨c,hc⟩ := ce a ha
    have eq : (fun x => !a x) ∘ r = fun _ => !c := by funext x; exact congrArg Bool.not (congrFun hc x)
    exact Or.inr ⟨eq ▸ con _,Or.inl ⟨_,eq⟩⟩
  · exact Or.inl (Or.inr ⟨p,a,ha,b,hb,rfl⟩)
  · rw [swapBin p a b]
    exact Or.inr ⟨(mixed p b a hb ha).1,Or.inr (mixed p b a hb ha).2⟩
  · exact Or.inr ⟨(mixed p a b ha hb).1,Or.inr (mixed p a b ha hb).2⟩
  · obtain ⟨c,hc⟩ := ce a ha
    obtain ⟨d,hd⟩ := ce b hb
    have eq : bin p a b ∘ r = fun _ => if p then c && d else c || d := by
      change bin p (a ∘ r) (b ∘ r) = _
      rw [hc,hd]; rfl
    exact Or.inr ⟨eq ▸ con _,Or.inl ⟨_,eq⟩⟩

theorem imIns {α β} (r : β → α) (v : Fn α) (S) :
    imageF r (insert v S) = insert (v ∘ r) (imageF r S) := Set.image_insert_eq

theorem imOp {α β} (r : β → α) {S : Set (Fn α)} {v} (h : Op S v) : Op (imageF r S) (v ∘ r) := by
  rcases h with ⟨a,ha,rfl⟩ | ⟨p,a,ha,b,hb,rfl⟩
  · exact Or.inl ⟨_,⟨_,ha,rfl⟩,rfl⟩
  · exact Or.inr ⟨p,_,⟨_,ha,rfl⟩,_,⟨_,hb,rfl⟩,rfl⟩

theorem cutOne {α β} (r : β → α) (E : Set (Fn α)) (ce : ∀ e ∈ E, ∃ b, e ∘ r = fun _ => b)
    {S f k} (cs : ∀ b : Bool, (fun _ => b) ∈ S) (nc : ¬ ∃ b, f ∘ r = fun _ => b)
    (h : Der (S ∪ E) f k) :
    Der S f k ∨ ∃ l, l+1 ≤ k ∧ Der (imageF r S) (f ∘ r) l := by
  induction k generalizing S with
  | zero =>
    rcases h with hf | hf
    exact Or.inl hf
    exact (nc (ce f hf)).elim
  | succ k ih =>
    rcases h with (hf | hf) | ⟨v,op,ht⟩
    · exact Or.inl (Or.inl hf)
    · exact (nc (ce f hf)).elim
    · rcases categorize r S E cs ce op with ord | ⟨hv,_⟩
      · rw [← Set.insert_union] at ht
        rcases ih (fun b => Set.mem_insert_of_mem _ (cs b)) ht with rr | ⟨l,hl,rr⟩
        · exact Or.inl (Or.inr ⟨v,ord,rr⟩)
        · rw [imIns] at rr
          exact Or.inr ⟨l+1,by omega,Or.inr ⟨_,imOp r ord,rr⟩⟩
      · refine Or.inr ⟨k,by omega,projectD r ht ?_⟩
        rintro _ ⟨w,(rfl | hw | hw),rfl⟩
        · exact hv
        · exact ⟨_,hw,rfl⟩
        · obtain ⟨b,eq⟩ := ce w hw
          exact ⟨_,cs b,eq.symm⟩

theorem cutTwo {α β} (r : β → α) (E : Set (Fn α)) (ne : E.Nonempty) (ce : ∀ e ∈ E, ∃ b, e ∘ r = fun _ => b)
    {S f k} (cs : ∀ b : Bool, (fun _ => b) ∈ S) (nc : ¬ ∃ b, f ∘ r = fun _ => b)
    (h : Der (S ∪ E) f k) :
    (∃ e ∈ E, Der (insert e S) f k) ∨ ∃ l, l+2 ≤ k ∧ Der (imageF r S) (f ∘ r) l := by
  obtain ⟨e,he⟩ := ne
  induction k generalizing S with
  | zero =>
    rcases h with hf | hf
    exact Or.inl ⟨_,he,Set.mem_insert_of_mem _ hf⟩
    exact (nc (ce f hf)).elim
  | succ k ih =>
    rcases h with (hf | hf) | ⟨v,op,ht⟩
    · exact Or.inl ⟨_,he,Or.inl (Set.mem_insert_of_mem _ hf)⟩
    · exact (nc (ce f hf)).elim
    · rcases categorize r S E cs ce op with ord | ⟨hv,hv'⟩
      · rw [← Set.insert_union] at ht
        rcases ih (fun b => Set.mem_insert_of_mem _ (cs b)) ht with ⟨a,ha,rr⟩ | ⟨l,hl,rr⟩
        · rw [Set.insert_comm] at rr
          exact Or.inl ⟨a,ha,Or.inr ⟨v,op_mono (Set.subset_insert ..) ord,rr⟩⟩
        · rw [imIns] at rr
          exact Or.inr ⟨l+1,by omega,Or.inr ⟨_,imOp r ord,rr⟩⟩
      · rcases hv' with pure | ⟨a,ha,hop⟩
        · have ht' : Der (S ∪ insert v E) f k := by simpa [Set.union_insert] using ht
          rcases cutOne r (insert v E) (by rintro w (rfl | hw); exact pure; exact ce w hw) cs nc ht' with rr | ⟨l,hl,rr⟩
          · exact Or.inl ⟨e,he,extendD rr (Set.subset_insert ..) (by omega)⟩
          · exact Or.inr ⟨l,by omega,rr⟩
        · rw [← Set.insert_union] at ht
          rcases cutOne r E ce (fun b => Set.mem_insert_of_mem _ (cs b)) nc ht with rr | ⟨l,hl,rr⟩
          · exact Or.inl ⟨a,ha,Or.inr ⟨v,hop,extendD rr (Set.insert_subset_insert (Set.subset_insert ..)) (by omega)⟩⟩
          · rw [imIns,Set.insert_eq_of_mem hv] at rr
            exact Or.inr ⟨l,by omega,rr⟩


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

theorem transportR {α β : Type} (R : α → β → Prop) {S : Set (Fn α)} {T : Set (Fn β)}
    {P : Set (Fn α) → Prop} {Q : Set (Fn β) → Prop} {k}
    (h : Rch S P k) (m : ∀ v ∈ S, ∃ w ∈ T, ∀ x y, R x y → v x = w y)
    (pq : ∀ U U', P U → (∀ v ∈ U, ∃ w ∈ U', ∀ x y, R x y → v x = w y) → Q U') :
    Rch T Q k := by
  induction k generalizing S T with
  | zero => exact pq _ _ h m
  | succ k ih =>
    rcases h with hP | ⟨v,op,tail⟩
    · exact Or.inl (pq _ _ hP m)
    · have step : ∃ w, Op T w ∧ ∀ x y, R x y → v x = w y := by
        rcases op with ⟨a,ha,rfl⟩ | ⟨p,a,ha,b,hb,rfl⟩
        · obtain ⟨a',ha',ea⟩ := m _ ha
          exact ⟨_,Or.inl ⟨_,ha',rfl⟩,fun x y h => congrArg Bool.not (ea x y h)⟩
        · obtain ⟨a',ha',ea⟩ := m _ ha
          obtain ⟨b',hb',eb⟩ := m _ hb
          exact ⟨_,Or.inr ⟨p,_,ha',_,hb',rfl⟩,fun x y h => by simp [bin,ea x y h,eb x y h]⟩
      obtain ⟨w,hw,ew⟩ := step
      refine Or.inr ⟨w,hw,ih tail ?_⟩
      rintro t (rfl | ht)
      · exact ⟨_,Set.mem_insert ..,ew⟩
      · obtain ⟨u,hu,e⟩ := m _ ht
        exact ⟨_,Set.mem_insert_of_mem _ hu,e⟩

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

theorem splitR {α : Type} {S : Set (Fn α)} {P : Set (Fn α) → Prop} {c : Prop} {k}
    (h : Rch S (fun U => P U ∨ c) k) : Rch S P k ∨ c := by
  induction k generalizing S with
  | zero => exact h
  | succ k ih =>
    rcases h with (hP | hc) | ⟨v,op,tail⟩
    · exact Or.inl (Or.inl hP)
    · exact Or.inr hc
    · rcases ih tail with rr | hc
      · exact Or.inl (Or.inr ⟨v,op,rr⟩)
      · exact Or.inr hc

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

theorem invR {α : Type} {S : Set (Fn α)} {P : Set (Fn α) → Prop} {k} (I : Fn α → Prop)
    (h : Rch S P k) (hS : ∀ v ∈ S, I v)
    (hn : ∀ a, I a → I (fun x => !(a x))) (hb : ∀ p a b, I a → I b → I (bin p a b)) :
    ∃ U, (∀ v ∈ U, I v) ∧ P U := by
  induction k generalizing S with
  | zero => exact ⟨S,hS,h⟩
  | succ k ih =>
    rcases h with hP | ⟨v,op,tail⟩
    · exact ⟨S,hS,hP⟩
    · apply ih tail
      rintro t (rfl | ht)
      · rcases op with ⟨a,ha,rfl⟩ | ⟨p,a,ha,b,hb',rfl⟩
        · exact hn a (hS a ha)
        · exact hb p a b (hS a ha) (hS b hb')
      · exact hS t ht

theorem cutOneR {α β : Type} (r : β → α) (E : Set (Fn α)) (ce : ∀ e ∈ E, ∃ b, e ∘ r = fun _ => b)
    {S : Set (Fn α)} {P : Set (Fn α) → Prop} {Q : Set (Fn β) → Prop} {k}
    (cs : ∀ b : Bool, (fun _ => b) ∈ S)
    (pq : ∀ U U', P U → imageF r U ⊆ U' → Q U')
    (h : Rch (S ∪ E) P k) :
    Rch S (fun U => P (U ∪ E)) k ∨ ∃ l, l+1 ≤ k ∧ Rch (imageF r S) Q l := by
  induction k generalizing S with
  | zero => exact Or.inl h
  | succ k ih =>
    rcases h with hP | ⟨v,op,ht⟩
    · exact Or.inl (Or.inl hP)
    · rcases categorize r S E cs ce op with ord | ⟨hv,_⟩
      · rw [← Set.insert_union] at ht
        rcases ih (fun b => Set.mem_insert_of_mem _ (cs b)) ht with rr | ⟨l,hl,rr⟩
        · exact Or.inl (Or.inr ⟨v,ord,rr⟩)
        · rw [imIns] at rr
          exact Or.inr ⟨l+1,by omega,Or.inr ⟨_,imOp r ord,rr⟩⟩
      · refine Or.inr ⟨k,by omega,?_⟩
        apply transportR (fun x y => x = r y) ht
        · rintro w (rfl | hw | hw)
          · exact ⟨_,hv,by rintro x y rfl; rfl⟩
          · exact ⟨_,⟨w,hw,rfl⟩,by rintro x y rfl; rfl⟩
          · obtain ⟨b,eq⟩ := ce w hw
            exact ⟨_,⟨_,cs b,rfl⟩,by rintro x y rfl; exact congrFun eq y⟩
        · intro U U' hP hm
          apply pq U U' hP
          rintro _ ⟨u,hu,rfl⟩
          obtain ⟨w,hw,e⟩ := hm u hu
          have eq : u ∘ r = w := funext fun y => e _ y rfl
          show u ∘ r ∈ U'
          rw [eq]
          exact hw

abbrev Wd (α : Type) := α × Bool

def yv {α : Type} : Fn (Wd α) := fun z => z.2

def oldW {α : Type} (S : Set (Fn α)) : Set (Fn (Wd α)) := imageF Prod.fst S

def top {α : Type} (x : α) : Wd α := (x, true)

def Tgt {α : Type} (w g : Fn α) (G : Fn (Wd α)) : Prop :=
  (∀ z, G (z, false) = false) ∧ ∀ z, G (z, w z) = g z

def Bad {α : Type} (w g : Fn α) (U : Set (Fn (Wd α))) : Prop :=
  ∃ G, Tgt w g G ∧ ((∃ a ∈ U, G = fun x => !(a x)) ∨ ∃ a ∈ U, ∃ b ∈ U, G = bin false a b)

def Qd {α : Type} (w g : Fn α) (U : Set (Fn α)) : Prop :=
  ∃ x, Op U x ∧ ∀ z, (w z && x z) = g z

theorem badMono {α : Type} (w g : Fn α) (U U' : Set (Fn (Wd α))) (h : Bad w g U) (s : U ⊆ U') :
    Bad w g U' := by
  obtain ⟨G,hG,(⟨a,ha,e⟩ | ⟨a,ha,b,hb,e⟩)⟩ := h
  · exact ⟨G,hG,Or.inl ⟨a,s ha,e⟩⟩
  · exact ⟨G,hG,Or.inr ⟨a,s ha,b,s hb,e⟩⟩

theorem tgtTop {α : Type} {w g : Fn α} {G : Fn (Wd α)} (h : Tgt w g G) (z : α) :
    (w z && G (z, true)) = g z := by
  have h1 := h.2 z
  cases hw : w z
  · rw [hw] at h1
    rw [← h1, h.1 z]
    rfl
  · rw [hw] at h1
    simpa using h1

theorem projBad {α : Type} (w g : Fn α) (U : Set (Fn (Wd α))) (U' : Set (Fn α))
    (h : Bad w g U) (s : imageF top U ⊆ U') : Qd w g U' := by
  obtain ⟨G,hG,(⟨a,ha,rfl⟩ | ⟨a,ha,b,hb,rfl⟩)⟩ := h
  · exact ⟨fun z => !(a (top z)),Or.inl ⟨a ∘ top,s ⟨a,ha,rfl⟩,rfl⟩,fun z => tgtTop hG z⟩
  · exact ⟨bin false (a ∘ top) (b ∘ top),Or.inr ⟨false,_,s ⟨a,ha,rfl⟩,_,s ⟨b,hb,rfl⟩,rfl⟩,
      fun z => tgtTop hG z⟩

theorem constFalse {α : Type} {g : Fn α} (nc : ∃ x y, g x ≠ g y) (h : ∀ z, g z = false) : False := by
  obtain ⟨x,y,d⟩ := nc
  exact d (by rw [h x,h y])

theorem terminal {α : Type} (g w : Fn α) (nc : ∃ x y, g x ≠ g y) (U : Set (Fn (Wd α)))
    (hU : ∀ u ∈ U, ∀ z b, u (z, b) = u (z, false))
    (v : Fn (Wd α)) (c : Bool) (hv : ∀ z, v (z, true) = c)
    (h : Bad w g (U ∪ {v})) : Tgt w g v ∨ Tgt w g yv := by
  obtain ⟨G,hG,hbad⟩ := h
  have zero : (∀ x, G x = false) → False := fun e =>
    constFalse nc (fun z => by rw [← hG.2 z]; exact e _)
  have same : (∀ x, G x = v x) → Tgt w g v := fun e =>
    ⟨fun z => by rw [← e]; exact hG.1 z,fun z => by rw [← e]; exact hG.2 z⟩
  rcases hbad with ⟨a,(ha | rfl),rfl⟩ | ⟨a,ha,b,hb,rfl⟩
  · exfalso
    apply zero
    rintro ⟨z,b⟩
    have h0 := hG.1 z
    simp only at h0
    simp only [hU a ha z b, h0]
  · have h0 : ∀ z, a (z, false) = true := fun z => by simpa using hG.1 z
    cases c
    · right
      refine ⟨fun _ => rfl,fun z => ?_⟩
      have h1 := hG.2 z
      cases hw : w z
      · rw [hw] at h1
        rw [← h1]
        simp [yv, h0 z]
      · rw [hw] at h1
        rw [← h1]
        simp [yv, hv z]
    · exfalso
      apply constFalse nc
      intro z
      have h1 := hG.2 z
      cases hw : w z
      · rw [hw] at h1
        rw [← h1]
        simp [h0 z]
      · rw [hw] at h1
        rw [← h1]
        simp [hv z]
  · have h0 : ∀ z, a (z, false) = false ∧ b (z, false) = false := fun z => by
      simpa [bin] using hG.1 z
    have oz : ∀ u ∈ U, (∀ z, u (z, false) = false) → ∀ x, u x = false := by
      rintro u hu e ⟨z,b⟩
      rw [hU u hu z b, e z]
    rcases ha with ha | rfl <;> rcases hb with hb | rfl
    · exfalso
      apply zero
      intro x
      simp [bin, oz a ha (fun z => (h0 z).1) x, oz b hb (fun z => (h0 z).2) x]
    · left
      apply same
      intro x
      simp [bin, oz a ha (fun z => (h0 z).1) x]
    · left
      apply same
      intro x
      simp [bin, oz b hb (fun z => (h0 z).2) x]
    · left
      apply same
      intro x
      simp [bin]

theorem badYv {α : Type} (g w : Fn α) (nc : ∃ x y, g x ≠ g y) (U : Set (Fn (Wd α)))
    (h : Bad w g (U ∪ {yv})) : Bad w g U ∨ Tgt w g yv := by
  obtain ⟨G,hG,hbad⟩ := h
  have viaY : (∀ z, G (z, true) = true) → Tgt w g yv := fun e => by
    refine ⟨fun _ => rfl,fun z => ?_⟩
    have h1 := hG.2 z
    cases hw : w z
    · rw [hw] at h1
      rw [← h1, hG.1 z]
      simp [yv]
    · rw [hw] at h1
      rw [← h1, e z]
      simp [yv]
  rcases hbad with ⟨a,(ha | rfl),e⟩ | ⟨a,ha,b,hb,e⟩
  · exact Or.inl ⟨G,hG,Or.inl ⟨a,ha,e⟩⟩
  · exfalso
    obtain ⟨x,_,_⟩ := nc
    have h0 := hG.1 x
    rw [e] at h0
    simp [yv] at h0
  · rcases ha with ha | rfl
    · rcases hb with hb | rfl
      · exact Or.inl ⟨G,hG,Or.inr ⟨a,ha,b,hb,e⟩⟩
      · right
        apply viaY
        intro z
        rw [e]
        simp [bin, yv]
    · right
      apply viaY
      intro z
      rw [e]
      simp [bin, yv]

theorem classify {α : Type} (S : Set (Fn α)) {v : Fn (Wd α)} (h : Op (oldW S ∪ {yv}) v) :
    (∃ v0, Op S v0 ∧ v = v0 ∘ Prod.fst) ∨ (∃ a0 ∈ S, v = bin true yv (a0 ∘ Prod.fst)) ∨
      ∃ c : Bool, ∀ z, v (z, true) = c := by
  rcases h with ⟨a,(⟨a0,ha0,rfl⟩ | rfl),rfl⟩ | ⟨p,a,(⟨a0,ha0,rfl⟩ | rfl),b,(⟨b0,hb0,rfl⟩ | rfl),rfl⟩
  · exact Or.inl ⟨fun x => !(a0 x),Or.inl ⟨a0,ha0,rfl⟩,rfl⟩
  · exact Or.inr (Or.inr ⟨false,fun z => by simp [yv]⟩)
  · exact Or.inl ⟨bin p a0 b0,Or.inr ⟨p,a0,ha0,b0,hb0,rfl⟩,rfl⟩
  · cases p
    · exact Or.inr (Or.inr ⟨true,fun z => by simp [bin, yv]⟩)
    · exact Or.inr (Or.inl ⟨a0,ha0,swapBin _ _ _⟩)
  · cases p
    · exact Or.inr (Or.inr ⟨true,fun z => by simp [bin, yv]⟩)
    · exact Or.inr (Or.inl ⟨b0,hb0,rfl⟩)
  · exact Or.inr (Or.inr ⟨true,fun z => by cases p <;> simp [bin, yv]⟩)

theorem oldFree {α : Type} (S : Set (Fn α)) : ∀ u ∈ oldW S, ∀ z b, u (z, b) = u (z, false) := by
  rintro _ ⟨u0,_,rfl⟩ z b
  rfl

theorem oldConst {α : Type} {S : Set (Fn α)} (cs : ∀ b : Bool, (fun _ => b) ∈ S) (b : Bool) :
    (fun _ => b) ∈ oldW S := ⟨fun _ => b,cs b,rfl⟩

theorem finishB {α : Type} (g w : Fn α) (S T : Set (Fn α)) (ts : T ⊆ S) {l k : Nat} (hl : l + 1 ≤ k)
    (h : Rch T (Qd w g) l) : ∃ G, Tgt w g G ∧ Der (oldW S ∪ {yv}) G (k+1) := by
  obtain ⟨x,hx,d⟩ := closeR (monoR h ts (le_refl l)
    (fun U U' hU s => by
      obtain ⟨x,op,hx⟩ := hU
      exact ⟨x,op_mono s op,hx⟩))
  have d1 : Der (oldW S ∪ {yv}) (x ∘ Prod.fst) (l+1) :=
    projectD Prod.fst d (fun _ hu => Or.inl hu)
  have d2 := appendOp d1 true (a := yv) (Or.inr rfl)
  refine ⟨_,?_,extendD d2 (fun _ e => e) (by omega)⟩
  exact ⟨fun z => by simp [bin, yv],fun z => by simpa [bin, yv] using hx z⟩

theorem main {α : Type} (g : Fn α) (nc : ∃ x y, g x ≠ g y) :
    ∀ (k : Nat) (S : Set (Fn α)) (w : Fn α), (∀ b : Bool, (fun _ => b) ∈ S) →
      Rch (oldW S ∪ {yv}) (Bad w g) k → ∃ G, Tgt w g G ∧ Der (oldW S ∪ {yv}) G k := by
  have yvTop : ∀ z : α, (yv : Fn (Wd α)) (z, true) = true := fun _ => rfl
  have term0 : ∀ (S : Set (Fn α)) (w : Fn α) (k : Nat), Bad w g (oldW S ∪ {yv}) →
      ∃ G, Tgt w g G ∧ Der (oldW S ∪ {yv}) G k := by
    intro S w k hb
    have ht : Tgt w g yv := (terminal g w nc (oldW S) (oldFree S) yv true yvTop hb).elim id id
    exact ⟨yv,ht,direct (Or.inr rfl) _⟩
  intro k
  induction k with
  | zero =>
    intro S w cs h
    exact term0 S w 0 h
  | succ k ih =>
    intro S w cs h
    rcases h with hb | ⟨v,op,tail⟩
    · exact term0 S w _ hb
    · have tail1 : Rch ((oldW S ∪ {v}) ∪ {yv}) (Bad w g) k :=
        monoR tail (by
          rintro u (rfl | hu | hu)
          · exact Or.inl (Or.inr rfl)
          · exact Or.inl (Or.inl hu)
          · exact Or.inr hu) (le_refl k) (badMono w g)
      have ceY : ∀ e ∈ ({yv} : Set (Fn (Wd α))), ∃ b, e ∘ top = fun _ => b := by
        rintro e rfl
        exact ⟨true,rfl⟩
      rcases classify S op with ⟨v0,op0,rfl⟩ | ⟨a0,ha0,rfl⟩ | ⟨c,hc⟩
      · have tail' : Rch (oldW (insert v0 S) ∪ {yv}) (Bad w g) k :=
          monoR tail (by
            rintro u (rfl | hu | hu)
            · exact Or.inl ⟨v0,Set.mem_insert ..,rfl⟩
            · obtain ⟨u0,hu0,rfl⟩ := hu
              exact Or.inl ⟨u0,Set.mem_insert_of_mem _ hu0,rfl⟩
            · exact Or.inr hu) (le_refl k) (badMono w g)
        obtain ⟨G,hG,d⟩ := ih (insert v0 S) w (fun b => Set.mem_insert_of_mem _ (cs b)) tail'
        refine ⟨G,hG,Or.inr ⟨_,op,extendD d ?_ (le_refl k)⟩⟩
        rintro u (⟨u0,(rfl | hu0),rfl⟩ | hu)
        · exact Set.mem_insert ..
        · exact Set.mem_insert_of_mem _ (Or.inl ⟨u0,hu0,rfl⟩)
        · exact Set.mem_insert_of_mem _ (Or.inr hu)
      · let t : Fn (Wd α) := bin true yv (a0 ∘ Prod.fst)
        have csT : ∀ b : Bool, (fun _ => b) ∈ oldW S ∪ {t} := fun b => Or.inl (oldConst cs b)
        rcases cutOneR top {yv} ceY csT (projBad w g) tail1 with A | ⟨l,hl,B⟩
        · have A' : Rch (oldW S ∪ {t}) (fun U => Bad w g U ∨ Tgt w g yv) k :=
            monoR A (fun _ e => e) (le_refl k)
              (fun U U' hU s => (badYv g w nc U hU).imp (fun hb => badMono w g U U' hb s) id)
          rcases splitR A' with A'' | hy
          · have T1 : Rch (oldW S ∪ {yv}) (Bad (fun z => w z && a0 z) g) k := by
              apply transportR (fun (x y : Wd α) => y = (x.1, x.2 && a0 x.1)) A''
              · rintro u (⟨u0,hu0,rfl⟩ | rfl)
                · exact ⟨u0 ∘ Prod.fst,Or.inl ⟨u0,hu0,rfl⟩,by rintro x y rfl; rfl⟩
                · exact ⟨yv,Or.inr rfl,by rintro x y rfl; simp [t, bin, yv]⟩
              · intro U U' hU hm
                obtain ⟨G,hG,hbad⟩ := hU
                have tg : ∀ G' : Fn (Wd α), (∀ x y, y = (x.1, x.2 && a0 x.1) → G x = G' y) →
                    Tgt (fun z => w z && a0 z) g G' := fun G' e =>
                  ⟨fun z => by rw [← e (z, false) (z, false) (by simp)]; exact hG.1 z,
                   fun z => by rw [← e (z, w z) (z, w z && a0 z) rfl]; exact hG.2 z⟩
                rcases hbad with ⟨a,ha,rfl⟩ | ⟨a,ha,b,hb,rfl⟩
                · obtain ⟨a',ha',ea⟩ := hm a ha
                  exact ⟨fun x => !(a' x),tg _ (fun x y e => by simp [ea x y e]),Or.inl ⟨a',ha',rfl⟩⟩
                · obtain ⟨a',ha',ea⟩ := hm a ha
                  obtain ⟨b',hb',eb⟩ := hm b hb
                  exact ⟨bin false a' b',tg _ (fun x y e => by simp [bin, ea x y e, eb x y e]),
                    Or.inr ⟨a',ha',b',hb',rfl⟩⟩
            obtain ⟨G',hG',d'⟩ := ih S _ cs T1
            obtain ⟨G2,d2,e2⟩ := transport (fun (x y : Wd α) => x = (y.1, y.2 && a0 y.1)) d'
              (T := oldW S ∪ {t}) (by
                rintro u (⟨u0,hu0,rfl⟩ | rfl)
                · exact ⟨u0 ∘ Prod.fst,Or.inl ⟨u0,hu0,rfl⟩,by rintro x y rfl; rfl⟩
                · exact ⟨t,Or.inr rfl,by rintro x y rfl; simp [t, bin, yv]⟩)
            refine ⟨G2,?_,Or.inr ⟨t,op,extendD d2 ?_ (le_refl k)⟩⟩
            · refine ⟨fun z => ?_,fun z => ?_⟩
              · rw [← e2 (z, false) (z, false) (by simp)]
                exact hG'.1 z
              · rw [← e2 (z, w z && a0 z) (z, w z) rfl]
                exact hG'.2 z
            · rintro u (hu | rfl)
              · exact Set.mem_insert_of_mem _ (Or.inl hu)
              · exact Set.mem_insert ..
          · exact ⟨yv,hy,direct (Or.inr rfl) _⟩
        · apply finishB g w S _ _ hl B
          rintro _ ⟨u,(⟨u0,hu0,rfl⟩ | rfl),rfl⟩
          · exact hu0
          · have e : t ∘ top = a0 := funext fun z => by simp [t, bin, yv, top]
            show t ∘ top ∈ S
            rw [e]
            exact ha0
      · have csV : ∀ b : Bool, (fun _ => b) ∈ oldW S ∪ {v} := fun b => Or.inl (oldConst cs b)
        have vTop : v ∘ top = fun _ => c := funext fun z => hc z
        have imS : imageF top (oldW S) ⊆ S := by
          rintro _ ⟨_,⟨u0,hu0,rfl⟩,rfl⟩
          exact hu0
        rcases cutOneR top {yv} ceY csV (projBad w g) tail1 with A | ⟨l,hl,B⟩
        · have A' : Rch (oldW S ∪ {v}) (fun U => Bad w g U ∨ Tgt w g yv) k :=
            monoR A (fun _ e => e) (le_refl k)
              (fun U U' hU s => (badYv g w nc U hU).imp (fun hb => badMono w g U U' hb s) id)
          rcases splitR A' with A'' | hy
          · have ceV : ∀ e ∈ ({v} : Set (Fn (Wd α))), ∃ b, e ∘ top = fun _ => b := by
              rintro e rfl
              exact ⟨c,vTop⟩
            rcases cutOneR top {v} ceV (oldConst cs) (projBad w g) A'' with A2 | ⟨l,hl,B2⟩
            · obtain ⟨U,hU,hb⟩ := invR (fun u : Fn (Wd α) => ∀ z b, u (z, b) = u (z, false)) A2
                (oldFree S) (fun a ha z b => by simp only [ha z b])
                (fun p a b ha hb z bb => by simp only [bin, ha z bb, hb z bb])
              rcases terminal g w nc U hU v c hc hb with hv | hy
              · exact ⟨v,hv,Or.inr ⟨v,op,direct (Set.mem_insert ..) _⟩⟩
              · exact ⟨yv,hy,direct (Or.inr rfl) _⟩
            · exact finishB g w S _ imS hl B2
          · exact ⟨yv,hy,direct (Or.inr rfl) _⟩
        · apply finishB g w S _ _ hl B
          rintro _ ⟨u,(hu | rfl),rfl⟩
          · exact imS ⟨u,hu,rfl⟩
          · show u ∘ top ∈ S
            rw [vTop]
            exact cs c

theorem simulateR {α : Type} (gs : List Gate) (hgs : FanInTwo ⟨gs,0⟩)
    (w : α → List Bool) (d : ℕ) (hl : ∀ x, (w x).length = d)
    (S : Set (Fn α)) (P : Set (Fn α) → Prop) (hc : ∀ b : Bool, (fun _ => b) ∈ S)
    (hw : ∀ i, atWire w i ∈ S)
    (hP : ∀ U : Set (Fn α), (∀ b : Bool, (fun _ => b) ∈ U) →
      (∀ i, atWire (fun x => execute gs (w x)) i ∈ U) → P U) :
    Rch S P gs.length := by
  induction gs generalizing w d S with
  | nil => exact hP S hc hw
  | cons g gs ih =>
    let v : Fn α := fun x => g.op.eval (g.inputs.map fun i => (w x).getD i false)
    let w' := fun x => w x ++ [v x]
    have h := hgs g (by simp)
    refine Or.inr ⟨v,gate_step w S hc hw g h.1 h.2,ih (fun t ht => hgs t (List.mem_cons_of_mem _ ht))
      w' (d+1) (fun x => by simp [w',hl]) _ (fun b => Set.mem_insert_of_mem _ (hc b)) ?_ hP⟩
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

theorem notBase {n : ℕ} (y : Fin n) (g : F n) (nc : ∃ x x', g x ≠ g x')
    (hy : ∀ x, g (Function.update x y (!(x y))) = g x) :
    ¬ Base (fun x : X n => x y && g x) := by
  obtain ⟨⟨x1,h1⟩,⟨x0,h0⟩⟩ := bits nc
  rintro (⟨b,e⟩ | ⟨i,e⟩)
  · have e1 := congrFun e (Function.update x1 y true)
    have e0 := congrFun e (Function.update x1 y false)
    simp [fixed hy, h1] at e1 e0
    rw [e1] at e0
    exact Bool.noConfusion e0
  · by_cases hi : i = y
    · subst hi
      have e1 := congrFun e (Function.update x0 i true)
      simp [fixed hy, h0] at e1
    · have e2 := congrFun e (Function.update x1 y false)
      have e3 := congrFun e (Function.update x1 y true)
      simp [fixed hy, h1, Function.update_of_ne hi] at e2 e3
      rw [e2] at e3
      exact Bool.noConfusion e3

theorem andOut {n : ℕ} (y : Fin n) (g : F n) (C : Circuit) (nc : ∃ x x', g x ≠ g x')
    (hy : ∀ x, g (Function.update x y (!(x y))) = g x) (hmin : IsMinimalCircuit n C)
    (hfun : circuitFun n C = fun x => x y && g x) :
    ∃ j a b : ℕ, C.output = n + j ∧ C.gates[j]? = some ⟨GateOp.and, [a, b]⟩ := by
  let f : F n := fun x => x y && g x
  have hev : ∀ x : X n, (W C.gates (List.ofFn x)).getD C.output false = f x :=
    fun x => congrFun hfun x
  have nb := notBase y g nc hy
  have ncf : ∃ x x', f x ≠ f x' := by
    obtain ⟨⟨x1,h1⟩,_⟩ := bits nc
    exact ⟨Function.update x1 y true,Function.update x1 y false,by simp [f, fixed hy, h1]⟩
  have h1 : n ≤ C.output := by
    by_contra hlt
    have hlt' : C.output < n := by omega
    apply nb
    right
    refine ⟨⟨C.output,hlt'⟩,funext fun x => ?_⟩
    have e := hev x
    rw [W_input _ _ _ (by simpa using hlt'), ofFn_getD] at e
    simp only [hlt', dite_true] at e
    exact e.symm
  have h2 : C.output < n + C.gates.length := by
    by_contra hge
    apply nb
    left
    refine ⟨false,funext fun x => ?_⟩
    have e := hev x
    rw [W_beyond _ _ _ (by simp; omega)] at e
    exact e.symm
  obtain ⟨j,hj⟩ : ∃ j, C.output = n + j := ⟨C.output - n,by omega⟩
  have hjl : j < C.gates.length := by omega
  rcases hg : C.gates[j] with ⟨op,ins⟩
  have hsplit : C.gates = (C.gates.take j ++ [⟨op,ins⟩]) ++ C.gates.drop (j+1) := by
    rw [List.append_assoc, List.singleton_append, ← hg, ← List.drop_eq_getElem_cons hjl,
      List.take_append_drop]
  have hpre : (C.gates.take j).length = j := by simp; omega
  have hval : ∀ x : X n, f x = op.eval (ins.map fun i => (W (C.gates.take j) (List.ofFn x)).getD i false) := by
    intro x
    have e := hev x
    rw [hj, hsplit, W_getD_prefix _ _ _ _ (by simp [hpre])] at e
    have l := W_last (C.gates.take j) ⟨op,ins⟩ (List.ofFn x)
    simp only [List.length_ofFn, hpre] at l
    rw [← e, l]
  have hFT : FanInTwo ⟨C.gates.take j,0⟩ := fun t ht => hmin.1 t (List.mem_of_mem_take ht)
  have hG := hmin.1 _ (List.getElem_mem hjl)
  rw [hg] at hG
  obtain ⟨hop,hlen⟩ := hG
  by_cases good : ∃ a b, ins = [a,b] ∧ op = GateOp.and
  · obtain ⟨a,b,rfl,rfl⟩ := good
    exact ⟨j,a,b,hj,by rw [List.getElem?_eq_getElem hjl, hg]⟩
  · exfalso
    have hR : Rch (initial n) (fun U => (∃ a ∈ U, f = fun x => !(a x)) ∨
        ∃ a ∈ U, ∃ b ∈ U, f = bin false a b) (C.gates.take j).length := by
      apply simulateR (C.gates.take j) hFT List.ofFn n (by simp) (initial n) _
        (fun b => Or.inl ⟨b,rfl⟩)
      · intro i
        by_cases hi : i < n
        · exact Or.inr ⟨⟨i,hi⟩,funext (fun x => by simp [atWire,hi])⟩
        · exact Or.inl ⟨false,funext (fun x => by simp [atWire,hi])⟩
      · intro U hc hw
        have fe : f = fun x => op.eval (ins.map fun i =>
            atWire (fun x => execute (C.gates.take j) (List.ofFn x)) i x) := funext hval
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
        change op = _ ∨ op = _ ∨ op = _ at hop
        change ins.length ≤ 2 at hlen
        rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩
        · rcases hop with rfl | rfl | rfl
          · exact Or.inr ⟨_,hc true,_,hc true,by rw [fe]; funext x; simp [GateOp.eval, bin]⟩
          · exact Or.inr ⟨_,hc false,_,hc false,by rw [fe]; funext x; simp [GateOp.eval, bin]⟩
          · exact Or.inr ⟨_,hc true,_,hc true,by rw [fe]; funext x; simp [GateOp.eval, bin]⟩
        · rcases hop with rfl | rfl | rfl
          · exact Or.inr ⟨_,hw a,_,hw a,by rw [fe]; funext x; simp [GateOp.eval, bin]⟩
          · exact Or.inr ⟨_,hw a,_,hw a,by rw [fe]; funext x; simp [GateOp.eval, bin]⟩
          · exact Or.inl ⟨_,hw a,by rw [fe]; funext x; simp [GateOp.eval]⟩
        · rcases hop with rfl | rfl | rfl
          · exact (good ⟨a,b,rfl,rfl⟩).elim
          · exact Or.inr ⟨_,hw a,_,hw b,by rw [fe]; funext x; simp [GateOp.eval, bin]⟩
          · exact Or.inl ⟨_,hw a,by rw [fe]; funext x; simp [GateOp.eval]⟩
        · simp at hlen
    let ρ : Wd (X n) → X n := fun z => Function.update z.1 y z.2
    have hW : Rch (oldW (initial n) ∪ {yv}) (Bad (fun _ => true) g) (C.gates.take j).length := by
      apply transportR (fun (x : X n) (z : Wd (X n)) => x = ρ z) hR
      · rintro v (⟨b,rfl⟩ | ⟨i,rfl⟩)
        · exact ⟨fun _ => b,Or.inl (oldConst (fun b => Or.inl ⟨b,rfl⟩) b),by rintro x z rfl; rfl⟩
        · by_cases hi : i = y
          · subst hi
            exact ⟨yv,Or.inr rfl,by rintro x z rfl; simp [ρ, yv]⟩
          · exact ⟨(fun x : X n => x i) ∘ Prod.fst,Or.inl ⟨_,Or.inr ⟨i,rfl⟩,rfl⟩,
              by rintro x z rfl; simp [ρ, hi]⟩
      · intro U U' hU hm
        have tg : Tgt (fun _ => true) g (f ∘ ρ) :=
          ⟨fun z => by simp [f, ρ],fun z => by simp [f, ρ, fixed hy]⟩
        rcases hU with ⟨a,ha,e⟩ | ⟨a,ha,b,hb,e⟩
        · obtain ⟨a',ha',ea⟩ := hm a ha
          refine ⟨f ∘ ρ,tg,Or.inl ⟨a',ha',funext fun z => ?_⟩⟩
          show f (ρ z) = !(a' z)
          rw [e]
          simp only [ea _ z rfl]
        · obtain ⟨a',ha',ea⟩ := hm a ha
          obtain ⟨b',hb',eb⟩ := hm b hb
          refine ⟨f ∘ ρ,tg,Or.inr ⟨a',ha',b',hb',funext fun z => ?_⟩⟩
          show f (ρ z) = bin false a' b' z
          rw [e]
          simp [bin, ea _ z rfl, eb _ z rfl]
    obtain ⟨Gs,hT,d⟩ := main g nc _ (initial n) (fun _ => true) (fun b => Or.inl ⟨b,rfl⟩) hW
    have d' : Der (initial n) (Gs ∘ fun x : X n => (x, x y)) (C.gates.take j).length :=
      projectD _ d (by
        rintro _ ⟨u,(⟨u0,hu0,rfl⟩ | rfl),rfl⟩
        · exact hu0
        · exact Or.inr ⟨y,rfl⟩)
    have eqf : (Gs ∘ fun x : X n => (x, x y)) = f := funext fun x => by
      show Gs (x, x y) = (x y && g x)
      cases hx : x y
      · simpa using hT.1 x
      · simpa using hT.2 x
    rw [eqf] at d'
    obtain ⟨D,hD,hsz,hevD⟩ := equivCan f _ ncf (toCan d')
    have hle := hmin.2 D hD (by rw [hfun]; exact funext hevD)
    simp only [Circuit.size] at hle hsz
    omega


end PEqualNP.Outside.L_meta_425_aux

theorem PEqualNP.Outside.L_meta_425 : ∀ (n : ℕ) (y : Fin n) (g : (Fin n → Bool) → Bool) (C : PEqualNP.CircuitLowerBounds.Circuit), (∃ x x' : Fin n → Bool, g x ≠ g x') → (∀ x : Fin n → Bool, g (Function.update x y (!(x y))) = g x) → PEqualNP.MetaComplexity.IsMinimalCircuit n C → PEqualNP.MetaComplexity.circuitFun n C = (fun x : Fin n → Bool => x y && g x) → ∃ j a b : ℕ, C.output = n + j ∧ C.gates[j]? = some ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [a, b]⟩ := by
  intro n y g C nc hy hmin hfun
  exact PEqualNP.Outside.L_meta_425_aux.andOut y g C nc hy hmin hfun
