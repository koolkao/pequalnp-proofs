import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171467

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

abbrev Fn (U : Type) := U → Bool
def K {U : Type} (b : Bool) : Fn U := fun _ => b
def mix {U : Type} (o : Bool) (x y : Fn U) : Fn U :=
  fun u => if o then x u && y u else x u || y u
def Av {U : Type} (S : Set (Fn U)) (x : Fn U) := x ∈ S ∨ ∃ b, x = K b
def Can {U : Type} : ℕ → Set (Fn U) → Fn U → Prop
  | 0, S, f => Av S f
  | k+1, S, f => Av S f ∨ ∃ o x y, Av S x ∧ Av S y ∧ Can k (insert (mix o x y) S) f

theorem doneC {U k S} {f : Fn U} (h : Av S f) : Can k S f := by
  cases k <;> first | exact h | exact Or.inl h

theorem avLift {U} {S T : Set (Fn U)} (h : ∀ x ∈ S, Av T x) {x} (hx : Av S x) : Av T x :=
  hx.elim (h x) Or.inr

theorem weak {U k} {S T : Set (Fn U)} {f} (h : Can k S f) (i : ∀ x ∈ S, Av T x) : Can k T f := by
  induction k generalizing S T with
  | zero => exact avLift i h
  | succ k ih =>
    rcases h with h | ⟨o,x,y,hx,hy,h⟩
    · exact Or.inl (avLift i h)
    · refine Or.inr ⟨o,x,y,avLift i hx,avLift i hy,ih h ?_⟩
      intro z hz
      rcases Set.mem_insert_iff.mp hz with rfl|hz
      · exact Or.inl (Set.mem_insert _ _)
      · exact avLift (fun a ha => Or.inl (Set.mem_insert_of_mem _ ha)) (i z hz)

theorem collapse {U k S} {z f : Fn U} (hz : Av S z) (h : Can k (insert z S) f) : Can k S f :=
  weak h (fun _ ha => (Set.mem_insert_iff.mp ha).elim (fun e => e ▸ hz) Or.inl)

theorem more {U k l S} {f : Fn U} (h : Can k S f) (hk : k ≤ l) : Can l S f := by
  induction k generalizing S l with
  | zero => exact doneC h
  | succ k ih =>
    cases l with
    | zero => omega
    | succ l =>
      rcases h with h|⟨o,x,y,hx,hy,h⟩
      · exact Or.inl h
      · exact Or.inr ⟨o,x,y,hx,hy,ih h (by omega)⟩

theorem mixC {U} (o b : Bool) (x : Fn U) :
    (mix o (K b) x = x ∨ ∃ c, mix o (K b) x = K c) ∧
    (mix o x (K b) = x ∨ ∃ c, mix o x (K b) = K c) := by
  cases o <;> cases b <;> constructor <;> first
    | solve | left; funext u; simp [mix,K]
    | solve | right; refine ⟨true, ?_⟩; funext u; simp [mix,K]
    | right; exact ⟨false, by funext u; simp [mix,K]⟩

theorem mixZero {U} (o : Bool) (x : Fn U) : mix o (K false) x = (if o then K false else x) ∧
    mix o x (K false) = (if o then K false else x) := by cases o <;> constructor <;> funext u <;> simp [mix,K]

def im {U V} (p : V → U) (S : Set (Fn U)) : Set (Fn V) := (fun x => x ∘ p) '' S

theorem mapped {U V k S} {f : Fn U} (h : Can k S f) (p : V → U) :
    Can k (im p S) (f ∘ p) := by
  have lift (T : Set (Fn U)) (x : Fn U) (a : Av T x) : Av (im p T) (x ∘ p) := by
    rcases a with a|⟨b,rfl⟩
    · exact Or.inl ⟨_,a,rfl⟩
    · exact Or.inr ⟨b,rfl⟩
  induction k generalizing S with
  | zero => exact lift _ _ h
  | succ k ih =>
    rcases h with h|⟨o,x,y,hx,hy,h⟩
    · exact Or.inl (lift _ _ h)
    · refine Or.inr ⟨o,_,_,lift _ _ hx,lift _ _ hy,weak (ih h) ?_⟩
      rintro _ ⟨z,hz,rfl⟩
      rcases Set.mem_insert_iff.mp hz with rfl|hz
      · exact Or.inl (Set.mem_insert _ _)
      · exact Or.inl (Set.mem_insert_of_mem _ ⟨_,hz,rfl⟩)

theorem propertyC {U k S} {f : Fn U} (h : Can k S f) (P : Fn U → Prop)
    (hc : ∀ b, P (K b)) (hm : ∀ o x y, P x → P y → P (mix o x y))
    (hs : ∀ x ∈ S, P x) : P f := by
  have aux (T : Set (Fn U)) (ht : ∀ x ∈ T, P x) (z) (hz : Av T z) : P z :=
    hz.elim (ht _) (fun ⟨_,e⟩ => e ▸ hc _)
  induction k generalizing S with
  | zero => exact aux _ hs _ h
  | succ k ih =>
    rcases h with h|⟨o,x,y,hx,hy,h⟩
    · exact aux _ hs _ h
    · exact ih h (fun _ hz => (Set.mem_insert_iff.mp hz).elim
        (fun e => e ▸ hm _ _ _ (aux _ hs _ hx) (aux _ hs _ hy)) (hs _))

theorem cut {U k S} {f x : Fn U} (h : Can k (insert x S) f) (hne : f ≠ x) :
    Can k S f ∨ ∀ {V : Type} (p : V → U), x ∘ p = K false →
      ∃ j, j+1 ≤ k ∧ Can j (im p (insert x S)) (f ∘ p) := by
  classical
  have av (T : Set (Fn U)) (z) (hz : Av (insert x T) z) (ne : z ≠ x) : Av T z := by
    rcases hz with hz|hc
    · exact Or.inl ((Set.mem_insert_iff.mp hz).resolve_left ne)
    · exact Or.inr hc
  induction k generalizing S with
  | zero => exact Or.inl (av _ _ h hne)
  | succ k ih =>
    rcases h with h|⟨o,a,b,ha,hb,ht⟩
    · exact Or.inl (Or.inl (av _ _ h hne))
    by_cases hits : a = x ∨ b = x
    · right
      intro V p hp
      refine ⟨k,le_rfl,weak (mapped ht p) ?_⟩
      rintro _ ⟨z,hz,rfl⟩
      rcases Set.mem_insert_iff.mp hz with rfl|hz
      · have avm (z) (hz : Av (insert x S) z) : Av (im p (insert x S)) (z ∘ p) := by
          rcases hz with h|⟨v,rfl⟩
          · exact Or.inl ⟨_,h,rfl⟩
          · exact Or.inr ⟨v,rfl⟩
        change Av _ (mix o (a ∘ p) (b ∘ p))
        rcases hits with rfl|rfl
        · rw [hp,(mixZero ..).1]; cases o <;> first | exact avm _ hb | exact Or.inr ⟨false,rfl⟩
        · rw [hp,(mixZero ..).2]; cases o <;> first | exact avm _ ha | exact Or.inr ⟨false,rfl⟩
      · exact Or.inl ⟨_,hz,rfl⟩
    · rw [Set.insert_comm] at ht
      rcases ih ht with hh|hh
      · exact Or.inl (Or.inr ⟨o,a,b,av _ _ ha (fun e => hits (.inl e)),av _ _ hb (fun e => hits (.inr e)),hh⟩)
      · right
        intro V p hp
        obtain ⟨j,hj,h⟩ := hh p hp
        have am (z) (hz : Av (insert x S) z) : Av (im p (insert x S)) (z ∘ p) := mapped (k := 0) hz p
        refine ⟨j+1,by omega,Or.inr ⟨o,_,_,am _ ha,am _ hb,weak h ?_⟩⟩
        rintro _ ⟨z,hz,rfl⟩
        rw [Set.insert_comm] at hz
        rcases Set.mem_insert_iff.mp hz with rfl|hz
        · exact Or.inl (Set.mem_insert _ _)
        · exact Or.inl (Set.mem_insert_of_mem _ ⟨_,hz,rfl⟩)


abbrev Ix (n m : ℕ) := Fin n ⊕ Fin m
abbrev Val (n m : ℕ) := Ix n m → Bool
def atom {I : Type} (i : I) : Fn (I → Bool) := fun z => z i
def atoms (I : Type) : Set (Fn (I → Bool)) := Set.range atom
def bits {n m} (z : Val n m) := List.ofFn (fun a => z (.inl a)) ++ List.ofFn (fun b => z (.inr b))
def cell {n m} (a : Fin n) (b : Fin m) : Val n m :=
  Sum.elim (fun i => decide (i = a)) (fun j => decide (j = b))
def sig {n m} (G : List Gate) (i : ℕ) : Fn (Val n m) :=
  fun z => (Circuit.mk G i).eval (bits z)
def legal (G : List Gate) : Prop := Monotone2 ⟨G,0⟩
theorem bitsLen {n m} (z : Val n m) : (bits z).length = n+m := by simp [bits]
theorem initL {n m} (a : Fin n) : sig (m := m) [] a.val = atom (.inl a) := by
  funext z
  change (bits z).getD a.val false = _
  simp [bits,List.getD_eq_getElem?_getD,List.getElem?_append,a.isLt,atom]
theorem initR {n m} (b : Fin m) : sig (n := n) [] (n+b.val) = atom (.inr b) := by
  funext z
  change (bits z).getD (n+b.val) false = _
  simp [bits,List.getD_eq_getElem?_getD,atom]
theorem initAll {n m} (i : ℕ) : Av (atoms (Ix n m)) (sig [] i) := by
  by_cases h : i < n
  · exact Or.inl ⟨.inl ⟨i,h⟩,(initL _).symm⟩
  by_cases hh : i < n+m
  · let b : Fin m := ⟨i-n,by omega⟩
    have e : n+b.val=i := by dsimp [b]; omega
    rw [← e]; exact Or.inl ⟨.inr b,(initR _).symm⟩
  · right; refine ⟨false,?_⟩; funext z
    change (bits z).getD i false = false
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by rw [bitsLen]; omega : (bits z).length ≤ i)]

theorem wireLength (G : List Gate) (v : List Bool) :
    ((Circuit.mk G 0).wires v).length = v.length + G.length := by
  induction G using List.reverseRecOn with
  | nil => simp [Circuit.wires]
  | append_singleton G g ih => simpa [Circuit.wires,List.foldl_append,Nat.add_assoc] using congrArg Nat.succ ih

def gateFn {U} (g : Gate) (w : ℕ → Fn U) : Fn U := fun z => g.op.eval (g.inputs.map fun i => w i z)

theorem sigGate {n m} (G : List Gate) (g : Gate) (i : ℕ) :
    sig (n := n) (m := m) (G ++ [g]) i =
      if i = n+m+G.length then gateFn g (sig G) else sig G i := by
  funext z
  let w := (Circuit.mk G 0).wires (bits z)
  have hw : w.length = n+m+G.length := (wireLength ..).trans (by rw [bitsLen])
  have sn : (Circuit.mk (G++[g]) i).wires (bits z) = w ++ [gateFn g (sig G) z] := by
    simp [w,Circuit.wires,List.foldl_append,gateFn,sig,Circuit.eval]
  change ((Circuit.mk (G++[g]) i).wires (bits z)).getD i false = _
  rw [sn]
  split_ifs with e
  · rw [← hw] at e; subst i; simp [List.getD_eq_getElem?_getD]
  · change _ = w.getD i false
    by_cases hi : i < w.length
    · simp [List.getD_eq_getElem?_getD,List.getElem?_append,hi]
    · have q : w.length+1 ≤ i := by omega
      simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by simpa using q : (w ++ [_]).length ≤ i),
        List.getElem?_eq_none (by omega : w.length ≤ i)]

theorem gateForm {U} (g : Gate) (w : ℕ → Fn U)
    (hg : g.op ∈ ({GateOp.and,.or} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    (∃ b, gateFn g w = K b) ∨ (∃ i, gateFn g w = w i) ∨ ∃ o i j, gateFn g w = mix o (w i) (w j) := by
  rcases g with ⟨op,l⟩
  obtain ⟨hop,hl⟩ := hg
  change op = .and ∨ op = .or at hop
  change l.length ≤ 2 at hl
  cases l with
  | nil => left; rcases hop with rfl|rfl; exact ⟨true,rfl⟩; exact ⟨false,rfl⟩
  | cons i l =>
    cases l with
    | nil => right; left; refine ⟨i,?_⟩; funext z; rcases hop with rfl|rfl <;> simp [gateFn,GateOp.eval]
    | cons j l =>
      cases l with
      | cons k t => simp at hl
      | nil =>
        right; right; rcases hop with rfl|rfl
        · refine ⟨true,i,j,?_⟩; funext z; simp [gateFn,GateOp.eval,mix]
        · refine ⟨false,i,j,?_⟩; funext z; simp [gateFn,GateOp.eval,mix]

theorem fromG {n m} (G : List Gate) (hG : legal G) (k : ℕ) (f : Fn (Val n m))
    (h : Can k (Set.range (sig G)) f) : Can (G.length+k) (atoms (Ix n m)) f := by
  induction G using List.reverseRecOn generalizing k with
  | nil => exact more (weak h (fun _ ⟨i,e⟩ => e ▸ initAll i)) (by simp)
  | append_singleton G g ih =>
    have lg : legal G := fun a ha => hG a (by simp [ha])
    let w := sig (n := n) (m := m) G
    have tailH : Can k (insert (gateFn g w) (Set.range w)) f := by
      apply weak h
      rintro _ ⟨i,rfl⟩
      rw [sigGate]; split
      · exact Or.inl (Set.mem_insert _ _)
      · exact Or.inl (Set.mem_insert_of_mem _ ⟨_,rfl⟩)
    have stepH : Can (k+1) (Set.range w) f := by
      rcases gateForm g w (hG g (by simp)) with ⟨b,e⟩|⟨i,e⟩|⟨o,i,j,e⟩ <;> rw [e] at tailH
      · exact more (collapse (Or.inr ⟨b,rfl⟩) tailH) (by omega)
      · exact more (collapse (Or.inl ⟨i,rfl⟩) tailH) (by omega)
      · exact Or.inr ⟨o,_,_,Or.inl ⟨i,rfl⟩,Or.inl ⟨j,rfl⟩,tailH⟩
    exact more (ih lg _ stepH) (by simp; omega)

abbrev Block (I : Type) := Finset I
def joinB {I : Type} (b : Block I) : Fn (I → Bool) :=
  fun z => decide (∃ i ∈ b, z i = true)
def basis {I : Type} (B : Set (Block I)) := joinB '' B
def kill {I : Type} [DecidableEq I] (d : Block I) (z : I → Bool) : I → Bool :=
  fun i => if i ∈ d then false else z i
theorem joinKill {I : Type} [DecidableEq I] {d b : Block I} (h : b ⊆ d) :
    joinB b ∘ kill d = K false := by
  funext z
  simp only [Function.comp_apply,joinB,K,decide_eq_false_iff_not]
  rintro ⟨i,hi,e⟩; simp [kill,h hi] at e
theorem joinUnion {I : Type} [DecidableEq I] (a b : Block I) :
    joinB (a∪b) = mix false (joinB a) (joinB b) := by
  funext z; apply Bool.eq_iff_iff.mpr
  simp [joinB,mix]; aesop
theorem joinOne {I : Type} [DecidableEq I] (i : I) : joinB {i} = atom i := by
  funext z; simp [joinB,atom]
theorem joinAgree {I} {b : Block I} {z w : I → Bool} (h : ∀ i ∈ b, z i = w i) :
    joinB b z = joinB b w := by
  apply Bool.eq_iff_iff.mpr; simp only [joinB,decide_eq_true_eq]; constructor <;> rintro ⟨i,hi,e⟩
  · exact ⟨i,hi,(h i hi).symm.trans e⟩
  · exact ⟨i,hi,(h i hi).trans e⟩
theorem joinCell {n m} (b : Block (Ix n m)) (a : Fin n) (v : Fin m) :
    joinB b (cell a v) = true ↔ Sum.inl a ∈ b ∨ Sum.inr v ∈ b := by
  simp only [joinB,decide_eq_true_eq]
  constructor
  · rintro ⟨i,hi,h⟩; cases i with
    | inl i => change decide (i=a) = true at h; obtain rfl := of_decide_eq_true h; exact Or.inl hi
    | inr i => change decide (i=v) = true at h; obtain rfl := of_decide_eq_true h; exact Or.inr hi
  · rintro (h|h)
    · exact ⟨_,h,by simp [cell]⟩
    · exact ⟨_,h,by simp [cell]⟩

theorem mixOrder (o a b c d : Bool) : a ≤ c → b ≤ d →
    (if o then a && b else a || b) ≤ (if o then c && d else c || d) := by decide +revert
theorem canOrder {U k S} {f : Fn U} (h : Can k S f) (z w : U) (hq : ∀ x ∈ S, x z ≤ x w) :
    f z ≤ f w := propertyC h (fun x => x z ≤ x w) (fun _ => le_rfl)
      (fun o x y => mixOrder o (x z) (y z) (x w) (y w)) hq

def Sep {I} (B : Set (Block I)) := ∀ a ∈ B, ∀ b ∈ B, ∀ i ∈ a, i ∈ b → a = b
def Shape {n m} (b : Block (Ix n m)) :=
  (∃ i, b = {i}) ∨ ∃ (a : Fin n) (v : Fin m), b = {.inl a,.inr v}
def Essential {I : Type} (f : Fn (I → Bool)) := ∀ i, ∃ z w, (∀ j, j ≠ i → z j = w j) ∧ f z ≠ f w
def Twins {n m} (f : Fn (Val n m)) :=
  (∀ a a' : Fin n, a ≠ a' → ∃ b, f (cell a b) ≠ f (cell a' b)) ∧
  (∀ b b' : Fin m, b ≠ b' → ∃ a, f (cell a b) ≠ f (cell a b'))

theorem shapeOf {n m k B} {f : Fn (Val n m)} (h : Can k (basis B) f) (ds : Sep B)
    (tw : Twins f) {b} (hb : b ∈ B) (ne : b.Nonempty) : Shape b := by
  classical
  have same {i j} (hi : i∈b) (hj : j∈b) (c) (hc : c∈B) : i∈c ↔ j∈c := by
    constructor
    · intro e; rwa [← ds _ hb _ hc _ hi e]
    · intro e; rwa [← ds _ hb _ hc _ hj e]
  have rows {a a' : Fin n} (ha : Sum.inl a ∈ b) (ha' : Sum.inl a' ∈ b) : a = a' := by
    by_contra hn
    obtain ⟨v,hv⟩ := tw.1 _ _ hn
    apply hv
    apply propertyC h (fun x => x (cell a v) = x (cell a' v)) (fun _ => rfl)
      (fun o x y hx hy => by simp only [mix,hx,hy])
    rintro _ ⟨c,hc,rfl⟩; apply Bool.eq_iff_iff.mpr
    rw [joinCell,joinCell,same ha ha' c hc]
  have cols {v v' : Fin m} (hv : Sum.inr v ∈ b) (hv' : Sum.inr v' ∈ b) : v = v' := by
    by_contra hn
    obtain ⟨a,ha⟩ := tw.2 _ _ hn
    apply ha
    apply propertyC h (fun x => x (cell a v) = x (cell a v')) (fun _ => rfl)
      (fun o x y hx hy => by simp only [mix,hx,hy])
    rintro _ ⟨c,hc,rfl⟩; apply Bool.eq_iff_iff.mpr
    rw [joinCell,joinCell,same hv hv' c hc]
  have ri {a : Fin n} (ha : Sum.inl a ∈ b) (i : Fin n) : Sum.inl i ∈ b ↔ i = a := ⟨fun h => rows h ha,fun e => e ▸ ha⟩
  have ci {v : Fin m} (hv : Sum.inr v ∈ b) (i : Fin m) : Sum.inr i ∈ b ↔ i = v := ⟨fun h => cols h hv,fun e => e ▸ hv⟩
  by_cases hr : ∃ a : Fin n, Sum.inl a ∈ b
  · obtain ⟨a,ha⟩ := hr
    by_cases hc : ∃ v : Fin m, Sum.inr v ∈ b
    · obtain ⟨v,hv⟩ := hc
      right; refine ⟨a,v,Finset.ext fun i => ?_⟩
      cases i <;> simp [ri ha,ci hv]
    · left; refine ⟨.inl a,Finset.ext fun i => ?_⟩
      push Not at hc
      cases i <;> simp [ri ha,hc]
  · obtain ⟨i,hi⟩ := ne
    cases i with
    | inl i => exact (hr ⟨_,hi⟩).elim
    | inr v =>
      left; refine ⟨.inr v,Finset.ext fun i => ?_⟩
      push Not at hr
      cases i <;> simp [ci hi,hr]

theorem ignored {I} {k B} {f : Fn (I → Bool)} (h : Can k (basis B) f) (ess : Essential f) (i : I) :
    ∃ b ∈ B, i ∈ b := by
  classical
  by_contra! hn
  obtain ⟨z,w,eq,diff⟩ := ess i
  apply diff
  apply propertyC h (fun x => x z = x w) (fun _ => rfl) (fun o x y hx hy => by simp only [mix,hx,hy])
  rintro _ ⟨b,hb,rfl⟩
  exact joinAgree (fun j hj => eq j (fun e => hn b hb (e ▸ hj)))

theorem notSmall {n m} {f : Fn (Val n m)} (hn : 3 ≤ n) (ess : Essential f)
    {a b : Block (Ix n m)} (ha : Shape a) (hb : Shape b)
    (x : Fn (Val n m)) (dep : ∀ z w, (∀ i ∈ a ∪ b, z i = w i) → x z = x w) : f ≠ x := by
  classical
  have bound (c : Block (Ix n m)) (hc : Shape c) : ∃ r : Fin n, ∀ i : Fin n, Sum.inl i ∈ c → i=r := by
    rcases hc with ⟨i,rfl⟩|⟨r,v,rfl⟩
    · cases i with
      | inl r => exact ⟨r,by simp⟩
      | inr v => exact ⟨⟨0,by omega⟩,by simp⟩
    · exact ⟨r,by simp⟩
  obtain ⟨r,hr⟩ := bound a ha
  obtain ⟨s,hs⟩ := bound b hb
  have ex : ∃ t : Fin n, t ∉ ({r,s} : Finset (Fin n)) := by
    by_contra! bad
    have incl : (Finset.univ : Finset (Fin n)) ⊆ {r,s} := fun i _ => bad i
    have q := Finset.card_le_card incl
    have p := Finset.card_insert_le r ({s} : Finset (Fin n))
    simp only [Finset.card_univ,Fintype.card_fin,Finset.card_singleton] at q p
    omega
  obtain ⟨t,ht⟩ := ex
  obtain ⟨z,w,eq,diff⟩ := ess (.inl t)
  rintro rfl
  apply diff
  apply dep z w
  intro i hi; apply eq
  rintro rfl
  rcases Finset.mem_union.mp hi with h|h
  · exact ht (by simp [hr _ h])
  · exact ht (by simp [hs _ h])

def Prep {I : Type} [DecidableEq I] (B : Set (Block I)) (d : Block I) (c : ℕ) :=
  ∀ {k f}, Can k (im (kill d) (basis B)) f → Can (c+k) (atoms I) f
def extra {I} (d : Block I) := if d.card = 1 then 0 else 1
def Cheap {I : Type} [DecidableEq I] (B : Set (Block I)) (c : ℕ) :=
  ∀ d ∈ B, ∃ l, l + extra d ≤ c ∧ Prep B d l
def Found {n m} (f : Fn (Val n m)) (s : ℕ) :=
  ∃ (d : Block (Ix n m)) (j : ℕ), Shape d ∧ (∀ a v, Sum.inl a ∈ d → Sum.inr v ∈ d → f (cell a v) = false) ∧
    j + 2 + extra d ≤ s ∧ Can j (atoms (Ix n m)) (f ∘ kill d)

theorem falsePair {n m B k} {f : Fn (Val n m)} (h : Can k (basis B) f) (ds : Sep B)
    (hz : ∀ a, ∃ v, f (cell a v) = false) {d} (hd : d ∈ B) :
    ∀ a v, Sum.inl a ∈ d → Sum.inr v ∈ d → f (cell a v) = false := by
  intro a v ha hv
  obtain ⟨w,hw⟩ := hz a
  have e := canOrder h (cell a v) (cell a w) (by
    rintro _ ⟨b,hb,rfl⟩
    cases e : joinB b (cell a v) with
    | false => exact Bool.false_le _
    | true =>
      have : Sum.inl a ∈ b := ((joinCell ..).mp e).elim id (fun q => ds _ hd _ hb _ hv q ▸ ha)
      rw [(joinCell ..).mpr (Or.inl this)])
  rw [hw] at e; exact le_antisymm e (Bool.false_le _)

theorem peel {n m k B T c s} {f g : Fn (Val n m)} {d : Block (Ix n m)}
    (sub : T ⊆ B) (hd : d ∈ B) (shape : Shape d)
    (fp : ∀ a v, Sum.inl a ∈ d → Sum.inr v ∈ d → f (cell a v) = false)
    (cheap : Cheap B c) (budget : c+(k+1) ≤ s) (nf : f ≠ joinB d)
    (ag : Av (im (kill d) (basis B)) (g ∘ kill d))
    (h : Can k (insert g (basis T)) f) :
    Found f s ∨ Can k (insert g (basis (T \ {d}))) f := by
  classical
  let R := insert g (basis (T \ {d}))
  have sub' : Can k (insert (joinB d) R) f := by
    apply weak h
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl|⟨b,hb,rfl⟩
    · exact Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    · by_cases e : b=d
      · subst b; exact Or.inl (Set.mem_insert _ _)
      · exact Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨b,⟨hb,e⟩,rfl⟩))
  rcases cut sub' nf with keep|win
  · exact Or.inr keep
  · obtain ⟨j,hj,out⟩ := win (kill d) (joinKill (Finset.Subset.refl d))
    obtain ⟨l,hl,pre⟩ := cheap d hd
    refine Or.inl ⟨d,l+j,shape,fp,by omega,pre (weak out ?_)⟩
    rintro _ ⟨x,hx,rfl⟩
    rcases Set.mem_insert_iff.mp hx with rfl|hx
    · exact Or.inl ⟨_,⟨d,hd,rfl⟩,rfl⟩
    rcases Set.mem_insert_iff.mp hx with rfl|⟨b,hb,rfl⟩
    · exact ag
    · exact Or.inl ⟨_,⟨b,sub hb.1,rfl⟩,rfl⟩

theorem mergePrep {I : Type} [DecidableEq I] {B T : Set (Block I)} {a b : Block I}
    (ta : T ⊆ B) (ha : a∈B) (hb : b∈B) (d : Block I) {l} (pre : Prep B d l) :
    Prep (insert (a∪b) T) d (l+1) := by
  intro k f out
  have ax (x : Block I) (hx : x∈B) : Av (im (kill d) (basis B)) (joinB x ∘ kill d) :=
    Or.inl ⟨_,⟨_,hx,rfl⟩,rfl⟩
  apply more (pre (k := k+1) (Or.inr ⟨false,_,_,ax a ha,ax b hb,weak out ?_⟩)) (by omega)
  rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
  rcases Set.mem_insert_iff.mp hz with rfl|hz
  · rw [joinUnion]; exact Or.inl (Set.mem_insert _ _)
  · exact Or.inl (Set.mem_insert_of_mem _ ⟨_,⟨_,ta hz,rfl⟩,rfl⟩)

theorem stage {n m} {f : Fn (Val n m)} (hn : 3 ≤ n) (ess : Essential f) (tw : Twins f)
    (hz : ∀ a, ∃ v, f (cell a v) = false) (s k c : ℕ) (B : Set (Block (Ix n m)))
    (budget : c+k ≤ s) (prog : Can k (basis B) f) (ds : Sep B) (ne : ∀ d ∈ B, d.Nonempty)
    (full : ∀ d, Prep B d c) (cheap : Cheap B c) : Found f s := by
  classical
  have shape (d) (hd : d∈B) := shapeOf prog ds tw hd (ne d hd)
  have nf (d) (hd : d∈B) : f ≠ joinB d :=
    notSmall hn ess (shape d hd) (shape d hd) _ (fun _ _ h => joinAgree (fun _ hi => h _ (Finset.mem_union_left _ hi)))
  have nav : ¬ Av (basis B) f := by
    rintro (⟨d,hd,e⟩|⟨b,rfl⟩)
    · exact nf _ hd e.symm
    · obtain ⟨_,_,_,h⟩ := ess (.inl ⟨0,by omega⟩); exact h rfl
  induction k generalizing c B with
  | zero => exact (nav prog).elim
  | succ k ih =>
    have recur (B' : Set (Block (Ix n m))) (c') (hc : c'+k ≤ s) (p : Can k (basis B') f)
        (ds' : Sep B') (ne' : ∀ d ∈ B', d.Nonempty) (fp : ∀ d, Prep B' d c') (cp : Cheap B' c') : Found f s := by
      apply ih c' B' hc p ds' ne' fp cp
      all_goals first
        | exact fun d hd => shapeOf p ds' tw hd (ne' d hd)
        | intro d hd; exact notSmall hn ess (shapeOf p ds' tw hd (ne' d hd)) (shapeOf p ds' tw hd (ne' d hd)) (joinB d)
            (fun _ _ h => joinAgree (fun _ hi => h _ (Finset.mem_union_left _ hi)))
        | rintro (⟨d,hd,e⟩|⟨b,rfl⟩)
          · exact notSmall hn ess (shapeOf p ds' tw hd (ne' d hd)) (shapeOf p ds' tw hd (ne' d hd)) (joinB d)
              (fun _ _ h => joinAgree (fun _ hi => h _ (Finset.mem_union_left _ hi))) e.symm
          · obtain ⟨_,_,_,h⟩ := ess (.inl ⟨0,by omega⟩); exact h rfl
    have again (p : Can k (basis B) f) := recur B c (by omega) p ds ne full cheap
    obtain ⟨o,x,y,hx,hy,tailH⟩ := prog.resolve_left nav
    have triv (av : Av (basis B) (mix o x y)) := again (collapse av tailH)
    rcases hx with ⟨a,ha,rfl⟩|⟨q,rfl⟩
    case inr =>
      rcases (mixC o q y).1 with e|e
      · exact triv (by rw [e]; exact hy)
      · exact triv (Or.inr e)
    rcases hy with ⟨b,hb,rfl⟩|⟨q,rfl⟩
    case inr =>
      rcases (mixC o q (joinB a)).2 with e|e
      · exact triv (by rw [e]; exact Or.inl ⟨_,ha,rfl⟩)
      · exact triv (Or.inr e)
    by_cases eq : a=b
    · subst b
      have e : mix o (joinB a) (joinB a) = joinB a := by funext z; cases o <;> simp [mix]
      exact triv (by rw [e]; exact Or.inl ⟨_,ha,rfl⟩)
    let g := mix o (joinB a) (joinB b)
    have avA : Av (im (kill a) (basis B)) (g ∘ kill a) := by
      change Av _ (mix o (joinB a ∘ kill a) (joinB b ∘ kill a))
      rw [joinKill (Finset.Subset.refl a),(mixZero ..).1]
      cases o
      · exact Or.inl ⟨_,⟨_,hb,rfl⟩,rfl⟩
      · exact Or.inr ⟨false,rfl⟩
    have avB : Av (im (kill b) (basis B)) (g ∘ kill b) := by
      change Av _ (mix o (joinB a ∘ kill b) (joinB b ∘ kill b))
      rw [joinKill (Finset.Subset.refl b),(mixZero ..).2]
      cases o
      · exact Or.inl ⟨_,⟨_,ha,rfl⟩,rfl⟩
      · exact Or.inr ⟨false,rfl⟩
    rcases peel (Set.Subset.rfl) ha (shape _ ha) (falsePair prog ds hz ha) cheap budget (nf _ ha) avA tailH with win|p
    · exact win
    rcases peel (Set.sdiff_subset : B \ {a} ⊆ B) hb (shape _ hb) (falsePair prog ds hz hb) cheap budget (nf _ hb) avB p with win|p
    · exact win
    let T := (B \ {a}) \ {b}
    have incl : T ⊆ B := fun _ h => h.1.1
    have dis (d) (hd : d∈T) (i) (hi : i∈a∪b) : i∉d := by
      intro e
      rcases Finset.mem_union.mp hi with h|h
      · exact hd.1.2 (ds _ (incl hd) _ ha _ e h)
      · exact hd.2 (ds _ (incl hd) _ hb _ e h)
    cases o with
    | false =>
      let B' := insert (a∪b) T
      have out : Can k (basis B') f := by
        apply weak p
        intro x hx
        rcases Set.mem_insert_iff.mp hx with rfl|⟨d,hd,rfl⟩
        · exact Or.inl ⟨_,Set.mem_insert _ _,joinUnion a b⟩
        · exact Or.inl ⟨_,Set.mem_insert_of_mem _ hd,rfl⟩
      apply recur B' (c+1) (by omega) out
      · intro u hu v hv i hi hj
        rcases Set.mem_insert_iff.mp hu with rfl|hu <;> rcases Set.mem_insert_iff.mp hv with rfl|hv
        · rfl
        · exact (dis _ hv _ hi hj).elim
        · exact (dis _ hu _ hj hi).elim
        · exact ds _ (incl hu) _ (incl hv) _ hi hj
      · intro d hd; rcases Set.mem_insert_iff.mp hd with rfl|hd
        · exact (ne _ ha).mono Finset.subset_union_left
        · exact ne _ (incl hd)
      · intro d; exact mergePrep incl ha hb d (full d)
      · intro d hd; rcases Set.mem_insert_iff.mp hd with e|hd
        · subst d
          refine ⟨c,?_,?_⟩
          · unfold extra; split <;> omega
          · intro j z h; apply full (a∪b) (weak h ?_)
            rintro _ ⟨_,⟨u,hu,rfl⟩,rfl⟩
            rcases Set.mem_insert_iff.mp hu with rfl|hu
            · exact Or.inr ⟨false,joinKill (Finset.Subset.refl _)⟩
            · exact Or.inl ⟨_,⟨_,incl hu,rfl⟩,rfl⟩
        · obtain ⟨l,hl,pre⟩ := cheap _ (incl hd)
          exact ⟨l+1,by omega,mergePrep incl ha hb d pre⟩
    | true =>
      have ng : f ≠ mix true (joinB a) (joinB b) := notSmall hn ess (shape _ ha) (shape _ hb) _
        (fun _ _ h => by
          have ea := joinAgree (fun i hi => h i (Finset.mem_union_left b hi))
          have eb := joinAgree (fun i hi => h i (Finset.mem_union_right a hi))
          simp only [mix,ea,eb])
      rcases cut p ng with skip|win
      · obtain ⟨i,hi⟩ := ne _ ha
        obtain ⟨d,hd,e⟩ := ignored skip ess i
        exact (dis _ hd _ (Finset.mem_union_left _ hi) e).elim
      · have zeroG : mix true (joinB a) (joinB b) ∘ kill a = K false := by
          change mix true (joinB a ∘ kill a) (joinB b ∘ kill a) = _
          rw [joinKill (Finset.Subset.refl _),(mixZero ..).1]; rfl
        obtain ⟨j,hj,out⟩ := win (kill a) zeroG
        obtain ⟨l,hl,pre⟩ := cheap _ ha
        refine ⟨a,l+j,shape _ ha,falsePair prog ds hz ha,by omega,pre (weak out ?_)⟩
        rintro _ ⟨x,hx,rfl⟩
        rcases Set.mem_insert_iff.mp hx with rfl|⟨d,hd,rfl⟩
        · exact Or.inr ⟨false,zeroG⟩
        · exact Or.inl ⟨_,⟨_,incl hd,rfl⟩,rfl⟩

theorem findBlock {n m k} {f : Fn (Val n m)} (prog : Can k (atoms (Ix n m)) f)
    (hn : 3 ≤ n) (ess : Essential f) (tw : Twins f) (hz : ∀ a, ∃ v, f (cell a v) = false) : Found f k := by
  classical
  let B : Set (Block (Ix n m)) := Set.range fun i => {i}
  have base : basis B = atoms (Ix n m) := by
    ext x; constructor
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩; exact ⟨_,(joinOne i).symm⟩
    · rintro ⟨i,rfl⟩; exact ⟨{i},⟨i,rfl⟩,joinOne i⟩
  have pre (d) : Prep B d 0 := by
    intro j x h
    rw [Nat.zero_add]
    apply weak h
    rintro _ ⟨_,⟨_,⟨i,rfl⟩,rfl⟩,rfl⟩
    rw [joinOne]
    by_cases hi : i∈d
    · right; refine ⟨false,?_⟩; funext z; simp [Function.comp_apply,atom,kill,hi,K]
    · left; refine ⟨i,?_⟩; funext z; simp [Function.comp_apply,atom,kill,hi]
  apply stage hn ess tw hz k k 0 B (by omega) (base ▸ prog) _ _ pre
  · rintro _ ⟨i,rfl⟩
    exact ⟨0,by simp [extra],pre _⟩
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ t ht ht'
    simp only [Finset.mem_singleton] at ht ht'; rw [← ht,← ht']
  · rintro _ ⟨i,rfl⟩; exact ⟨i,by simp⟩

def Mixed {n m} (f : Fn (Val n m)) :=
  (∀ a (q : Bool), ∃ b, f (cell a b) = q) ∧ (∀ b (q : Bool), ∃ a, f (cell a b) = q)

theorem funcMono {I k} {f : Fn (I → Bool)} (prog : Can k (atoms I) f) : Monotone f := by
  intro z w h; exact canOrder prog _ _ (fun _ ⟨i,e⟩ => e ▸ h i)

def onlyL {n m} (a : Fin n) : Val n m := Sum.elim (fun i => decide (i=a)) (fun _ => false)
def onlyR {n m} (b : Fin m) : Val n m := Sum.elim (fun _ => false) (fun i => decide (i=b))
theorem zeroL {n m} {f : Fn (Val n m)} (mon : Monotone f) (mixed : Mixed f) (a : Fin n) :
    f (onlyL a) = false := by
  obtain ⟨b,h⟩ := mixed.1 a false
  have e : onlyL a ≤ cell a b := by rintro (i|i); exact le_rfl; exact Bool.false_le _
  exact le_antisymm (h ▸ mon e) (Bool.false_le _)
theorem zeroR {n m} {f : Fn (Val n m)} (mon : Monotone f) (mixed : Mixed f) (b : Fin m) :
    f (onlyR b) = false := by
  obtain ⟨a,h⟩ := mixed.2 b false
  have e : onlyR b ≤ cell a b := by rintro (i|i); exact Bool.false_le _; exact le_rfl
  exact le_antisymm (h ▸ mon e) (Bool.false_le _)
theorem essMixed {n m} {f : Fn (Val n m)} (mon : Monotone f) (mixed : Mixed f) : Essential f := by
  intro i; cases i with
  | inl a =>
    obtain ⟨b,h⟩ := mixed.1 a true
    refine ⟨cell a b,onlyR b,?_,by rw [h,zeroR mon mixed]; decide⟩
    rintro (j|j) hj
    · simpa [cell,onlyR] using (show j ≠ a from fun e => hj (congrArg Sum.inl e))
    · rfl
  | inr b =>
    obtain ⟨a,h⟩ := mixed.2 b true
    refine ⟨cell a b,onlyL a,?_,by rw [h,zeroL mon mixed]; decide⟩
    rintro (j|j) hj
    · rfl
    · simpa [cell,onlyL] using (show j ≠ b from fun e => hj (congrArg Sum.inr e))

theorem getProg {n m s} {A : Fin n → Fin m → Bool} (h : RepSizeAtMost A s) :
    ∃ f : Fn (Val n m), Can s (atoms (Ix n m)) f ∧ ∀ a b, f (cell a b) = A a b := by
  obtain ⟨C,lg,cs,rep⟩ := h
  refine ⟨sig C.gates C.output,more (fromG C.gates lg 0 _ (Or.inl ⟨_,rfl⟩)) ?_,rep⟩
  simpa [Circuit.size] using cs


theorem sparse {U k S} {f : Fn U} (h : Can k S f) :
    ∃ T : Finset (Fn U), (∀ x ∈ T, Av S x) ∧ T.card ≤ k+1 ∧
      ∀ z w, (∀ x ∈ T, x z = x w) → f z = f w := by
  classical
  have base (S : Set (Fn U)) (k : ℕ) (hf : Av S f) :
      ∃ T : Finset (Fn U), (∀ x ∈ T, Av S x) ∧ T.card ≤ k+1 ∧
        ∀ z w, (∀ x ∈ T, x z = x w) → f z = f w :=
    ⟨{f},by simpa using hf,by simp,fun _ _ hh => hh f (by simp)⟩
  induction k generalizing S with
  | zero => exact base S 0 h
  | succ k ih =>
    rcases h with hf|⟨o,x,y,hx,hy,tailH⟩
    · exact base S _ hf
    let g := mix o x y
    obtain ⟨T,ht,ct,det⟩ := ih tailH
    have orig (a) (ha : a∈T) (hn : a≠g) : Av S a := by
      rcases ht a ha with e|e
      · exact Or.inl ((Set.mem_insert_iff.mp e).resolve_left hn)
      · exact Or.inr e
    by_cases hg : g∈T
    · let R := T.erase g
      refine ⟨insert x (insert y R),?_,?_,?_⟩
      · intro a ha
        simp only [Finset.mem_insert] at ha
        rcases ha with rfl|rfl|ha
        · exact hx
        · exact hy
        · exact orig _ (Finset.mem_erase.mp ha).2 (Finset.mem_erase.mp ha).1
      · have c₁ := Finset.card_insert_le x (insert y R)
        have c₂ := Finset.card_insert_le y R
        have c₃ : R.card = T.card-1 := Finset.card_erase_of_mem hg
        have c₄ := Finset.card_pos.mpr ⟨g,hg⟩
        omega
      · intro z w agree
        apply det z w
        intro a ha
        by_cases e : a=g
        · subst a
          have ex := agree x (by simp)
          have ey := agree y (by simp)
          simp only [g,mix,ex,ey]
        · exact agree _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨e,ha⟩)))
    · exact ⟨T,fun a ha => orig a ha (fun eq => hg (eq ▸ ha)),by omega,det⟩

theorem baseBound {n m k} {f : Fn (Val n m)} (h : Can k (atoms (Ix n m)) f) (ess : Essential f) :
    n+m ≤ k+1 := by
  classical
  obtain ⟨T,ht,bound,det⟩ := sparse h
  have allAtoms (i : Ix n m) : atom i ∈ T := by
    by_contra miss
    obtain ⟨z,w,e,ne⟩ := ess i
    apply ne; apply det z w
    intro a ha
    rcases ht a ha with ⟨j,rfl⟩|⟨b,rfl⟩
    · exact e j (fun he => miss (he ▸ ha))
    · rfl
  let emb (i : Ix n m) : ↥T := ⟨atom i,allAtoms i⟩
  have inj : Function.Injective emb := by
    intro i j e
    have eq : atom i = atom j := congrArg Subtype.val e
    have a := congrFun eq (fun l => decide (l=i))
    simpa [atom,eq_comm] using a.symm
  have size := Fintype.card_le_of_injective emb inj
  simp only [Ix,Fintype.card_sum,Fintype.card_fin,Fintype.card_coe] at size
  omega

def many {n : ℕ} (p : Fin n → Prop) [DecidablePred p] := (Finset.univ.filter p).card
def robust {n m} (A : Fin n → Fin m → Bool) (t : ℕ) :=
  (∀ a a', a ≠ a' → t < many (fun b => A a b ≠ A a' b)) ∧
  (∀ b b', b ≠ b' → t < many (fun a => A a b ≠ A a b')) ∧
  (∀ a (q : Bool), t < many (fun b => A a b = q)) ∧ (∀ b (q : Bool), t < many (fun a => A a b = q))

theorem witnessOf {n t} {p : Fin n → Prop} [DecidablePred p] (h : t < many p) : ∃ i, p i := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt h); exact ⟨i,(Finset.mem_filter.mp hi).2⟩

theorem wide {n} (x : Fin n → Bool) (h : ∀ q, 1 < many (fun i => x i = q)) : 3 ≤ n := by
  let T := Finset.univ.filter (fun i => x i = true)
  let F := Finset.univ.filter (fun i => x i = false)
  have dis : Disjoint T F := by
    apply Finset.disjoint_left.mpr
    intro i ha hb; have p := (Finset.mem_filter.mp ha).2; have q := (Finset.mem_filter.mp hb).2
    change x i = true at p; change x i = false at q; simp_all
  have cap := Finset.card_le_card (Finset.subset_univ (T∪F))
  rw [Finset.card_union_of_disjoint dis,Finset.card_univ,Fintype.card_fin] at cap
  have hT : 1 < T.card := h true
  have hF : 1 < F.card := h false
  omega

theorem countPull {n l} (e : Fin l ↪ Fin n) (p : Fin n → Prop) [DecidablePred p] :
    many p ≤ many (fun i => p (e i)) + (n-l) := by
  classical
  let R := Finset.univ.map e
  have cover : (Finset.univ.filter p) ⊆ (R.filter p) ∪ (Finset.univ \ R) := by
    intro i hi; by_cases h : i∈R
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h,(Finset.mem_filter.mp hi).2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩)
  have c := (Finset.card_le_card cover).trans (Finset.card_union_le ..)
  have miss := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ R)
  have size : R.card = l := by simp [R]
  have part : (R.filter p).card = many (fun i => p (e i)) := by
    dsimp [R,many]; rw [Finset.filter_map,Finset.card_map]; rfl
  rw [size,Finset.card_univ,Fintype.card_fin] at miss
  rw [part] at c
  change (Finset.univ.filter p).card ≤ _
  omega

theorem robustPull {n m r c t} {A : Fin n → Fin m → Bool} (h : robust A (t+1))
    (x : Fin r ↪ Fin n) (y : Fin c ↪ Fin m) (hr : n ≤ r+1) (hc : m ≤ c+1) :
    robust (fun i j => A (x i) (y j)) t := by
  have row (p : Fin n → Prop) [DecidablePred p] (a : t+1 < many p) :
      t < many (fun i => p (x i)) := by have := countPull x p; omega
  have col (p : Fin m → Prop) [DecidablePred p] (a : t+1 < many p) :
      t < many (fun i => p (y i)) := by have := countPull y p; omega
  exact ⟨fun a b ne => col _ (h.1 _ _ (x.injective.ne ne)),
    fun a b ne => row _ (h.2.1 _ _ (y.injective.ne ne)),
    fun a q => col _ (h.2.2.1 (x a) q),fun b q => row _ (h.2.2.2 (y b) q)⟩

noncomputable def liftVal {I J : Type} (e : I ↪ J) (z : I → Bool) (j : J) : Bool := by
  classical
  exact if h : ∃ i, e i = j then z h.choose else false

theorem liftAt {I J : Type} (e : I ↪ J) (z : I → Bool) (i : I) : liftVal e z (e i) = z i := by
  classical
  have h : ∃ l, e l = e i := ⟨i,rfl⟩
  simp only [liftVal,dite_eq_left h]
  rw [e.injective h.choose_spec]
theorem liftAway {I J : Type} (e : I ↪ J) (z : I → Bool) (j : J) (h : ¬ ∃ i, e i=j) :
    liftVal e z j = false := by classical simp [liftVal,h]
theorem liftProg {I J : Type} {f : Fn (J → Bool)} {k} (prog : Can k (atoms J) f) (e : I ↪ J) :
    Can k (atoms I) (f ∘ liftVal e) := by
  classical
  apply weak (mapped prog (liftVal e))
  rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
  by_cases h : ∃ i, e i = j
  · obtain ⟨i,rfl⟩ := h
    left; exact ⟨i,funext fun z => (liftAt e z i).symm⟩
  · right; exact ⟨false,funext fun z => liftAway e z j h⟩

def combine {n m r c} (x : Fin r ↪ Fin n) (y : Fin c ↪ Fin m) : Ix r c ↪ Ix n m :=
  ⟨Sum.map x y,Sum.map_injective.mpr ⟨x.injective,y.injective⟩⟩
theorem cellOn {n m} (a : Fin n) (b : Fin m) (i : Ix n m) :
    cell a b i = true ↔ i = .inl a ∨ i = .inr b := by cases i <;> simp [cell]
theorem liftCell {n m r c} (x : Fin r ↪ Fin n) (y : Fin c ↪ Fin m) (a : Fin r) (b : Fin c) :
    liftVal (combine x y) (cell a b) = cell (x a) (y b) := by
  classical
  let e := combine x y
  funext j
  by_cases inR : ∃ i, e i=j
  · obtain ⟨i,rfl⟩ := inR
    rw [liftAt]; cases i <;> simp [cell,combine,e,x.injective.eq_iff,y.injective.eq_iff]
  · rw [liftAway _ _ _ inR]
    apply Bool.eq_iff_iff.mpr; rw [cellOn]
    simp only [Bool.false_eq_true,false_iff,not_or]
    exact ⟨fun h => inR ⟨.inl a,h.symm⟩,fun h => inR ⟨.inr b,h.symm⟩⟩
theorem killAway {n m} (d : Block (Ix n m)) (a : Fin n) (v : Fin m)
    (ha : Sum.inl a ∉ d) (hv : Sum.inr v ∉ d) :
    kill d (cell a v) = cell a v := by
  funext i
  by_cases hi : i∈d
  · have h : cell a v i ≠ true := fun h => ((cellOn ..).mp h).elim (fun e => ha (e ▸ hi)) (fun e => hv (e ▸ hi))
    simp [kill,hi,Bool.eq_false_iff.mpr h]
  · simp [kill,hi]

theorem robustMixed {n m t} {A : Fin n → Fin m → Bool} {f : Fn (Val n m)}
    (good : robust A t) (ev : ∀ a b, f (cell a b) = A a b) : Mixed f := by
  constructor
  · intro a q; obtain ⟨b,h⟩ := witnessOf (good.2.2.1 a q); exact ⟨b,(ev ..).trans h⟩
  · intro b q; obtain ⟨a,h⟩ := witnessOf (good.2.2.2 b q); exact ⟨a,(ev ..).trans h⟩

theorem lower {n m s t} {A : Fin n → Fin m → Bool} {f : Fn (Val n m)}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (good : robust A t) (p : Can s (atoms (Ix n m)) f)
    (ev : ∀ a b, f (cell a b) = A a b) : n+m+t ≤ s+1 := by
  induction t generalizing n m s with
  | zero =>
    have mixed := robustMixed good ev
    exact baseBound (n := n) (m := m) p (essMixed (funcMono p) mixed)
  | succ t ih =>
    have mixed := robustMixed good ev
    have twins : Twins f := by
      constructor
      · intro a b h; obtain ⟨v,e⟩ := witnessOf (good.1 a b h); exact ⟨v,by simpa only [ev] using e⟩
      · intro a b h; obtain ⟨u,e⟩ := witnessOf (good.2.1 a b h); exact ⟨u,by simpa only [ev] using e⟩
    have nbig : 3 ≤ n := wide (fun i => A i ⟨0,by omega⟩) (fun q => by
      have := good.2.2.2 ⟨0,by omega⟩ q; omega)
    obtain ⟨d,j,shape,_,cost,out⟩ := findBlock p nbig (essMixed (funcMono p) mixed) twins (fun a => mixed.1 a false)
    have descend {r c} (x : Fin r ↪ Fin n) (y : Fin c ↪ Fin m)
        (rp : 1 ≤ r) (cp : 1 ≤ c) (nr : n ≤ r+1) (mc : m ≤ c+1)
        (loss : n+m ≤ r+c+1+extra d)
        (ar : ∀ i, Sum.inl (x i) ∉ d) (ac : ∀ i, Sum.inr (y i) ∉ d) : n+m+(t+1) ≤ s+1 := by
      have small := liftProg out (combine x y)
      have val (a : Fin r) (b : Fin c) : ((f ∘ kill d) ∘ liftVal (combine x y)) (cell a b) = A (x a) (y b) := by
        simp only [Function.comp_apply,liftCell,killAway d _ _ (ar a) (ac b),ev]
      have bound := ih rp cp (robustPull good x y nr mc) small val
      omega
    have mbig : 3 ≤ m := wide (fun b => A ⟨0,by omega⟩ b) (fun q => by
      have := good.2.2.1 ⟨0,by omega⟩ q; omega)
    cases n with
    | zero => omega
    | succ n =>
      cases m with
      | zero => omega
      | succ m =>
        rcases shape with ⟨i,rfl⟩|⟨a,b,rfl⟩
        · cases i with
          | inl a =>
            apply descend a.succAboveEmb (Function.Embedding.refl _) (by omega) (by omega) (by omega) (by omega) (by simp [extra]; omega)
            · intro i; simp
            · simp
          | inr b =>
            apply descend (Function.Embedding.refl _) b.succAboveEmb (by omega) (by omega) (by omega) (by omega) (by simp [extra]; omega)
            · simp
            · intro i; simp
        · apply descend a.succAboveEmb b.succAboveEmb (by omega) (by omega) (by omega) (by omega) (by simp [extra]; omega)
          · intro i; simp
          · intro i; simp

end PEqualNP.Outside.L_meta_171467

theorem PEqualNP.Outside.L_meta_171467 : ∀ (N t s : ℕ) (A : Fin N → Fin N → Bool), 1 ≤ N →
  (∀ u u' : Fin N, u ≠ u' → t < (Finset.univ.filter (fun v : Fin N => A u v ≠ A u' v)).card) →
  (∀ v v' : Fin N, v ≠ v' → t < (Finset.univ.filter (fun u : Fin N => A u v ≠ A u v')).card) →
  (∀ u : Fin N, t < (Finset.univ.filter (fun v : Fin N => A u v = true)).card ∧
    t < (Finset.univ.filter (fun v : Fin N => A u v = false)).card) →
  (∀ v : Fin N, t < (Finset.univ.filter (fun u : Fin N => A u v = true)).card ∧
    t < (Finset.univ.filter (fun u : Fin N => A u v = false)).card) →
  PEqualNP.Represents.RepSizeAtMost A s → 2 * N + t / 2 ≤ s + 4 := by
  intro N t s A hn rows cols hr hc rep
  obtain ⟨f,p,ev⟩ := PEqualNP.Outside.L_meta_171467.getProg rep
  have h : PEqualNP.Outside.L_meta_171467.robust A t := by
    refine ⟨rows,cols,?_,?_⟩
    · intro a q; cases q; exact (hr a).2; exact (hr a).1
    · intro b q; cases q; exact (hc b).2; exact (hc b).1
  have bound := PEqualNP.Outside.L_meta_171467.lower hn hn h p ev
  omega
