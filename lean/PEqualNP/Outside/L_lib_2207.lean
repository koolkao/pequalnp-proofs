import PEqualNP.Defs
import Mathlib.Data.Fin.Tuple.Sort

namespace PEqualNP.Outside.L_lib_2207_aux
open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity
open Classical
open PEqualNP.NotBracket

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

def good (n : Nat) (A : List Gate) :=
  FanInTwo ⟨A,0⟩ ∧ NestedCover.ReadsBack n ⟨A,0⟩

def cost (A : List Gate) := notCount ⟨A,0⟩

def extendsG (n : Nat) (A B : List Gate) :=
  (∃ T, B = A ++ T) ∧ good n B ∧ cost B = cost A

theorem ext_refl {n A} (h : good n A) : extendsG n A A :=
  ⟨⟨[], by simp⟩,h,rfl⟩

theorem ext_trans {n A B C} (h : extendsG n A B) (j : extendsG n B C) :
    extendsG n A C := by
  obtain ⟨⟨T,rfl⟩,_,h⟩ := h
  obtain ⟨⟨U,rfl⟩,g,j⟩ := j
  exact ⟨⟨T ++ U, List.append_assoc ..⟩,g,j.trans h⟩

theorem good_add {n A} (h : good n A) (g : Gate)
    (ho : g.op = .and ∨ g.op = .or ∨ g.op = .not)
    (hs : g.inputs.length ≤ 2) (hr : ∀ i ∈ g.inputs, i < n+A.length) :
    good n (A ++ [g]) := by
  constructor
  · intro a ha
    change a ∈ A ++ [g] at ha
    rcases List.mem_append.mp ha with ha | ha
    · exact h.1 _ ha
    · obtain rfl : a = g := by simpa using ha
      exact ⟨ho,hs⟩
  · intro j hj
    change j < (A ++ [g]).length at hj
    simp only [List.length_append,List.length_singleton] at hj
    by_cases hj' : j < A.length
    · simpa [NestedCover.gateAt,List.getD_eq_getElem?_getD,List.getElem?_append_left hj']
        using h.2 j hj'
    · obtain rfl : j = A.length := by omega
      simpa [NestedCover.gateAt,List.getD_eq_getElem?_getD] using hr

variable {α : Type} {n : Nat} {X : α → List Bool}

def tap (n : Nat) (X : α → List Bool) (A : List Gate) (f : α → Bool) :=
  ∃ i < n + A.length, ∀ a, (W A (X a)).getD i false = f a

theorem tap_keep (len : ∀ a, (X a).length = n) {A B f}
    (h : ∃ T, B = A ++ T) (p : tap n X A f) : tap n X B f := by
  obtain ⟨T,rfl⟩ := h
  obtain ⟨i,hi,hh⟩ := p
  exact ⟨i, by simp; omega, fun a => (W_getD_prefix _ _ _ _ (by rw [len]; exact hi)).trans (hh a)⟩

theorem tap_gate (len : ∀ a, (X a).length = n) (A : List Gate) (g : Gate) :
    tap n X (A ++ [g]) (fun a => g.op.eval (g.inputs.map fun i => (W A (X a)).getD i false)) := by
  refine ⟨n + A.length, by simp, fun a => ?_⟩
  simpa [len] using W_last A g (X a)

def construct (n : Nat) (X : α → List Bool) (A : List Gate) (f : α → Bool) :=
  ∀ P, extendsG n A P → ∃ Q, extendsG n P Q ∧ tap n X Q f

theorem useTap (len : ∀ a, (X a).length = n) {A f} (p : tap n X A f) :
    construct n X A f := fun P h => ⟨P, ext_refl h.2.1, tap_keep len h.1 p⟩

theorem mono_add {n A} (h : good n A) (g : Gate)
    (ho : g.op = .and ∨ g.op = .or) (hs : g.inputs.length ≤ 2)
    (hr : ∀ i ∈ g.inputs, i < n + A.length) : extendsG n A (A ++ [g]) := by
  refine ⟨⟨[g],rfl⟩,good_add h _ (ho.imp_right Or.inl) hs hr,?_⟩
  rcases ho with ho | ho <;> simp [cost,notCount,ho]

theorem buildConst (len : ∀ a, (X a).length = n) (A : List Gate) (v : Bool) :
    construct n X A (fun _ => v) := by
  intro P h
  cases v
  · exact ⟨_, mono_add h.2.1 ⟨.or,[]⟩ (Or.inr rfl) (by decide) (by simp),
      tap_gate len P ⟨.or,[]⟩⟩
  · exact ⟨_, mono_add h.2.1 ⟨.and,[]⟩ (Or.inl rfl) (by decide) (by simp),
      tap_gate len P ⟨.and,[]⟩⟩

theorem buildBin (len : ∀ a, (X a).length = n) {A f g}
    (p : construct n X A f) (q : construct n X A g) (v : Bool) :
    construct n X A (fun a => if v then f a && g a else f a || g a) := by
  intro P h
  obtain ⟨Q,hQ,tQ⟩ := p P h
  obtain ⟨R,hR,tR⟩ := q Q (ext_trans h hQ)
  obtain ⟨i,hi,ei⟩ := tap_keep len hR.1 tQ
  obtain ⟨j,hj,ej⟩ := tR
  cases v
  · let G : Gate := ⟨.or,[i,j]⟩
    refine ⟨_,ext_trans (ext_trans hQ hR) (mono_add hR.2.1 G (Or.inr rfl) (by simp [G])
      (by simp [G,hi,hj])),?_⟩
    simpa [G,GateOp.eval,ei,ej,-List.getD_eq_getElem?_getD] using tap_gate len R G
  · let G : Gate := ⟨.and,[i,j]⟩
    refine ⟨_,ext_trans (ext_trans hQ hR) (mono_add hR.2.1 G (Or.inl rfl) (by simp [G])
      (by simp [G,hi,hj])),?_⟩
    simpa [G,GateOp.eval,ei,ej,-List.getD_eq_getElem?_getD] using tap_gate len R G

theorem buildAny (len : ∀ a, (X a).length = n) {A} {ι : Type} (S : Finset ι)
    (f : ι → α → Bool) (hp : ∀ i ∈ S, construct n X A (f i)) :
    construct n X A (fun a => decide (∃ i ∈ S, f i a = true)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using buildConst len A false
  | @insert i S hi ih =>
    have h := buildBin len (hp i (by simp)) (ih (fun j hj => hp j (by simp [hj]))) false
    simpa using h

theorem buildAll (len : ∀ a, (X a).length = n) {A} {ι : Type} (S : Finset ι)
    (f : ι → α → Bool) (hp : ∀ i ∈ S, construct n X A (f i)) :
    construct n X A (fun a => decide (∀ i ∈ S, f i a = true)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using buildConst len A true
  | @insert i S hi ih =>
    have h := buildBin len (hp i (by simp)) (ih (fun j hj => hp j (by simp [hj]))) true
    simpa using h

def dom (X : α → List Bool) (A : List Gate) (a b : α) :=
  ∀ i, (W A (X a)).getD i false = true → (W A (X b)).getD i false = true

theorem synth [Fintype α] (len : ∀ a, (X a).length = n) (A : List Gate) (f : α → Bool)
    (mono : ∀ a b, dom X A a b → f a = true → f b = true) : construct n X A f := by
  classical
  let bit := fun (i : Fin (n+A.length)) (a : α) => (W A (X a)).getD i.val false
  let mask := fun a : α => Finset.univ.filter (fun i => bit i a = true)
  let term := fun (a b : α) => decide (∀ i ∈ mask a, bit i b = true)
  have ht (a : α) : construct n X A (term a) := by
    convert buildAll len (mask a) bit (fun i _ => useTap len ⟨i,i.isLt,fun _ => rfl⟩) using 2
    apply Bool.eq_iff_iff.mpr
    simp [term]
  have h := buildAny len (Finset.univ.filter (fun a => f a = true)) term (fun a _ => ht a)
  convert h using 2
  rename_i b
  symm
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,Finset.mem_filter,Finset.mem_univ,true_and,term,mask]
  constructor
  · rintro ⟨a,ha,hab⟩
    apply mono a b _ ha
    intro i hi
    by_cases hl : i < n+A.length
    · exact hab ⟨i,hl⟩ hi
    · rw [W_beyond _ _ _ (by rw [len]; omega)] at hi
      contradiction
  · intro hb
    exact ⟨b,hb,fun _ h => h⟩

theorem dom_prev (len : ∀ a, (X a).length = n) {A B : List Gate} {a b : α}
    (h : ∃ T, B = A ++ T) (p : dom X B a b) : dom X A a b := by
  obtain ⟨T,rfl⟩ := h
  intro i hi
  by_cases hl : i < n+A.length
  · rw [← W_getD_prefix A T _ _ (by rw [len]; exact hl)] at hi ⊢
    exact p i hi
  · rw [W_beyond _ _ _ (by rw [len]; omega)] at hi
    contradiction

theorem compileRank [Fintype α] (len : ∀ a, (X a).length = n) (b : Nat) (A : List Gate)
    (goodA : good n A) (rank : α → Nat) (f : α → Bool)
    (bound : ∀ a, rank a < 2^b)
    (ordered : ∀ a c, dom X A a c → rank a ≤ rank c)
    (equal : ∀ a c, dom X A a c → rank a = rank c → f a = f c) :
    ∃ Q, good n Q ∧ cost Q ≤ cost A + b ∧ tap n X Q f ∧ tap n X Q (fun a => !(f a)) := by
  classical
  induction b generalizing A rank with
  | zero =>
    have eqf (a c : α) (p : dom X A a c) : f a = f c := by
      apply equal a c p
      have := bound a
      have := bound c
      simp_all
    obtain ⟨P,hP,tP⟩ := synth len A f (fun a c hp => (eqf a c hp) ▸ id) A (ext_refl goodA)
    obtain ⟨Q,hQ,tQ⟩ := synth len A (fun a => !(f a)) (fun a c hp => (eqf a c hp) ▸ id) P hP
    exact ⟨Q,hQ.2.1,by rw [hQ.2.2,hP.2.2]; omega,tap_keep len hQ.1 tP,tQ⟩
  | succ b ih =>
    let K := 2^b
    let high := fun a => decide (K ≤ rank a)
    obtain ⟨P,hP,i,hi,ei⟩ := synth len A high (by
      intro a c hp
      simpa [high] using fun (v : K ≤ rank a) => v.trans (ordered a c hp)) A (ext_refl goodA)
    let G : Gate := ⟨.not,[i]⟩
    let Q := P ++ [G]
    have gQ : good n Q := good_add hP.2.1 G (Or.inr (Or.inr rfl)) (by simp [G]) (by simp [G,hi])
    have cQ : cost Q = cost A + 1 := by
      rw [← hP.2.2]
      simp [Q,G,cost,notCount]
    have low : tap n X Q (fun a => !(high a)) := by
      simpa [Q,G,GateOp.eval,-List.getD_eq_getElem?_getD,ei] using tap_gate len P G
    obtain ⟨j,_,ej⟩ := low
    have prev (a c : α) (d : dom X Q a c) : dom X A a c :=
      dom_prev len hP.1 (dom_prev len ⟨[G],rfl⟩ d)
    have same (a c : α) (d : dom X Q a c) : K ≤ rank a ↔ K ≤ rank c := by
      refine ⟨fun h => h.trans (ordered a c (prev a c d)),?_⟩
      intro hc
      by_contra ha
      have := d j
      rw [ej,ej] at this
      simp [high,ha,hc] at this
    let r := fun a => if K ≤ rank a then rank a - K else rank a
    have rb (a : α) : r a < 2^b := by
      have := bound a
      rw [pow_succ] at this
      dsimp [r,K]
      split <;> omega
    obtain ⟨R,gR,cR,tR,uR⟩ := ih Q gQ r rb (by
      intro a c d
      have := ordered a c (prev a c d)
      simp only [r, same a c d]
      split <;> omega) (by
      intro a c d he
      apply equal a c (prev a c d)
      have h := same a c d
      simp only [r,h] at he
      split at he <;> omega)
    exact ⟨R,gR,by omega,tR,uR⟩

theorem new_dom (len : ∀ a, (X a).length = n) {A : List Gate} {g : Gate} {a c : α}
    (p : dom X A a c)
    (q : g.op.eval (g.inputs.map fun i => (W A (X a)).getD i false) = true →
      g.op.eval (g.inputs.map fun i => (W A (X c)).getD i false) = true) :
    dom X (A ++ [g]) a c := by
  intro i
  rcases lt_trichotomy i (n+A.length) with hi | rfl | hi
  · rw [W_getD_prefix _ _ _ _ (by rw [len]; exact hi),W_getD_prefix _ _ _ _ (by rw [len]; exact hi)]
    exact p i
  · have ea := W_last A g (X a)
    have ec := W_last A g (X c)
    rw [len] at ea ec
    rwa [ea,ec]
  · rw [W_beyond _ _ _ (by simp [len]; omega)]
    simp

theorem extractRank (len : ∀ a, (X a).length = n) (A : List Gate)
    (legal : FanInTwo ⟨A,0⟩) :
    ∃ r : α → Nat, (∀ a, r a < 2^(cost A)) ∧
      (∀ a c, dom X [] a c → r a ≤ r c) ∧
      ∀ a c, dom X [] a c → r a = r c → dom X A a c := by
  classical
  induction A using List.reverseRecOn with
  | nil => exact ⟨fun _ => 0,fun _ => by change 0 < 1; decide, fun _ _ _ => le_rfl,fun _ _ d _ => d⟩
  | append_singleton A g ih =>
    obtain ⟨r,br,ord,eqr⟩ := ih (fun a ha => legal a (List.mem_append_left _ ha))
    obtain ⟨ho,_⟩ := legal g (by simp)
    change g.op = .and ∨ g.op = .or ∨ g.op = .not at ho
    rcases ho with ho | ho | ho
    · refine ⟨r,by simpa [cost,notCount,ho] using br,ord,?_⟩
      intro a c d e
      apply new_dom len (eqr a c d e)
      simpa [ho,GateOp.eval,-List.getD_eq_getElem?_getD] using
        fun (p : ∀ i ∈ g.inputs, (W A (X a)).getD i false = true) i hi => eqr a c d e i (p i hi)
    · refine ⟨r,by simpa [cost,notCount,ho] using br,ord,?_⟩
      intro a c d e
      apply new_dom len (eqr a c d e)
      simp [ho,GateOp.eval,-List.getD_eq_getElem?_getD]
      exact fun i hi ht => ⟨i,hi,eqr a c d e i ht⟩
    · let z := fun a => (g.inputs.map fun i => (W A (X a)).getD i false).headD false
      have hz (a c : α) (p : dom X A a c) : z a = true → z c = true := by
        dsimp [z]
        cases g.inputs with
        | nil => simp
        | cons i _ => exact p i
      let v := fun a => (z a).toNat
      have hv (a : α) : v a ≤ 1 := by dsimp [v]; cases z a <;> decide
      have hc : cost (A++[g]) = cost A + 1 := by simp [cost,notCount,ho]
      refine ⟨fun a => 2*r a + v a,?_,?_,?_⟩
      · intro a
        dsimp only
        rw [hc,pow_succ]
        have := hv a
        have := br a
        omega
      · intro a c d
        dsimp only
        have h := ord a c d
        have h₁ := hv a
        by_cases e : r a = r c
        · have := hz a c (eqr a c d e)
          dsimp [v]
          cases ha : z a <;> cases hh : z c <;> simp_all
        · omega
      · intro a c d e
        dsimp only at e
        have h₁ := hv a
        have h₂ := hv c
        have er : r a = r c := by omega
        have ev : v a = v c := by omega
        apply new_dom len (eqr a c d er)
        rw [ho]
        change (!z a) = true → (!z c) = true
        dsimp [v] at ev
        cases ha : z a <;> cases hh : z c <;> simp_all

def path {α : Type} (R : α → α → Prop) (s : Nat) (a : α) :=
  ∃ z : Fin (s+1) → α, z (Fin.last s) = a ∧ ∀ i j, i < j → R (z i) (z j)

theorem pathZero {R : α → α → Prop} (a : α) : path R 0 a :=
  ⟨fun _ => a,rfl,by intro i j h; omega⟩

theorem pathExtend {R : α → α → Prop} (tr : ∀ a b c, R a b → R b c → R a c)
    {s a b} (p : path R s a) (h : R a b) : path R (s+1) b := by
  obtain ⟨z,hz,hR⟩ := p
  refine ⟨Fin.lastCases b z,by simp,?_⟩
  intro i j
  induction j using Fin.lastCases with
  | last =>
    induction i using Fin.lastCases with
    | last => simp
    | cast i =>
      simp only [Fin.lastCases_castSucc,Fin.lastCases_last]
      intro _
      by_cases he : i = Fin.last s
      · simpa [he,hz] using h
      · exact tr _ _ _ (hR i (Fin.last s) (lt_of_le_of_ne i.le_last he)) (hz ▸ h)
  | cast j =>
    induction i using Fin.lastCases with
    | last => intro h; exact False.elim (not_lt_of_ge (Fin.le_last _) h)
    | cast i => simpa using hR i j

theorem rankOfBound {R : α → α → Prop} (tr : ∀ a b c, R a b → R b c → R a c)
    {B : Nat} (bd : ∀ s (z : Fin s → α), (∀ i j, i < j → R (z i) (z j)) → s ≤ B) :
    ∃ r : α → Nat, (∀ a, r a < B) ∧ ∀ a c, R a c → r a < r c := by
  classical
  let H := fun a => (Finset.range B).filter (fun s => path R s a)
  have mem (a : α) (s : Nat) (p : path R s a) : s ∈ H a := by
    obtain ⟨z,_,hz⟩ := show path R s a from p
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (bd (s+1) z hz),p⟩
  have ne (a : α) : (H a).Nonempty := ⟨0,mem a _ (pathZero a)⟩
  let r := fun a => (H a).max' (ne a)
  have hm (a : α) : r a ∈ H a := Finset.max'_mem _ _
  refine ⟨r,fun a => Finset.mem_range.mp (Finset.mem_filter.mp (hm a)).1,?_⟩
  intro a c hac
  exact Finset.le_max' _ _ (mem c _ (pathExtend tr (Finset.mem_filter.mp (hm a)).2 hac))

noncomputable def word {k : Nat} (x : Finset (Fin k)) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  List.ofFn (fun i : Fin k => decide (i ∈ x))
noncomputable def negword {k : Nat} (x : Finset (Fin k)) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  List.ofFn (fun i : Fin k => decide (i ∉ x))
noncomputable def dataW {k l : Nat} (x y : Finset (Fin k)) (r : Finset (Fin l)) :=
  word x ++ negword x ++ word y ++ word r

def precedes (x y : List Bool) := ∀ i, x.getD i false = true → y.getD i false = true

theorem prec_append {a b c d : List Bool} (hl : a.length = b.length) :
    precedes (a++c) (b++d) ↔ precedes a b ∧ precedes c d := by
  have left (a c : List Bool) (i : Nat) (h : i < a.length) :
      (a++c).getD i false = a.getD i false := by
    simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left h]
  have right (a c : List Bool) (j : Nat) :
      (a++c).getD (a.length+j) false = c.getD j false := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,List.getD_eq_getElem?_getD]
  constructor
  · intro h
    constructor
    · intro i hi
      have he : i < a.length := by
        by_contra! no
        simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none no] at hi
      exact (left b d i (hl ▸ he)) ▸ h i ((left a c i he).symm ▸ hi)
    · intro j hj
      have h' := h (a.length+j)
      rw [right,hl,right] at h'
      exact h' hj
  · rintro ⟨h₁,h₂⟩ i
    by_cases hi : i < a.length
    · rw [left _ _ _ hi,left _ _ _ (hl ▸ hi)]
      exact h₁ i
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hi)
      rw [right,hl,right]
      exact h₂ j

theorem prec_fn {k : Nat} (f g : Fin k → Bool) :
    precedes (List.ofFn f) (List.ofFn g) ↔ ∀ i, f i = true → g i = true := by
  constructor
  · intro h i
    simpa [List.getD_eq_getElem?_getD] using h i.val
  · intro h i
    by_cases hi : i < k
    · simpa [List.getD_eq_getElem?_getD,hi] using h ⟨i,hi⟩
    · simp [List.getD_eq_getElem?_getD,hi]

theorem data_order {k l : Nat} (x y x' y' : Finset (Fin k)) (r r' : Finset (Fin l)) :
    precedes (dataW x y r) (dataW x' y' r') ↔ x = x' ∧ y ⊆ y' ∧ r ⊆ r' := by
  unfold dataW
  rw [prec_append (by simp [word,negword]),prec_append (by simp [word,negword]),
    prec_append (by simp [word])]
  simp only [word,negword,prec_fn,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩
    exact ⟨Finset.Subset.antisymm (fun i hi => h₁ i hi) (fun i hi => by
      by_contra hh
      exact h₂ i hh hi),fun i hi => h₃ i hi,fun i hi => h₄ i hi⟩
  · rintro ⟨rfl,h₁,h₂⟩
    exact ⟨⟨⟨fun _ => id,fun _ => id⟩,fun _ h => h₁ h⟩,fun _ h => h₂ h⟩

theorem stair {k : Nat} (s : Nat) (z : Fin (s+1) → Finset (Fin k))
    (h : ∀ i j, i < j → z i ⊂ z j) :
    ∃ x ⊆ z (Fin.last s), ∀ i, (x ∩ z i).card = i.val := by
  classical
  induction s with
  | zero =>
    exact ⟨∅,Finset.empty_subset _,fun i => by simp⟩
  | succ s ih =>
    obtain ⟨x,hx,hc⟩ := ih (fun i => z i.castSucc) (fun i j hij => h _ _ (by exact hij))
    have hs := h (Fin.last s).castSucc (Fin.last (s+1)) (Fin.castSucc_lt_last _)
    obtain ⟨v,hv,hn⟩ := Finset.exists_of_ssubset hs
    have hsub : x ⊆ z (Fin.last (s+1)) := hx.trans hs.1
    have hnv : v ∉ x := fun e => hn (hx e)
    refine ⟨insert v x,Finset.insert_subset hv hsub,?_⟩
    intro i
    induction i using Fin.lastCases with
    | last =>
      rw [Finset.inter_eq_left.mpr (Finset.insert_subset hv hsub),Finset.card_insert_of_notMem hnv]
      have t := hc (Fin.last s)
      rw [Finset.inter_eq_left.mpr hx] at t
      simpa using t
    | cast i =>
      have hle : z i.castSucc ⊆ z (Fin.last s).castSucc := by
        by_cases e : i = Fin.last s
        · simp [e]
        · exact (h _ _ (show i < Fin.last s from lt_of_le_of_ne i.le_last e)).1
      have hh : v ∉ z i.castSucc := fun e => hn (hle e)
      simpa [Finset.insert_inter_of_notMem hh] using hc i

def ach (n b : Nat) (X : α → List Bool) (f : α → Bool) :=
  ∃ A, good n A ∧ cost A ≤ b ∧ tap n X A f ∧ tap n X A (fun a => !(f a))

theorem ach_pull {β : Type} {b f} (h : ach n b X f) (p : β → α) :
    ach n b (fun t => X (p t)) (fun t => f (p t)) := by
  obtain ⟨A,hA,cA,⟨i,hi,ei⟩,⟨j,hj,ej⟩⟩ := h
  exact ⟨A,hA,cA,⟨i,hi,fun t => ei (p t)⟩,⟨j,hj,fun t => ej (p t)⟩⟩

theorem chainSize {s n b : Nat} {X : Fin s → List Bool} {f : Fin s → Bool}
    (len : ∀ i, (X i).length = n) (h : ach n b X f)
    (p : ∀ i j, i < j → precedes (X i) (X j))
    (alt : ∀ i j : Fin s, j.val = i.val+1 → f i ≠ f j) : s ≤ 2^b := by
  obtain ⟨A,gA,cA,⟨u,_,eu⟩,⟨v,_,ev⟩⟩ := h
  obtain ⟨r,br,ord,eqr⟩ := extractRank len A gA.1
  have step (i j : Fin s) (e : j.val = i.val+1) : r i < r j := by
    have d : dom X [] i j := p i j (by omega)
    apply lt_of_le_of_ne (ord i j d)
    intro er
    have hu := eqr i j d er u
    have hv := eqr i j d er v
    rw [eu,eu] at hu
    rw [ev,ev] at hv
    have := alt i j e
    cases e₁ : f i <;> cases e₂ : f j <;> simp_all
  have inj : Function.Injective (fun i : Fin s => (⟨r i,br i⟩ : Fin (2^cost A))) := by
    cases s with
    | zero => exact fun i => Fin.elim0 i
    | succ s =>
      apply StrictMono.injective
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      exact step _ _ rfl
  have hc := Fintype.card_le_of_injective _ inj
  simpa using hc.trans (show Fintype.card (Fin (2^cost A)) ≤ 2^b by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) cA)

abbrev V (k : Nat) := Finset (Fin k)
noncomputable def parity {k : Nat} (x y : V k) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  decide ((x ∩ y).card % 2 = 1)
theorem parity_eq {k : Nat} (x y : V k) : parity x y = decide ((x ∩ y).card % 2 = 1) := by
  unfold parity
  congr!

def mat {β : Type} {k l : Nat} (b : Nat) (y : β → V k) (r : β → V l) (f : V k → V k → Bool) :=
  ach (3*k+l) b (fun a : V k × β => dataW a.1 (y a.2) (r a.2)) (fun a => f a.1 (y a.2))

def shortC {β : Type} {k l : Nat} (B : Nat) (y : β → V k) (r : β → V l) :=
  ∀ s (z : Fin s → β), (∀ i j, i < j → y (z i) ⊂ y (z j) ∧ r (z i) ⊆ r (z j)) → s ≤ B

theorem mat_short {β : Type} {k l b : Nat} {y : β → V k} {r : β → V l}
    (h : mat b y r parity) : shortC (2^b) y r := by
  intro s z p
  cases s with
  | zero => exact Nat.zero_le _
  | succ s =>
    obtain ⟨x,_,hx⟩ := stair s (fun i => y (z i)) (fun i j hi => (p i j hi).1)
    apply chainSize (X := fun i => dataW x (y (z i)) (r (z i))) (f := fun i => parity x (y (z i)))
      (fun _ => by simp [dataW,word,negword]; omega) (ach_pull h (fun i => (x,z i)))
    · exact fun i j hi => (data_order ..).mpr ⟨rfl,(p i j hi).1.1,(p i j hi).2⟩
    · intro i j e
      simp only [parity_eq,hx,ne_eq,decide_eq_decide]
      omega

theorem short_mat {β : Type} [Fintype β] {k l b : Nat} {y : β → V k} {r : β → V l}
    (h : shortC (2^b) y r) (f : V k → V k → Bool) : mat b y r f := by
  classical
  let R := fun a c => y a ⊂ y c ∧ r a ⊆ r c
  obtain ⟨v,bv,ov⟩ := rankOfBound (R := R)
    (fun _ _ _ p q => ⟨lt_trans p.1 q.1,p.2.trans q.2⟩) h
  let S := fun a => Finset.univ.filter (fun c => y c ⊆ y a ∧ r c ⊆ r a)
  let rank := fun a => (S a).sup v
  have mem (a : β) : a ∈ S a := by simp [S]
  have le (a c : β) (hy : y a ⊆ y c) (hr : r a ⊆ r c) : rank a ≤ rank c := by
    apply Finset.sup_mono
    intro d hd
    simp only [S,Finset.mem_filter,Finset.mem_univ,true_and] at hd ⊢
    exact ⟨hd.1.trans hy,hd.2.trans hr⟩
  have lt (a c : β) (hy : y a ⊂ y c) (hr : r a ⊆ r c) : rank a < rank c := by
    apply lt_of_lt_of_le _ (Finset.le_sup (f := v) (mem c))
    apply (Finset.sup_lt_iff (by change 0 < v c; have := ov a c ⟨hy,hr⟩; omega)).mpr
    intro d hd
    simp only [S,Finset.mem_filter,Finset.mem_univ,true_and] at hd
    exact ov d c ⟨lt_of_le_of_lt hd.1 hy,hd.2.trans hr⟩
  let X := fun a : V k × β => dataW a.1 (y a.2) (r a.2)
  have dord (a c : V k × β) (d : dom X [] a c) := (data_order ..).mp d
  obtain ⟨Q,gQ,cQ,tQ,uQ⟩ := compileRank (X := X) (n := 3*k+l)
    (fun _ => by simp [X,dataW,word,negword]; omega) b [] (by constructor <;> simp [FanInTwo,NestedCover.ReadsBack])
    (fun a => rank a.2) (fun a => f a.1 (y a.2))
    (fun a => (Finset.sup_lt_iff (by positivity : 0 < 2^b)).mpr (fun i _ => bv i))
    (fun a c d => le _ _ (dord a c d).2.1 (dord a c d).2.2) (by
      intro a c d he
      obtain ⟨ex,hy,hr⟩ := dord a c d
      have ey : y a.2 = y c.2 := by
        by_contra hh
        have := lt _ _ (lt_of_le_of_ne hy hh) hr
        omega
      rw [ex,ey])
  exact ⟨Q,gQ,by simpa [cost,notCount] using cQ,tQ,uQ⟩

def initial {k : Nat} (i : Fin (k+1)) : V k := Finset.univ.filter (fun j => j.val < i.val)

theorem initial_lt {k : Nat} {i j : Fin (k+1)} (h : i < j) : initial i ⊂ initial j := by
  refine ⟨?_,?_⟩
  · intro a ha
    simp only [initial,Finset.mem_filter,Finset.mem_univ,true_and] at ha ⊢
    exact lt_trans ha h
  · intro sub
    let a : Fin k := ⟨i.val,by omega⟩
    have ha : a ∈ initial j := by simpa [initial,a] using h
    have := sub ha
    simp [initial,a] at this

theorem arrange {n : Nat} (w : Fin n → Nat) : ∃ σ : Equiv.Perm (Fin n), Antitone (w ∘ σ) := by
  let f := fun i => OrderDual.toDual (w i)
  exact ⟨Tuple.sort f, Tuple.monotone_sort f⟩


def recv {l : Nat} (t : Nat) (a r : V l) := r ⊆ a ∧ a.card ≤ r.card+t
abbrev Sample {k l : Nat} (t : Nat) (h : V k → V l) := {p : V k × V l // recv t (h p.1) p.2}
def colY {k l t} {h : V k → V l} (p : Sample t h) := p.val.1
def colR {k l t} {h : V k → V l} (p : Sample t h) := p.val.2

theorem mono_iff {A : List Gate} : Monotone2 ⟨A,0⟩ ↔ FanInTwo ⟨A,0⟩ ∧ cost A ≤ 0 := by
  classical
  have eq : cost A ≤ 0 ↔ ∀ g ∈ A, g.op ≠ .not := by simp [cost,notCount,List.filter_eq_nil_iff]
  rw [eq]
  constructor
  · intro h
    constructor
    · intro g hg
      obtain ⟨ho,hl⟩ := h g hg
      exact ⟨ho.imp_right Or.inl,hl⟩
    · intro g hg
      obtain ⟨ho,_⟩ := h g hg
      change g.op = .and ∨ g.op = .or at ho
      rcases ho with ho | ho <;> simp [ho]
  · rintro ⟨h,p⟩ g hg
    obtain ⟨ho,hl⟩ := h g hg
    rcases ho with ho | ho | ho
    · exact ⟨Or.inl ho,hl⟩
    · exact ⟨Or.inr ho,hl⟩
    · exact False.elim (p _ hg ho)

theorem recv_iff {l : Nat} {t : Nat} {a r : V l} :
    recv t a r ↔ r ⊆ a ∧ (a \ r).card ≤ t := by
  unfold recv
  have eq (h : r ⊆ a) := Finset.card_sdiff_add_card_eq_card h
  constructor <;> rintro ⟨h,hc⟩ <;> exact ⟨h,by have := eq h; omega⟩

def separates {k l} (t : Nat) (h : V k → V l) :=
  ∀ y z : V k, y ⊂ z → t < (h y \ h z).card

theorem short_one {k l t} (h : V k → V l) :
    shortC 1 (@colY k l t h) colR ↔ separates t h := by
  classical
  constructor
  · intro sh y z hy
    by_contra! hh
    let a : Sample t h := ⟨(y,h y ∩ h z),recv_iff.mpr ⟨Finset.inter_subset_left,by
      simpa [Finset.sdiff_inter_self_right] using hh⟩⟩
    let c : Sample t h := ⟨(z,h z),recv_iff.mpr ⟨le_rfl,by simp⟩⟩
    have p := sh 2 (fun i => if i = 0 then a else c) (by
      intro i j hij
      have hi : i = 0 := Fin.ext (by omega)
      have hj : j ≠ 0 := by omega
      simp only [hi,ite_true,ite_false,hj,eq_self]
      exact ⟨hy,Finset.inter_subset_right⟩)
    omega
  · intro sep s z hz
    by_contra! hh
    let i : Fin s := ⟨0,by omega⟩
    let j : Fin s := ⟨1,by omega⟩
    obtain ⟨hy,hr⟩ := hz i j (by exact Nat.zero_lt_one)
    have sub : colR (z i) ⊆ h (colY (z j)) := hr.trans (z j).property.1
    have hc := Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl (h (colY (z i)))) sub)
    have h₁ := (recv_iff.mp (z i).property).2
    have h₂ := sep _ _ hy
    exact (not_lt_of_ge (hc.trans h₁)) h₂

def separated {l} (t : Nat) (A : Finset (V l)) :=
  ∀ a ∈ A, ∀ c ∈ A, a ≠ c → t < max (a \ c).card (c \ a).card

theorem sep_code {k l t} : (∃ h : V k → V l, separates t h) ↔
    ∃ A : Finset (V l), k+1 ≤ A.card ∧ separated t A := by
  classical
  constructor
  · rintro ⟨h,sep⟩
    let w := fun i : Fin (k+1) => h (initial i)
    have lt (i j : Fin (k+1)) (p : i < j) : t < (w i \ w j).card := sep _ _ (initial_lt p)
    have inj : Function.Injective w := by
      intro i j e
      rcases lt_trichotomy i j with p | p | p
      · have := lt i j p
        simp [e] at this
      · exact p
      · have := lt j i p
        simp [e] at this
    refine ⟨Finset.univ.image w,by simp [Finset.card_image_of_injective _ inj],?_⟩
    intro a ha c hc ne
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hc
    rcases lt_trichotomy i j with p | p | p
    · exact lt_of_lt_of_le (lt _ _ p) (le_max_left ..)
    · exact False.elim (ne (congrArg w p))
    · exact lt_of_lt_of_le (lt _ _ p) (le_max_right ..)
  · rintro ⟨A,hA,sep⟩
    let E := (Fintype.equivFin A).symm
    let raw := fun i : Fin (k+1) => (E (Fin.castLE (by simpa using hA) i)).val
    have inj : Function.Injective raw := by
      intro i j e
      exact Fin.ext (congrArg (fun j : Fin (Fintype.card A) => j.val) (E.injective (Subtype.ext e)))
    obtain ⟨σ,ord⟩ := arrange (fun i => (raw i).card)
    let idx := fun y : V k => (⟨y.card, by have := Finset.card_le_univ y; simp at this; omega⟩ : Fin (k+1))
    refine ⟨fun y => raw (σ (idx y)),?_⟩
    intro y z hy
    have lt : idx y < idx z := Finset.card_lt_card hy
    have ne : raw (σ (idx y)) ≠ raw (σ (idx z)) := fun eq => lt.ne (σ.injective (inj eq))
    have diff := sep (raw (σ (idx y))) (E _).property (raw (σ (idx z))) (E _).property ne
    have cs : (raw (σ (idx z))).card ≤ (raw (σ (idx y))).card := ord lt.le
    have le : (raw (σ (idx z)) \ raw (σ (idx y))).card ≤ (raw (σ (idx y)) \ raw (σ (idx z))).card := by
      have p := Finset.card_sdiff_add_card_inter (raw (σ (idx z))) (raw (σ (idx y)))
      have q := Finset.card_sdiff_add_card_inter (raw (σ (idx y))) (raw (σ (idx z)))
      rw [Finset.inter_comm] at p
      omega
    simpa [max_eq_left le] using diff

theorem pack {l t} {A : Finset (V l)} (sep : separated t A) :
    A.sum (fun a => (Finset.range (t+1)).sum (fun j => a.card.choose j)) ≤ 2^l := by
  classical
  let shadow := fun (a : V l) (j : Nat) => (a.powersetCard j).image (fun d => a \ d)
  have eq (a : V l) (j : Nat) : (shadow a j).card = a.card.choose j := by
    rw [← Finset.card_powersetCard]
    apply Finset.card_image_iff.mpr
    intro d hd e he h
    have dsub := (Finset.mem_powersetCard.mp hd).1
    have esub := (Finset.mem_powersetCard.mp he).1
    change a \ d = a \ e at h
    simpa [Finset.sdiff_sdiff_eq_self dsub,Finset.sdiff_sdiff_eq_self esub] using congrArg (fun r => a \ r) h
  have prop {a r : V l} {j : Nat} (hr : r ∈ shadow a j) : r ⊆ a ∧ (a \ r).card = j := by
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨sub,e⟩ := Finset.mem_powersetCard.mp hd
    exact ⟨Finset.sdiff_subset,by simpa [Finset.sdiff_sdiff_eq_self sub] using e⟩
  let allR := fun a => (Finset.range (t+1)).biUnion (shadow a)
  have card (a : V l) : (allR a).card = (Finset.range (t+1)).sum (fun j => a.card.choose j) := by
    unfold allR
    rw [Finset.card_biUnion (by
      intro i _ j _ ne
      apply Finset.disjoint_left.mpr
      intro r hi hj
      exact ne ((prop hi).2.symm.trans (prop hj).2))]
    simp only [eq]
  have recvR {a r : V l} (h : r ∈ allR a) : recv t a r := by
    obtain ⟨j,hj,hr⟩ := Finset.mem_biUnion.mp h
    exact recv_iff.mpr ⟨(prop hr).1,by have := Finset.mem_range.mp hj; rw [(prop hr).2]; omega⟩
  have dis : (A : Set (V l)).PairwiseDisjoint allR := by
    intro a ha c hc ne
    apply Finset.disjoint_left.mpr
    intro r hr hs
    obtain ⟨h₁,h₂⟩ := recv_iff.mp (recvR hr)
    obtain ⟨h₃,h₄⟩ := recv_iff.mp (recvR hs)
    have p := Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl a) h₃)
    have q := Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl c) h₁)
    exact (not_lt_of_ge (max_le (p.trans h₂) (q.trans h₄))) (sep a ha c hc ne)
  have bd := Finset.card_le_univ (A.biUnion allR)
  simpa [Finset.card_biUnion dis,card,V] using bd

def wt {l : Nat} (a : V l) := a.sum (fun i => i.val+1)

theorem smallWord {l : Nat} (a : V l) (h : a.card ≤ 1) : a = ∅ ∨ ∃ i, a = {i} := by
  by_cases hz : a.card = 0
  · exact Or.inl (Finset.card_eq_zero.mp hz)
  · exact Or.inr (Finset.card_eq_one.mp (by omega))

theorem checksum {l : Nat} (a c : V l) (eq : wt a % (l+1) = wt c % (l+1)) (ne : a ≠ c) :
    1 < max (a \ c).card (c \ a).card := by
  classical
  by_contra! h
  have ha := smallWord _ (le_trans (le_max_left ..) h)
  have hc := smallWord _ (le_trans (le_max_right ..) h)
  have decomp (a c : V l) : wt (a \ c) + wt (a ∩ c) = wt a := by
    unfold wt
    rw [← Finset.sum_union (by exact Finset.disjoint_left.mpr (fun i hi hj =>
      (Finset.mem_sdiff.mp hi).2 (Finset.mem_inter.mp hj).2)),Finset.sdiff_union_inter]
  have md : wt (a \ c) + wt (a ∩ c) ≡ wt (c \ a) + wt (a ∩ c) [MOD l+1] := by
    rw [decomp,Finset.inter_comm a c,decomp]
    exact eq
  have e := Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) md
  have elim (d : V l) (hd : d = ∅ ∨ ∃ i, d = {i}) : wt d < l+1 := by
    rcases hd with rfl | ⟨i,rfl⟩
    · simp [wt]
    · simp [wt]
  have same := e.eq_of_lt_of_lt (elim _ ha) (elim _ hc)
  have ds : a \ c = c \ a := by
    rcases ha with a₁ | ⟨i,a₁⟩ <;> rcases hc with c₁ | ⟨j,c₁⟩ <;> rw [a₁,c₁] at same ⊢ <;> simp_all [wt]
    exact Fin.ext same
  apply ne
  ext i
  have hi := Finset.ext_iff.mp ds i
  simp only [Finset.mem_sdiff] at hi
  tauto

theorem many_checks {k l : Nat} (hk : k*(l+1) < 2^l) :
    ∃ A : Finset (V l), k+1 ≤ A.card ∧ separated 1 A := by
  classical
  let f := fun a : V l => (⟨wt a % (l+1),Nat.mod_lt _ (by omega)⟩ : Fin (l+1))
  let cells := fun j => (Finset.univ : Finset (V l)).filter (fun a => f a = j)
  have tot : Finset.univ.sum (fun j => (cells j).card) = 2^l := by
    simpa [cells,V] using Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (V l)) Finset.univ f
  have ex : ∃ j, k < (cells j).card := by
    by_contra! hh
    have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hh j)
    rw [tot] at h
    simp [Nat.mul_comm] at h
    omega
  obtain ⟨j,hj⟩ := ex
  refine ⟨cells j,hj,?_⟩
  intro a ha c hc ne
  exact checksum a c (congrArg Fin.val ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hc).2.symm)) ne

def posFit {k l} (t : Nat) (h : V k → V l) (f : V k → V k → Bool) :=
  ∃ (C : Circuit) (u v : Nat), Monotone2 C ∧ NestedCover.ReadsBack (3*k+l) C ∧
    u < 3*k+l+C.size ∧ v < 3*k+l+C.size ∧ ∀ x y r, r ⊆ h y → (h y \ r).card ≤ t →
    (C.wires (dataW x y r)).getD u false = f x y ∧ (C.wires (dataW x y r)).getD v false = !(f x y)

theorem posMat {k l t} (h : V k → V l) (f : V k → V k → Bool) :
    posFit t h f ↔ mat 0 (@colY k l t h) colR f := by
  constructor
  · rintro ⟨C,u,v,mono,back,hu,hv,hf⟩
    obtain ⟨fan,cb⟩ := (mono_iff (A := C.gates)).mp mono
    have hit (x : V k) (p : Sample t h) := hf x p.val.1 p.val.2 p.property.1 (recv_iff.mp p.property).2
    exact ⟨C.gates,⟨fan,back⟩,cb,⟨u,hu,fun a => (hit a.1 a.2).1⟩,⟨v,hv,fun a => (hit a.1 a.2).2⟩⟩
  · rintro ⟨A,⟨fan,back⟩,cb,⟨u,hu,eu⟩,⟨v,hv,ev⟩⟩
    refine ⟨⟨A,0⟩,u,v,mono_iff.mpr ⟨fan,cb⟩,back,hu,hv,?_⟩
    intro x y r hs ht
    let p : Sample t h := ⟨(y,r),recv_iff.mpr ⟨hs,ht⟩⟩
    exact ⟨eu (x,p),ev (x,p)⟩

theorem recorded_statement :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ k l t : Nat,
  let V := Finset (Fin k)
  let W := Finset (Fin l)
  let fits := fun (h : V → W) (f : V → V → Bool) =>
    ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (u v : Nat),
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack (3*k+l) C ∧
      u < 3*k+l+C.size ∧ v < 3*k+l+C.size ∧ ∀ (x y : V) (r : W),
        r ⊆ h y → ((h y).filter (fun j => j ∉ r)).card ≤ t →
        let w := C.wires ((List.ofFn fun i : Fin k => decide (i ∈ x)) ++
          (List.ofFn fun i : Fin k => decide (i ∉ x)) ++
          (List.ofFn fun i : Fin k => decide (i ∈ y)) ++
          (List.ofFn fun j : Fin l => decide (j ∈ r)))
        w.getD u false = f x y ∧ w.getD v false = !(f x y)
  let walsh := fun x y : V => decide ((x ∩ y).card % 2 = 1)
  let minus := fun a c : W => (a.filter (fun j => j ∉ c)).card
  let separated := fun A : Finset W => ∀ a ∈ A, ∀ c ∈ A, a ≠ c →
    t < max (minus a c) (minus c a)
  (∀ h, (fits h walsh ↔ ∀ y z : V, y ⊂ z → t < minus (h y) (h z)) ∧
    (fits h walsh ↔ ∀ f, fits h f)) ∧
  ((∃ h, fits h walsh) ↔ ∃ A : Finset W, k+1 ≤ A.card ∧ separated A) ∧
  (∀ A : Finset W, separated A →
    A.sum (fun a => (Finset.range (t+1)).sum (fun j => a.card.choose j)) ≤ 2^l) ∧
  (t = 1 → k*(l+1) < 2^l → ∃ h, fits h walsh) := by
  classical
  dsimp only
  intro k l t
  simp only [Finset.filter_notMem_eq_sdiff]
  have eq (h : V k → V l) : posFit t h parity ↔ separates t h :=
    (posMat h parity).trans (Iff.trans ⟨mat_short,fun p => short_mat p parity⟩ (short_one h))
  have ex : (∃ h : V k → V l, posFit t h parity) ↔ ∃ A : Finset (V l), k+1 ≤ A.card ∧ separated t A :=
    (exists_congr eq).trans sep_code
  refine ⟨fun h => ⟨?_,?_⟩,?_,?_,?_⟩
  · convert eq h using 0; congr!
  · change posFit t h parity ↔ ∀ f, posFit t h f
    exact ⟨fun p f => (posMat h f).mpr (short_mat (mat_short ((posMat h parity).mp p)) f),fun p => p parity⟩
  · convert ex using 0; congr!
  · intro A h
    apply pack
    convert h using 0; congr!
  · rintro rfl hk
    exact ex.mpr (many_checks hk)

end PEqualNP.Outside.L_lib_2207_aux

theorem PEqualNP.Outside.L_lib_2207 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ k l t : Nat,
  let V := Finset (Fin k)
  let W := Finset (Fin l)
  let fits := fun (h : V → W) (f : V → V → Bool) =>
    ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (u v : Nat),
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack (3*k+l) C ∧
      u < 3*k+l+C.size ∧ v < 3*k+l+C.size ∧ ∀ (x y : V) (r : W),
        r ⊆ h y → ((h y).filter (fun j => j ∉ r)).card ≤ t →
        let w := C.wires ((List.ofFn fun i : Fin k => decide (i ∈ x)) ++
          (List.ofFn fun i : Fin k => decide (i ∉ x)) ++
          (List.ofFn fun i : Fin k => decide (i ∈ y)) ++
          (List.ofFn fun j : Fin l => decide (j ∈ r)))
        w.getD u false = f x y ∧ w.getD v false = !(f x y)
  let walsh := fun x y : V => decide ((x ∩ y).card % 2 = 1)
  let minus := fun a c : W => (a.filter (fun j => j ∉ c)).card
  let separated := fun A : Finset W => ∀ a ∈ A, ∀ c ∈ A, a ≠ c →
    t < max (minus a c) (minus c a)
  (∀ h, (fits h walsh ↔ ∀ y z : V, y ⊂ z → t < minus (h y) (h z)) ∧
    (fits h walsh ↔ ∀ f, fits h f)) ∧
  ((∃ h, fits h walsh) ↔ ∃ A : Finset W, k+1 ≤ A.card ∧ separated A) ∧
  (∀ A : Finset W, separated A →
    A.sum (fun a => (Finset.range (t+1)).sum (fun j => a.card.choose j)) ≤ 2^l) ∧
  (t = 1 → k*(l+1) < 2^l → ∃ h, fits h walsh) :=
  PEqualNP.Outside.L_lib_2207_aux.recorded_statement
