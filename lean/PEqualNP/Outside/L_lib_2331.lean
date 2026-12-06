import PEqualNP.Defs
import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Data.Fin.Tuple.Sort

namespace PEqualNP.Outside.L_lib_2331_aux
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


def changes {α : Type} (R : α → α → Prop) (f : α → Bool) {s : Nat} (z : Fin (s+1) → α) :=
  (∀ i j, i < j → R (z i) (z j)) ∧ ∀ i j : Fin (s+1), j.val = i.val+1 → f (z i) ≠ f (z j)

theorem changeAppend {R : α → α → Prop} {f : α → Bool} (tr : ∀ a b c, R a b → R b c → R a c)
    {s : Nat} {z : Fin (s+1) → α} {c : α} (p : changes R f z) (hc : R (z (Fin.last s)) c)
    (hf : f (z (Fin.last s)) ≠ f c) : changes R f (Fin.lastCases c z) := by
  constructor
  · intro i j
    induction j using Fin.lastCases with
    | last =>
      induction i using Fin.lastCases with
      | last => simp
      | cast i =>
        simp only [Fin.lastCases_castSucc,Fin.lastCases_last]
        intro _
        by_cases e : i = Fin.last s
        · simpa [e] using hc
        · exact tr _ _ _ (p.1 i _ (lt_of_le_of_ne i.le_last e)) hc
    | cast j =>
      induction i using Fin.lastCases with
      | last => intro h; exact False.elim (not_lt_of_ge (Fin.le_last _) h)
      | cast i => simpa using p.1 i j
  · intro i j
    induction j using Fin.lastCases with
    | last =>
      induction i using Fin.lastCases with
      | last => simp
      | cast i =>
        intro e
        have hi : i = Fin.last s := Fin.ext (by simpa using e.symm)
        simpa [hi] using hf
    | cast j =>
      induction i using Fin.lastCases with
      | last => intro h; simp only [Fin.val_castSucc,Fin.val_last] at h; omega
      | cast i => simpa using p.2 i j

theorem ach_changes [Fintype α] {b : Nat} {f : α → Bool} (len : ∀ a, (X a).length = n) :
    ach n b X f ↔ ¬∃ z : Fin (2^b+1) → α, changes (dom X []) f z := by
  classical
  let R := dom X []
  have refl (a : α) : R a a := fun _ => id
  have tr (a c d : α) (p : R a c) (q : R c d) : R a d := fun i h => q i (p i h)
  constructor
  · rintro h ⟨z,p⟩
    have := chainSize (fun i => len (z i)) (ach_pull h z) p.1 p.2
    omega
  · intro no
    let B := 2^b
    let ends := fun s (a : α) => ∃ z : Fin (s+1) → α, changes R f z ∧ R (z (Fin.last s)) a
    have bounded (s : Nat) (a : α) (h : ends s a) : s < B := by
      by_contra! he
      obtain ⟨z,p,_⟩ := h
      let castI := Fin.castLE (Nat.succ_le_succ he)
      exact no ⟨fun i => z (castI i),fun i j hi => p.1 _ _ hi,fun i j hi => p.2 _ _ hi⟩
    let S := fun a => (Finset.range B).filter (fun s => ends s a)
    have mem (s a) (h : ends s a) : s ∈ S a := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (bounded s a h),h⟩
    have ne (a : α) : (S a).Nonempty := ⟨0,mem 0 a ⟨fun _ => a,by
      constructor <;> intro i j h <;> omega,refl a⟩⟩
    let rank := fun a => (S a).max' (ne a)
    have hr (a : α) : ends (rank a) a := (Finset.mem_filter.mp (Finset.max'_mem _ (ne a))).2
    apply compileRank len b [] (by constructor <;> simp [FanInTwo,NestedCover.ReadsBack]) rank f
      (fun a => bounded _ _ (hr a)) _ _ |>.imp
    · intro Q h
      simpa [cost,notCount] using h
    · intro a c d
      obtain ⟨z,p,h⟩ := hr a
      exact Finset.le_max' _ _ (mem _ c ⟨z,p,tr _ _ _ h d⟩)
    · intro a c d he
      by_contra hf
      obtain ⟨z,p,h⟩ := hr a
      have ext (v : α) (hv : R (z (Fin.last (rank a))) v) (vc : R v c)
          (ff : f (z (Fin.last (rank a))) ≠ f v) : ends (rank a + 1) c :=
        ⟨Fin.lastCases v z,changeAppend tr p hv ff,by simpa using vc⟩
      have en : ends (rank a+1) c := by
        by_cases eq : f (z (Fin.last (rank a))) = f a
        · exact ext c (tr _ _ _ h d) (refl c) (eq ▸ hf)
        · exact ext a h d eq
      have hle : rank a + 1 ≤ rank c := Finset.le_max' _ _ (mem _ _ en)
      omega

def rowFit {k l} (b : Nat) (h : V k → V l) (S : Finset (V k)) :=
  ach (3*k+l) b (fun a : S × V k => dataW a.1.val a.2 (h a.2)) (fun a => parity a.1.val a.2)

def colChain {k l s} (h : V k → V l) (z : Fin s → V k) :=
  ∀ i j, i < j → z i ⊂ z j ∧ h (z i) ⊆ h (z j)

def rowBad {k l} (B : Nat) (h : V k → V l) (x : V k) :=
  ∃ z : Fin (B+1) → V k, colChain h z ∧
    ∀ i j : Fin (B+1), j.val = i.val+1 → parity x (z i) ≠ parity x (z j)

theorem rowCriterion {k l b} (h : V k → V l) (S : Finset (V k)) :
    rowFit b h S ↔ ∀ x ∈ S, ¬rowBad (2^b) h x := by
  classical
  unfold rowFit
  rw [ach_changes (by intro a; simp [dataW,word,negword]; omega)]
  constructor
  · rintro no x hx ⟨z,inc,flip⟩
    exact no ⟨fun i => (⟨x,hx⟩,z i),fun i j p => (data_order ..).mpr ⟨rfl,(inc i j p).1.1,(inc i j p).2⟩,flip⟩
  · rintro no ⟨z,inc,flip⟩
    have comp (i j : Fin (2^b+1)) (p : i ≤ j) :
        (z i).1.val = (z j).1.val ∧ (z i).2 ⊆ (z j).2 ∧ h (z i).2 ⊆ h (z j).2 := by
      rcases p.eq_or_lt with rfl | lt
      · exact ⟨rfl,le_rfl,le_rfl⟩
      · exact (data_order ..).mp (inc i j lt)
    have ex (i : Fin (2^b+1)) := (comp 0 i (Fin.zero_le _)).1
    have flips (i j : Fin (2^b+1)) (p : j.val = i.val+1) : parity (z 0).1.val (z i).2 ≠ parity (z 0).1.val (z j).2 := by
      have := flip i j p
      simpa only [← ex i,← ex j] using this
    apply no _ (z 0).1.property
    refine ⟨fun i => (z i).2,?_,flips⟩
    intro i j p
    have sm : StrictMono (fun i => (z i).2) := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro v
      have sub := (comp v.castSucc v.succ (Fin.castSucc_le_succ _)).2.1
      exact lt_of_le_of_ne sub (fun e => flips _ _ rfl (congrArg (parity (z 0).1.val) e))
    exact ⟨sm p,(comp _ _ p.le).2.2⟩

def delta {B k : Nat} (z : Fin (B+1) → V k) (i : Fin B) := z i.succ \ z i.castSucc
def blocks {B k : Nat} (d : Fin B → V k) :=
  (∀ i, (d i).Nonempty) ∧ ∀ i j, i ≠ j → Disjoint (d i) (d j)

theorem chainBlocks {B k l} {z : Fin (B+1) → V k} {h : V k → V l} (hc : colChain h z) : blocks (delta z) := by
  have dj (i j : Fin B) (p : i < j) : Disjoint (delta z i) (delta z j) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨hin,_⟩ := Finset.mem_sdiff.mp ha
    obtain ⟨_,hout⟩ := Finset.mem_sdiff.mp hb
    have le : i.succ ≤ j.castSucc := by exact p
    rcases le.eq_or_lt with he | lt
    · exact hout (he ▸ hin)
    · exact hout ((hc _ _ lt).1.1 hin)
  constructor
  · intro i
    obtain ⟨a,ha,hn⟩ := Finset.exists_of_ssubset (hc i.castSucc i.succ Fin.castSucc_lt_succ).1
    exact ⟨a,Finset.mem_sdiff.mpr ⟨ha,hn⟩⟩
  · intro i j ne
    rcases lt_or_gt_of_ne ne with lt | lt
    · exact dj i j lt
    · exact (dj j i lt).symm

theorem parity_step {k : Nat} (x a c : V k) (h : a ⊆ c) :
    parity x a ≠ parity x c ↔ parity x (c \ a) = true := by
  classical
  have sub : x ∩ a ⊆ x ∩ c := Finset.inter_subset_inter (Finset.Subset.refl _) h
  have e : (x ∩ c) \ (x ∩ a) = x ∩ (c \ a) := by ext; simp; tauto
  have t := Finset.card_sdiff_add_card_eq_card sub
  rw [e] at t
  simp only [parity_eq,ne_eq,decide_eq_decide,decide_eq_true_eq]
  omega

theorem badProfile {k l B} (h : V k → V l) (x : V k) : rowBad B h x ↔
    ∃ z : Fin (B+1) → V k, colChain h z ∧ ∀ i, parity x (delta z i) = true := by
  constructor
  · rintro ⟨z,hz,alt⟩
    exact ⟨z,hz,fun i => (parity_step _ _ _ (hz _ _ Fin.castSucc_lt_succ).1.1).mp (alt _ _ rfl)⟩
  · rintro ⟨z,hz,hit⟩
    refine ⟨z,hz,?_⟩
    intro i j e
    let a : Fin B := ⟨i.val,by omega⟩
    have e₁ : i = a.castSucc := Fin.ext rfl
    have e₂ : j = a.succ := Fin.ext e
    rw [e₁,e₂]
    exact (parity_step _ _ _ (hz _ _ Fin.castSucc_lt_succ).1.1).mpr (hit a)

theorem fullHit {k B} (d : Fin B → V k) (hd : blocks d) :
    ∃ x : V k, ∀ i, parity x (d i) = true := by
  classical
  choose a ha using hd.1
  let x := Finset.univ.image a
  refine ⟨x,?_⟩
  intro i
  have eq : x ∩ d i = {a i} := by
    ext v
    constructor
    · intro hv
      obtain ⟨vx,vi⟩ := Finset.mem_inter.mp hv
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp vx
      by_cases he : j = i
      · simp [he]
      · exact False.elim (Finset.disjoint_left.mp (hd.2 j i he) (ha j) vi)
    · intro hv
      obtain rfl := Finset.mem_singleton.mp hv
      exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),ha i⟩
  simp [parity_eq,eq]

def publicRow {k l} (b : Nat) (h : V k → V l) (S : Finset (V k)) :=
  ∃ (C : Circuit) (u v : Nat), FanInTwo C ∧ NestedCover.ReadsBack (3*k+l) C ∧
    notCount C ≤ b ∧ u < 3*k+l+C.size ∧ v < 3*k+l+C.size ∧ ∀ x ∈ S, ∀ y : V k,
    (C.wires (dataW x y (h y))).getD u false = parity x y ∧ (C.wires (dataW x y (h y))).getD v false = !(parity x y)

theorem publicRow_iff {k l b} (h : V k → V l) (S : Finset (V k)) : publicRow b h S ↔ rowFit b h S := by
  constructor
  · rintro ⟨C,u,v,fan,back,cb,hu,hv,hf⟩
    exact ⟨C.gates,⟨fan,back⟩,cb,⟨u,hu,fun a => (hf _ a.1.property a.2).1⟩,
      ⟨v,hv,fun a => (hf _ a.1.property a.2).2⟩⟩
  · rintro ⟨A,⟨fan,back⟩,cb,⟨u,hu,eu⟩,⟨v,hv,ev⟩⟩
    exact ⟨⟨A,0⟩,u,v,fan,back,cb,hu,hv,fun x hx y => ⟨eu (⟨x,hx⟩,y),ev (⟨x,hx⟩,y)⟩⟩


def shattered {k} (S : Finset (V k)) (T : V k) := ∀ a ⊆ T, ∃ x ∈ S, x ∩ T = a
def nested {k} (K : Finset (V k)) := ∀ y ∈ K, ∀ z ∈ K, y ⊆ z ∨ z ⊆ y
def inside {k} (C T : V k) (K : Finset (V k)) := ∀ y ∈ K, C ⊆ y ∧ y ⊆ C ∪ T

theorem thinSet {k l b} {S : Finset (V k)} {h : V k → V l} {T C : V k}
    (fit : rowFit b h S) (sh : shattered S T) (K : Finset (V k)) (win : inside C T K)
    (ord : ∀ y ∈ K, ∀ z ∈ K, (y ⊆ z ∧ h y ⊆ h z) ∨ (z ⊆ y ∧ h z ⊆ h y)) : K.card ≤ 2^b := by
  classical
  by_contra! large
  let E := (Fintype.equivFin K).symm
  let v := fun i => (E i).val
  let σ := Tuple.sort (fun i => (v i).card)
  let z := fun i : Fin (2^b+1) => v (σ (Fin.castLE (by simpa using large) i))
  have mem (i) : z i ∈ K := (E _).property
  have chain : colChain h z := by
    intro i j p
    have lt : (Fin.castLE (by simpa using large) i : Fin (Fintype.card K)) < Fin.castLE (by simpa using large) j := p
    have le : (z i).card ≤ (z j).card := Tuple.monotone_sort (fun i => (v i).card) lt.le
    have ne : z i ≠ z j := fun e => p.ne (Fin.ext (congrArg (fun x : Fin (Fintype.card K) => x.val)
      (σ.injective (E.injective (Subtype.ext e)))))
    rcases ord _ (mem i) _ (mem j) with hz | hz
    · exact ⟨lt_of_le_of_ne hz.1 ne,hz.2⟩
    · exact False.elim (ne (Finset.eq_of_subset_of_card_le hz.1 le).symm)
  obtain ⟨a,ha⟩ := fullHit _ (chainBlocks chain)
  obtain ⟨x,hx,eq⟩ := sh (a ∩ T) Finset.inter_subset_right
  apply (rowCriterion h S).mp fit _ hx
  apply (badProfile h x).mpr
  refine ⟨z,chain,?_⟩
  intro i
  have sub : delta z i ⊆ T := by
    intro u hu
    obtain ⟨p,q⟩ := Finset.mem_sdiff.mp hu
    rcases Finset.mem_union.mp ((win _ (mem i.succ)).2 p) with hc | ht
    · exact False.elim (q ((win _ (mem i.castSucc)).1 hc))
    · exact ht
  have same : x ∩ delta z i = a ∩ delta z i := by
    have q := congrArg (fun t => t ∩ delta z i) eq
    simpa only [Finset.inter_assoc,Finset.inter_eq_right.mpr sub] using q
  simpa only [parity_eq,same] using ha i

theorem interval {k} (low high : V k) (sub : low ⊆ high) :
    ∃ K : Finset (V k), nested K ∧ (∀ v ∈ K, low ⊆ v ∧ v ⊆ high) ∧
      K.card + low.card = high.card + 1 ∧ low ∈ K ∧ high ∈ K := by
  classical
  induction high using Finset.strongInductionOn with
  | _ high ih =>
    by_cases eq : low = high
    · subst high
      exact ⟨{low},by simp [nested],by simp,by simp [Nat.add_comm],by simp,by simp⟩
    · obtain ⟨a,ha,hn⟩ := Finset.exists_of_ssubset (lt_of_le_of_ne sub eq)
      let H := high.erase a
      have ss := Finset.erase_ssubset ha
      obtain ⟨K,ord,all,card,hlo,hhi⟩ := ih H ss (Finset.subset_erase.mpr ⟨sub,hn⟩)
      have off : high ∉ K := fun h => ss.2 ((all _ h).2)
      have top (y) (hy : y ∈ K) : y ⊆ high := (all _ hy).2.trans ss.1
      refine ⟨insert high K,?_,?_,?_,Finset.mem_insert_of_mem hlo,Finset.mem_insert_self ..⟩
      · intro y hy z hz
        rcases Finset.mem_insert.mp hy with e | my <;> rcases Finset.mem_insert.mp hz with f | mz
        · rw [e,f]; exact Or.inl le_rfl
        · rw [e]; exact Or.inr (top _ mz)
        · rw [f]; exact Or.inl (top _ my)
        · exact ord _ my _ mz
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact ⟨sub,le_rfl⟩
        · exact ⟨(all _ hy).1,top _ hy⟩
      · rw [Finset.card_insert_of_notMem off]
        have hh : H.card + 1 = high.card := Finset.card_erase_add_one ha
        omega

theorem colorSizes {k l b} {S : Finset (V k)} {h : V k → V l} {T C : V k}
    (fit : rowFit b h S) (sh : shattered S T) {K : Finset (V k)} (win : inside C T K) (ord : nested K) :
    ∀ w : V l, (K.filter (fun y => h y = w)).card ≤ 2^b := by
  intro w
  apply thinSet fit sh _ (fun y hy => win _ (Finset.mem_filter.mp hy).1)
  intro y hy z hz
  obtain ⟨ym,ye⟩ := Finset.mem_filter.mp hy
  obtain ⟨zm,ze⟩ := Finset.mem_filter.mp hz
  exact (ord y ym z zm).imp (fun a => ⟨a,by rw [ye,ze]⟩) (fun a => ⟨a,by rw [ze,ye]⟩)

theorem sumColors {k l} (K : Finset (V k)) (h : V k → V l) : K.card =
    Finset.univ.sum (fun w => (K.filter (fun y => h y = w)).card) :=
  Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)

theorem capShat {k l b} {S : Finset (V k)} {h : V k → V l} {T : V k}
    (fit : rowFit b h S) (sh : shattered S T) : T.card+1 ≤ 2^b*2^l := by
  obtain ⟨K,ord,all,card,_,_⟩ := interval ∅ T (Finset.empty_subset _)
  have sizes := colorSizes fit sh (C := ∅) (by simpa [inside] using all) ord
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun w _ => sizes w)
  rw [← sumColors] at sum
  simpa [V,Nat.mul_comm,show K.card = T.card+1 by simpa using card] using sum

theorem saturated {k l b} {S : Finset (V k)} {h : V k → V l} {T C : V k}
    (fit : rowFit b h S) (sh : shattered S T) {K : Finset (V k)} (win : inside C T K) (ord : nested K)
    (cap : K.card = 2^b*2^l) (w : V l) : (K.filter (fun y => h y = w)).card = 2^b := by
  have le := colorSizes fit sh win ord
  by_contra ne
  have lt := Finset.sum_lt_sum (fun a (_ : a ∈ Finset.univ) => le a)
    ⟨w,Finset.mem_univ _,lt_of_le_of_ne (le w) ne⟩
  rw [← sumColors,cap] at lt
  simp [V,Nat.mul_comm] at lt

theorem nested_insert {k} {x : V k} {K : Finset (V k)} (n : nested K)
    (c : ∀ y ∈ K, x ⊆ y ∨ y ⊆ x) : nested (insert x K) := by
  intro y hy z hz
  rcases Finset.mem_insert.mp hy with e | my <;> rcases Finset.mem_insert.mp hz with f | mz
  · rw [e,f]; exact Or.inl le_rfl
  · rw [e]; exact c _ mz
  · rw [f]; exact (c _ my).symm
  · exact n _ my _ mz

theorem ends {k l b} {S : Finset (V k)} {h : V k → V l} {T : V k} (fit : rowFit b h S)
    (sh : shattered S T) (cap : T.card+1 = 2^b*2^l) {C : V k} (dis : Disjoint C T) :
    h C = Finset.univ ∧ h (C ∪ T) = ∅ := by
  let H := C ∪ T
  obtain ⟨K,ord,all,sz,lo,hi⟩ := interval C H Finset.subset_union_left
  have size : K.card = 2^b*2^l := by
    have q : H.card = C.card+T.card := Finset.card_union_of_disjoint dis
    omega
  have upper (endpt : V k) (he : endpt ∈ K) (w : V l) (ne : h endpt ≠ w)
      (cmp : ∀ y ∈ K.filter (fun z => h z = w),
        (endpt ⊆ y ∧ h endpt ⊆ h y) ∨ (y ⊆ endpt ∧ h y ⊆ h endpt)) : False := by
    let U := K.filter (fun z => h z = w)
    have notin : endpt ∉ U := by simp [U,ne]
    have sub : insert endpt U ⊆ K := Finset.insert_subset he (Finset.filter_subset ..)
    have bd := thinSet fit sh (insert endpt U) (fun _ hy => all _ (sub hy)) (by
      intro a ha c hc
      rcases Finset.mem_insert.mp ha with e | am <;> rcases Finset.mem_insert.mp hc with f | cm
      · rw [e,f]; exact Or.inl ⟨le_rfl,le_rfl⟩
      · rw [e]; exact cmp _ cm
      · rw [f]; exact (cmp _ am).symm
      · obtain ⟨ak,ae⟩ := Finset.mem_filter.mp am
        obtain ⟨ck,ce⟩ := Finset.mem_filter.mp cm
        rw [ae,ce]
        simpa using ord _ ak _ ck)
    have u : U.card = 2^b := saturated fit sh all ord size w
    rw [Finset.card_insert_of_notMem notin,u] at bd
    omega
  constructor
  · by_contra ne
    exact upper C lo _ ne (fun y hy => Or.inl ⟨(all _ (Finset.mem_filter.mp hy).1).1,by
      rw [(Finset.mem_filter.mp hy).2]; exact Finset.subset_univ _⟩)
  · by_contra ne
    exact upper H hi _ ne (fun y hy => Or.inr ⟨(all _ (Finset.mem_filter.mp hy).1).2,by
      rw [(Finset.mem_filter.mp hy).2]; exact Finset.empty_subset _⟩)

theorem swapColor {k l b} {S : Finset (V k)} {h : V k → V l} {T : V k} (fit : rowFit b h S)
    (sh : shattered S T) (cap : T.card+1 = 2^b*2^l) (M : V k) {p q : Fin k}
    (pt : p ∈ T) (qt : q ∈ T) (pm : p ∉ M) (qm : q ∉ M) (ne : p ≠ q) :
    h (insert p M) = h (insert q M) := by
  classical
  let C := M \ T
  let H := C ∪ T
  let N := insert p (insert q M)
  have cs : C ⊆ M := Finset.sdiff_subset
  have mh : M ⊆ H := by intro a ha; by_cases ht : a ∈ T <;> simp [H,C,ha,ht]
  have nh : N ⊆ H := Finset.insert_subset (Finset.mem_union_right _ pt)
    (Finset.insert_subset (Finset.mem_union_right _ qt) mh)
  obtain ⟨L,nL,wl,cl,_,_⟩ := interval C M cs
  obtain ⟨U,nU,wu,cu,_,_⟩ := interval N H nh
  let K := L ∪ U
  have mn : M ⊆ N := (Finset.subset_insert q M).trans (Finset.subset_insert p _)
  have cross (a) (ha : a ∈ L) (c) (hc : c ∈ U) : a ⊆ c := (wl _ ha).2.trans (mn.trans (wu _ hc).1)
  have dis : Disjoint L U := Finset.disjoint_left.mpr (fun a al au =>
    pm ((wl _ al).2 ((wu _ au).1 (Finset.mem_insert_self ..))))
  have nk : nested K := by
    intro a ha c hc
    rcases Finset.mem_union.mp ha with al | au <;> rcases Finset.mem_union.mp hc with cl | cu
    · exact nL _ al _ cl
    · exact Or.inl (cross _ al _ cu)
    · exact Or.inr (cross _ cl _ au)
    · exact nU _ au _ cu
  have sz : K.card + 1 = 2^b*2^l := by
    have ds : Disjoint C T := Finset.disjoint_left.mpr (fun _ hc => (Finset.mem_sdiff.mp hc).2)
    have h₁ : H.card = C.card+T.card := Finset.card_union_of_disjoint ds
    have h₂ : N.card = M.card+2 := by simp [N,ne,pm,qm,Finset.card_insert_of_notMem]
    have h₃ : K.card = L.card+U.card := Finset.card_union_of_disjoint dis
    omega
  have wk : inside C T K := by
    intro a ha
    rcases Finset.mem_union.mp ha with al | au
    · exact ⟨(wl _ al).1,(wl _ al).2.trans mh⟩
    · exact ⟨cs.trans (mn.trans (wu _ au).1),(wu _ au).2⟩
  have sat (u : V k) (mu : M ⊂ u) (un : u ⊂ N) (w : V l) :
      ((insert u K).filter (fun z => h z = w)).card = 2^b := by
    have off : u ∉ K := by
      intro hu
      rcases Finset.mem_union.mp hu with al | au
      · exact mu.2 (wl _ al).2
      · exact un.2 (wu _ au).1
    apply saturated (C := C) fit sh _ _ (by rw [Finset.card_insert_of_notMem off,sz])
    · intro a ha
      rcases Finset.mem_insert.mp ha with e | ha
      · rw [e]; exact ⟨cs.trans mu.1,un.1.trans nh⟩
      · exact wk _ ha
    · apply nested_insert nk
      intro a ha
      rcases Finset.mem_union.mp ha with al | au
      · exact Or.inr ((wl _ al).2.trans mu.1)
      · exact Or.inl (un.1.trans (wu _ au).1)
  let a := insert p M
  let c := insert q M
  have ma : M ⊂ a := Finset.ssubset_insert pm
  have mc : M ⊂ c := Finset.ssubset_insert qm
  have an : a ⊂ N := by
    rw [show N = insert q a by simp [N,a,Finset.insert_comm]]
    exact Finset.ssubset_insert (by simp [a,Ne.symm ne,qm])
  have cn : c ⊂ N := Finset.ssubset_insert (by simp [c,ne,pm])
  have off : a ∉ K := by
    intro ha
    rcases Finset.mem_union.mp ha with al | au
    · exact ma.2 (wl _ al).2
    · exact an.2 (wu _ au).1
  by_contra hh
  have eq := (sat a ma an (h a)).trans (sat c mc cn (h a)).symm
  change h a ≠ h c at hh
  simp [Finset.filter_insert,Ne.symm hh,off] at eq

theorem onlySupport {k l b} {S A : Finset (V k)} {h : V k → V l} {T R : V k}
    (pos : 0 < l) (fs : rowFit b h S) (fa : rowFit b h A) (st : shattered S T) (sr : shattered A R)
    (ct : T.card+1 = 2^b*2^l) (cr : R.card+1 = 2^b*2^l) : T = R := by
  classical
  have diff : (Finset.univ : V l) ≠ ∅ := Finset.univ_nonempty_iff.mpr ⟨⟨0,pos⟩⟩ |>.ne_empty
  have start : h ∅ = Finset.univ := (ends fs st ct (C := ∅) (by simp)).1
  have endT : h T = ∅ := by simpa using (ends fs st ct (C := ∅) (by simp)).2
  by_contra ne
  have ns : ¬R ⊆ T := fun sub => ne (Finset.eq_of_subset_of_card_le sub (by omega)).symm
  obtain ⟨q,qr,qt⟩ := Finset.not_subset.mp ns
  by_cases dis : Disjoint T R
  · exact diff ((ends fa sr cr dis).1.symm.trans endT)
  obtain ⟨p,pt,pr⟩ := Finset.not_disjoint_iff.mp dis
  have pq : p ≠ q := fun e => qt (e ▸ pt)
  let P := T.erase p
  obtain ⟨K,nK,wK,cK,_,_⟩ := interval ∅ P (Finset.empty_subset _)
  let U := fun (i : Fin k) => K.image (fun y => insert i y)
  have pn (y) (hy : y ∈ K) : p ∉ y := fun t => Finset.notMem_erase p T ((wK _ hy).2 t)
  have qn (y) (hy : y ∈ K) : q ∉ y := fun t => qt (Finset.mem_of_mem_erase ((wK _ hy).2 t))
  have color (y) (hy : y ∈ K) : h (insert p y) = h (insert q y) := swapColor fa sr cr _ pr qr (pn _ hy) (qn _ hy) pq
  have inj (i : Fin k) (ni : ∀ y ∈ K, i ∉ y) : Set.InjOn (fun y : V k => insert i y) K := by
    intro y hy z hz e
    simpa [ni y hy,ni z hz] using congrArg (fun t => t.erase i) e
  have card (i : Fin k) (ni : ∀ y ∈ K, i ∉ y) : (U i).card = K.card := Finset.card_image_iff.mpr (inj i ni)
  have nu (i : Fin k) : nested (U i) := by
    intro a ha c hc
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hc
    exact (nK _ hy _ hz).imp (Finset.insert_subset_insert i) (Finset.insert_subset_insert i)
  let H := insert q T
  have subH (x) (hx : x ∈ U q) : x ⊆ H := by
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.insert_subset_insert q ((wK _ hy).2.trans (Finset.erase_subset ..))
  have hpOff : (∅ : V k) ∉ U p := by simp [U]
  have hqOff : H ∉ U q := by
    rintro mem
    obtain ⟨y,hy,e⟩ := Finset.mem_image.mp mem
    have hpH : p ∈ insert q y := e ▸ Finset.mem_insert_of_mem pt
    exact pn _ hy ((Finset.mem_insert.mp hpH).resolve_left pq)
  have sz : K.card+1 = 2^b*2^l := by
    have t : P.card+1 = T.card := Finset.card_erase_add_one pt
    simp only [Finset.card_empty,Nat.add_zero] at cK
    omega
  have a := saturated (C := ∅) fs st (K := insert ∅ (U p)) (by
    intro y hy
    simp only [Finset.empty_union,Finset.empty_subset,true_and]
    rcases Finset.mem_insert.mp hy with eq | hy
    · simp [eq]
    · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
      exact Finset.insert_subset pt ((wK _ hz).2.trans (Finset.erase_subset ..)))
    (nested_insert (nu p) (fun y _ => Or.inl (Finset.empty_subset y)))
    (by rw [Finset.card_insert_of_notMem hpOff,card p pn,sz]) ∅
  have c := saturated (C := {q}) fs st (K := insert H (U q)) (by
    intro y hy
    rcases Finset.mem_insert.mp hy with eq | hy
    · simp [eq,H]
    · obtain ⟨z,hz,e⟩ := Finset.mem_image.mp hy
      exact ⟨by simp [← e],by simpa [H] using subH _ hy⟩)
    (nested_insert (nu q) (fun y hy => Or.inr (subH _ hy)))
    (by rw [Finset.card_insert_of_notMem hqOff,card q qn,sz]) ∅
  have endH : h H = ∅ := by simpa [H] using (ends fs st ct (C := {q}) (by simp [qt])).2
  have filt (i : Fin k) (ni : ∀ y ∈ K, i ∉ y) :
      ((U i).filter (fun y => h y = ∅)).card = (K.filter (fun y => h (insert i y) = ∅)).card := by
    dsimp only [U]
    rw [Finset.filter_image,Finset.card_image_iff.mpr ((inj i ni).mono (Finset.filter_subset ..))]
  have eqK : K.filter (fun y => h (insert p y) = ∅) = K.filter (fun y => h (insert q y) = ∅) :=
    Finset.filter_congr (fun y hy => by rw [color y hy])
  simp [Finset.filter_insert,start,diff] at a
  simp [Finset.filter_insert,endH,hqOff] at c
  rw [filt _ pn,eqK,← filt _ qn] at a
  omega

theorem familySize {k l b} {S : Finset (V k)} {h : V k → V l} (pos : 0 < l) (fit : rowFit b h S) :
    S.card ≤ 1 + (Finset.range (2^b*2^l-1)).sum (fun i => Nat.choose k i) := by
  classical
  let d := 2^b*2^l-1
  have npos : 0 < 2^b*2^l := by positivity
  have shat (T : V k) (ht : T ∈ S.shatterer) : shattered S T := by
    have h := Finset.mem_shatterer.mp ht
    intro a ha
    obtain ⟨x,hx,eq⟩ := h ha
    exact ⟨x,hx,(Finset.inter_comm x T).trans eq⟩
  let top := S.shatterer.filter (fun T => T.card = d)
  have count : top.card ≤ 1 := Finset.card_le_one.mpr (by
    intro T ht R hr
    obtain ⟨tm,tc⟩ := Finset.mem_filter.mp ht
    obtain ⟨rm,rc⟩ := Finset.mem_filter.mp hr
    apply onlySupport pos fit fit (shat _ tm) (shat _ rm) <;> dsimp [d] at tc rc <;> omega)
  let small := (Finset.range d).biUnion (fun i => (Finset.univ : V k).powersetCard i)
  have sub : S.shatterer ⊆ top ∪ small := by
    intro T ht
    have le := capShat fit (shat T ht)
    by_cases eq : T.card = d
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht,eq⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨T.card,Finset.mem_range.mpr (by dsimp [d] at *; omega),
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,rfl⟩⟩)
  have smallCount := Finset.card_biUnion_le (s := Finset.range d) (t := fun i => (Finset.univ : V k).powersetCard i)
  simp only [Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin] at smallCount
  exact (Finset.card_le_card_shatterer S).trans ((Finset.card_le_card sub).trans
    ((Finset.card_union_le top small).trans (Nat.add_le_add count smallCount)))

theorem recorded_statement :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ k l b : Nat,
  let V := Finset (Fin k)
  let odd := fun x y : V => (x ∩ y).card % 2 = 1
  let fit := fun (h : V → Finset (Fin l)) (S : Finset V) =>
    ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (u v : Nat),
      PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack (3*k+l) C ∧
      PEqualNP.NotBracket.notCount C ≤ b ∧ u < 3*k+l+C.size ∧ v < 3*k+l+C.size ∧
      ∀ x ∈ S, ∀ y : V,
        let w := C.wires ((List.ofFn fun i : Fin k => decide (i ∈ x)) ++
          (List.ofFn fun i : Fin k => decide (i ∉ x)) ++
          (List.ofFn fun i : Fin k => decide (i ∈ y)) ++
          (List.ofFn fun j : Fin l => decide (j ∈ h y)))
        w.getD u false = decide (odd x y) ∧ w.getD v false = !(decide (odd x y))
  let B := 2^b
  let q := 2^l
  let d := B*q-1
  let shat := fun (S : Finset V) (T : V) =>
    ∀ a : V, a ⊆ T → ∃ x ∈ S, x ∩ T = a
  ∀ h : V → Finset (Fin l),
    (∀ (S : Finset V) (T : V), fit h S → shat S T → T.card + 1 ≤ B*q) ∧
    (0 < l →
    (∀ (S A : Finset V) (T R : V), fit h S → fit h A → shat S T → shat A R →
      T.card = d → R.card = d → T = R) ∧
    (∀ S : Finset V, fit h S →
      S.card ≤ 1 + (Finset.range d).sum (fun i => Nat.choose k i))) := by
  classical
  dsimp only
  intro k l b h
  have pos : 0 < (2:Nat)^b*2^l := by positivity
  constructor
  · intro S T fit sh
    apply capShat ((publicRow_iff h S).mp fit)
    unfold shattered
    convert sh using 0; congr!
  · intro hl
    constructor
    · intro S A T R fs fa st sr ct cr
      apply onlySupport hl ((publicRow_iff h S).mp fs) ((publicRow_iff h A).mp fa) (ct := by omega) (cr := by omega)
      · unfold shattered
        convert st using 0; congr!
      · unfold shattered
        convert sr using 0; congr!
    · intro S fs
      exact familySize hl ((publicRow_iff h S).mp fs)

end PEqualNP.Outside.L_lib_2331_aux

theorem PEqualNP.Outside.L_lib_2331 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ k l b : Nat,
  let V := Finset (Fin k)
  let odd := fun x y : V => (x ∩ y).card % 2 = 1
  let fit := fun (h : V → Finset (Fin l)) (S : Finset V) =>
    ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (u v : Nat),
      PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack (3*k+l) C ∧
      PEqualNP.NotBracket.notCount C ≤ b ∧ u < 3*k+l+C.size ∧ v < 3*k+l+C.size ∧
      ∀ x ∈ S, ∀ y : V,
        let w := C.wires ((List.ofFn fun i : Fin k => decide (i ∈ x)) ++
          (List.ofFn fun i : Fin k => decide (i ∉ x)) ++
          (List.ofFn fun i : Fin k => decide (i ∈ y)) ++
          (List.ofFn fun j : Fin l => decide (j ∈ h y)))
        w.getD u false = decide (odd x y) ∧ w.getD v false = !(decide (odd x y))
  let B := 2^b
  let q := 2^l
  let d := B*q-1
  let shat := fun (S : Finset V) (T : V) =>
    ∀ a : V, a ⊆ T → ∃ x ∈ S, x ∩ T = a
  ∀ h : V → Finset (Fin l),
    (∀ (S : Finset V) (T : V), fit h S → shat S T → T.card + 1 ≤ B*q) ∧
    (0 < l →
    (∀ (S A : Finset V) (T R : V), fit h S → fit h A → shat S T → shat A R →
      T.card = d → R.card = d → T = R) ∧
    (∀ S : Finset V, fit h S →
      S.card ≤ 1 + (Finset.range d).sum (fun i => Nat.choose k i))) :=
  PEqualNP.Outside.L_lib_2331_aux.recorded_statement
