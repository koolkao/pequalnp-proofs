import PEqualNP.Defs
import Mathlib.Data.Fin.Tuple.Sort

namespace PEqualNP.Outside.L_lib_2263_aux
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

def prefixSets {B k} (d : Fin B → V k) (j : Fin (B+1)) :=
  (Finset.univ.filter (fun i : Fin B => i.val < j.val)).biUnion d

theorem prefixMem {B k} {d : Fin B → V k} {j : Fin (B+1)} {v : Fin k} :
    v ∈ prefixSets d j ↔ ∃ i : Fin B, i.val < j.val ∧ v ∈ d i := by simp [prefixSets]

theorem prefixStrict {B k} {d : Fin B → V k} (hd : blocks d) : StrictMono (prefixSets d) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  constructor
  · intro v hv
    obtain ⟨j,hj,hv⟩ := prefixMem.mp hv
    exact prefixMem.mpr ⟨j,lt_trans hj Fin.castSucc_lt_succ,hv⟩
  · intro sub
    obtain ⟨v,hv⟩ := hd.1 i
    obtain ⟨j,hj,vj⟩ := prefixMem.mp (sub (prefixMem.mpr ⟨i,Nat.lt_succ_self _,hv⟩))
    exact Finset.disjoint_left.mp (hd.2 j i (by exact (show j < i from hj).ne)) vj hv

theorem prefixDelta {B k} {d : Fin B → V k} (hd : blocks d) (i : Fin B) : delta (prefixSets d) i = d i := by
  ext v
  simp only [delta,Finset.mem_sdiff,prefixMem,Fin.val_succ,Fin.val_castSucc]
  constructor
  · rintro ⟨⟨j,hj,vm⟩,no⟩
    have eq : j = i := Fin.ext (by by_contra hn; exact no ⟨j,by omega,vm⟩)
    exact eq ▸ vm
  · intro hv
    refine ⟨⟨i,by omega,hv⟩,?_⟩
    rintro ⟨j,hj,hv'⟩
    exact Finset.disjoint_left.mp (hd.2 j i (show j ≠ i from Fin.ne_of_lt hj)) hv' hv

def hits {k : Nat} (B : Nat) (S : Finset (V k)) :=
  ∀ d : Fin B → V k, blocks d → ∃ x ∈ S, ∀ i, parity x (d i) = true

def adequate {k : Nat} (b : Nat) (S : Finset (V k)) :=
  ∀ l (h : V k → V l), rowFit b h S → rowFit b h Finset.univ

theorem enough {k b} {S : Finset (V k)} (p : hits (2^b) S) : adequate b S := by
  intro l h fit
  rw [rowCriterion] at fit ⊢
  rintro x _ bad
  obtain ⟨z,hz,_⟩ := (badProfile h x).mp bad
  obtain ⟨y,hy,hit⟩ := p _ (chainBlocks hz)
  exact fit _ hy ((badProfile h y).mpr ⟨z,hz,hit⟩)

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

theorem adequate_hits {k b} (S : Finset (V k)) : adequate b S ↔ hits (2^b) S := by
  classical
  refine ⟨?_,enough⟩
  intro adeq d hd
  let B := 2^b
  let z := prefixSets d
  let tag := fun y : V k => if y ∈ Set.range z then none else some y
  let E := Fintype.equivFin (Option (V k))
  let h := fun y => ({E (tag y)} : V (Fintype.card (Option (V k))))
  have heq (y v : V k) (p : h y ⊆ h v) : tag y = tag v :=
    E.injective (Finset.singleton_subset_singleton.mp p)
  have chain : colChain h z := by
    intro i j p
    refine ⟨prefixStrict hd p,?_⟩
    simp [h,tag]
  have bad : ¬rowFit b h Finset.univ := by
    intro fit
    obtain ⟨x,hx⟩ := fullHit d hd
    exact (rowCriterion h _).mp fit x (Finset.mem_univ _) ((badProfile h _).mpr
      ⟨z,chain,fun i => by simpa [z,prefixDelta hd] using hx i⟩)
  have fail : ¬rowFit b h S := fun f => bad (adeq _ h f)
  rw [rowCriterion] at fail
  push Not at fail
  obtain ⟨x,hx,bb⟩ := fail
  obtain ⟨w,hw,hit⟩ := (badProfile h _).mp bb
  have eqtag (i : Fin (B+1)) : tag (w 0) = tag (w i) := by
    rcases (Fin.zero_le i).eq_or_lt with e | p
    · rw [e]
    · exact heq _ _ (hw _ _ p).2
  have zeroMem : w 0 ∈ Set.range z := by
    by_contra hn
    let j : Fin (B+1) := ⟨1,by dsimp [B]; have := Nat.two_pow_pos b; omega⟩
    have e := eqtag j
    have ne := (hw 0 j (by exact Nat.zero_lt_one)).1.ne
    by_cases hj : w j ∈ Set.range z <;> simp [tag,-Set.mem_range,hn,hj,ne] at e
  have cover (i : Fin (B+1)) : ∃ j, z j = w i := by
    by_contra hn
    have off : w i ∉ Set.range z := hn
    have e := eqtag i
    simp [tag,-Set.mem_range,zeroMem,off] at e
  choose g hg using cover
  have sm : StrictMono g := by
    intro i j p
    apply (prefixStrict hd).lt_iff_lt.mp
    change z (g i) < z (g j)
    rw [hg,hg]
    exact (hw _ _ p).1
  have idg (i) : g i = i := le_antisymm (sm.dual.id_le i) (sm.id_le i)
  have wz : w = z := funext (fun i => by simpa [idg] using (hg i).symm)
  exact ⟨x,hx,fun i => by simpa [wz,z,prefixDelta hd] using hit i⟩

def flipSet {k} (x y : V k) := (x \ y) ∪ (y \ x)

theorem flip_twice {k} (x y : V k) : flipSet (flipSet x y) y = x := by
  ext i
  simp only [flipSet,Finset.mem_union,Finset.mem_sdiff]
  tauto

theorem parity_flip {k} (x y d : V k) :
    parity (flipSet x y) d = Bool.xor (parity x d) (parity y d) := by
  classical
  let a := x ∩ d
  let c := y ∩ d
  have e : flipSet x y ∩ d = (a \ c) ∪ (c \ a) := by
    ext v
    simp only [flipSet,a,c,Finset.mem_inter,Finset.mem_sdiff,Finset.mem_union]
    tauto
  have dis : Disjoint (a \ c) (c \ a) := Finset.disjoint_left.mpr
    (fun _ hi hj => (Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp hj).1)
  have p := Finset.card_sdiff_add_card_inter a c
  have q := Finset.card_sdiff_add_card_inter c a
  rw [Finset.inter_comm] at q
  simp only [parity_eq,e,Finset.card_union_of_disjoint dis]
  change decide (((a \ c).card + (c \ a).card) % 2 = 1) = Bool.xor (decide (a.card % 2 = 1)) (decide (c.card % 2 = 1))
  by_cases ha : a.card % 2 = 1 <;> by_cases hc : c.card % 2 = 1 <;> simp [ha,hc] <;> omega

theorem realize {B k} (d : Fin B → V k) (hd : blocks d) (p : Fin B → Bool) :
    ∃ x : V k, ∀ i, parity x (d i) = p i := by
  classical
  choose a ha using hd.1
  let x := (Finset.univ.filter (fun i => p i = true)).image a
  refine ⟨x,?_⟩
  intro i
  have sub (v : Fin k) (hv : v ∈ x ∩ d i) : v = a i ∧ p i = true := by
    obtain ⟨vx,vi⟩ := Finset.mem_inter.mp hv
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp vx
    by_cases he : j = i
    · subst j
      exact ⟨rfl,(Finset.mem_filter.mp hj).2⟩
    · exact False.elim (Finset.disjoint_left.mp (hd.2 j i he) (ha j) vi)
  cases hi : p i
  · have eq : x ∩ d i = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun v hv => by
      have := (sub v hv).2; simp [hi] at this)
    simp [parity_eq,eq]
  · have eq : x ∩ d i = {a i} := by
      ext v
      constructor
      · intro h; simpa using (sub v h).1
      · intro h
        obtain rfl := Finset.mem_singleton.mp h
        exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩),ha i⟩
    simp [parity_eq,eq]

noncomputable def fibre {k B} (d : Fin B → V k) (p : Fin B → Bool) :=
  (Finset.univ : Finset (V k)).filter (fun x => ∀ i, parity x (d i) = p i)

theorem blocks_le {k B} {d : Fin B → V k} (hd : blocks d) : B ≤ k := by
  choose a ha using hd.1
  have inj : Function.Injective a := by
    intro i j e
    by_contra ne
    exact Finset.disjoint_left.mp (hd.2 i j ne) (ha i) (e ▸ ha j)
  simpa using Fintype.card_le_of_injective a inj

theorem fibre_card {k B} (d : Fin B → V k) (hd : blocks d) (p : Fin B → Bool) :
    (fibre d p).card = 2^(k-B) := by
  classical
  let val := fun (x : V k) (i : Fin B) => parity x (d i)
  have eq (q : Fin B → Bool) : (fibre d q).card = (fibre d p).card := by
    obtain ⟨v,hv⟩ := realize d hd (fun i => Bool.xor (q i) (p i))
    have shift (q' p' : Bool) : Bool.xor q' (Bool.xor q' p') = p' := by cases q' <;> cases p' <;> rfl
    have shift' (q' p' : Bool) : Bool.xor p' (Bool.xor q' p') = q' := by cases q' <;> cases p' <;> rfl
    let E : fibre d q ≃ fibre d p := {
      toFun := fun x => ⟨flipSet x.val v, Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun i => by
        rw [parity_flip,hv,(Finset.mem_filter.mp x.property).2 i,shift]⟩⟩
      invFun := fun x => ⟨flipSet x.val v, Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun i => by
        rw [parity_flip,hv,(Finset.mem_filter.mp x.property).2 i,shift']⟩⟩
      left_inv := fun x => Subtype.ext (flip_twice _ _)
      right_inv := fun x => Subtype.ext (flip_twice _ _) }
    simpa using Fintype.card_congr E
  have fe (q : Fin B → Bool) : (Finset.univ.filter (fun x => val x = q)) = fibre d q := by
    ext x; simp [fibre,val,funext_iff]
  have sum := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (V k)) Finset.univ val
  have total : 2^B * (fibre d p).card = 2^k := by simpa [fe,eq,V] using sum
  have pow : 2^B * 2^(k-B) = (2:Nat)^k := by rw [← pow_add,Nat.add_sub_of_le (blocks_le hd)]
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^B)
  exact total.trans pow.symm

abbrev Banks (k B : Nat) := {d : Fin B → V k // blocks d}

theorem countBanks (k B : Nat) : Fintype.card (Banks k B) ≤ (B+1)^k := by
  classical
  let key := fun (d : Banks k B) (v : Fin k) => if h : ∃ i, v ∈ d.val i then some h.choose else none
  have eq (d : Banks k B) (v : Fin k) (i : Fin B) : v ∈ d.val i ↔ key d v = some i := by
    by_cases h : ∃ j, v ∈ d.val j
    · simp only [key,h,dite_true,Option.some.injEq]
      exact ⟨fun hi => by
        by_contra ne
        exact Finset.disjoint_left.mp (d.property.2 _ _ ne) h.choose_spec hi, fun e => e ▸ h.choose_spec⟩
    · simp [key,h,show v ∉ d.val i from fun p => h ⟨i,p⟩]
  have inj : Function.Injective key := by
    intro a c e
    apply Subtype.ext
    funext i
    ext v
    rw [eq,eq,e]
  simpa using Fintype.card_le_of_injective key inj

theorem samples {k B m : Nat} (hm : (B+1)^k * (2^B-1)^m < (2^B)^m) :
    ∃ S : Finset (V k), S.card ≤ m ∧ hits B S := by
  classical
  by_cases ex : Nonempty (Banks k B)
  · have le := blocks_le ex.some.property
    let U := 2^(k-B)
    let Q := 2^B
    have pow : 2^k = Q*U := by dsimp [Q,U]; rw [← pow_add,Nat.add_sub_of_le le]
    let miss := fun d : Banks k B => (fibre d.val (fun _ => true))ᶜ
    have cardM (d : Banks k B) : (miss d).card = (Q-1)*U := by
      simp only [miss,Finset.card_compl,fibre_card _ d.property,V,Fintype.card_finset,Fintype.card_fin,pow]
      rw [Nat.sub_mul,Nat.one_mul]
    by_contra! no
    let Row := Fin m → V k
    have fail (y : Row) : ∃ d : Banks k B, ∀ j, y j ∈ miss d := by
      have small : (Finset.univ.image y).card ≤ m := by simpa using Finset.card_image_le (s := Finset.univ) (f := y)
      have nohit := no (Finset.univ.image y) small
      simp only [hits] at nohit
      push Not at nohit
      obtain ⟨d,hd,h⟩ := nohit
      refine ⟨⟨d,hd⟩,?_⟩
      intro j
      have p := h (y j) (Finset.mem_image_of_mem y (Finset.mem_univ j))
      simpa [miss,fibre] using p
    choose D hD using fail
    let enc := fun y : Row => (⟨D y,fun j => ⟨y j,hD y j⟩⟩ : Σ d : Banks k B, Fin m → miss d)
    let out := fun (v : Σ d : Banks k B, Fin m → miss d) (j : Fin m) => (v.2 j).val
    have inj : Function.Injective enc := fun _ _ h => congrArg out h
    have cnt := Fintype.card_le_of_injective enc inj
    have h₁ : (Q*U)^m ≤ Fintype.card (Banks k B) * ((Q-1)*U)^m := by
      simpa [Row,V,Fintype.card_sigma,cardM,pow] using cnt
    have h₂ := Nat.mul_le_mul_right (((Q-1)*U)^m) (countBanks k B)
    have h₃ := h₁.trans h₂
    rw [mul_pow,mul_pow,← Nat.mul_assoc] at h₃
    have ub : 0 < U^m := by dsimp [U]; positivity
    exact (not_lt_of_ge h₃) (Nat.mul_lt_mul_of_pos_right hm ub)
  · exact ⟨∅,by simp,fun d hd => False.elim (ex ⟨⟨d,hd⟩⟩)⟩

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


def intersecting {k n : Nat} (g : Fin n → V k) :=
  ∀ a c : V k, a.Nonempty → c.Nonempty → ∃ j, parity a (g j) = true ∧ parity c (g j) = true

theorem hitsTwo {k} (S : Finset (V k)) : hits 2 S ↔
    ∀ a c : V k, a.Nonempty → c.Nonempty → Disjoint a c →
      ∃ x ∈ S, parity a x = true ∧ parity c x = true := by
  have comm (x y : V k) : parity x y = parity y x := by simp only [parity_eq,Finset.inter_comm x y]
  constructor
  · intro h a c ha hc hd
    let d : Fin 2 → V k := ![a,c]
    have bd : blocks d := by
      constructor
      · intro i; fin_cases i <;> assumption
      · intro i j ne
        fin_cases i <;> fin_cases j <;> first | exact hd | exact hd.symm | exact False.elim (ne rfl)
    obtain ⟨x,hx,hh⟩ := h d bd
    exact ⟨x,hx,(comm x a) ▸ hh 0,(comm x c) ▸ hh 1⟩
  · intro h d bd
    obtain ⟨x,hx,ha,hc⟩ := h (d 0) (d 1) (bd.1 _) (bd.1 _) (bd.2 0 1 (by decide))
    exact ⟨x,hx,fun i => by fin_cases i <;> rw [comm]; assumption'⟩

theorem paritySingle {k} (a : V k) (i : Fin k) : parity a {i} = decide (i ∈ a) := by
  by_cases hi : i ∈ a <;> simp [parity_eq,Finset.inter_singleton_of_notMem,hi]

theorem hitsCode {k m} (S : Finset (V k)) (hs : S.card ≤ m) (p : hits 2 S) :
    ∃ g : Fin (k+m) → V k, intersecting g := by
  classical
  let E := (Fintype.equivFin S).symm
  let rest := fun j : Fin m => if hj : j.val < Fintype.card S then (E ⟨j.val,hj⟩).val else ∅
  refine ⟨Fin.addCases (fun i => {i}) rest,?_⟩
  intro a c ha hc
  by_cases dis : Disjoint a c
  · obtain ⟨x,hx,h₁,h₂⟩ := (hitsTwo S).mp p a c ha hc dis
    let idx := E.symm ⟨x,hx⟩
    let j : Fin m := ⟨idx.val,lt_of_lt_of_le idx.isLt (by simpa using hs)⟩
    have eq : rest j = x := by
      have hj : j.val < Fintype.card S := idx.isLt
      simp only [rest,hj,dite_true]
      exact congrArg Subtype.val (E.apply_symm_apply ⟨x,hx⟩)
    exact ⟨Fin.natAdd k j,by simpa [eq] using h₁,by simpa [eq] using h₂⟩
  · obtain ⟨i,hi,hj⟩ := Finset.not_disjoint_iff.mp dis
    exact ⟨Fin.castAdd m i,by simp [paritySingle,hi,hj]⟩

theorem flip_nonempty {k} {x c : V k} (e : x ≠ c) : (flipSet x c).Nonempty := by
  by_contra! no
  apply e
  ext i
  have h : i ∉ flipSet x c := by simp [no]
  simp only [flipSet,Finset.mem_union,Finset.mem_sdiff] at h
  tauto

theorem pickInfo {k n} {g : Fin n → V k} (hit : intersecting g) (s : Nat) (hs : s ≤ k) :
    ∃ p : Fin s → Fin n, Function.Surjective (fun (x : V k) i => parity x (g (p i))) := by
  classical
  induction s with
  | zero => exact ⟨Fin.elim0,fun _ => ⟨∅,funext (fun i => Fin.elim0 i)⟩⟩
  | succ s ih =>
    obtain ⟨p,sur⟩ := ih (by omega)
    let f := fun (x : V k) i => parity x (g (p i))
    have small : Fintype.card (Fin s → Bool) < Fintype.card (V k) := by simpa [V] using Nat.pow_lt_pow_right (by decide : 1 < 2) (show s < k from hs)
    obtain ⟨x,c,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f small
    let u := flipSet x c
    have hz := flip_nonempty ne
    obtain ⟨j,hj,_⟩ := hit u u hz hz
    have zero (i : Fin s) : parity u (g (p i)) = false := by
      have h : parity x (g (p i)) = parity c (g (p i)) := congrFun eq i
      simp [u,parity_flip,h]
    refine ⟨Fin.lastCases j p,?_⟩
    intro v
    obtain ⟨y,hy⟩ := sur (fun i => v i.castSucc)
    have hy' (i : Fin s) := congrFun hy i
    by_cases same : parity y (g j) = v (Fin.last s)
    · refine ⟨y,funext (fun i => ?_)⟩
      induction i using Fin.lastCases with
      | last => simpa using same
      | cast i => simpa using hy' i
    · refine ⟨flipSet y u,funext (fun i => ?_)⟩
      induction i using Fin.lastCases with
      | last => simp only [Fin.lastCases_last,parity_flip,hj]; cases e₁ : parity y (g j) <;> cases e₂ : v (Fin.last s) <;> simp_all
      | cast i => simpa [parity_flip,zero] using hy' i

def mask {k} (v : Fin k → Bool) : V k := Finset.univ.filter (fun i => v i = true)

theorem mask_bij (k) : Function.Bijective (@mask k) := by
  constructor
  · intro a b e
    funext i
    apply Bool.eq_iff_iff.mpr
    simpa [mask] using Finset.ext_iff.mp e i
  · intro a
    exact ⟨fun i => decide (i ∈ a),by ext; simp [mask]⟩

theorem codeHits {k m} {g : Fin (k+m) → V k} (hit : intersecting g) :
    ∃ S : Finset (V k), S.card ≤ m ∧ hits 2 S := by
  classical
  obtain ⟨p,onto⟩ := pickInfo hit k le_rfl
  let v := fun (x : V k) (i : Fin k) => parity x (g (p i))
  let f := fun x => mask (v x)
  have sur : Function.Surjective f := (mask_bij k).2.comp onto
  let E : V k ≃ V k := Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr sur,sur⟩
  have test (a : V k) (i : Fin k) : parity (E.symm a) (g (p i)) = decide (i ∈ a) := by
    apply Bool.eq_iff_iff.mpr
    have e := E.apply_symm_apply a
    have he : i ∈ mask (v (E.symm a)) ↔ i ∈ a := Finset.ext_iff.mp e i
    simpa only [mask,v,Finset.mem_filter,Finset.mem_univ,true_and,decide_eq_true_eq] using he
  have inj : Function.Injective p := by
    intro i j e
    have eq := test {i} j
    rw [← e,test] at eq
    simpa [eq_comm] using eq.symm
  let sys := Finset.univ.image p
  let rows := fun j => Finset.univ.filter (fun i : Fin k => parity (E.symm {i}) (g j) = true)
  let S := sysᶜ.image rows
  have val (a : V k) (j : Fin (k+m)) : parity a (rows j) = parity (E.symm a) (g j) := by
    induction a using Finset.induction_on with
    | empty =>
      have zero : E.symm ∅ = ∅ := by
        apply E.injective
        rw [Equiv.apply_symm_apply]
        ext i
        simp [E,f,v,mask,parity_eq]
      simp [zero,parity_eq]
    | @insert i a hi ih =>
      have fa : flipSet {i} a = insert i a := by
        ext t
        simp only [flipSet,Finset.mem_union,Finset.mem_sdiff,Finset.mem_singleton,Finset.mem_insert]
        by_cases e : t = i <;> simp_all
      have lin : E.symm (insert i a) = flipSet (E.symm {i}) (E.symm a) := by
        apply E.injective
        rw [Equiv.apply_symm_apply]
        ext t
        change _ ↔ t ∈ mask (v (flipSet (E.symm {i}) (E.symm a)))
        simp [mask,v,parity_flip,test]
        by_cases e : t = i <;> simp_all
      rw [lin,← fa,parity_flip,parity_flip,ih]
      congr 1
      have comm : parity {i} (rows j) = parity (rows j) {i} := by simp only [parity_eq,Finset.inter_comm]
      rw [comm,paritySingle]
      simp [rows]
  refine ⟨S,?_,(hitsTwo S).mpr ?_⟩
  · have small := Finset.card_image_le (s := sysᶜ) (f := rows)
    simpa [S,sys,Finset.card_compl,Finset.card_image_of_injective _ inj] using small
  · intro a c ha hc dis
    have non (a : V k) (ha : a.Nonempty) : (E.symm a).Nonempty := by
      by_contra! eq
      obtain ⟨i,hi⟩ := ha
      have := test a i
      simp [eq,parity_eq,hi] at this
    obtain ⟨j,h₁,h₂⟩ := hit _ _ (non _ ha) (non _ hc)
    have hj : j ∉ sys := by
      intro m
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp m
      rw [test] at h₁ h₂
      exact Finset.disjoint_left.mp dis (of_decide_eq_true h₁) (of_decide_eq_true h₂)
    exact ⟨rows j,Finset.mem_image_of_mem _ (Finset.mem_compl.mpr hj),by rwa [val],by rwa [val]⟩

theorem flip_card {n} (a d : V n) :
    a.card + (flipSet a d).card = 2*(a \ d).card + d.card := by
  have dis : Disjoint (a \ d) (d \ a) := Finset.disjoint_left.mpr
    (fun _ ha hd => (Finset.mem_sdiff.mp ha).2 (Finset.mem_sdiff.mp hd).1)
  rw [flipSet,Finset.card_union_of_disjoint dis]
  have ha := Finset.card_sdiff_add_card_inter a d
  have hd := Finset.card_sdiff_add_card_inter d a
  rw [Finset.inter_comm] at hd
  omega

noncomputable def weights {k n} (g : Fin n → V k) (a : V k) := Finset.univ.filter (fun j => parity a (g j) = true)

theorem weight_linear {k n} (g : Fin n → V k) (a c : V k) :
    weights g (flipSet a c) = flipSet (weights g a) (weights g c) := by
  ext j
  change (j ∈ Finset.univ.filter (fun i => parity (flipSet a c) (g i) = true)) ↔ _
  rw [Finset.mem_filter,parity_flip]
  simp only [flipSet,weights,Finset.mem_sdiff,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
  cases parity a (g j) <;> cases parity c (g j) <;> decide

theorem minWeight {k n} {g : Fin n → V k} (hit : intersecting g) {a : V k} (ha : a.Nonempty) :
    k ≤ (weights g a).card := by
  classical
  let f := fun (x : V k) (j : weights g a) => parity x (g j.val)
  have inj : Function.Injective f := by
    intro x c eq
    by_contra ne
    obtain ⟨j,h₁,h₂⟩ := hit a _ ha (flip_nonempty ne)
    let p : weights g a := ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h₁⟩⟩
    have e : parity x (g j) = parity c (g j) := congrFun eq p
    simp [parity_flip,e] at h₂
  have le : 2^k ≤ 2^(weights g a).card := by simpa [V] using Fintype.card_le_of_injective f inj
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp le

theorem griesmer {k n} (P : V k) (T : V n) (F : V k → V n) (δ : Nat)
    (sub : ∀ x ⊆ P, F x ⊆ T) (lin : ∀ x y, F (flipSet x y) = flipSet (F x) (F y))
    (dist : ∀ x ⊆ P, x.Nonempty → δ+1 ≤ (F x).card) :
    (Finset.range P.card).sum (fun i => δ / 2^i + 1) ≤ T.card := by
  classical
  induction P using Finset.strongInductionOn generalizing T F δ with
  | _ P ih =>
    by_cases hp : P.Nonempty
    · let U := P.powerset.erase ∅
      have pm : P ∈ U := Finset.mem_erase.mpr ⟨hp.ne_empty,Finset.mem_powerset.mpr le_rfl⟩
      obtain ⟨d,hd,minw⟩ := Finset.exists_min_image U (fun x => (F x).card) ⟨P,pm⟩
      obtain ⟨hne,hsub⟩ := Finset.mem_erase.mp hd
      have dp := Finset.mem_powerset.mp hsub
      obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hip := dp hi
      let D := F d
      let H := fun x => F x \ D
      have linH (x c : V k) : H (flipSet x c) = flipSet (H x) (H c) := by
        unfold H
        rw [lin]
        unfold flipSet
        ext j
        simp only [Finset.mem_sdiff,Finset.mem_union]
        tauto
      have minD (x : V k) (hx : x ⊆ P) (nx : x.Nonempty) : D.card ≤ (F x).card :=
        minw _ (Finset.mem_erase.mpr ⟨nx.ne_empty,Finset.mem_powerset.mpr hx⟩)
      have distH (x : V k) (hx : x ⊆ P.erase i) (hn : x.Nonempty) : δ/2+1 ≤ (H x).card := by
        have no : i ∉ x := fun h => Finset.notMem_erase i P (hx h)
        have xp := hx.trans (Finset.erase_subset ..)
        have ud : flipSet x d ⊆ P := Finset.union_subset (Finset.sdiff_subset.trans xp) (Finset.sdiff_subset.trans dp)
        have un : (flipSet x d).Nonempty := ⟨i,Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi,no⟩)⟩
        have p := minD x xp hn
        have q := minD _ ud un
        rw [lin] at q
        have r := flip_card (F x) D
        have dlarge : δ+1 ≤ D.card := dist d dp (Finset.nonempty_iff_ne_empty.mpr hne)
        change δ/2+1 ≤ (F x \ D).card
        change D.card ≤ (flipSet (F x) D).card at q
        omega
      have next := ih (P.erase i) (Finset.erase_ssubset hip) (T \ D) H (δ/2)
        (fun x hx => Finset.sdiff_subset_sdiff (sub x (hx.trans (Finset.erase_subset ..))) le_rfl) linH distH
      have card := Finset.card_erase_add_one hip
      have sum : (Finset.range P.card).sum (fun i => δ / 2^i + 1) =
          (Finset.range (P.erase i).card).sum (fun j => δ/2 / 2^j + 1) + (δ+1) := by
        rw [← card,Finset.sum_range_succ']
        simp [pow_succ,Nat.div_div_eq_div_mul,Nat.mul_comm]
      rw [sum]
      have dsub := sub d dp
      have dt := Finset.card_sdiff_add_card_eq_card dsub
      have db : δ+1 ≤ D.card := dist d dp (Finset.nonempty_iff_ne_empty.mpr hne)
      change (T \ D).card + D.card = T.card at dt
      omega
    · have eq := Finset.not_nonempty_iff_eq_empty.mp hp
      simp [eq]

theorem grBound {k m} {g : Fin (k+m) → V k} (hit : intersecting g) :
    (Finset.range k).sum (fun i => (k+2^i-1)/2^i) ≤ k+m := by
  cases k with
  | zero => simp
  | succ k =>
    have q := griesmer (Finset.univ : V (k+1)) (Finset.univ : V (k+1+m)) (weights g) k
      (fun _ _ => Finset.subset_univ _) (weight_linear g) (fun _ _ hn => minWeight hit hn)
    simpa [Nat.succ_add,Nat.add_div_right,show ∀ i : Nat, 0 < 2^i from fun _ => by positivity] using q

theorem fourBudget (k : Nat) : ∃ S : Finset (V k), S.card ≤ 4*k ∧ hits 2 S := by
  cases k with
  | zero =>
    refine ⟨∅,by simp,fun d hd => ?_⟩
    have := blocks_le hd
    omega
  | succ k =>
    apply samples
    change 3^(k+1) * 3^(4*(k+1)) < 4^(4*(k+1))
    rw [pow_mul,pow_mul,← mul_pow]
    exact Nat.pow_lt_pow_left (by decide) (by omega)

theorem recorded_statement :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ k : Nat,
  let V := Finset (Fin k)
  let odd := fun x y : V => (x ∩ y).card % 2 = 1
  let fit := fun (l : Nat) (h : V → Finset (Fin l)) (S : Finset V) =>
    ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (u v : Nat),
      PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack (3*k+l) C ∧
      PEqualNP.NotBracket.notCount C ≤ 1 ∧ u < 3*k+l+C.size ∧ v < 3*k+l+C.size ∧
      ∀ x ∈ S, ∀ y : V,
        let w := C.wires ((List.ofFn fun i : Fin k => decide (i ∈ x)) ++
          (List.ofFn fun i : Fin k => decide (i ∉ x)) ++
          (List.ofFn fun i : Fin k => decide (i ∈ y)) ++
          (List.ofFn fun j : Fin l => decide (j ∈ h y)))
        w.getD u false = decide (odd x y) ∧ w.getD v false = !(decide (odd x y))
  let adequate := fun (S : Finset V) =>
    ∀ (l : Nat) (h : V → Finset (Fin l)), fit l h S → fit l h Finset.univ
  let budget := fun m : Nat => ∃ S : Finset V, S.card ≤ m ∧ adequate S
  let code := fun m : Nat => ∃ g : Fin (k+m) → V,
    ∀ a c : V, a.Nonempty → c.Nonempty →
      ∃ j, odd a (g j) ∧ odd c (g j)
  (∀ m, budget m ↔ code m) ∧ budget (4*k) ∧
    ∀ m, budget m → (Finset.range k).sum (fun i => (k + 2^i - 1) / 2^i) ≤ k+m := by
  classical
  dsimp only
  intro k
  let ad := fun S : Finset (V k) => ∀ l (h : V k → V l), publicRow 1 h S → publicRow 1 h Finset.univ
  have eq (S : Finset (V k)) : ad S ↔ hits 2 S := by
    simpa only [ad,adequate,publicRow_iff,pow_one] using adequate_hits (b := 1) S
  let budget := fun m => ∃ S : Finset (V k), S.card ≤ m ∧ ad S
  let code := fun m => ∃ g : Fin (k+m) → V k, intersecting g
  have iffBC (m) : budget m ↔ code m := by
    constructor
    · rintro ⟨S,sm,hh⟩; exact hitsCode S sm ((eq S).mp hh)
    · rintro ⟨g,hg⟩
      obtain ⟨S,hs,h⟩ := codeHits hg
      exact ⟨S,hs,(eq S).mpr h⟩
  change (∀ m, budget m ↔ _) ∧ budget (4*k) ∧ ∀ m, budget m → _
  refine ⟨?_,?_,?_⟩
  · intro m
    rw [iffBC]
    simp only [code,intersecting,parity,decide_eq_true_eq]
  · obtain ⟨S,hs,h⟩ := fourBudget k
    exact ⟨S,hs,(eq S).mpr h⟩
  · intro m hm
    obtain ⟨g,hg⟩ := (iffBC m).mp hm
    exact grBound hg

end PEqualNP.Outside.L_lib_2263_aux

theorem PEqualNP.Outside.L_lib_2263 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ k : Nat,
  let V := Finset (Fin k)
  let odd := fun x y : V => (x ∩ y).card % 2 = 1
  let fit := fun (l : Nat) (h : V → Finset (Fin l)) (S : Finset V) =>
    ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (u v : Nat),
      PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack (3*k+l) C ∧
      PEqualNP.NotBracket.notCount C ≤ 1 ∧ u < 3*k+l+C.size ∧ v < 3*k+l+C.size ∧
      ∀ x ∈ S, ∀ y : V,
        let w := C.wires ((List.ofFn fun i : Fin k => decide (i ∈ x)) ++
          (List.ofFn fun i : Fin k => decide (i ∉ x)) ++
          (List.ofFn fun i : Fin k => decide (i ∈ y)) ++
          (List.ofFn fun j : Fin l => decide (j ∈ h y)))
        w.getD u false = decide (odd x y) ∧ w.getD v false = !(decide (odd x y))
  let adequate := fun (S : Finset V) =>
    ∀ (l : Nat) (h : V → Finset (Fin l)), fit l h S → fit l h Finset.univ
  let budget := fun m : Nat => ∃ S : Finset V, S.card ≤ m ∧ adequate S
  let code := fun m : Nat => ∃ g : Fin (k+m) → V,
    ∀ a c : V, a.Nonempty → c.Nonempty →
      ∃ j, odd a (g j) ∧ odd c (g j)
  (∀ m, budget m ↔ code m) ∧ budget (4*k) ∧
    ∀ m, budget m → (Finset.range k).sum (fun i => (k + 2^i - 1) / 2^i) ≤ k+m :=
  PEqualNP.Outside.L_lib_2263_aux.recorded_statement
