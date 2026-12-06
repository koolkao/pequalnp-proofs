import PEqualNP.Defs
import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fin.Tuple.Sort

namespace PEqualNP.Outside.L_lib_3069_aux

abbrev gate (T : Type) := T × T × Bool

def step {X Y : Type} (A : Set (Set (X × Y))) (g : gate (Set (X × Y))) :=
  A ∪ {u | g.1 ∈ A ∧ g.2.1 ∈ A ∧ u = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)}

abbrev Bank (X Y : Type) := Set (Set (X × Y))

def Rows {X Y} (A : Bank X Y) := ∀ a : Set X, {z | z.1 ∈ a} ∈ A

def Build {X Y I : Type} (A : Bank X Y) (n : Nat) (f : I → Set (X × Y)) :=
  ∃ gs : List (gate (Set (X × Y))), gs.length ≤ n ∧ ∀ i, f i ∈ gs.foldl step A

theorem persists {X Y} (A : Bank X Y) (gs : List (gate (Set (X × Y)))) :
    A ⊆ gs.foldl step A := by
  induction gs generalizing A with
  | nil => exact Set.Subset.rfl
  | cons g gs ih => exact Set.Subset.trans (fun _ h => Or.inl h) (ih (step A g))

theorem joinBuild {X Y I J} {A : Bank X Y} {n m} {f : I → Set (X × Y)} {g : J → Set (X × Y)}
    (b : Build A n f)
    (cont : ∀ B, A ⊆ B → (∀ i, f i ∈ B) → Build B m g) : Build A (n+m) g := by
  obtain ⟨gs,hl,hf⟩ := b
  obtain ⟨ls,hn,hg⟩ := cont _ (persists A gs) hf
  exact ⟨gs++ls,by simp; omega,by simpa only [List.foldl_append] using hg⟩

theorem select {X Y I : Type} [Fintype I] (A : Bank X Y) (hr : Rows A)
    (u v : I → Set (X × Y)) (hu : ∀ i, u i ∈ A) (hv : ∀ i, v i ∈ A) (p : X → I → Bool) :
    Build A (3*Fintype.card I) (fun i => {z | if p z.1 i then z ∈ u i else z ∈ v i}) := by
  classical
  let dst (i : I) : Set (X × Y) := {z | if p z.1 i then z ∈ u i else z ∈ v i}
  suffices all : ∀ S : Finset I, ∃ gs : List (gate (Set (X × Y))), gs.length ≤ 3*S.card ∧
      ∀ i ∈ S, dst i ∈ gs.foldl step A by
    obtain ⟨gs,hg,hd⟩ := all Finset.univ
    exact ⟨gs,by simpa using hg,fun i => hd i (Finset.mem_univ _)⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨[],by simp,by simp⟩
  | insert i S hi ih =>
    obtain ⟨gs,hg,hd⟩ := ih
    let B := gs.foldl step A
    let a : Set (X × Y) := {z | p z.1 i = true}
    let b : Set (X × Y) := {z | p z.1 i = false}
    let g : gate (Set (X × Y)) := (u i,a,true)
    let h : gate (Set (X × Y)) := (v i,b,true)
    let k : gate (Set (X × Y)) := (u i ∩ a,v i ∩ b,false)
    have ha : a ∈ B := persists A gs (hr {x | p x i = true})
    have hb : b ∈ B := persists A gs (hr {x | p x i = false})
    have h₁ : u i ∩ a ∈ step B g := Or.inr ⟨persists A gs (hu i),ha,rfl⟩
    have h₂ : v i ∩ b ∈ step (step B g) h := Or.inr ⟨Or.inl (persists A gs (hv i)),Or.inl hb,rfl⟩
    have eq : dst i = (u i ∩ a) ∪ (v i ∩ b) := by
      ext z
      cases hz : p z.1 i <;> simp [dst,a,b,hz]
    refine ⟨gs++[g,h,k],by simp [hi]; omega,?_⟩
    intro j hj
    rw [List.foldl_append]
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact Or.inr ⟨Or.inl h₁,h₂,eq⟩
    · exact Or.inl (Or.inl (Or.inl (hd j hj)))

theorem splitPerm {I : Type} [Fintype I] (p : Equiv.Perm (Bool × I)) :
    ∃ (r s : I → Bool) (f g : Equiv.Perm I), ∀ i,
      p (r i,i) = (s (f i),f i) ∧ p (!(r i),i) = (!(s (g i)),g i) := by
  classical
  let nb (i : I) : Finset I := {(p (false,i)).2,(p (true,i)).2}
  have hall (T : Finset I) : T.card ≤ (T.biUnion nb).card := by
    have h : ((Finset.univ : Finset Bool) ×ˢ T).card ≤
        ((Finset.univ : Finset Bool) ×ˢ T.biUnion nb).card := by
      apply Finset.card_le_card_of_injOn p
      · rintro ⟨b,i⟩ hi
        refine Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_biUnion.mpr
          ⟨i,(Finset.mem_product.mp hi).2,?_⟩⟩
        cases b <;> simp [nb]
      · exact p.injective.injOn
    simp only [Finset.card_product,Finset.card_univ,Fintype.card_bool] at h
    omega
  obtain ⟨f,hinj,hmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' nb).mp hall
  let F := Equiv.ofBijective f ⟨hinj,Finite.injective_iff_surjective.mp hinj⟩
  have pick (i : I) : ∃ b : Bool, (p (b,i)).2 = F i := by
    have h := hmem i
    simp only [nb,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with he | he
    · exact ⟨false,he.symm⟩
    · exact ⟨true,he.symm⟩
  choose r hr using pick
  let s (j : I) := (p (r (F.symm j),F.symm j)).1
  have hF (i) : p (r i,i) = (s (F i),F i) := Prod.ext (by simp [s]) (hr i)
  let g (i : I) := (p (!(r i),i)).2
  have hg (i) : p (!(r i),i) = (!(s (g i)),g i) := by
    refine Prod.ext ?_ rfl
    have hn : (p (!(r i),i)).1 ≠ s (g i) := by
      intro eq
      have he := hF (F.symm (g i))
      rw [F.apply_symm_apply] at he
      have hpair : p (!(r i),i) = (s (g i),g i) := Prod.ext eq rfl
      have hh := p.injective (hpair.trans he.symm)
      have hi := congrArg Prod.snd hh
      change i = F.symm (g i) at hi
      have hb := congrArg Prod.fst hh
      change (!(r i)) = r (F.symm (g i)) at hb
      rw [← hi] at hb
      cases h : r i <;> simp [h] at hb
    cases hh : s (g i) <;> cases hh' : (p (!(r i),i)).1 <;> simp_all
  have gi : Function.Injective g := by
    intro i j he
    have hp := (hg i).trans ((by rw [he] : (!(s (g i)),g i) = (!(s (g j)),g j)).trans (hg j).symm)
    exact congrArg Prod.snd (p.injective hp)
  exact ⟨r,s,F,Equiv.ofBijective g ⟨gi,Finite.injective_iff_surjective.mp gi⟩,fun i => ⟨hF i,hg i⟩⟩

def routed {X Y I J : Type} (src : I → Set (X × Y)) (p : X → J → I) (j : J) :
    Set (X × Y) := {z | z ∈ src (p z.1 j)}

theorem permRoute {X Y : Type} (d : Nat) (I : Type) [Fintype I] (size : Fintype.card I = 2^d)
    (A : Bank X Y) (hr : Rows A) (src : I → Set (X × Y)) (hs : ∀ i, src i ∈ A)
    (p : X → Equiv.Perm I) : Build A (6*2^d*d) (routed src (fun x => p x)) := by
  classical
  induction d generalizing I A with
  | zero =>
    let e := Fintype.equivFinOfCardEq (size.trans (pow_zero _))
    have idp (x) (i) : p x i = i := e.injective (Subsingleton.elim _ _)
    exact ⟨[],by simp,fun i => by simpa [routed,idp,Set.ofPred_mem_eq] using hs i⟩
  | succ d ih =>
    let J := Fin (2^d)
    have sizeJ : Fintype.card J = 2^d := Fintype.card_fin _
    let e : I ≃ Bool × J := Fintype.equivOfCardEq (by simp [size,sizeJ,pow_succ,Nat.mul_comm])
    let P (x : X) := (e.symm.trans (p x)).trans e
    choose r s f g hsplit using fun x => splitPerm (P x)
    let which (x : X) (j : Bool × J) := if j.1 then !(s x j.2) else s x j.2
    let pre (j : Bool × J) : Set (X × Y) :=
      {z | if which z.1 j then z ∈ src (e.symm (true,j.2)) else z ∈ src (e.symm (false,j.2))}
    obtain ⟨a,ha,hpre⟩ := select A hr (fun j : Bool × J => src (e.symm (true,j.2)))
      (fun j => src (e.symm (false,j.2))) (fun _ => hs _) (fun _ => hs _) which
    let B := a.foldl step A
    have rp (j) : pre j ∈ B := hpre j
    obtain ⟨b,hb,hf⟩ := ih J sizeJ B (fun t => persists A a (hr t)) (fun j => pre (false,j))
      (fun j => rp _) f
    let C := b.foldl step B
    obtain ⟨c,hc,hg⟩ := ih J sizeJ C (fun t => persists B b (persists A a (hr t)))
      (fun j => pre (true,j)) (fun j => persists B b (rp (true,j))) g
    let D := c.foldl step C
    let u (i : I) := routed (fun j => pre (false,j)) (fun x => f x) (e i).2
    let v (i : I) := routed (fun j => pre (true,j)) (fun x => g x) (e i).2
    let pick (x : X) (i : I) := decide ((e i).1 = r x (e i).2)
    obtain ⟨ls,hl,hd⟩ := select D (fun t => persists C c (persists B b (persists A a (hr t))))
      u v (fun i => persists C c (hf _)) (fun i => hg _) pick
    refine ⟨a++b++c++ls,?_,fun i => ?_⟩
    · simp only [List.length_append]
      simp only [Fintype.card_prod,Fintype.card_bool,sizeJ] at ha
      rw [size] at hl
      rw [pow_succ] at hl ⊢
      nlinarith only [ha,hb,hc,hl]
    · simp only [List.foldl_append]
      have eq : routed src (fun x => p x) i =
          {z | if pick z.1 i then z ∈ u i else z ∈ v i} := by
        ext z
        have ee : (e i).1 = r z.1 (e i).2 ∨ (e i).1 = !(r z.1 (e i).2) := by
          cases (e i).1 <;> cases r z.1 (e i).2 <;> decide
        have back (q : Bool × J) (hq : e i = q) : p z.1 i = e.symm (P z.1 q) := by
          rw [← hq]
          simp [P]
        rcases ee with h | h
        · have hq := back (r z.1 (e i).2,(e i).2) (Prod.ext h rfl)
          rw [(hsplit z.1 (e i).2).1] at hq
          change (z ∈ src (p z.1 i)) ↔ _
          rw [hq]
          simp only [Set.mem_ofPred_eq,pick,h,decide_true,ite_true,u,routed,pre,which,Bool.false_eq_true,ite_false]
          cases s z.1 (f z.1 (e i).2) <;> rfl
        · have hq := back (!(r z.1 (e i).2),(e i).2) (Prod.ext h rfl)
          rw [(hsplit z.1 (e i).2).2] at hq
          have ne : (e i).1 ≠ r z.1 (e i).2 := by rw [h]; cases r z.1 (e i).2 <;> decide
          change (z ∈ src (p z.1 i)) ↔ _
          rw [hq]
          simp only [Set.mem_ofPred_eq,pick,ne,decide_false,Bool.false_eq_true,ite_false,v,routed,pre,which,ite_true]
          cases s z.1 (g z.1 (e i).2) <;> rfl
      exact eq ▸ hd i

theorem starts {w : Nat} (v : Fin w → Fin w) :
    ∃ (a : Fin w → Fin w) (p : Equiv.Perm (Fin w)), ∀ i,
      a i ≤ i ∧ v (a i) = v i ∧ p (a i) = v i ∧ ∀ j, v i = v j → a i = a j := by
  classical
  let T (i : Fin w) := Finset.univ.filter (fun j => v j = v i)
  have hi (i) : i ∈ T i := by simp [T]
  let a (i : Fin w) := (T i).min' ⟨i,hi i⟩
  have hv (i) : v (a i) = v i := (Finset.mem_filter.mp ((T i).min'_mem _)).2
  have ha {i j} (hh : v i = v j) : a i = a j := by
    have eq : T i = T j := by simp [T,hh]
    exact le_antisymm (Finset.min'_le _ _ (eq ▸ (T j).min'_mem _))
      (Finset.min'_le _ _ (eq ▸ (T i).min'_mem _))
  let J := {j : Fin w // a j = j}
  let f (j : J) := v j.val
  have inj : Function.Injective f := fun i j h => Subtype.ext ((i.property.symm.trans (ha h)).trans j.property)
  let e := Equiv.ofInjective f inj
  let p := e.extendSubtype
  refine ⟨a,p,fun i => ⟨Finset.min'_le _ _ (hi i),hv i,?_,fun _ h => ha h⟩⟩
  have mem : a (a i) = a i := ha (hv i)
  unfold p
  rw [Equiv.extendSubtype_apply_of_mem e (a i) mem]
  exact hv i

theorem fill {X Y : Type} {w : Nat} (A : Bank X Y) (hr : Rows A)
    (src seed : Fin w → Set (X × Y)) (hs : ∀ i, seed i ∈ A)
    (v a : X → Fin w → Fin w) (hm : ∀ x, Monotone (v x))
    (spec : ∀ x i, a x i ≤ i ∧ v x (a x i) = v x i ∧ ∀ j, v x i = v x j → a x i = a x j)
    (good : ∀ x i y, (x,y) ∈ seed (a x i) ↔ (x,y) ∈ src (v x i)) (h : Nat) :
    ∃ f : Fin w → Set (X × Y), Build A (3*w*h) f ∧ ∀ x i y,
      i.val < (a x i).val+2^h → ((x,y) ∈ f i ↔ (x,y) ∈ src (v x i)) := by
  classical
  induction h with
  | zero =>
    refine ⟨seed,⟨[],by simp,hs⟩,?_⟩
    intro x i y near
    have hh := (spec x i).1
    have he : (a x i).val = i.val := by change (a x i).val ≤ i.val at hh; simp only [pow_zero] at near; omega
    simpa only [Fin.ext he] using good x i y
  | succ h ih =>
    obtain ⟨f,build,hf⟩ := ih
    let back (i : Fin w) : Fin w := ⟨i.val-2^h,lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
    let use (x : X) (i : Fin w) := decide ((a x i).val+2^h ≤ i.val)
    let g (i : Fin w) : Set (X × Y) := {z | if use z.1 i then z ∈ f (back i) else z ∈ f i}
    refine ⟨g,?_,?_⟩
    · rw [Nat.mul_succ]
      apply joinBuild build
      intro B hAB hB
      simpa only [Fintype.card_fin] using select B (fun t => hAB (hr t)) (fun i => f (back i)) f
        (fun i => hB _) hB use
    · intro x i y near
      rw [pow_succ] at near
      by_cases hu : (a x i).val+2^h ≤ i.val
      · have hle : a x i ≤ back i := by change _ ≤ i.val-2^h; omega
        have hh := le_antisymm (hm x (show back i ≤ i from Nat.sub_le _ _))
          ((spec x i).2.1 ▸ hm x hle)
        have same := (spec x (back i)).2.2 i hh
        have key := hf x (back i) y (by rw [same]; change i.val-2^h < _; omega)
        simpa only [g,Set.mem_ofPred_eq,use,hu,decide_true,ite_true,hh] using key
      · simpa only [g,Set.mem_ofPred_eq,use,hu,decide_false,Bool.false_eq_true,ite_false] using
          hf x i y (by omega)

theorem routeAll {X Y : Type} (d : Nat) (A : Bank X Y) (hr : Rows A)
    (src : Fin (2^d) → Set (X × Y)) (hs : ∀ i, src i ∈ A)
    (pick : X → Fin (2^d) → Fin (2^d)) :
    Build A (16*2^d*(d+1)) (routed src pick) := by
  classical
  let I := Fin (2^d)
  let order (x : X) := Tuple.sort (pick x)
  let v (x : X) (i : I) := pick x (order x i)
  have hm (x) : Monotone (v x) := Tuple.monotone_sort _
  choose a p spec using fun x => starts (v x)
  let seed := routed src (fun x => p x)
  obtain ⟨as,has,hseed⟩ := permRoute d I (Fintype.card_fin _) A hr src hs p
  let B := as.foldl step A
  obtain ⟨f,⟨bs,hbs,hf⟩,out⟩ := fill B (fun t => persists A as (hr t)) src seed hseed v a hm
    (fun x i => ⟨(spec x i).1,(spec x i).2.1,(spec x i).2.2.2⟩)
    (by intro x i y; change (_,_) ∈ src (p x (a x i)) ↔ _; rw [(spec x i).2.2.1]) d
  let C := bs.foldl step B
  obtain ⟨cs,hcs,hout⟩ := permRoute d I (Fintype.card_fin _) C (fun t => persists B bs (persists A as (hr t)))
    f hf (fun x => (order x).symm)
  refine ⟨as++bs++cs,?_,fun i => ?_⟩
  · simp only [List.length_append]
    nlinarith only [has,hbs,hcs,Nat.zero_le (2^d*d),Nat.zero_le (2^d)]
  · simp only [List.foldl_append]
    have eq : routed src pick i = routed f (fun x => (order x).symm) i := by
      ext z
      let j := (order z.1).symm i
      have he := out z.1 j z.2 (by have := j.isLt; change j.val < 2^d at this; omega)
      simpa [routed,v,j] using he.symm
    exact eq ▸ hout i

abbrev Big (I X Y : Type) := Set ((I × X) × (I × Y))

def agrees {I X Y} (i : I) (b : Big I X Y) (a : Set (X × Y)) :=
  ∀ x y, ((i,x),(i,y)) ∈ b ↔ (x,y) ∈ a

def op {α : Type} (b : Bool) (u v : Set α) := if b then u ∩ v else u ∪ v

theorem operation {I X Y : Type} (A : Bank (I × X) (I × Y)) (hr : Rows A)
    (u v : Big I X Y) (hu : u ∈ A) (hv : v ∈ A) (mode : I → Bool) :
    ∃ b : Big I X Y, Build A 5 (fun _ : Unit => b) ∧
    ∀ i x y, ((i,x),(i,y)) ∈ b ↔ ((i,x),(i,y)) ∈ op (mode i) u v := by
  let g : gate (Big I X Y) := (u,v,true)
  let h : gate (Big I X Y) := (u,v,false)
  let B := step (step A g) h
  have hu' : u ∩ v ∈ B := Or.inl (Or.inr ⟨hu,hv,rfl⟩)
  have hv' : u ∪ v ∈ B := Or.inr ⟨Or.inl hu,Or.inl hv,rfl⟩
  obtain ⟨gs,hg,hd⟩ := select B (fun t => Or.inl (Or.inl (hr t))) (fun _ : Unit => u ∩ v)
    (fun _ => u ∪ v) (fun _ => hu') (fun _ => hv') (fun x _ => mode x.1)
  refine ⟨_,⟨[g,h]++gs,by simp at hg ⊢; omega,fun _ => by simpa [B,List.foldl_append] using hd ()⟩,?_⟩
  intro i x y
  change (if mode i then _ else _) ↔ _
  cases mode i <;> rfl

theorem supply {I X Y : Type} (d : Nat) (A : Bank (I × X) (I × Y)) (hr : Rows A)
    (l ext : Fin (2^d) → Big I X Y) (hl : ∀ j, l j ∈ A) (he : ∀ j, ext j ∈ A)
    (want : I → Fin (2^d) → Set (X × Y)) (lv : I → Fin (2^d) → Set (X × Y))
    (good : ∀ i j, agrees i (l j) (lv i j)) :
    ∃ out : Fin (2^d) → Big I X Y, Build A ((16*(d+1)+3)*2^d) out ∧ ∀ i j,
      (agrees i (ext j) (want i j) ∨ ∃ t, want i j = lv i t) → agrees i (out j) (want i j) := by
  classical
  let use (i : I) (j) := ∃ t, want i j = lv i t
  let pick (x : I × X) (j) : Fin (2^d) := if h : use x.1 j then h.choose else ⟨0,by positivity⟩
  obtain ⟨gs,hg,hs⟩ := routeAll d A hr l hl pick
  let B := gs.foldl step A
  let f (j) := routed l pick j
  let flag (x : I × X) (j) := decide (use x.1 j)
  let out (j) : Big I X Y := {z | if flag z.1 j then z ∈ f j else z ∈ ext j}
  obtain ⟨ls,hh,hd⟩ := select B (fun t => persists A gs (hr t)) f ext hs (fun j => persists A gs (he j)) flag
  refine ⟨out,⟨gs++ls,?_,by simpa only [List.foldl_append] using hd⟩,?_⟩
  · simp only [Fintype.card_fin] at hh
    simp only [List.length_append]
    nlinarith only [hg,hh]
  · intro i j h x y
    by_cases hu : use i j
    · have pickEq : pick (i,x) j = hu.choose := dite_eq_left hu
      have key := good i hu.choose x y
      simpa only [out,Set.mem_ofPred_eq,flag,hu,decide_true,ite_true,f,routed,pickEq] using key.trans (Iff.of_eq (congrArg (fun a : Set (X × Y) => (x,y) ∈ a) hu.choose_spec.symm))
    · have key := (h.resolve_right hu) x y
      simpa only [out,Set.mem_ofPred_eq,flag,hu,decide_false,Bool.false_eq_true,ite_false] using key

theorem simulate {I X Y : Type} (h : Nat) (A : Bank (I × X) (I × Y)) (hr : Rows A)
    (val : I → Nat → Set (X × Y)) (arg : I → Nat → Bool → Set (X × Y))
    (mode : I → Nat → Bool) (eq : ∀ i j, j < 2^h → val i j = op (mode i j) (arg i j false) (arg i j true))
    (ext : Nat → Bool → Big I X Y) (he : ∀ j < 2^h, ∀ b, ext j b ∈ A)
    (source : ∀ i j, j < 2^h → ∀ b, agrees i (ext j b) (arg i j b) ∨ ∃ l < j, arg i j b = val i l) :
    ∃ gs : List (gate (Big I X Y)), gs.length ≤ 32*2^h*(h+1)^2 ∧
      ∀ j < 2^h, ∃ u ∈ gs.foldl step A, ∀ i, agrees i u (val i j) := by
  classical
  induction h generalizing A val arg mode ext with
  | zero =>
    obtain ⟨out,⟨gs,hg,ho⟩,spec⟩ := operation A hr (ext 0 false) (ext 0 true)
      (he 0 (by decide) false) (he 0 (by decide) true) (fun i => mode i 0)
    refine ⟨gs,by simp; omega,?_⟩
    intro j hj
    have h : j = 0 := by simpa using hj
    subst j
    refine ⟨out,ho (),fun i x y => ?_⟩
    have harg (b) := (source i 0 (by decide) b).resolve_right (by simp)
    rw [spec,eq i 0 (by decide)]
    cases mode i 0 <;> simp [op,(harg false) x y,(harg true) x y]
  | succ h ih =>
    let n := 2^h
    have lengthEq : 2^(h+1) = n+n := by simp [n,pow_succ,Nat.mul_two]
    have lo {j} (hj : j < n) : j < 2^(h+1) := by omega
    have hi {j} (hj : j < n) : n+j < 2^(h+1) := by omega
    obtain ⟨gs,hg,left⟩ := ih A hr val arg mode (fun i j hj => eq i j (lo hj)) ext
      (fun j hj => he j (lo hj)) (fun i j hj => source i j (lo hj))
    let B := gs.foldl step A
    choose l hl vl using fun j : Fin n => left j.val j.isLt
    have get (D : Bank (I × X) (I × Y)) (sub : B ⊆ D) (b : Bool) :=
      supply h D (fun t => sub (persists A gs (hr t))) l (fun j => ext (n+j.val) b)
        (fun j => sub (hl j)) (fun j => sub (persists A gs (he _ (hi j.isLt) b)))
        (fun i j => arg i (n+j.val) b) (fun i j => val i j.val) (fun i j => vl j i)
    obtain ⟨u,⟨bs,hb,hu⟩,su⟩ := get B Set.Subset.rfl false
    let C := bs.foldl step B
    obtain ⟨v,⟨cs,hc,hv⟩,sv⟩ := get C (persists B bs) true
    let D := cs.foldl step C
    let rhs (j : Nat) (b : Bool) : Big I X Y := if hj : j < n then
      (if b then v ⟨j,hj⟩ else u ⟨j,hj⟩) else ∅
    have hd (j) (hj : j < n) (b) : rhs j b ∈ D := by
      cases b
      · simpa [rhs,hj] using persists C cs (hu ⟨j,hj⟩)
      · simpa [rhs,hj] using hv ⟨j,hj⟩
    have hsrc (i j) (hj : j < n) (b) :
        agrees i (rhs j b) (arg i (n+j) b) ∨ ∃ l < j, arg i (n+j) b = val i (n+l) := by
      by_cases before : agrees i (ext (n+j) b) (arg i (n+j) b) ∨
          ∃ z : Fin n, arg i (n+j) b = val i z.val
      · left
        cases b
        · simpa [rhs,hj] using su i ⟨j,hj⟩ before
        · simpa [rhs,hj] using sv i ⟨j,hj⟩ before
      · obtain ⟨t,ht,ha⟩ := (source i (n+j) (hi hj) b).resolve_left (fun hh => before (Or.inl hh))
        have ge : n ≤ t := by
          by_contra! lt
          exact before (Or.inr ⟨⟨t,lt⟩,ha⟩)
        exact Or.inr ⟨t-n,by omega,by rwa [show n+(t-n) = t by omega]⟩
    obtain ⟨ds,hds,right⟩ := ih D (fun t => persists C cs (persists B bs (persists A gs (hr t))))
      (fun i j => val i (n+j)) (fun i j => arg i (n+j)) (fun i j => mode i (n+j))
      (fun i j hj => eq i _ (hi hj)) rhs hd hsrc
    refine ⟨gs++bs++cs++ds,?_,?_⟩
    · simp only [List.length_append,lengthEq]
      dsimp only [n]
      nlinarith only [hg,hb,hc,hds,Nat.zero_le (2^h*h),Nat.zero_le (2^h)]
    · intro j hj
      simp only [List.foldl_append]
      by_cases lt : j < n
      · obtain ⟨a,ha,hs⟩ := left j lt
        exact ⟨a,persists D ds (persists C cs (persists B bs ha)),hs⟩
      · obtain ⟨a,ha,hs⟩ := right (j-n) (by change j-n < n; omega)
        exact ⟨a,ha,by simpa [show n+(j-n) = j by omega] using hs⟩

def Free {X Y : Type} (u : Set (X × Y)) :=
  (∃ a : Set X, u = {z | z.1 ∈ a}) ∨ (∃ a : Set Y, u = {z | z.2 ∈ a})

def known {X Y} (f : Nat → Set (X × Y)) (j : Nat) (u : Set (X × Y)) :=
  Free u ∨ ∃ l < j, u = f l

def legal {X Y} (f : Nat → Set (X × Y)) (j : Nat) (u : Set (X × Y)) :=
  ∃ b a c, known f j a ∧ known f j c ∧ u = op b a c

theorem copyKnown {X Y} {f : Nat → Set (X × Y)} {j u} (h : known f j u) : legal f j u :=
  ⟨true,u,u,h,h,(Set.inter_self u).symm⟩

theorem mapLegal {X Y} {f g : Nat → Set (X × Y)} {j t u}
    (map : ∀ a, known f j a → known g t a) (h : legal f j u) : legal g t u := by
  obtain ⟨b,a,c,h₁,h₂,e⟩ := h
  exact ⟨b,a,c,map _ h₁,map _ h₂,e⟩

theorem emptyFree {X Y : Type} : Free (∅ : Set (X × Y)) := Or.inl ⟨∅,rfl⟩

theorem program {X Y : Type} (gs : List (gate (Set (X × Y)))) :
    ∃ f : Nat → Set (X × Y), (∀ j < gs.length, legal f j (f j)) ∧
      ∀ u ∈ gs.foldl step {z | Free z}, known f gs.length u := by
  classical
  induction gs using List.reverseRecOn with
  | nil => exact ⟨fun _ => ∅,by simp,fun _ hu => Or.inl hu⟩
  | append_singleton gs g ih =>
    obtain ⟨f,hf,ha⟩ := ih
    let B := gs.foldl step {z | Free z}
    let ok := g.1 ∈ B ∧ g.2.1 ∈ B
    let v := if ok then op g.2.2 g.1 g.2.1 else ∅
    let t (j : Nat) := if j = gs.length then v else f j
    have prev {j n} (hj : j ≤ gs.length) (hn : j ≤ n) (u) (hu : known f j u) : known t n u := by
      rcases hu with hh | ⟨l,hl,hh⟩
      · exact Or.inl hh
      · exact Or.inr ⟨l,by omega,by simpa [t,show l ≠ gs.length by omega] using hh⟩
    refine ⟨t,?_,?_⟩
    · intro j hj
      simp only [List.length_append,List.length_singleton] at hj
      by_cases he : j = gs.length
      · subst j
        simp only [t,ite_true]
        by_cases hh : ok
        · exact ⟨g.2.2,g.1,g.2.1,prev le_rfl le_rfl _ (ha _ hh.1),prev le_rfl le_rfl _ (ha _ hh.2),
            by simp [v,hh]⟩
        · rw [show v = ∅ by simp [v,hh]]
          exact copyKnown (Or.inl emptyFree)
      · simp only [t,he,ite_false]
        exact mapLegal (prev (by omega) le_rfl) (hf j (by omega))
    · intro u hu
      rw [List.foldl_append] at hu
      rcases hu with hh | ⟨h₁,h₂,eq⟩
      · exact prev le_rfl (by simp) _ (ha _ hh)
      · have hh : ok := ⟨h₁,h₂⟩
        exact Or.inr ⟨gs.length,by simp,by simpa [t,v,hh,op] using eq⟩

theorem normalize {X Y : Type} {gs : List (gate (Set (X × Y)))} {T : Set (X × Y)}
    {s : Nat} (pos : 0 < s) (len : gs.length ≤ s) (target : T ∈ gs.foldl step {z | Free z}) :
    ∃ f : Nat → Set (X × Y), f (s-1) = T ∧ ∀ j < s, legal f j (f j) := by
  classical
  obtain ⟨v,hv,knownT⟩ := program gs
  let f (j : Nat) := if j = s-1 then T else if j < gs.length then v j else ∅
  have map {j t} (hj : j ≤ gs.length) (ht : j ≤ t) (hsmall : t < s) :
      ∀ a, known v j a → known f t a := by
    rintro a (hf | ⟨l,hl,eq⟩)
    · exact Or.inl hf
    · exact Or.inr ⟨l,by omega,by simpa [f,show l ≠ s-1 by omega,show l < gs.length by omega] using eq⟩
  refine ⟨f,by simp [f],?_⟩
  intro j hj
  by_cases last : j = s-1
  · rw [show f j = T by simp [f,last]]
    rcases knownT T target with h | ⟨l,hl,eq⟩
    · exact copyKnown (Or.inl h)
    · exact eq.symm ▸ mapLegal (map (j := l) (t := j) (by omega) (by omega) hj) (hv l hl)
  · by_cases lt : j < gs.length
    · simpa only [f,last,ite_false,lt,ite_true] using mapLegal (map lt.le le_rfl hj) (hv j lt)
    · rw [show f j = ∅ by simp [f,last,lt]]
      exact copyKnown (Or.inl emptyFree)

theorem initialOperands {I X Y J : Type} [Fintype J] (want : I → J → Set (X × Y)) :
    ∃ ext : J → Big I X Y,
      Build {z | Free z} (Fintype.card J) ext ∧ ∀ i j, Free (want i j) → agrees i (ext j) (want i j) := by
  classical
  let a (i : I) (j : J) : Set X :=
    if h : ∃ a : Set X, want i j = {z | z.1 ∈ a} then h.choose else ∅
  let c (i : I) (j : J) : Set Y :=
    if h : ∃ a : Set X, want i j = {z | z.1 ∈ a} then ∅ else
      if h : ∃ a : Set Y, want i j = {z | z.2 ∈ a} then h.choose else ∅
  let L (j : J) : Big I X Y := {z | z.1.2 ∈ a z.1.1 j}
  let R (j : J) : Big I X Y := {z | z.2.2 ∈ c z.2.1 j}
  let out (j) := L j ∪ R j
  refine ⟨out,?_,?_⟩
  · suffices loop : ∀ S : Finset J, ∃ gs : List (gate (Big I X Y)), gs.length ≤ S.card ∧
        ∀ j ∈ S, out j ∈ gs.foldl step {z | Free z} by
      obtain ⟨gs,hg,ho⟩ := loop Finset.univ
      exact ⟨gs,by simpa using hg,fun j => ho j (Finset.mem_univ _)⟩
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨[],by simp,by simp⟩
    | insert j S hj ih =>
      obtain ⟨gs,hg,ho⟩ := ih
      let g : gate (Big I X Y) := (L j,R j,false)
      refine ⟨gs++[g],by simp [hj]; omega,?_⟩
      intro l hl
      rw [List.foldl_append]
      rcases Finset.mem_insert.mp hl with rfl | hl
      · exact Or.inr ⟨persists _ gs (Or.inl ⟨{z | z.2 ∈ a z.1 l},rfl⟩ : Free (L l)),
          persists _ gs (Or.inr ⟨{z | z.2 ∈ c z.1 l},rfl⟩ : Free (R l)),rfl⟩
      · exact Or.inl (ho l hl)
  · intro i j h x y
    by_cases row : ∃ a : Set X, want i j = {z | z.1 ∈ a}
    · change (x ∈ a i j ∨ y ∈ c i j) ↔ _
      simp only [a,c,dite_eq_left row,Set.notMem_empty,or_false]
      exact (Set.ext_iff.mp row.choose_spec (x,y)).symm
    · have col := h.resolve_left row
      change (x ∈ a i j ∨ y ∈ c i j) ↔ _
      simp only [a,c,dite_eq_right row,dite_eq_left col,Set.notMem_empty,false_or]
      exact (Set.ext_iff.mp col.choose_spec (x,y)).symm

theorem isolate {b q : Nat} {X Y : Type} (card : b ≤ q.choose (q/2))
    (A : Bank (Fin b × X) (Fin b × Y)) (free : ∀ u, Free u → u ∈ A)
    (u : Big (Fin b) X Y) (hu : u ∈ A) :
    Build A (2*q) (fun _ : Unit => {z | z.1.1 = z.2.1 ∧ z ∈ u}) := by
  classical
  let F := (Finset.univ : Finset (Fin q)).powersetCard (q/2)
  have hF : F.card = q.choose (q/2) := by simp [F]
  let emb : Fin b ↪ F := (Fin.castLEEmb (show b ≤ Fintype.card F by simpa [hF] using card)).trans (Fintype.equivFin F).symm.toEmbedding
  let c (i : Fin b) := (emb i).val
  have hc (i) : (c i).card = q/2 := (Finset.mem_powersetCard.mp (emb i).property).2
  have code {i j} (sub : c i ⊆ c j) : i = j := emb.injective (Subtype.ext
    (Finset.eq_of_subset_of_card_le sub (by rw [hc,hc])))
  let target (T : Finset (Fin q)) : Big (Fin b) X Y :=
    {z | z ∈ u ∧ ∀ t ∈ T, t ∈ c z.1.1 → t ∈ c z.2.1}
  have all (T : Finset (Fin q)) : Build A (2*T.card) (fun _ : Unit => target T) := by
    induction T using Finset.induction_on with
    | empty => exact ⟨[],by simp,fun _ => by simpa [target] using hu⟩
    | insert t T ht ih =>
      obtain ⟨gs,hg,hv⟩ := ih
      let L : Big (Fin b) X Y := {z | t ∉ c z.1.1}
      let R : Big (Fin b) X Y := {z | t ∈ c z.2.1}
      let g : gate (Big (Fin b) X Y) := (L,R,false)
      let h : gate (Big (Fin b) X Y) := (target T,L ∪ R,true)
      have htest : L ∪ R ∈ step (gs.foldl step A) g := Or.inr
        ⟨persists _ gs (free _ (Or.inl ⟨{x | t ∉ c x.1},rfl⟩)),
         persists _ gs (free _ (Or.inr ⟨{x | t ∈ c x.1},rfl⟩)),rfl⟩
      have eq : target (insert t T) = target T ∩ (L ∪ R) := by
        ext z
        simp only [target,L,R,Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_union,Finset.forall_mem_insert]
        tauto
      refine ⟨gs++[g,h],by simp [ht]; omega,fun _ => ?_⟩
      rw [List.foldl_append]
      exact Or.inr ⟨Or.inl (hv ()),htest,eq⟩
  obtain ⟨gs,hg,ho⟩ := all Finset.univ
  have eq : target Finset.univ = {z | z.1.1 = z.2.1 ∧ z ∈ u} := by
    ext z
    change (z ∈ u ∧ ∀ t ∈ Finset.univ, t ∈ c z.1.1 → t ∈ c z.2.1) ↔ _
    constructor
    · rintro ⟨hz,h⟩
      exact ⟨code (fun t ht => h t (Finset.mem_univ _) ht),hz⟩
    · rintro ⟨he,hz⟩
      exact ⟨hz,fun _ _ hh => he ▸ hh⟩
  exact ⟨gs,by simpa using hg,fun _ => eq ▸ ho ()⟩

theorem diagonalUpper {b q h : Nat} {X Y : Type} (R : Fin b → Set (X × Y))
    (card : b ≤ q.choose (q/2)) (build : ∀ i, ∃ gs : List (gate (Set (X × Y))),
      gs.length ≤ 2^h ∧ R i ∈ gs.foldl step {u | Free u}) :
    ∃ gs : List (gate (Big (Fin b) X Y)), gs.length ≤ 2*q+64*2^h*(h+1)^2 ∧
      {z | z.1.1 = z.2.1 ∧ (z.1.2,z.2.2) ∈ R z.1.1} ∈ gs.foldl step {u | Free u} := by
  classical
  let n := 2^h
  have norm (i : Fin b) : ∃ f : Nat → Set (X × Y), f (n-1) = R i ∧ ∀ j < n, legal f j (f j) := by
    obtain ⟨gs,len,t⟩ := build i
    exact normalize (by positivity : 0 < 2^h) len t
  choose val final legalV using norm
  have spec (i : Fin b) (j : Fin n) := legalV i j.val j.isLt
  choose mode a c ha hc eq using spec
  let arg (i : Fin b) (j : Nat) (t : Bool) :=
    if h : j < n then (if t then c i ⟨j,h⟩ else a i ⟨j,h⟩) else ∅
  let opAt (i : Fin b) (j : Nat) := if hj : j < n then mode i ⟨j,hj⟩ else false
  let J := Fin n × Bool
  obtain ⟨ext,⟨gs,hg,he⟩,hagree⟩ := initialOperands (J := J) (fun i j => arg i j.1.val j.2)
  let B := gs.foldl step {z | Free z}
  let e (j : Nat) (t : Bool) : Big (Fin b) X Y := if hj : j < n then ext (⟨j,hj⟩,t) else ∅
  have src (i j) (hj : j < n) (t : Bool) : agrees i (e j t) (arg i j t) ∨ ∃ l < j, arg i j t = val i l := by
    have kk : known (val i) j (arg i j t) := by
      cases t
      · simpa [arg,hj] using ha i ⟨j,hj⟩
      · simpa [arg,hj] using hc i ⟨j,hj⟩
    rcases kk with hu | hh
    · exact Or.inl (by simpa [e,hj] using hagree i (⟨j,hj⟩,t) hu)
    · exact Or.inr hh
  obtain ⟨bs,hb,out⟩ := simulate h B (fun t => persists _ gs (Or.inl ⟨t,rfl⟩ : Free _))
    val arg opAt (by intro i j hj; simpa [opAt,arg,show j < n from hj] using eq i ⟨j,hj⟩)
    e (fun j hj t => by simpa [e,show j < n from hj] using he (⟨j,hj⟩,t)) src
  have pos : 0 < n := by dsimp [n]; positivity
  obtain ⟨u,hu,hd⟩ := out (n-1) (by change n-1 < n; omega)
  let C := bs.foldl step B
  obtain ⟨cs,hcs,ho⟩ := isolate card C (fun _ ht => persists B bs (persists _ gs ht)) u hu
  have et : {z | z.1.1 = z.2.1 ∧ z ∈ u} = {z | z.1.1 = z.2.1 ∧ (z.1.2,z.2.2) ∈ R z.1.1} := by
    ext ⟨⟨i,x⟩,j,y⟩
    change (i = j ∧ _ ) ↔ (i = j ∧ _)
    by_cases h : i = j
    · subst j
      simpa [final,n] using hd i x y
    · simp [h]
  refine ⟨gs++bs++cs,?_,?_⟩
  · simp only [J,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,n] at hg
    simp only [List.length_append]
    nlinarith only [hg,hb,hcs,Nat.zero_le (2^h*h^2),Nat.zero_le (2^h*h),Nat.zero_le (2^h)]
  · simp only [List.foldl_append]
    exact et ▸ ho ()

def baseStep {Z : Type} (A : Set (Set Z)) (g : gate (Set Z)) :=
  A ∪ {u | g.1 ∈ A ∧ g.2.1 ∈ A ∧ u = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)}

def transfer {Z : Type} (T : Finset (Set Z)) (z z' : Z) := ∀ u ∈ T, z ∈ u → z' ∈ u

theorem support {Z : Type} (A : Set (Set Z)) (gs : List (gate (Set Z)))
    (T : Finset (Set Z)) (ht : ∀ u ∈ T, u ∈ gs.foldl baseStep A) :
    ∃ F : Finset (Set Z), F.card ≤ T.card + gs.length ∧ (∀ u ∈ F, u ∈ A) ∧
      ∀ z z', transfer F z z' → transfer T z z' := by
  classical
  induction gs using List.reverseRecOn generalizing T with
  | nil => exact ⟨T,by simp,ht,fun _ _ hh => hh⟩
  | append_singleton gs g ih =>
    let v := if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1
    have old (u) (hu : u ∈ T) (hne : u ≠ v) : u ∈ gs.foldl baseStep A := by
      have h := ht u hu
      rw [List.foldl_append] at h
      exact h.elim id (fun hhh => (hne hhh.2.2).elim)
    by_cases h : ∀ u ∈ T, u ∈ gs.foldl baseStep A
    · obtain ⟨F,hF,ha,tr⟩ := ih T h
      exact ⟨F,by simp; omega,ha,tr⟩
    push Not at h
    obtain ⟨u,hu,hnot⟩ := h
    have hh := ht u hu
    rw [List.foldl_append] at hh
    obtain ⟨h₁,h₂,he⟩ := hh.resolve_left hnot
    have hv : v ∈ T := by change u = v at he; rwa [← he]
    let P := insert g.1 (insert g.2.1 (T.erase v))
    obtain ⟨F,hF,ha,tr⟩ := ih P (by
      intro f hf
      simp only [P,Finset.mem_insert,Finset.mem_erase] at hf
      rcases hf with rfl | rfl | ⟨hne,hm⟩
      · exact h₁
      · exact h₂
      · exact old _ hm hne)
    have bound : P.card ≤ T.card+1 := by
      have := Finset.card_insert_le g.1 (insert g.2.1 (T.erase v))
      have := Finset.card_insert_le g.2.1 (T.erase v)
      have := Finset.card_erase_add_one hv
      dsimp [P]
      omega
    refine ⟨F,by simp; omega,ha,?_⟩
    intro z z' hzz f hf hz
    have hd := tr z z' hzz
    by_cases eq : f = v
    · subst f
      have h1 := hd g.1 (by simp [P])
      have h2 := hd g.2.1 (by simp [P])
      dsimp only [v] at hz ⊢
      cases hb : g.2.2 <;> simp only [hb,Bool.false_eq_true,ite_false,ite_true] at hz ⊢ <;> first
        | exact ⟨h1 hz.1,h2 hz.2⟩
        | exact hz.elim (fun h => Or.inl (h1 h)) (fun h => Or.inr (h2 h))
    · exact hd f (by simp [P,Finset.mem_erase.mpr ⟨eq,hf⟩]) hz

theorem codeBound {b : Nat} {α : Type} [Fintype α] (code : Fin b → Finset α)
    (hs : ∀ i j, code i ⊆ code j → i = j) :
    b ≤ (Fintype.card α).choose (Fintype.card α/2) := by
  classical
  have hinj : Function.Injective code := fun _ _ hh => hs _ _ (hh ▸ Finset.Subset.rfl)
  have h : IsAntichain (fun a b : Finset α => a ⊆ b) ↑(Finset.univ.image code) := by
    intro a ha b hb ne hab
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
    exact ne (congrArg code (hs i j hab))
  simpa only [Finset.card_image_of_injective _ hinj,Finset.card_univ,Fintype.card_fin] using h.sperner

theorem diagonalLower :
let can := fun (X Y : Type) (target : Set (X × Y)) (s : Nat) =>
  let T := Set (X × Y)
  let free : Set T := {u | (∃ a : Set X, u = {p | p.1 ∈ a}) ∨
                             (∃ a : Set Y, u = {p | p.2 ∈ a})}
  let baseStep := fun (A : Set T) (g : T × T × Bool) => A ∪ {u |
    g.1 ∈ A ∧ g.2.1 ∈ A ∧ u = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)}
  ∃ gs : List (T × T × Bool), gs.length ≤ s ∧ target ∈ gs.foldl baseStep free
∀ (b q h : Nat) (X Y : Type) (R : Fin b → Set (X × Y)), 2 ≤ b →
  b ≤ q.choose (q/2) → (∀ a : Nat, b ≤ a.choose (a/2) → q ≤ a) →
  (∀ i, can X Y (R i) (2^h)) →
  let D : Set ((Fin b × X) × (Fin b × Y)) :=
    {z | z.1.1 = z.2.1 ∧ (z.1.2,z.2.2) ∈ R z.1.1}
  ((∀ i, ∃ x y, (x,y) ∈ R i) →
    ∀ s : Nat, can (Fin b × X) (Fin b × Y) D s → 2*q-1 ≤ s) := by
  classical
  dsimp only
  intro b q h X Y R _ _ hmin _ hnon s
  rintro ⟨gs,hg,hD⟩
  choose x y hxy using hnon
  let D : Set ((Fin b × X) × (Fin b × Y)) :=
    {z | z.1.1 = z.2.1 ∧ (z.1.2,z.2.2) ∈ R z.1.1}
  let row (u : Set ((Fin b × X) × (Fin b × Y))) :=
    ∃ a : Set (Fin b × X), u = {p | p.1 ∈ a}
  let col (u : Set ((Fin b × X) × (Fin b × Y))) :=
    ∃ a : Set (Fin b × Y), u = {p | p.2 ∈ a}
  obtain ⟨F,hF,free,tr⟩ := support {u | row u ∨ col u} gs {D}
    (by intro u hu; rw [Finset.mem_singleton.mp hu]; exact hD)
  let A := F.filter row
  let B := F \ A
  have hrow {u} (hu : u ∈ A) : row u := (Finset.mem_filter.mp hu).2
  have hcol {u} (hu : u ∈ B) : col u := (free u (Finset.mem_sdiff.mp hu).1).resolve_left
    (fun hr => (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hu).1,hr⟩))
  let p (i j : Fin b) := ((i,x i),(j,y j))
  let ac (i : Fin b) := Finset.univ.filter (fun u : A => p i i ∈ u.val)
  let bc (i : Fin b) := Finset.univ.filter (fun u : B => p i i ∈ u.val)
  have qa : q ≤ A.card := hmin _ (by
    simpa only [Fintype.card_coe] using codeBound ac (by
      intro i j sub
      have ht : transfer F (p i i) (p j i) := by
        intro u hu hi
        by_cases ha : u ∈ A
        · have hm := (Finset.mem_filter.mp (sub (show (⟨u,ha⟩ : A) ∈ ac i from
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩))).2
          obtain ⟨a,rfl⟩ := hrow ha
          exact hm
        · obtain ⟨a,rfl⟩ := hcol (Finset.mem_sdiff.mpr ⟨hu,ha⟩)
          exact hi
      have hd : p j i ∈ D := tr _ _ ht D (Finset.mem_singleton_self _) ⟨rfl,hxy i⟩
      exact hd.1.symm))
  have qb : q ≤ B.card := hmin _ (by
    simpa only [Fintype.card_coe] using codeBound bc (by
      intro i j sub
      have ht : transfer F (p i i) (p i j) := by
        intro u hu hi
        by_cases hb : u ∈ B
        · have hm := (Finset.mem_filter.mp (sub (show (⟨u,hb⟩ : B) ∈ bc i from
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩))).2
          obtain ⟨a,rfl⟩ := hcol hb
          exact hm
        · have ha : u ∈ A := by
            by_contra hn
            exact hb (Finset.mem_sdiff.mpr ⟨hu,hn⟩)
          obtain ⟨a,rfl⟩ := hrow ha
          exact hi
      have hd : p i j ∈ D := tr _ _ ht D (Finset.mem_singleton_self _) ⟨rfl,hxy i⟩
      exact hd.1))
  have eq : B.card + A.card = F.card := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  rw [Finset.card_singleton] at hF
  omega

end PEqualNP.Outside.L_lib_3069_aux

theorem PEqualNP.Outside.L_lib_3069 :
let can := fun (X Y : Type) (target : Set (X × Y)) (s : Nat) =>
  let T := Set (X × Y)
  let free : Set T := {u | (∃ a : Set X, u = {p | p.1 ∈ a}) ∨
                             (∃ a : Set Y, u = {p | p.2 ∈ a})}
  let step := fun (A : Set T) (g : T × T × Bool) => A ∪ {u |
    g.1 ∈ A ∧ g.2.1 ∈ A ∧ u = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)}
  ∃ gs : List (T × T × Bool), gs.length ≤ s ∧ target ∈ gs.foldl step free
∀ (b q h : Nat) (X Y : Type) (R : Fin b → Set (X × Y)), 2 ≤ b →
  b ≤ q.choose (q/2) → (∀ a : Nat, b ≤ a.choose (a/2) → q ≤ a) →
  (∀ i, can X Y (R i) (2^h)) →
  let D : Set ((Fin b × X) × (Fin b × Y)) :=
    {z | z.1.1 = z.2.1 ∧ (z.1.2,z.2.2) ∈ R z.1.1}
  can (Fin b × X) (Fin b × Y) D (2*q + 64*2^h*(h+1)^2) ∧
  ((∀ i, ∃ x y, (x,y) ∈ R i) →
    ∀ s : Nat, can (Fin b × X) (Fin b × Y) D s → 2*q-1 ≤ s) := by
  dsimp only
  intro b q h X Y R hb hq hmin hc
  constructor
  · exact L_lib_3069_aux.diagonalUpper R hq hc
  · exact L_lib_3069_aux.diagonalLower b q h X Y R hb hq hmin hc
