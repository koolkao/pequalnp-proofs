import PEqualNP.Defs
import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fin.Tuple.Sort

namespace PEqualNP.Outside.L_lib_3068_aux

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

def row {X Y : Type} (u : Set (X × Y)) := ∃ a : Set X, u = {p | p.1 ∈ a}

def grows {X Y : Type} (F : Finset (Set X)) (u : Set (X × Y)) :=
  ∀ x x' : X, (∀ a ∈ F, x ∈ a → x' ∈ a) → ∀ y : Y, (x,y) ∈ u → (x',y) ∈ u

theorem enlarge {X Y : Type} {F G : Finset (Set X)} {u : Set (X × Y)}
    (hs : F ⊆ G) (h : grows F u) : grows G u :=
  fun x x' hh => h x x' (fun a ha => hh a (hs ha))

theorem addRow {X Y : Type} (a : Set X) (F : Finset (Set X)) [DecidableEq (Set X)] :
    grows (insert a F) ({p | p.1 ∈ a} : Set (X × Y)) :=
  fun _ _ h _ => h a (Finset.mem_insert_self _ _)

theorem combine {X Y : Type} {F : Finset (Set X)} {u v : Set (X × Y)}
    (b : Bool) (hu : grows F u) (hv : grows F v) :
    grows F (if b then u ∩ v else u ∪ v) := by
  intro x x' h y hm
  cases b
  · exact hm.elim (fun hh => Or.inl (hu _ _ h _ hh)) (fun hh => Or.inr (hv _ _ h _ hh))
  · exact ⟨hu _ _ h _ hm.1,hv _ _ h _ hm.2⟩

theorem controls {X Y : Type} (A : Set (Set (X × Y)))
    (hA : ∀ u ∈ A, row u ∨ grows ∅ u) (gs : List (gate (Set (X × Y)))) :
    ∃ F : Finset (Set X), F.card ≤ gs.length ∧
      ∀ u ∈ gs.foldl step A, row u ∨ grows F u := by
  classical
  induction gs using List.reverseRecOn with
  | nil => exact ⟨∅,by simp,hA⟩
  | append_singleton gs g ih =>
    obtain ⟨F,hF,H⟩ := ih
    let T := gs.foldl step A
    suffices ex : ∃ G : Finset (Set X), F ⊆ G ∧ G.card ≤ F.card+1 ∧
        (g.1 ∈ T → g.2.1 ∈ T →
          row (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1) ∨
          grows G (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)) by
      obtain ⟨G,hs,hg,op⟩ := ex
      refine ⟨G,by simp; omega,?_⟩
      intro u hu
      rw [List.foldl_append] at hu
      rcases hu with hu | ⟨h₁,h₂,rfl⟩
      · exact (H u hu).imp_right (enlarge hs)
      · exact op h₁ h₂
    by_cases h₁ : g.1 ∈ T
    · by_cases h₂ : g.2.1 ∈ T
      · rcases H _ h₁ with ⟨a,ha⟩ | ha <;> rcases H _ h₂ with ⟨b,hb⟩ | hb
        · refine ⟨F,Finset.Subset.rfl,by omega,fun _ _ => Or.inl ?_⟩
          refine ⟨if g.2.2 then a ∩ b else a ∪ b,?_⟩
          rw [ha,hb]
          cases g.2.2 <;> rfl
        · refine ⟨insert a F,Finset.subset_insert _ _,Finset.card_insert_le _ _,fun _ _ => Or.inr ?_⟩
          exact combine _ (ha ▸ addRow a F) (enlarge (Finset.subset_insert _ _) hb)
        · refine ⟨insert b F,Finset.subset_insert _ _,Finset.card_insert_le _ _,fun _ _ => Or.inr ?_⟩
          exact combine _ (enlarge (Finset.subset_insert _ _) ha) (hb ▸ addRow b F)
        · exact ⟨F,Finset.Subset.rfl,by omega,fun _ _ => Or.inr (combine _ ha hb)⟩
      · exact ⟨F,Finset.Subset.rfl,by omega,fun _ h => (h₂ h).elim⟩
    · exact ⟨F,Finset.Subset.rfl,by omega,fun h _ => (h₁ h).elim⟩

theorem rowCodes {w s : Nat} (gs : List (gate (Set (((Fin w → Fin w) × (Fin w → Bool))))))
    (hlen : gs.length ≤ s)
    (A : Set (Set ((Fin w → Fin w) × (Fin w → Bool))))
    (hA : ∀ u ∈ A, row u ∨ grows ∅ u)
    (hout : ∀ i : Fin w,
      {z : (Fin w → Fin w) × (Fin w → Bool) | z.2 (z.1 i) = true} ∈ gs.foldl step A) :
    ∃ (F : Finset (Set (Fin w → Fin w))) (code : (Fin w → Fin w) → Finset F),
      F.card ≤ s ∧ ∀ x x', code x ⊆ code x' → x = x' := by
  classical
  obtain ⟨F,hF,h⟩ := controls A hA gs
  let code (x : Fin w → Fin w) := Finset.univ.filter (fun a : F => x ∈ a.val)
  refine ⟨F,code,hF.trans hlen,fun x x' hs => ?_⟩
  funext i
  have t := h _ (hout i)
  rcases t with ⟨a,ha⟩ | hg
  · have he := Set.ext_iff.mp ha
    have h₁ := he (x,fun _ => true)
    have h₂ := he (x,fun _ => false)
    simp only [Set.mem_ofPred_eq] at h₁ h₂
    exact Bool.noConfusion (h₂.mpr (h₁.mp trivial))
  · let y (j : Fin w) := decide (x i = j)
    have hmono (a : Set (Fin w → Fin w)) (ha : a ∈ F) (hx : x ∈ a) : x' ∈ a :=
      (Finset.mem_filter.mp (hs (show (⟨a,ha⟩ : F) ∈ code x from
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩))).2
    exact of_decide_eq_true (hg x x' hmono y (show y (x i) = true by simp [y]))

theorem lower {w s : Nat} (gs : List (gate (Set (((Fin w → Fin w) × (Fin w → Bool))))))
    (hlen : gs.length ≤ s)
    (A : Set (Set ((Fin w → Fin w) × (Fin w → Bool))))
    (hA : ∀ u ∈ A, row u ∨ grows ∅ u)
    (hout : ∀ i : Fin w,
      {z : (Fin w → Fin w) × (Fin w → Bool) | z.2 (z.1 i) = true} ∈ gs.foldl step A) :
    w^w ≤ s.choose (s/2) := by
  classical
  obtain ⟨F,code,hs,hc⟩ := rowCodes gs hlen A hA hout
  have inj : Function.Injective code := fun _ _ he => hc _ _ (he ▸ Finset.Subset.rfl)
  let family := Finset.univ.image code
  have ac : IsAntichain (fun a b => a ⊆ b) (family : Set (Finset F)) := by
    intro a ha b hb ne hab
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hb
    exact ne (congrArg code (hc x y hab))
  have h := ac.sperner
  simp only [family,Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_coe] at h
  exact h.trans ((Nat.choose_le_choose _ hs).trans (Nat.choose_le_middle _ _))

theorem routingLower :
∀ d : Nat,
  let w := 2^d
  let W := Fin w
  let can := fun (X Y : Type) (src dst : W → Set (X × Y)) (s : Nat) =>
    let T := Set (X × Y)
    let init : Set T := Set.range src ∪ {u | (∃ a : Set X, u = {z | z.1 ∈ a}) ∨
      (∃ a : Set Y, u = {z | z.2 ∈ a})}
    let step := fun (A : Set T) (g : T × T × Bool) => A ∪ {u |
      g.1 ∈ A ∧ g.2.1 ∈ A ∧ u = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)}
    ∃ gs : List (T × T × Bool), gs.length ≤ s ∧ ∀ i, dst i ∈ gs.foldl step init
  (let X := W → W
   let Y := W → Bool
   ∀ s : Nat, can X Y (fun i => {z | z.2 i = true})
     (fun i => {z | z.2 (z.1 i) = true}) s → w^w ≤ s.choose (s/2)) := by
  intro d
  dsimp only
  rintro s ⟨gs,hg,ho⟩
  apply lower gs hg _ _ ho
  intro u hu
  rcases hu with ⟨i,rfl⟩ | hr | ⟨b,rfl⟩
  · exact Or.inr (fun _ _ _ _ h => h)
  · exact Or.inl hr
  · exact Or.inr (fun _ _ _ _ h => h)

end PEqualNP.Outside.L_lib_3068_aux

theorem PEqualNP.Outside.L_lib_3068 :
∀ d : Nat,
  let w := 2^d
  let W := Fin w
  let can := fun (X Y : Type) (src dst : W → Set (X × Y)) (s : Nat) =>
    let T := Set (X × Y)
    let init : Set T := Set.range src ∪ {u | (∃ a : Set X, u = {z | z.1 ∈ a}) ∨
      (∃ a : Set Y, u = {z | z.2 ∈ a})}
    let step := fun (A : Set T) (g : T × T × Bool) => A ∪ {u |
      g.1 ∈ A ∧ g.2.1 ∈ A ∧ u = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)}
    ∃ gs : List (T × T × Bool), gs.length ≤ s ∧ ∀ i, dst i ∈ gs.foldl step init
  (∀ (X Y : Type) (src : W → Set (X × Y)) (pick : X → W → W),
    can X Y src (fun j => {z | z ∈ src (pick z.1 j)}) (16*w*(d+1))) ∧
  (let X := W → W
   let Y := W → Bool
   ∀ s : Nat, can X Y (fun i => {z | z.2 i = true})
     (fun i => {z | z.2 (z.1 i) = true}) s → w^w ≤ s.choose (s/2)) := by
  intro d
  constructor
  · intro X Y src pick
    exact L_lib_3068_aux.routeAll d _ (fun a => Or.inr (Or.inl ⟨a,rfl⟩)) src
      (fun i => Or.inl ⟨i,rfl⟩) pick
  · exact L_lib_3068_aux.routingLower d
