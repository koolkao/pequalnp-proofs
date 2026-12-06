import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2748_aux

def diff {α : Type} [DecidableEq α] (x y : Finset α) := (x \ y) ∪ (y \ x)

theorem diff_twice {α : Type} [DecidableEq α] (x y : Finset α) : diff (diff x y) y = x := by
  ext i
  simp [diff]
  tauto

theorem shift_sum {α G : Type} [DecidableEq α] [AddCommGroup G] (f : α → G) (x y : Finset α) :
    (diff x y).sum f = x.sum f + y.sum (fun i => if i ∈ x then -f i else f i) := by
  classical
  have hd : Disjoint (x \ y) (y \ x) := Finset.disjoint_left.mpr fun _ h₁ h₂ =>
    (Finset.mem_sdiff.mp h₂).2 (Finset.mem_sdiff.mp h₁).1
  have e₁ : (x \ y) ∪ (x ∩ y) = x := by ext; simp
  have d₁ : Disjoint (x \ y) (x ∩ y) := Finset.disjoint_left.mpr fun _ h₁ h₂ =>
    (Finset.mem_sdiff.mp h₁).2 (Finset.mem_inter.mp h₂).2
  have h₁ := Finset.sum_union (f := f) d₁
  rw [e₁] at h₁
  rw [diff,Finset.sum_union hd,Finset.sum_ite]
  have ea : y.filter (fun i => i ∈ x) = x ∩ y := by ext; simp [and_comm]
  have eb : y.filter (fun i => i ∉ x) = y \ x := by ext; simp
  rw [ea,eb,Finset.sum_neg_distrib,h₁]
  abel

def delta {V : Type} [DecidableEq V] (v : V) : V → ℤ := Pi.single v 1

def chain {E V : Type} (a b : E → V) : V → List E → V → Prop
  | s, [], t => s=t
  | s, e::es, t => a e=s ∧ chain a b (b e) es t

theorem suffix_chain {E V : Type} {a b : E → V} {s t : V} (pre : List E) (e : E) (rest : List E)
    (hh : chain a b s (pre ++ e :: rest) t) : chain a b (a e) (e::rest) t := by
  induction pre generalizing s with
  | nil => exact ⟨rfl,hh.2⟩
  | cons x xs ih => exact ih hh.2

theorem simple_chain {E V : Type} {a b : E → V} {s t : V} {es : List E}
    (hh : chain a b s es t) : ∃ l : List E, l.Nodup ∧ l ⊆ es ∧ chain a b s l t := by
  induction es generalizing s with
  | nil => exact ⟨[],List.nodup_nil,List.Subset.refl _,hh⟩
  | cons e es ih =>
    obtain ⟨r,nd,sub,ok⟩ := ih hh.2
    by_cases he : e ∈ r
    · obtain ⟨pre,rest,eq⟩ := List.append_of_mem he
      subst r
      refine ⟨e::rest,(List.nodup_append.mp nd).2.1,?_,?_⟩
      · intro z hz
        exact List.mem_cons_of_mem _ (sub (List.mem_append_right _ hz))
      · rw [← hh.1]
        exact suffix_chain pre e rest ok
    · exact ⟨e::r,List.nodup_cons.mpr ⟨he,nd⟩,List.cons_subset_cons _ sub,hh.1,ok⟩

theorem chain_sum {E V : Type} [DecidableEq E] [DecidableEq V] {a b : E → V} {s t : V} {l : List E}
    (hl : chain a b s l t) (hn : l.Nodup) :
    l.toFinset.sum (fun e => delta (a e) - delta (b e)) = delta s - delta t := by
  induction l generalizing s with
  | nil => change s=t at hl; simp [hl]
  | cons e es ih =>
    have hh := ih hl.2 hn.of_cons
    have hne := List.nodup_cons.mp hn
    rw [List.toFinset_cons,Finset.sum_insert (by simpa using hne.1),hh,hl.1]
    abel

theorem path_cut {E V P : Type} [DecidableEq E] [DecidableEq V] [DecidableEq P] (a b : E → V) (port : P → V)
    (arcs : Finset E) (out inn : Finset P)
    (bal : arcs.sum (fun e => delta (a e)-delta (b e)) =
      out.sum (fun i => delta (port i)) - inn.sum (fun i => delta (port i)))
    (i : P) (hi : i ∈ out) : ∃ j ∈ inn, ∃ U ⊆ arcs,
      U.sum (fun e => delta (a e)-delta (b e)) = delta (port i)-delta (port j) := by
  classical
  let reach (v : V) := ∃ l : List E, (∀ e ∈ l, e ∈ arcs) ∧ chain a b (port i) l v
  have hs : reach (port i) := ⟨[],by simp,rfl⟩
  have extR {e} (he : e ∈ arcs) (hr : reach (a e)) : reach (b e) := by
    obtain ⟨l,hl,hp⟩ := hr
    have app {s t : V} {l : List E} (h : chain a b s l t) (heq : a e = t) :
        chain a b s (l++[e]) (b e) := by
      induction l generalizing s with
      | nil => exact ⟨heq.trans h.symm,rfl⟩
      | cons x l ih => exact ⟨h.1,ih h.2⟩
    refine ⟨l++[e],?_,app hp rfl⟩
    intro z hz
    rcases List.mem_append.mp hz with h | h
    · exact hl _ h
    · simpa [List.mem_singleton.mp h] using he
  suffices ∃ j ∈ inn, reach (port j) by
    obtain ⟨j,hj,l,hl,hp⟩ := this
    obtain ⟨r,nd,sub,ok⟩ := simple_chain hp
    exact ⟨j,hj,r.toFinset,fun e he => hl _ (sub (List.mem_toFinset.mp he)),chain_sum ok nd⟩
  by_contra! hn
  let vs := (arcs.image a ∪ arcs.image b ∪ out.image port ∪ inn.image port).filter reach
  let val (v : V) : ℤ := if v ∈ vs then 1 else 0
  have eval (v : V) : vs.sum (delta v) = val v := by
    classical
    simp [delta,Pi.single_apply,val]
  have e (X : Finset E) (f : E → V → ℤ) : vs.sum (X.sum f) = X.sum (fun z => vs.sum (f z)) := by
    simp only [Finset.sum_apply]
    exact Finset.sum_comm
  have e' (X : Finset P) (f : P → V → ℤ) : vs.sum (X.sum f) = X.sum (fun z => vs.sum (f z)) := by
    simp only [Finset.sum_apply]
    exact Finset.sum_comm
  have hbal := congrArg (fun f : V → ℤ => vs.sum f) bal
  simp only [e,Pi.sub_apply,Finset.sum_sub_distrib,e',eval] at hbal
  have lhs : (∑ e ∈ arcs, (val (a e)-val (b e))) ≤ 0 := by
    apply Finset.sum_nonpos
    intro e he
    have hv : a e ∈ vs → b e ∈ vs := fun ha => Finset.mem_filter.mpr ⟨by
      simp only [Finset.mem_union]
      exact Or.inl (Or.inl (Or.inr (Finset.mem_image_of_mem _ he))),extR he (Finset.mem_filter.mp ha).2⟩
    simp only [val]
    split_ifs <;> simp_all
  have rhs : inn.sum (fun j => val (port j)) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hh : port j ∉ vs := fun h => hn j hj (Finset.mem_filter.mp h).2
    simp [val,hh]
  have oi : 0 < out.sum (fun j => val (port j)) := by
    apply Finset.sum_pos' (fun j _ => by simp [val]; split <;> decide)
    refine ⟨i,hi,?_⟩
    have hv : port i ∈ vs := Finset.mem_filter.mpr ⟨by
      simp only [Finset.mem_union]
      exact Or.inl (Or.inr (Finset.mem_image_of_mem _ hi)),hs⟩
    simp [val,hv]
  rw [Finset.sum_sub_distrib] at lhs
  omega

def signed {α G : Type} [DecidableEq α] [AddCommGroup G] (x : Finset α) (f : α → G) (i : α) :=
  if i ∈ x then -f i else f i

theorem diff_cancel {α : Type} [DecidableEq α] (x y : Finset α) : diff x (diff x y) = y := by
  ext i
  simp [diff]
  tauto

theorem change_all {α G : Type} [DecidableEq α] [AddCommGroup G] (x y : Finset α) (f : α → G) :
    (diff x y).sum (signed x f) = y.sum f - x.sum f := by
  have hh := shift_sum f x (diff x y)
  rw [diff_cancel] at hh
  rw [hh]
  unfold signed
  abel

theorem both {α G : Type} [DecidableEq α] [AddCommGroup G] {x y u : Finset α} (hu : u ⊆ diff x y)
    (f : α → G) : (diff x u).sum f + (diff y u).sum f = x.sum f + y.sum f := by
  rw [shift_sum,shift_sum]
  have hh : (∑ i ∈ u, if i ∈ y then -f i else f i) = -(∑ i ∈ u, if i ∈ x then -f i else f i) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hm := hu hi
    simp [diff] at hm
    rcases hm with ⟨a,b⟩ | ⟨a,b⟩ <;> simp [a,b]
  rw [hh]
  abel

def arc {E V : Type} [DecidableEq V] (a b : E → V) (e : E) := delta (a e) - delta (b e)

def feasible {E V P : Type} [DecidableEq V] (a b : E → V) (port : P → V) (supply : V → ℤ)
    (F : Finset E) (T : Finset P) := F.sum (arc a b) + T.sum (fun i => delta (port i)) = supply

theorem balance_diff {α G : Type} [DecidableEq α] [AddCommGroup G] (x y : Finset α) (f : α → G) :
    (x \ y).sum f - (y \ x).sum f = x.sum f - y.sum f := by
  have hx := Finset.sum_sdiff (s₁ := x ∩ y) (s₂ := x) (f := f) Finset.inter_subset_left
  have hy := Finset.sum_sdiff (s₁ := x ∩ y) (s₂ := y) (f := f) Finset.inter_subset_right
  have ex : x \ (x ∩ y) = x \ y := by ext; simp
  have ey : y \ (x ∩ y) = y \ x := by ext; simp
  rw [ex] at hx
  rw [ey] at hy
  rw [← hx,← hy]
  abel

theorem exchange {E V P : Type} [DecidableEq E] [DecidableEq V] [DecidableEq P]
    (a b : E → V) (port : P → V) (supply : V → ℤ) (w : E → ℤ) (p : P → ℤ) (C : ℤ)
    (minim : ∀ F T, feasible a b port supply F T → C ≤ F.sum w + T.sum p)
    {F G : Finset E} {T U : Finset P} (hf : feasible a b port supply F T)
    (hg : feasible a b port supply G U) (of' : F.sum w + T.sum p = C)
    (og : G.sum w + U.sum p = C) (i : P) (hi : i ∈ T \ U) :
    ∃ j ∈ U \ T, ∃ F', feasible a b port supply F' (diff T {i,j}) ∧
      F'.sum w + (diff T {i,j}).sum p = C := by
  classical
  let aa (e : E) := if e ∈ F then b e else a e
  let bb (e : E) := if e ∈ F then a e else b e
  let term (z : P) := delta (port z)
  have ab (e : E) : delta (aa e)-delta (bb e) = signed F (arc a b) e := by
    by_cases h : e ∈ F <;> simp [aa,bb,signed,arc,h]
  have bal : (diff F G).sum (fun e => delta (aa e)-delta (bb e)) =
      (T \ U).sum term - (U \ T).sum term := by
    simp only [ab]
    rw [change_all,balance_diff]
    change F.sum (arc a b) + T.sum term = supply at hf
    change G.sum (arc a b) + U.sum term = supply at hg
    rw [← hf] at hg
    linear_combination (norm := abel) hg
  obtain ⟨j,hj,Z,hZ,hpath⟩ := path_cut aa bb port (diff F G) (T \ U) (U \ T) bal i hi
  obtain ⟨it,iu⟩ := Finset.mem_sdiff.mp hi
  obtain ⟨ju,jt⟩ := Finset.mem_sdiff.mp hj
  have ij : i ≠ j := by rintro rfl; contradiction
  have sub : ({i,j} : Finset P) ⊆ diff T U := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact Finset.mem_union_left _ hi
    · exact Finset.mem_singleton.mp hz ▸ Finset.mem_union_right _ hj
  simp only [ab] at hpath
  change (∑ e ∈ Z, if e ∈ F then -arc a b e else arc a b e) = term i-term j at hpath
  have hT : feasible a b port supply (diff F Z) (diff T {i,j}) := by
    change _ + _ = _ at hf ⊢
    rw [shift_sum,shift_sum,hpath]
    simp [ij,it,jt,term]
    convert hf using 1
    abel
  have hU : feasible a b port supply (diff G Z) (diff U {i,j}) := by
    unfold feasible at hf hg hT ⊢
    have he₁ := both hZ (arc a b)
    have he₂ := both sub (fun i => delta (port i))
    linear_combination (norm := abel) he₁ + he₂ + hf + hg - hT
  have mT := minim _ _ hT
  have mU := minim _ _ hU
  have e₁ := both hZ w
  have e₂ := both sub p
  exact ⟨j,hj,diff F Z,hT,by omega⟩

abbrev Word (n : Nat) := Finset (Fin n)
abbrev Vec (m : Nat) := Fin m → ZMod 2

def syn {α : Type} {m} (c : α → Vec m) (x : Finset α) := x.sum c

theorem syn_diff {α : Type} [DecidableEq α] {m} (c : α → Vec m) (x y : Finset α) :
    syn c (diff x y) = syn c x + syn c y := by
  unfold syn
  rw [shift_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  split
  · ext z
    exact CharTwo.neg_eq _
  · rfl

def vis {n h} (T : Finset (Fin n ⊕ Fin h)) := Finset.univ.filter fun i : Fin n => Sum.inl i ∈ T

theorem mem_vis {n h} (T : Finset (Fin n ⊕ Fin h)) (i : Fin n) : i ∈ vis T ↔ Sum.inl i ∈ T := by simp [vis]

def lab {n h m} (c : Fin n → Vec m) : (Fin n ⊕ Fin h) → Vec m := Sum.elim c (fun _ => 0)

theorem vis_sum {n h m} (c : Fin n → Vec m) (T : Finset (Fin n ⊕ Fin h)) : syn c (vis T) = syn (lab c) T := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [syn,vis]
  | insert a T ha ih =>
    cases a with
    | inl i =>
      have he : vis (insert (Sum.inl i) T) = insert i (vis T) := by ext; simp [vis]
      have h : i ∉ vis T := by simpa [vis] using ha
      simp only [he,syn,Finset.sum_insert h,Finset.sum_insert ha] at *
      rw [ih]
      rfl
    | inr i =>
      have he : vis (insert (Sum.inr i) T) = vis T := by ext; simp [vis]
      simpa [he,syn,ha,lab] using ih

theorem sum_delta {A V : Type} [DecidableEq V] (F : Finset A) (p : A → V) (j : V) :
    (F.sum (fun i => delta (p i))) j = ((F.filter fun i => p i = j).card : ℤ) := by
  simp [delta,Pi.single_apply,Finset.sum_apply,eq_comm]

theorem feas_iff {E V P : Type} [DecidableEq V] (a b : E → V) (p : P → V) (s : V → ℤ)
    (F : Finset E) (T : Finset P) : feasible a b p s F T ↔ ∀ j,
      ((F.filter (fun e => a e = j)).card : ℤ) + ((T.filter (fun i => p i = j)).card : ℤ) =
      ((F.filter (fun e => b e = j)).card : ℤ) + s j := by
  unfold feasible arc
  rw [Finset.sum_sub_distrib,funext_iff]
  simp only [Pi.add_apply,Pi.sub_apply,sum_delta]
  exact forall_congr' fun j => by omega

theorem total_ports {E V P : Type} [Fintype V] [DecidableEq V] (a b : E → V) (p : P → V) (s : V → ℤ)
    {F : Finset E} {T : Finset P} (hh : feasible a b p s F T) : (T.card : ℤ) = ∑ j, s j := by
  have he {A : Type} (S : Finset A) (f : A → V) : (∑ j, (S.sum (fun i => delta (f i))) j) = (S.card : ℤ) := by
    simp only [Finset.sum_apply]
    rw [Finset.sum_comm]
    simp [delta,Pi.single_apply]
  unfold feasible arc at hh
  rw [Finset.sum_sub_distrib] at hh
  rw [← hh]
  simp only [Pi.add_apply,Pi.sub_apply,Finset.sum_add_distrib,Finset.sum_sub_distrib,he,sub_self,zero_add]

def types {n m} (c : Fin n → Vec m) := (Finset.univ.image c).erase 0
def fiber {n m} (c : Fin n → Vec m) (z : Vec m) := Finset.univ.filter fun i => c i = z

def criterion {n m} (c : Fin n → Vec m) :=
  LinearIndependent (ZMod 2) (fun z : ↥(types c) => z.val) ∧ ∀ z ∈ types c, (fiber c z).card ≤ 2

def model {n m} (col : Fin n → Vec m) (rhs : Vec m) (h v a : Nat) (flip : Word n) (freeCost : Bool) :=
  let P := Fin n ⊕ Fin h
  ∃ (tail head : Fin a → Fin v) (port : P → Fin v) (supply : Fin v → ℤ) (w : Fin a → ℤ) (price : P → ℤ) (c : ℤ),
    (freeCost = true → (∀ e, w e = 0) ∧ ∀ i, price i = 0) ∧
    (∀ F T, feasible tail head port supply F T → c ≤ F.sum w + T.sum price) ∧
    ∀ X : Word n, syn col X = rhs ↔ ∃ F T, feasible tail head port supply F T ∧
      F.sum w + T.sum price = c ∧ vis T = diff X flip

theorem tag_mem {n m} (c : Fin n → Vec m) (i : Fin n) (hi : c i ≠ 0) : c i ∈ types c :=
  Finset.mem_erase.mpr ⟨hi,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

noncomputable def rep {n m} (c : Fin n → Vec m) (z : ↥(types c)) : Fin n :=
  (Finset.mem_image.mp (Finset.mem_erase.mp z.prop).2).choose

theorem rep_eq {n m} (c : Fin n → Vec m) (z : ↥(types c)) : c (rep c z) = z.val :=
  (Finset.mem_image.mp (Finset.mem_erase.mp z.prop).2).choose_spec.2

theorem rep_inj {n m} (c : Fin n → Vec m) : Function.Injective (rep c) :=
  fun a b he => Subtype.ext ((rep_eq c a).symm.trans ((congrArg c he).trans (rep_eq c b)))

theorem zero_or_one (a : ZMod 2) : a=0 ∨ a=1 := by fin_cases a <;> first | exact Or.inl rfl | exact Or.inr rfl

theorem group_sum {n m} (c : Fin n → Vec m) (X : Word n) :
    syn c X = ∑ z : ↥(types c), (((X.filter fun i => c i = z.val).card : ZMod 2) • z.val) := by
  classical
  have val (z : ↥(types c)) : ((X.filter fun i => c i = z.val).card : ZMod 2) • z.val =
      ∑ i ∈ X, if c i = z.val then z.val else 0 := by
    rw [← Finset.sum_filter]
    simp [Nat.cast_smul_eq_nsmul]
  simp only [val]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : c i = 0
  · simp [h,fun z : ↥(types c) => Ne.symm (Finset.mem_erase.mp z.prop).1]
  · let z : ↥(types c) := ⟨c i,tag_mem c i h⟩
    rw [Finset.sum_eq_single z]
    · simp [z]
    · intro a _ ha
      have hh : c i ≠ a.val := fun he => ha (Subtype.ext he.symm)
      simp [hh]
    · simp

theorem indep_iff {n m} (c : Fin n → Vec m) :
    LinearIndependent (ZMod 2) (fun z : ↥(types c) => z.val) ↔
    ∀ A : Finset ↥(types c), A.sum (fun z => z.val) = 0 → A = ∅ := by
  classical
  constructor
  · intro hi A hz
    have hh := (Fintype.linearIndependent_iff.mp hi) (fun z => if z ∈ A then 1 else 0) (by
      simp only [ite_smul,one_smul,zero_smul,Finset.sum_ite_mem]
      change (∑ z ∈ Finset.univ ∩ A, z.val) = 0
      rw [Finset.univ_inter]
      exact hz)
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    simpa [ha] using hh a
  · intro hh
    apply Fintype.linearIndependent_iff.mpr
    intro f hf z
    let A := Finset.univ.filter fun a => f a = 1
    have eq : (∑ a, f a • a.val) = A.sum (fun a => a.val) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro a _
      rcases zero_or_one (f a) with h | h <;> simp [h]
    have hA := hh A (eq ▸ hf)
    rcases zero_or_one (f z) with h | h
    · exact h
    · have hz : z ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
      simp [hA] at hz

theorem twice {m} (x y : Vec m) : x+y+y=x := funext fun _ => CharTwo.add_cancel_right _ _

theorem self_add {m} (x : Vec m) : x+x=0 := funext fun _ => CharTwo.add_self_eq_zero _

theorem switch {m} {x y z : Vec m} : x+y=z ↔ x=z+y := by
  constructor <;> intro h
  · rw [← h,twice]
  · rw [h,twice]

theorem rank_necessity {n m} (c : Fin n → Vec m) (base : Word n)
    (mate : ∀ Y Z : Word n, syn c Y = syn c base → syn c Z = syn c base →
      ∀ i ∈ Y \ Z, c i ≠ 0 → ∃ j ∈ Z \ Y, c j = c i) : criterion c := by
  classical
  have partner (A : Word n) (hz : syn c A = 0) (i : Fin n) (hi : i ∈ A) (hn : c i ≠ 0) :
      ∃ j ∈ A, c j = c i ∧ (j ∈ base ↔ i ∉ base) := by
    have hu : syn c (diff base A) = syn c base := by rw [syn_diff,hz,add_zero]
    by_cases hb : i ∈ base
    · obtain ⟨j,hj,hc⟩ := mate base (diff base A) rfl hu i (by simp [diff,hb,hi]) hn
      simp [diff] at hj
      exact ⟨j,by tauto,hc,by tauto⟩
    · obtain ⟨j,hj,hc⟩ := mate (diff base A) base hu rfl i (by simp [diff,hb,hi]) hn
      simp [diff] at hj
      exact ⟨j,by tauto,hc,by tauto⟩
  constructor
  · rw [indep_iff]
    intro A hA
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z hz
    have hsyn : syn c (A.image (rep c)) = 0 := by
      rw [syn,Finset.sum_image (fun _ _ _ _ he => rep_inj c he)]
      simpa only [rep_eq] using hA
    obtain ⟨j,hj,he,flip⟩ := partner _ hsyn _ (Finset.mem_image_of_mem (rep c) hz)
      (by rw [rep_eq c z]; exact (Finset.mem_erase.mp z.prop).1)
    obtain ⟨z',_,rfl⟩ := Finset.mem_image.mp hj
    simp only [rep_eq] at he
    have hzz : z'=z := Subtype.ext he
    subst z'
    tauto
  · intro z hz
    let f (i : ↥(fiber c z)) := decide (i.val ∈ base)
    have inj : Function.Injective f := by
      intro i j hij
      apply Subtype.ext
      by_contra hne
      have hi := (Finset.mem_filter.mp i.prop).2
      have hj := (Finset.mem_filter.mp j.prop).2
      have hs : syn c {i.val,j.val} = 0 := by simp [syn,hne,hi,hj,self_add]
      obtain ⟨a,ha,_,flip⟩ := partner _ hs i.val (by simp) (by rw [hi]; exact (Finset.mem_erase.mp hz).1)
      have he : i.val ∈ base ↔ j.val ∈ base := by
        by_cases a : i.val ∈ base <;> by_cases b : j.val ∈ base <;> simp [f,a,b] at hij ⊢
      simp only [Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> tauto
    simpa using Fintype.card_le_of_injective f inj

theorem necessity {n m h v a} {col : Fin n → Vec m} {rhs : Vec m} {flip B : Word n}
    (hB : syn col B = rhs) (hm : model col rhs h v a flip false) :
    criterion col ∧ (fiber col 0).card ≤ h := by
  classical
  obtain ⟨aa,bb,port,s,w,p,C,_,opti,rule⟩ := hm
  let base := diff B flip
  let take (Y : Word n) := ∃ F T, feasible aa bb port s F T ∧ F.sum w + T.sum p = C ∧ vis T = Y
  have eqY (Y : Word n) : syn col Y = syn col base ↔ take Y := by
    have hx := rule (diff Y flip)
    rw [diff_twice,syn_diff,switch] at hx
    simpa only [base,syn_diff,hB,take] using hx
  have equal {T U : Finset (Fin n ⊕ Fin h)} {F G : Finset (Fin a)}
      (hf : feasible aa bb port s F T) (hg : feasible aa bb port s G U)
      (of' : F.sum w + T.sum p = C) (og : G.sum w + U.sum p = C) :
      syn (lab col) T = syn (lab col) U := by
    rw [← vis_sum,← vis_sum]
    exact ((eqY _).mpr ⟨_,_,hf,of',rfl⟩).trans ((eqY _).mpr ⟨_,_,hg,og,rfl⟩).symm
  constructor
  · apply rank_necessity col base
    intro Y Z hy hz i hi hn
    obtain ⟨F,T,hf,of',rfl⟩ := (eqY Y).mp hy
    obtain ⟨G,U,hg,og,rfl⟩ := (eqY Z).mp hz
    have hit : Sum.inl i ∈ T \ U := by simpa only [Finset.mem_sdiff,mem_vis] using hi
    obtain ⟨j,hj,F',hf',of''⟩ := exchange aa bb port s w p C opti hf hg of' og _ hit
    have he := equal hf' hf of'' of'
    have hne : Sum.inl i ≠ j := by rintro rfl; exact (Finset.mem_sdiff.mp hit).2 (Finset.mem_sdiff.mp hj).1
    rw [syn_diff,add_eq_left] at he
    have heq : col i = lab col j := by
      have hs : col i + lab col j = 0 := by simpa [syn,hne,lab] using he
      exact funext fun l => CharTwo.add_eq_zero.mp (congrFun hs l)
    cases j with
    | inl j => exact ⟨j,by simpa only [Finset.mem_sdiff,mem_vis] using hj,heq.symm⟩
    | inr j => exact (hn heq).elim
  · let O := fiber col 0
    let Y := base \ O
    have hz (i) (hi : i ∈ O) : col i = 0 := (Finset.mem_filter.mp hi).2
    have sum0 (A : Word n) (hA : A ⊆ O) : syn col A = 0 := Finset.sum_eq_zero (fun i hi => hz _ (hA hi))
    have dy : Disjoint Y O := Finset.disjoint_left.mpr fun _ hi => (Finset.mem_sdiff.mp hi).2
    have ygood : syn col Y = syn col base := by
      have he : base = Y ∪ (base ∩ O) := by ext; simp [Y]
      have hd := Finset.disjoint_of_subset_right (Finset.inter_subset_right (s₁ := base)) dy
      conv_rhs => rw [he,syn,Finset.sum_union hd]
      rw [show (base ∩ O).sum col = 0 from sum0 _ Finset.inter_subset_right,add_zero]
      rfl
    have zgood : syn col (Y ∪ O) = syn col base := by
      rw [syn,Finset.sum_union dy,show O.sum col=0 from sum0 O le_rfl,add_zero]
      exact ygood
    obtain ⟨F,T,hf,_,hT⟩ := (eqY Y).mp ygood
    obtain ⟨G,U,hg,_,hU⟩ := (eqY _).mp zgood
    have same : T.card = U.card := by exact_mod_cast (total_ports _ _ _ _ hf).trans (total_ports _ _ _ _ hg).symm
    have left (T : Finset (Fin n ⊕ Fin h)) : T.toLeft = vis T := by ext; simp [vis]
    have ht := Finset.card_toLeft_add_card_toRight (u := T)
    have hu := Finset.card_toLeft_add_card_toRight (u := U)
    rw [left,hT] at ht
    rw [left,hU,Finset.card_union_of_disjoint dy] at hu
    have hhi := Finset.card_le_univ T.toRight
    simp only [Fintype.card_fin] at hhi
    change O.card ≤ h
    omega

noncomputable def reps {n m} (c : Fin n → Vec m) := Finset.univ.image (rep c)

theorem rep_filter {n m} (c : Fin n → Vec m) (z : ↥(types c)) :
    (reps c).filter (fun i => c i = z.val) = {rep c z} := by
  ext i
  simp only [reps,Finset.mem_filter,Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_singleton]
  constructor
  · rintro ⟨⟨a,rfl⟩,he⟩
    exact congrArg (rep c) (Subtype.ext ((rep_eq c a).symm.trans he))
  · rintro rfl
    exact ⟨⟨z,rfl⟩,rep_eq c z⟩

theorem count_rule {n m} {c : Fin n → Vec m} (hc : criterion c) (Y : Word n) :
    syn c Y = syn c (reps c) ↔ ∀ z : ↥(types c), (Y.filter (fun i => c i = z.val)).card = 1 := by
  classical
  let count (z : ↥(types c)) := (Y.filter (fun i => c i = z.val)).card
  rw [group_sum,group_sum]
  simp only [rep_filter,Finset.card_singleton,Nat.cast_one,one_smul]
  constructor
  · intro he z
    have hzero : ∑ a : ↥(types c), ((count a : ZMod 2)-1) • a.val = 0 := by
      simp only [sub_smul,one_smul,Finset.sum_sub_distrib,count]
      exact sub_eq_zero.mpr he
    have hh := Fintype.linearIndependent_iff.mp hc.1 _ hzero z
    have hle : count z ≤ 2 := (Finset.card_le_card (show Y.filter (fun i => c i = z.val) ⊆ fiber c z from
      fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩)).trans (hc.2 _ z.prop)
    change count z = 1
    have hx : (count z : ZMod 2) = 1 := sub_eq_zero.mp hh
    rcases (show count z=0 ∨ count z=1 ∨ count z=2 by omega) with e | e | e
    · rw [e] at hx; contradiction
    · exact e
    · rw [e] at hx; contradiction
  · intro he
    simp [he]

noncomputable def bank {n m} (c : Fin n → Vec m) (i : Fin n) :=
  if h : c i = 0 then i else rep c ⟨c i,tag_mem c i h⟩

theorem bank_color {n m} (c : Fin n → Vec m) (i : Fin n) : c (bank c i) = c i := by
  unfold bank
  split
  · rfl
  · exact rep_eq c _

theorem bank_zero {n m} (c : Fin n → Vec m) {j : Fin n} (hj : c j = 0) (i : Fin n) :
    bank c i = j ↔ i = j := by
  constructor
  · intro he
    have hz := (bank_color c i).symm.trans ((congrArg c he).trans hj)
    simpa [bank,hz] using he
  · rintro rfl
    simp [bank,hj]

theorem bank_rep {n m} (c : Fin n → Vec m) (z : ↥(types c)) (i : Fin n) :
    bank c i = rep c z ↔ c i = z.val := by
  constructor
  · intro he
    exact (bank_color c i).symm.trans ((congrArg c he).trans (rep_eq c z))
  · intro he
    have hn : c i ≠ 0 := he ▸ (Finset.mem_erase.mp z.prop).1
    simp only [bank,hn,↓reduceDIte]
    exact congrArg (rep c) (Subtype.ext he)

noncomputable def hindex {n m} (c : Fin n → Vec m) :
    Fin (fiber c 0).card ≃ ↥(fiber c 0) := (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm

noncomputable def hport {n m} (c : Fin n → Vec m) (j : Fin (fiber c 0).card) := (hindex c j).val

theorem hc_zero {n m} (c : Fin n → Vec m) (j : Fin (fiber c 0).card) : c (hport c j) = 0 :=
  (Finset.mem_filter.mp (hindex c j).prop).2

noncomputable def supplyAt {n m} (c : Fin n → Vec m) (j : Fin n) : ℤ := if c j = 0 ∨ j ∈ reps c then 1 else 0

theorem sum_ports {n m} (c : Fin n → Vec m) (Y : Word n) (J : Finset (Fin (fiber c 0).card)) :
    (Y.disjSum J).sum (fun i => delta (Sum.elim (bank c) (hport c) i)) =
      (fun j => (((Y.filter fun i => bank c i = j).card : ℤ) + ((J.filter fun i => hport c i = j).card : ℤ))) := by
  ext j
  rw [Finset.sum_disjSum]
  exact congrArg₂ (·+·) (sum_delta Y (bank c) j) (sum_delta J (hport c) j)

theorem forced {n m} (c : Fin n → Vec m) (Y : Word n) :
    (∃ T : Finset (Fin n ⊕ Fin (fiber c 0).card),
      T.sum (fun i => delta (Sum.elim (bank c) (hport c) i)) = supplyAt c ∧ vis T = Y) ↔
    ∀ z : ↥(types c), (Y.filter (fun i => c i = z.val)).card = 1 := by
  classical
  have vleft (T : Finset (Fin n ⊕ Fin (fiber c 0).card)) : T.toLeft = vis T := by ext; simp [vis]
  have repCount (z : ↥(types c)) (J : Finset (Fin (fiber c 0).card)) :
      J.filter (fun i => hport c i = rep c z) = ∅ := by
    apply Finset.filter_false_of_mem
    intro i _ he
    exact (Finset.mem_erase.mp z.prop).1 ((rep_eq c z).symm.trans ((congrArg c he.symm).trans (hc_zero c i)))
  have er (z : ↥(types c)) : rep c z ∈ reps c := Finset.mem_image_of_mem _ (Finset.mem_univ z)
  constructor
  · rintro ⟨T,hh,rfl⟩ z
    have h := congrFun hh (rep c z)
    conv_lhs at h => rw [← Finset.toLeft_disjSum_toRight (u := T),sum_ports]
    simp only [vleft,bank_rep,repCount,Finset.card_empty,Nat.cast_zero,add_zero,supplyAt,er,or_true,ite_true] at h
    exact_mod_cast h
  · intro hr
    let J := Finset.univ.filter fun i => hport c i ∉ Y
    refine ⟨Y.disjSum J,?_,by rw [← vleft,Finset.toLeft_disjSum]⟩
    rw [sum_ports]
    funext j
    by_cases hz : c j = 0
    · let z : ↥(fiber c 0) := ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩⟩
      let t := (hindex c).symm z
      have he (i) : hport c i = j ↔ i = t := by
        change (hindex c i).val = z.val ↔ _
        rw [← Subtype.ext_iff,← (hindex c).apply_eq_iff_eq]
        simp [t]
      have et : hport c t = j := (he _).mpr rfl
      simp only [bank_zero c hz,he,Finset.filter_eq']
      by_cases h : j ∈ Y <;> simp [J,et,h,supplyAt,hz]
    · by_cases hj : j ∈ reps c
      · obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hj
        simp [bank_rep,repCount,hr,supplyAt,er]
      · have no (i : Fin n) : bank c i ≠ j := by
          intro he
          by_cases hi : c i = 0
          · exact hz ((congrArg c he.symm).trans ((bank_color c i).trans hi))
          · exact hj (he ▸ (show bank c i ∈ reps c by simp only [bank,hi,↓reduceDIte]; exact er _))
        have nh (i) : hport c i ≠ j := fun he => hz ((congrArg c he.symm).trans (hc_zero c i))
        simp [no,nh,supplyAt,hz,hj]

theorem suff {n m} {c : Fin n → Vec m} {rhs : Vec m} {B : Word n}
    (hB : syn c B = rhs) (hc : criterion c) : ∃ flip, model c rhs (fiber c 0).card n 0 flip true := by
  classical
  let flip := diff B (reps c)
  let port := Sum.elim (bank c) (hport c)
  let a : Fin 0 → Fin n := Fin.elim0
  have eq (X : Word n) : syn c X = rhs ↔ syn c (diff X flip) = syn c (reps c) := by
    rw [syn_diff,switch,show syn c flip = rhs + syn c (reps c) by dsimp only [flip]; rw [syn_diff,hB],
      _root_.add_left_comm,self_add,add_zero]
  refine ⟨flip,a,a,port,supplyAt c,fun _ => 0,fun _ => 0,0,by simp,by simp,?_⟩
  intro X
  rw [eq,count_rule hc,← forced]
  constructor
  · rintro ⟨T,ht,hv⟩
    exact ⟨∅,T,by simpa [feasible,port] using ht,by simp,hv⟩
  · rintro ⟨F,T,hf,_,hv⟩
    have he : F = ∅ := Finset.eq_empty_of_isEmpty _
    exact ⟨T,by simpa [feasible,he,port] using hf,hv⟩

theorem main {n m} (c : Fin n → Vec m) (rhs : Vec m) (hs : ∃ B, syn c B = rhs) :
    (∀ b, (∃ h v a, h ≤ b ∧ ∃ flip, model c rhs h v a flip false) ↔
      criterion c ∧ (fiber c 0).card ≤ b) ∧
    (criterion c → ∃ flip, model c rhs (fiber c 0).card n 0 flip true) := by
  obtain ⟨B,hB⟩ := hs
  refine ⟨fun b => ⟨?_,?_⟩,suff hB⟩
  · rintro ⟨h,v,a,hle,flip,hm⟩
    have hh := necessity hB hm
    exact ⟨hh.1,hh.2.trans hle⟩
  · rintro ⟨hc,hb⟩
    obtain ⟨flip,aa,bb,port,s,w,p,C,_,minimal,rule⟩ := suff hB hc
    exact ⟨_,_,_,hb,flip,aa,bb,port,s,w,p,C,by simp,minimal,rule⟩

def recorded {n m} (col : Fin n → Vec m) (rhs : Vec m) (h v a : Nat) (flip : Word n) (freeCost : Bool) : Prop :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let diff := fun (X Y : Finset (Fin n)) => (X \ Y) ∪ (Y \ X)
    let P := Sum (Fin n) (Fin h)
    ∃ (tail head : Fin a → Fin v) (port : P → Fin v) (supply : Fin v → Int) (w : Fin a → Int) (price : P → Int) (c : Int),
      let flow := fun (F : Finset (Fin a)) (T : Finset P) =>
        ∀ j : Fin v,
          ((F.filter (fun e => tail e = j)).card : Int) + ((T.filter (fun i => port i = j)).card : Int) =
          ((F.filter (fun e => head e = j)).card : Int) + supply j
      let cost := fun (F : Finset (Fin a)) (T : Finset P) => (∑ e ∈ F, w e) + ∑ i ∈ T, price i
      let vis := fun (T : Finset P) => (Finset.univ : Finset (Fin n)).filter (fun i => Sum.inl i ∈ T)
      (freeCost = true → (∀ e, w e = 0) ∧ (∀ i, price i = 0)) ∧
      (∀ F T, flow F T → c ≤ cost F T) ∧
      ∀ X : Finset (Fin n), syn col X = rhs ↔
        ∃ F T, flow F T ∧ cost F T = c ∧ vis T = diff X flip

theorem recorded_iff {n m} (col : Fin n → Vec m) (rhs : Vec m) (h v a : Nat) (flip : Word n) (freeCost : Bool) :
    recorded col rhs h v a flip freeCost ↔ model col rhs h v a flip freeCost := by
  simp only [recorded,model,feas_iff,vis,diff]
  congr!

end PEqualNP.Outside.L_lib_2748_aux

theorem PEqualNP.Outside.L_lib_2748 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n m : Nat) (col : Fin n → (Fin m → ZMod 2)) (rhs : Fin m → ZMod 2),
  let syn := fun (X : Finset (Fin n)) => ∑ i ∈ X, col i
  (∃ B, syn B = rhs) →
  let diff := fun (X Y : Finset (Fin n)) => (X \ Y) ∪ (Y \ X)
  let model := fun (h v a : Nat) (flip : Finset (Fin n)) (freeCost : Bool) =>
    let P := Sum (Fin n) (Fin h)
    ∃ (tail head : Fin a → Fin v) (port : P → Fin v) (supply : Fin v → Int) (w : Fin a → Int) (price : P → Int) (c : Int),
      let flow := fun (F : Finset (Fin a)) (T : Finset P) =>
        ∀ j : Fin v,
          ((F.filter (fun e => tail e = j)).card : Int) + ((T.filter (fun i => port i = j)).card : Int) =
          ((F.filter (fun e => head e = j)).card : Int) + supply j
      let cost := fun (F : Finset (Fin a)) (T : Finset P) => (∑ e ∈ F, w e) + ∑ i ∈ T, price i
      let vis := fun (T : Finset P) => (Finset.univ : Finset (Fin n)).filter (fun i => Sum.inl i ∈ T)
      (freeCost = true → (∀ e, w e = 0) ∧ (∀ i, price i = 0)) ∧
      (∀ F T, flow F T → c ≤ cost F T) ∧
      ∀ X : Finset (Fin n), syn X = rhs ↔
        ∃ F T, flow F T ∧ cost F T = c ∧ vis T = diff X flip
  let D := ((Finset.univ : Finset (Fin n)).image col).erase 0
  let criterion := LinearIndependent (ZMod 2) (fun z : ↥D => z.val) ∧
    ∀ z ∈ D, ((Finset.univ : Finset (Fin n)).filter (fun i => col i = z)).card ≤ 2
  let z := ((Finset.univ : Finset (Fin n)).filter (fun i => col i = 0)).card
  (∀ b : Nat, (∃ h v a : Nat, h ≤ b ∧ ∃ flip, model h v a flip false) ↔ criterion ∧ z ≤ b) ∧
    (criterion → ∃ flip, model z n 0 flip true) := by
  intro n m col rhs
  dsimp only
  intro hs
  change (∀ b, (∃ h v a, h ≤ b ∧ ∃ flip, L_lib_2748_aux.recorded col rhs h v a flip false) ↔ _) ∧
    (_ → ∃ flip, L_lib_2748_aux.recorded col rhs _ n 0 flip true)
  simp only [L_lib_2748_aux.recorded_iff]
  convert! L_lib_2748_aux.main col rhs hs using 0
  simp only [L_lib_2748_aux.criterion,L_lib_2748_aux.fiber,L_lib_2748_aux.types]
  congr!
