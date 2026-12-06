import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3175_aux

open scoped Classical

abbrev V (n : ℕ) := Fin n → ZMod 2

def wt {n} (v : V n) := (Finset.univ.filter (fun i => v i ≠ 0)).card

def Trip {n} (t : ℕ) (u v : V n) (T : Set (V n)) :=
  ∃ pos : ℕ → V n, pos 0 = u ∧ pos t = v ∧
    (∀ j < t, wt (pos (j+1)-pos j) = 1) ∧ ∀ z ∈ T, ∃ j ≤ t, pos j = z

theorem trip_mono {n t u v} {T R : Set (V n)} (h : Trip t u v T) (hr : R ⊆ T) :
    Trip t u v R := by
  obtain ⟨p,h0,ht,hs,hc⟩ := h
  exact ⟨p,h0,ht,hs,fun z hz => hc z (hr hz)⟩

theorem stay {n} (u : V n) : Trip 0 u u {u} :=
  ⟨fun _ => u,rfl,rfl,by simp,by simp⟩

theorem join {n a b} {u v w : V n} {T R} (h : Trip a u v T) (g : Trip b v w R) :
    Trip (a+b) u w (T ∪ R) := by
  obtain ⟨p,p0,pa,ps,pc⟩ := h
  obtain ⟨q,q0,qb,qs,qc⟩ := g
  let f (j : ℕ) := if j ≤ a then p j else q (j-a)
  have left (j) (hj : j ≤ a) : f j = p j := by simp [f,hj]
  have right (j) : f (a+j) = q j := by cases j <;> simp [f,pa,q0]
  refine ⟨f,by simpa [f] using p0,(right b).trans qb,?_,?_⟩
  · intro j hj
    by_cases hja : j < a
    · rw [left _ hja,left _ hja.le]
      exact ps _ hja
    · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show a ≤ j by omega)
      rw [Nat.add_assoc, right, right]
      exact qs _ (by omega)
  · intro z hz
    rcases hz with hz|hz
    · obtain ⟨i,hi,rfl⟩ := pc z hz
      exact ⟨i,by omega,left _ hi⟩
    · obtain ⟨i,hi,rfl⟩ := qc z hz
      exact ⟨a+i,by omega,right _⟩

theorem wt_neg {n} (v : V n) : wt (-v) = wt v := by simp [wt]

theorem rev_trip {n t} {u v : V n} {T} (h : Trip t u v T) : Trip t v u T := by
  obtain ⟨p,p0,pt,ps,pc⟩ := h
  refine ⟨fun j => p (t-j),by simpa using pt,by simpa using p0,?_,?_⟩
  · intro j hj
    have hh := ps (t-(j+1)) (by omega)
    rw [show t-(j+1)+1 = t-j by omega] at hh
    rw [← neg_sub (p (t-j)) (p (t-(j+1))),wt_neg,hh]
  · intro z hz
    obtain ⟨j,hj,rfl⟩ := pc z hz
    exact ⟨t-j,by omega,by simp [Nat.sub_sub_self hj]⟩

theorem shift_trip {n t} {u v : V n} {T} (z : V n) (h : Trip t u v T) :
    Trip t (z+u) (z+v) ((fun y => z+y) '' T) := by
  obtain ⟨p,p0,pt,ps,pc⟩ := h
  refine ⟨fun j => z+p j,by simp [p0],by simp [pt],?_,?_⟩
  · intro j hj
    simpa using ps j hj
  · rintro _ ⟨a,ha,rfl⟩
    obtain ⟨j,hj,rfl⟩ := pc a ha
    exact ⟨j,hj,rfl⟩

theorem jump {n} (v : V n) : Trip (wt v) 0 v ∅ := by
  classical
  let mask (S : Finset (Fin n)) (i : Fin n) := if i ∈ S then v i else 0
  have aux (S : Finset (Fin n)) (hs : ∀ i ∈ S, v i ≠ 0) : Trip S.card 0 (mask S) ∅ := by
    induction S using Finset.induction_on with
    | empty =>
      have he : mask ∅ = 0 := by funext i; simp [mask]
      rw [he,Finset.card_empty]
      exact trip_mono (stay _) (Set.empty_subset _)
    | @insert a S ha ih =>
      have old := ih (fun i hi => hs i (Finset.mem_insert_of_mem hi))
      have unit : wt (mask (insert a S)-mask S) = 1 := by
        have he : Finset.univ.filter (fun i => (mask (insert a S)-mask S) i ≠ 0) = {a} := by
          ext i
          by_cases hi : i = a
          · subst i
            simp [mask,ha,hs a (by simp)]
          · simp [mask,hi]
        unfold wt
        rw [he,Finset.card_singleton]
      have last : Trip 1 (mask S) (mask (insert a S)) ∅ := by
        refine ⟨fun i => if i = 0 then mask S else mask (insert a S),by simp,by simp,?_,by simp⟩
        intro i hi
        obtain rfl : i = 0 := by omega
        simpa using unit
      rw [Finset.card_insert_of_notMem ha]
      exact trip_mono (join old last) (Set.empty_subset _)
  let S := Finset.univ.filter (fun i => v i ≠ 0)
  have he : mask S = v := by funext i; by_cases h : v i = 0 <;> simp [mask,S,h]
  have hh := aux S (fun _ hi => (Finset.mem_filter.mp hi).2)
  rw [he] at hh
  exact hh

abbrev Space (n : ℕ) := Submodule (ZMod 2) (V n)

def layer {n} (U : Space n) (h : ℕ) : Space n :=
  Submodule.span (ZMod 2) {v | v ∈ U ∧ wt v ≤ h}

noncomputable def q {n} (U : Space n) (h : ℕ) := Nat.card U / Nat.card (layer U h)

noncomputable def price {n} (U : Space n) (back : Bool) :=
  ∑ h ∈ Finset.range n, if back = true ∧ 1 < q U h then q U h else q U h - 1

theorem layer_le {n} (U : Space n) (h : ℕ) : layer U h ≤ U :=
  Submodule.span_le.mpr (fun _ hh => hh.1)

theorem layer_mono {n} {U W : Space n} {a b : ℕ} (hu : U ≤ W) (hh : a ≤ b) :
    layer U a ≤ layer W b := Submodule.span_mono (fun _ h => ⟨hu h.1,h.2.trans hh⟩)

theorem divide {n} (U : Space n) (h : ℕ) : Nat.card (layer U h) ∣ Nat.card U :=
  AddSubgroup.card_dvd_of_le (Submodule.toAddSubgroup_mono (layer_le U h))

theorem qpos {n} (U : Space n) (h : ℕ) : 0 < q U h := by
  have hh := Nat.mul_div_cancel' (divide U h)
  have hz : 0 < Nat.card U := Nat.card_pos
  change 0 < Nat.card U / Nat.card (layer U h)
  apply Nat.pos_of_ne_zero
  intro he
  rw [he,Nat.mul_zero] at hh
  omega

def grow {n} (U : Space n) (v : V n) : Space n := U ⊔ Submodule.span (ZMod 2) {v}

theorem grow_set {n} (U : Space n) (v : V n) :
    (grow U v : Set (V n)) = (U : Set (V n)) ∪ (fun z => v+z) '' (U : Set (V n)) := by
  ext x
  constructor
  · intro h
    obtain ⟨u,hu,y,hy,rfl⟩ := Submodule.mem_sup.mp h
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hy
    fin_cases c
    · left; change u + (0 : ZMod 2) • v ∈ U; simpa using hu
    · right; exact ⟨u,hu,by change v+u = u+(1 : ZMod 2) • v; simp [add_comm]⟩
  · rintro (h|⟨u,hu,rfl⟩)
    · exact (show U ≤ grow U v from le_sup_left) h
    · exact (grow U v).add_mem ((show Submodule.span (ZMod 2) {v} ≤ grow U v from le_sup_right) (Submodule.subset_span (Set.mem_singleton v))) ((show U ≤ grow U v from le_sup_left) hu)

theorem grow_card {n} (U : Space n) {v : V n} (hv : v ∉ U) :
    Nat.card (grow U v) = 2*Nat.card U := by
  classical
  let S := (U : Set (V n)).toFinset
  have he : ((grow U v : Set (V n))).toFinset = S ∪ S.image (fun z => v+z) := by
    ext x
    simp only [Set.mem_toFinset,Finset.mem_union,Finset.mem_image,S]
    rw [grow_set]
    rfl
  have hd : Disjoint S (S.image (fun z => v+z)) := by
    apply Finset.disjoint_left.mpr
    rintro x hx hh
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hh
    have := U.sub_mem (Set.mem_toFinset.mp hx) (Set.mem_toFinset.mp hy)
    exact hv (by simpa using this)
  have hh := congrArg Finset.card he
  rw [Finset.card_union_of_disjoint hd,Finset.card_image_of_injective _ (add_right_injective v)] at hh
  simp only [S,Set.toFinset_card,← Nat.card_eq_fintype_card] at hh
  rw [two_mul]
  exact hh

theorem count_lt {d n : ℕ} (hd : d ≤ n) :
    (∑ h ∈ Finset.range n, if h < d then 1 else 0) = d := by
  rw [Finset.sum_boole]
  have he : (Finset.range n).filter (fun h => h < d) = Finset.range d := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  simp [he]

theorem wt_le {n} (v : V n) : wt v ≤ n := by
  unfold wt
  simpa only [Fintype.card_fin] using Finset.card_le_univ (Finset.univ.filter (fun i => v i ≠ 0))

def Good {n} (L U : Space n) (v : V n) := U ≤ L ∧ U ≤ layer U (wt v) ∧
  (∀ z ∈ L, z ∉ U → wt v ≤ wt z) ∧ (∀ h, 1 < q U h ↔ h < wt v) ∧
  Trip (price U false) 0 v U

theorem good_start {n} (L : Space n) : Good L ⊥ 0 := by
  have hz : wt (0 : V n) = 0 := by simp [wt]
  have he (h : ℕ) : layer (⊥ : Space n) h = ⊥ := le_bot_iff.mp (layer_le _ _)
  have hq (h : ℕ) : q (⊥ : Space n) h = 1 := by rw [q,he,Nat.div_self Nat.card_pos]
  refine ⟨bot_le,bot_le,by simp [hz],by simp [hq,hz],?_⟩
  simpa [price,hq] using (stay (0 : V n))

theorem good_grow {n} (L U : Space n) (v z : V n) (hg : Good L U v)
    (hz : z ∈ L) (hout : z ∉ U) (hmin : ∀ y ∈ L, y ∉ U → wt z ≤ wt y) :
    Good L (grow U z) z := by
  obtain ⟨hul,hgen,hprev,_,walk⟩ := hg
  have huv : U ≤ grow U z := le_sup_left
  have hzl : grow U z ≤ L := sup_le hul (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hz))
  have hzm : z ∈ grow U z := (show Submodule.span (ZMod 2) {z} ≤ grow U z from le_sup_right) (Submodule.subset_span (Set.mem_singleton z))
  have hw := hprev z hz hout
  have large (h : ℕ) (hh : wt z ≤ h) : layer (grow U z) h = grow U z := by
    apply le_antisymm (layer_le _ _)
    exact sup_le (hgen.trans (layer_mono huv (hw.trans hh)))
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.subset_span ⟨hzm,hh⟩)))
  have low (h : ℕ) (hh : h < wt z) : layer (grow U z) h = layer U h := by
    apply le_antisymm _ (layer_mono huv le_rfl)
    apply Submodule.span_mono
    intro y hy
    refine ⟨?_,hy.2⟩
    by_contra ho
    exact (Nat.not_lt_of_ge ((hmin y (hzl hy.1) ho).trans hy.2)) hh
  have qhi h (hh : wt z ≤ h) : q (grow U z) h = 1 := by rw [q,large _ hh,Nat.div_self Nat.card_pos]
  have qlo h (hh : h < wt z) : q (grow U z) h = 2*q U h := by
    rw [q,low _ hh,grow_card _ hout,Nat.mul_div_assoc _ (divide _ _)]
    rfl
  have oldhi h (hh : wt z ≤ h) : q U h = 1 := by
    have he := le_antisymm (layer_le U h) (hgen.trans (layer_mono le_rfl (hw.trans hh)))
    rw [q,he,Nat.div_self Nat.card_pos]
  have hp : price (grow U z) false = 2*price U false + wt z := by
    simp only [price,Bool.false_eq_true,false_and,ite_false,Finset.mul_sum]
    rw [← count_lt (wt_le z),← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro h _
    by_cases hh : h < wt z
    · rw [qlo _ hh,ite_eq_left hh]
      have := qpos U h
      omega
    · simp [hh,qhi h (by omega),oldhi h (by omega)]
  refine ⟨hzl,(large _ le_rfl).ge,fun y hy ho => hmin y hy (fun h => ho (huv h)),?_,?_⟩
  · intro h
    by_cases hh : h < wt z
    · rw [qlo _ hh]
      have := qpos U h
      omega
    · rw [qhi h (by omega)]
      omega
  · have j := shift_trip v (jump z)
    have r := shift_trip z (rev_trip walk)
    simp only [add_zero,Set.image_empty] at j r
    rw [add_comm v z] at j
    have done := join (join walk j) r
    rw [show price U false+wt z+price U false = price (grow U z) false by omega] at done
    simpa only [Set.union_empty,grow_set] using done


theorem finish_good {n} (L U : Space n) (v : V n) (hg : Good L U v) : ∃ z, Good L L z := by
  classical
  by_cases eq : U = L
  · exact ⟨v,eq ▸ hg⟩
  obtain ⟨y,hy,ho⟩ := IsConcreteLE.exists_of_lt (lt_of_le_of_ne hg.1 eq)
  have ex : ∃ d, ∃ z ∈ L, z ∉ U ∧ wt z = d := ⟨_,y,hy,ho,rfl⟩
  obtain ⟨z,hz,hout,hw⟩ := Nat.find_spec ex
  have hnext := good_grow L U v z hg hz hout (fun a ha hb => hw ▸ Nat.find_min' ex ⟨a,ha,hb,rfl⟩)
  exact finish_good L (grow U z) z hnext
termination_by Nat.card L - Nat.card U
decreasing_by
  have hc := Nat.card_le_card_of_injective (Submodule.inclusion hnext.1) (Submodule.inclusion_injective _)
  rw [grow_card U hout] at hc ⊢
  have := Nat.card_pos (α := U)
  omega

theorem price_back {n} (L : Space n) (v : V n) (hh : ∀ h, 1 < q L h ↔ h < wt v) :
    price L true = price L false + wt v := by
  simp only [price,Bool.false_eq_true,false_and,ite_false,true_and]
  rw [← count_lt (wt_le v),← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro h _
  by_cases hp : h < wt v
  · have hq := (hh h).mpr hp
    simp [hp,hq]
    omega
  · have hq : ¬1 < q L h := fun hh' => hp ((hh h).mp hh')
    simp [hq,hp]

theorem upper {n} (L : Space n) (back : Bool) :
    ∃ v : V n, Trip (price L back) 0 v L ∧ (back = true → v = 0) := by
  obtain ⟨v,_,_,_,hh,walk⟩ := finish_good L ⊥ 0 (good_start L)
  cases back with
  | false => exact ⟨v,walk,by simp⟩
  | true =>
    refine ⟨0,?_,fun _ => rfl⟩
    rw [price_back L v hh]
    simpa using join walk (rev_trip (jump v))

def charge {n} {U : Space n} (c : ℕ → ℕ) (a : U) (xs : List U) : ℕ :=
  match xs with
  | [] => 0
  | b::ys => c (wt (a.val-b.val)) + charge c b ys

def tip {X : Type} (a : X) : List X → X
  | [] => a
  | b::ys => tip b ys

theorem tip_mem {X : Type} (a : X) (xs : List X) : tip a xs ∈ a::xs := by
  induction xs generalizing a with
  | nil => simp [tip]
  | cons b ys ih => exact List.mem_cons_of_mem _ (ih b)

theorem tri_wt {n} (a b c : V n) : wt (a-c) ≤ wt (a-b)+wt (b-c) := by
  apply (Finset.card_le_card _).trans (Finset.card_union_le _ _)
  intro i h
  have hi := (Finset.mem_filter.mp h).2
  by_cases he : (a-b) i = 0
  · apply Finset.mem_union_right
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    change b i - c i ≠ 0
    change a i - b i = 0 at he
    change a i - c i ≠ 0 at hi
    rwa [sub_eq_zero.mp he] at hi
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)

theorem compress {n} (U : Space n) (p : ℕ → V n) (t : ℕ) (h0 : p 0 = 0)
    (unit : ∀ j < t, wt (p (j+1)-p j) = 1) :
    ∃ (a : U) (xs : List U), tip a xs = 0 ∧ (p t ∈ U → a.val = p t) ∧
      charge id a xs + wt (p t-a.val) ≤ t ∧
      ∀ y : U, (∃ j ≤ t, p j = y.val) → y ∈ a::xs := by
  induction t with
  | zero =>
    refine ⟨0,[],rfl,by simp [h0],by simp [charge,h0,wt],?_⟩
    intro y hh
    obtain ⟨j,hj,h⟩ := hh
    have hy : y = 0 := Subtype.ext (by simpa [show j = 0 by omega,h0] using h.symm)
    simp [hy]
  | succ t ih =>
    obtain ⟨a,xs,ht,_,hb,hseen⟩ := ih (fun j hj => unit j (by omega))
    have hh := tri_wt (p (t+1)) (p t) a.val
    rw [unit _ (by omega)] at hh
    by_cases hmem : p (t+1) ∈ U
    · let b : U := ⟨p (t+1),hmem⟩
      refine ⟨b,a::xs,ht,fun _ => rfl,?_,?_⟩
      · simp only [charge,id_eq,b,sub_self,wt,Pi.zero_apply,ne_eq,not_true_eq_false,
          Finset.filter_false,Finset.card_empty,Nat.add_zero] at *
        omega
      · rintro y ⟨j,hj,he⟩
        rcases Nat.eq_or_lt_of_le hj with rfl|hj
        · exact List.mem_cons.mpr (Or.inl (Subtype.ext he.symm))
        · exact List.mem_cons_of_mem _ (hseen _ ⟨j,by omega,he⟩)
    · refine ⟨a,xs,ht,fun h => (hmem h).elim,by omega,?_⟩
      rintro y ⟨j,hj,he⟩
      apply hseen y
      refine ⟨j,?_,he⟩
      by_contra! hn
      have heq : j = t+1 := by omega
      exact hmem (heq ▸ he.symm ▸ y.property)

def long (h d : ℕ) : ℕ := if h < d then 1 else 0

theorem total_charge {n} {U : Space n} (a : U) (xs : List U) :
    (∑ h ∈ Finset.range n, charge (long h) a xs) = charge id a xs := by
  induction xs generalizing a with
  | nil => simp [charge]
  | cons b ys ih =>
    simp only [charge,Finset.sum_add_distrib,ih,id_eq]
    rw [show (∑ h ∈ Finset.range n, long h (wt (a.val-b.val))) = wt (a.val-b.val) from count_lt (wt_le _)]

theorem coset_bound {n} {U : Space n} {X : Type} [DecidableEq X] (f : U → X) (h : ℕ)
    (small : ∀ a b, wt (a.val-b.val) ≤ h → f a = f b) (a : U) (xs : List U) :
    let card := ((a::xs).toFinset.image f).card
    card ≤ charge (long h) a xs + 1 ∧
      (f a = f (tip a xs) → 1 < card → card ≤ charge (long h) a xs) := by
  induction xs generalizing a with
  | nil => simp [charge]
  | cons b ys ih =>
    let S := (b::ys).toFinset.image f
    have hb : f b ∈ S := Finset.mem_image_of_mem _ (by simp)
    have ht : f (tip b ys) ∈ S := Finset.mem_image_of_mem _ (List.mem_toFinset.mpr (tip_mem _ _))
    obtain ⟨h1,h2⟩ := ih b
    change S.card ≤ _ at h1
    change _ → 1 < S.card → S.card ≤ _ at h2
    have hcons : ((a::b::ys).toFinset.image f) = insert (f a) S := by
      rw [List.toFinset_cons,Finset.image_insert]
    simp only [hcons,charge,tip]
    by_cases he : f a = f b
    · rw [Finset.insert_eq_of_mem (he ▸ hb)]
      exact ⟨by omega,fun htip hc => by have := h2 (he ▸ htip) hc; omega⟩
    · have big : h < wt (a.val-b.val) := lt_of_not_ge (fun hh => he (small _ _ hh))
      rw [show long h (wt (a.val-b.val)) = 1 by simp [long,big]]
      have hh := Finset.card_insert_le (f a) S
      refine ⟨by omega,fun heq _ => ?_⟩
      rw [Finset.insert_eq_of_mem (heq ▸ ht)]
      omega


theorem lower {n} (U : Space n) (back : Bool) (p : ℕ → V n) (t : ℕ) (h0 : p 0 = 0)
    (unit : ∀ j < t, wt (p (j+1)-p j) = 1)
    (cover : ∀ v ∈ U, ∃ j ≤ t, p j = v) (closed : back = true → p t = 0) :
    price U back ≤ t := by
  classical
  obtain ⟨a,xs,ht,ha,hb,seen⟩ := compress U p t h0 unit
  have each (h : ℕ) : (if back = true ∧ 1 < q U h then q U h else q U h - 1) ≤
      charge (long h) a xs := by
    let K := (layer U h).comap U.subtype
    let f : U → U ⧸ K := Submodule.Quotient.mk
    let _ := Fintype.ofFinite (U ⧸ K)
    have hq : q U h = Nat.card (U ⧸ K) := by
      apply Nat.div_eq_of_eq_mul_left Nat.card_pos
      have hprod := K.toAddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
      have hK : Nat.card K = Nat.card (layer U h) :=
        Nat.card_congr (Submodule.comapSubtypeEquivOfLe (layer_le U h)).toEquiv
      rw [← hK]
      exact hprod
    have full : ((a::xs).toFinset.image f) = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro z
      obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective K z
      exact Finset.mem_image_of_mem _ (List.mem_toFinset.mpr (seen y (cover _ y.property)))
    have small (a b : U) (hh : wt (a.val-b.val) ≤ h) : f a = f b := by
      apply (Submodule.Quotient.eq K).mpr
      exact Submodule.subset_span ⟨U.sub_mem a.property b.property,hh⟩
    obtain ⟨h1,h2⟩ := coset_bound f h small a xs
    rw [full,Finset.card_univ,Fintype.card_eq_nat_card,← hq] at h1 h2
    split
    next hc =>
      obtain ⟨hc,hc'⟩ := hc
      have he := closed hc
      have ha' : a = 0 := Subtype.ext ((ha (he ▸ U.zero_mem)).trans he)
      exact h2 (congrArg f (ha'.trans ht.symm)) hc'
    next => omega
  have hall := Finset.sum_le_sum (s := Finset.range n) (fun h _ => each h)
  rw [total_charge] at hall
  exact hall.trans (by omega)

theorem solved {n} (L : Space n) (back : Bool) (budget : ℕ) :
    (∃ t : ℕ, ∃ pos : ℕ → V n, t ≤ budget ∧ pos 0 = 0 ∧
    (∀ j < t, wt (pos (j+1)-pos j) = 1) ∧
    (∀ v ∈ L, ∃ j ≤ t, pos j = v) ∧ (back = true → pos t = 0)) ↔ price L back ≤ budget := by
  constructor
  · rintro ⟨t,pos,ht,h0,hs,hc,hb⟩
    exact (lower L back pos t h0 hs hc hb).trans ht
  · intro hb
    obtain ⟨v,⟨pos,h0,ht,hs,hc⟩,hv⟩ := upper L back
    exact ⟨_,pos,hb,h0,hs,hc,fun h => ht.trans (hv h)⟩


abbrev F := ZMod 3

def sign2 (b : ZMod 2) : F := if b = 0 then 1 else -1

theorem sign_add (a b : ZMod 2) : sign2 (a+b) = sign2 a * sign2 b := by
  fin_cases a <;> fin_cases b <;> decide

theorem sign_sq (b : ZMod 2) : sign2 b * sign2 b = 1 := by fin_cases b <;> decide

def dot {n} (u x : V n) : ZMod 2 := ∑ i, u i * x i

def ch {n} (u x : V n) : F := sign2 (dot u x)

theorem ch_add {n} (u v x : V n) : ch (u+v) x = ch u x * ch v x := by
  simp [ch,dot,add_mul,Finset.sum_add_distrib,sign_add]

theorem ch_add_r {n} (u x y : V n) : ch u (x+y) = ch u x * ch u y := by
  simp [ch,dot,mul_add,Finset.sum_add_distrib,sign_add]

theorem ch_zero {n} (x : V n) : ch 0 x = 1 := by simp [ch,dot,sign2]

theorem ch_zero_r {n} (u : V n) : ch u 0 = 1 := by simp [ch,dot,sign2]

def single {n} (i : Fin n) : V n := Pi.single i 1

theorem ch_single {n} (i : Fin n) (x : V n) : ch (single i) x = sign2 (x i) := by
  simp [ch,dot,single,Pi.single_apply,ite_mul]

theorem ch_single_r {n} (v : V n) (i : Fin n) : ch v (single i) = sign2 (v i) := by
  simp [ch,dot,single,Pi.single_apply,mul_ite]

theorem twice {n} (v : V n) : v+v = 0 := by
  funext i
  change v i + v i = 0
  generalize v i = a
  fin_cases a <;> decide

theorem self_neg {n} (v : V n) : -v = v := neg_eq_of_add_eq_zero_left (twice v)

theorem wt_single {n} (i : Fin n) : wt (single i) = 1 := by
  unfold wt
  have h : Finset.univ.filter (fun j => single i j ≠ 0) = {i} := by
    ext j
    by_cases hij : i = j <;> simp_all [single,Pi.single_apply]
  rw [h,Finset.card_singleton]

theorem unit_single {n} {v : V n} (h : wt v = 1) : ∃ i, v = single i := by
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp h
  refine ⟨i,?_⟩
  have hm (j : Fin n) : v j ≠ 0 ↔ j = i := by
    have hh := Finset.ext_iff.mp hi j
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton] using hh
  funext j
  by_cases he : j = i
  · subst j
    have hne := (hm i).mpr rfl
    have hh : v i = 1 := by generalize v i = a at *; fin_cases a <;> trivial
    simp [single,hh]
  · have hh := not_ne_iff.mp (fun h => he ((hm j).mp h))
    simp [single,he,hh]

def pass {n} (L : Space n) (x : V n) := ∀ u ∈ L, dot u x = 0

noncomputable def fail {n} (L : Space n) (x : V n) : F := if pass L x then 0 else 1

theorem card_nz {n} (L : Space n) : (Nat.card L : F) ≠ 0 := by
  rw [Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card,Nat.cast_pow]
  exact pow_ne_zero _ (by decide)

theorem cancel_sign (s : F) (h : s = s * (-1)) : s = 0 := by
  exact (by decide : ∀ a : F, a = a * (-1) → a = 0) s h

theorem sum_ch {n} (L : Space n) (x : V n) :
    ∑ u : L, ch u.val x = if pass L x then (Nat.card L : F) else 0 := by
  classical
  split
  next hp =>
    have hh (u : L) : ch u.val x = 1 := by simp [ch,hp _ u.property,sign2]
    simp [hh,Nat.card_eq_fintype_card]
  next hn =>
    obtain ⟨v,hv,hne⟩ : ∃ v ∈ L, dot v x ≠ 0 := by simpa [pass] using hn
    let z : L := ⟨v,hv⟩
    have hsum := Equiv.sum_comp (Equiv.addRight z) (fun u : L => ch u.val x)
    change ∑ u : L, ch (u.val+v) x = _ at hsum
    simp only [ch_add,← Finset.sum_mul] at hsum
    have hz : ch v x = -1 := by simp [ch,sign2,hne]
    exact cancel_sign _ (hz ▸ hsum.symm)

theorem expansion {n} (L : Space n) (x : V n) :
    fail L x = 1 - (Nat.card L : F)⁻¹ * ∑ u : L, ch u.val x := by
  rw [sum_ch]
  by_cases hp : pass L x
  · simp only [fail,ite_eq_left hp,inv_mul_cancel₀ (card_nz L),sub_self]
  · simp [fail,hp]

theorem orth {n} (u v : V n) :
    ∑ x : V n, ch u x * ch v x = if u = v then (Nat.card (V n) : F) else 0 := by
  classical
  by_cases he : u = v
  · subst v
    simp [ch,sign_sq,Nat.card_eq_fintype_card]
  · have hne : u+v ≠ 0 := by
      intro h
      apply he
      rw [← self_neg v]
      exact eq_neg_of_add_eq_zero_left h
    obtain ⟨i,hi⟩ : ∃ i, (u+v) i ≠ 0 := by
      by_contra! hh
      exact hne (funext hh)
    rw [ite_eq_right he]
    simp only [← ch_add]
    have hsum := Equiv.sum_comp (Equiv.addRight (single i)) (ch (u+v))
    change ∑ x : V n, ch (u+v) (x+single i) = _ at hsum
    simp only [ch_add_r,← Finset.sum_mul,ch_single_r,sign2,ite_eq_right hi] at hsum
    exact cancel_sign _ hsum.symm

def amp {n} (f : V n → F) (u : V n) := ∑ x, f x * ch u x

theorem amp_fail {n} (L : Space n) (u : L) (hu : u.val ≠ 0) : amp (fail L) u.val ≠ 0 := by
  classical
  have hz : ∑ x, ch u.val x = 0 := by simpa [ch_zero,Ne.symm hu] using orth 0 u.val
  have hd : ∑ v : L, (if v.val = u.val then (Nat.card (V n) : F) else 0) = Nat.card (V n) := by
    simp only [← Subtype.ext_iff,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have he : amp (fail L) u.val = -(Nat.card L : F)⁻¹ * Nat.card (V n) := by
    simp only [amp,expansion,sub_mul,one_mul,Finset.sum_sub_distrib,hz,zero_sub,
      mul_assoc,← Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [orth,hd,neg_mul]
  rw [he]
  have hcard : (Nat.card (V n) : F) ≠ 0 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_fun,ZMod.card,Fintype.card_fin,Nat.cast_pow]
    exact pow_ne_zero _ (by decide : (2 : F) ≠ 0)
  exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (card_nz L))) hcard


abbrev Read (n : ℕ) := Fin n × (ZMod 2 → Equiv.Perm F)

def run {n} (L : List (Read n)) (x : V n) (s : F) :=
  L.foldl (fun a g => g.2 (x g.1) a) s

theorem affine_perm (e : Equiv.Perm F) (s : F) : e s = (e 1-e 0)*s+e 0 := by
  have tri : ∀ a b c : F, a ≠ b → a ≠ c → b ≠ c → c = (b-a)*2+a := by decide
  have hh := tri (e 0) (e 1) (e 2) (e.injective.ne (by decide)) (e.injective.ne (by decide))
    (e.injective.ne (by decide))
  fin_cases s
  · change e 0 = _ * 0 + _
    simp
  · change e 1 = _ * 1 + _
    simp
  · exact hh

theorem split_read (g : ZMod 2 → Equiv.Perm F) :
    ∃ (m : Bool) (a b c : F), a ≠ 0 ∧
      ∀ y s, g y s = a*(if m then sign2 y else 1)*s + (b+c*sign2 y) := by
  let slope (i : ZMod 2) := g i 1-g i 0
  have hn (i) : slope i ≠ 0 := sub_ne_zero.mpr ((g i).injective.ne (by decide))
  have both : ∀ a b : F, a ≠ 0 → b ≠ 0 → b = a ∨ b = -a := by decide
  have coeff : ∀ u v : F, ∃ b c : F, b+c*sign2 0 = u ∧ b+c*sign2 1 = v := by decide
  obtain ⟨b,c,h0,h1⟩ := coeff (g 0 0) (g 1 0)
  have off (y : ZMod 2) : b+c*sign2 y = g y 0 := by fin_cases y <;> assumption
  obtain h|h := both _ _ (hn 0) (hn 1)
  · refine ⟨false,slope 0,b,c,hn 0,?_⟩
    intro y s
    rw [affine_perm (g y) s,off]
    change slope y*s+_ = _
    rcases (by decide : ∀ y : ZMod 2, y = 0 ∨ y = 1) y with rfl|rfl <;> simp [h]
  · refine ⟨true,slope 0,b,c,hn 0,?_⟩
    intro y s
    rw [affine_perm (g y) s,off]
    change slope y*s+_ = _
    rcases (by decide : ∀ y : ZMod 2, y = 0 ∨ y = 1) y with rfl|rfl <;> simp [h,sign2]

theorem amp_step {n} (f g : V n → F) (v u w : V n) (B C : F)
    (he : ∀ x, g x = f x + B*ch v x + C*ch w x) (hu : v ≠ u) (hw : w ≠ u) :
    amp g u = amp f u := by
  simp only [amp,he,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,orth,
    ite_eq_right hu,ite_eq_right hw,mul_zero,add_zero]

noncomputable def Mark {n} (L : Space n) (S : Finset (V n)) := S.filter (fun v => v ∈ L)

def Route {n} (L : Space n) (t : ℕ) (v : V n) (S : Finset (V n)) :=
  0 ∈ S ∧ v ∈ S ∧ S.card ≤ t+1 ∧
    ∃ d, d+1 ≤ t+(Mark L S).card ∧ Trip d 0 v (Mark L S : Set (V n))

theorem route_start {n} (L : Space n) : Route L 0 0 {0} := by
  have he : Mark L {0} = {0} := by simp [Mark]
  exact ⟨by simp,by simp,by simp,0,by simp [he],by simpa [he] using (stay (0 : V n))⟩

theorem route_step {n t v S} (L : Space n) (r : Route L t v S) (i : Fin n) (m : Bool) :
    Route L (t+1) (if m then v+single i else v) (insert (v+single i) S) := by
  classical
  let z := v+single i
  obtain ⟨hz,hv,hs,d,hd,hw⟩ := r
  have step : Trip 1 v z {z} := by
    refine ⟨fun j => if j = 0 then v else z,by simp,by simp,?_,?_⟩
    · intro j hj
      have he : j = 0 := by omega
      simp [he,z,wt_single]
    · intro y hy
      exact ⟨1,le_rfl,by simpa using hy.symm⟩
  have hm : Mark L S ⊆ Mark L (insert z S) := Finset.filter_subset_filter _ (Finset.subset_insert _ _)
  have sup : (Mark L (insert z S) : Set (V n)) ⊆ (Mark L S : Set (V n)) ∪ {z} := by
    intro u hu
    obtain ⟨hu,hl⟩ := Finset.mem_filter.mp hu
    rcases Finset.mem_insert.mp hu with rfl|hu
    · exact Or.inr rfl
    · exact Or.inl (Finset.mem_filter.mpr ⟨hu,hl⟩)
  refine ⟨Finset.mem_insert_of_mem hz,by cases m <;> simp [hv],(Finset.card_insert_le _ _).trans (by omega),?_⟩
  cases m with
  | true =>
    exact ⟨d+1,by have hh := Finset.card_le_card hm; dsimp [z] at hh; omega,trip_mono (join hw step) sup⟩
  | false =>
    by_cases hnew : z ∈ L ∧ z ∉ S
    · have hh : Mark L (insert z S) = insert z (Mark L S) := by simp [Mark,Finset.filter_insert,hnew.1]
      have hn : z ∉ Mark L S := fun h => hnew.2 (Finset.mem_filter.mp h).1
      refine ⟨d+1+1,by change _ ≤ _+(Mark L (insert z S)).card; rw [hh,Finset.card_insert_of_notMem hn]; omega,?_⟩
      exact trip_mono (join (join hw step) (rev_trip step)) (fun _ h => Or.inl (sup h))
    · have sub : Mark L (insert z S) ⊆ Mark L S := by
        intro u hu
        obtain ⟨hu,hl⟩ := Finset.mem_filter.mp hu
        rcases Finset.mem_insert.mp hu with rfl|hu
        · exact Finset.mem_filter.mpr ⟨by by_contra h; exact hnew ⟨hl,h⟩,hl⟩
        · exact Finset.mem_filter.mpr ⟨hu,hl⟩
      exact ⟨d,by have hh := Finset.card_le_card hm; dsimp [z] at hh; omega,trip_mono hw sub⟩

theorem normal {n} (L : Space n) (xs : List (Read n)) :
    ∃ (v : V n) (A : F) (S : Finset (V n)), Route L xs.length v S ∧ A ≠ 0 ∧
      (∀ x s, run xs x s = A*ch v x*s + run xs x 0) ∧
      (∀ u ∉ S, amp (fun x => run xs x 0) u = 0) := by
  classical
  induction xs with
  | nil =>
    refine ⟨0,1,{0},route_start L,by decide,?_,?_⟩
    · simp [run,ch_zero]
    · simp [amp,run]
  | cons g xs ih =>
    obtain ⟨v,A,S,hr,hA,hrun,hamp⟩ := ih
    obtain ⟨m,a,b,c,ha,hg⟩ := split_read g.2
    let z := v+single g.1
    let v' := if m then z else v
    have eq0 (x : V n) : run (g::xs) x 0 = run xs x 0 + (A*b)*ch v x + (A*c)*ch z x := by
      change run xs x (g.2 (x g.1) 0) = _
      rw [hrun,hg]
      simp [z,ch_add,ch_single]
      ring
    refine ⟨v',A*a,insert z S,route_step L hr g.1 m,mul_ne_zero hA ha,?_,?_⟩
    · intro x s
      change run xs x (g.2 (x g.1) s) = _
      rw [hrun,hg,eq0]
      cases m <;> simp [v',z,ch_add,ch_single] <;> ring
    · intro u hu
      have hv : v ≠ u := fun h => hu (h ▸ Finset.mem_insert_of_mem hr.2.1)
      have hz : z ≠ u := fun h => hu (h ▸ Finset.mem_insert_self _ _)
      rw [amp_step _ _ _ _ _ _ _ eq0 hv hz]
      exact hamp u (fun h => hu (Finset.mem_insert_of_mem h))

def Works {n} (L : Space n) (t : ℕ) := ∃ (site : Fin t → Fin n) (next : Fin t → ZMod 2 → Equiv.Perm F),
  ∀ x s, (List.finRange t).foldl (fun b j => next j (x (site j)) b) s = s+fail L x

theorem list_works {n} (L : Space n) (t : ℕ) :
    Works L t ↔ ∃ xs : List (Read n), xs.length = t ∧ ∀ x s, run xs x s = s+fail L x := by
  constructor
  · rintro ⟨site,next,hw⟩
    refine ⟨List.ofFn (fun i => (site i,next i)),by simp,?_⟩
    simpa only [run,List.ofFn_eq_map,List.foldl_map] using hw
  · rintro ⟨xs,rfl,hw⟩
    refine ⟨fun i => (xs.get i).1,fun i => (xs.get i).2,?_⟩
    have he : (List.finRange xs.length).map xs.get = xs := by rw [← List.ofFn_eq_map,List.ofFn_get]
    intro x s
    have hh := hw x s
    unfold run at hh
    conv at hh => lhs; arg 3; rw [← he]
    simpa only [List.foldl_map] using hh

theorem read_lower {n} (L : Space n) (t : ℕ) (hw : Works L t) :
    max (Nat.card L-1) (price L true-(Nat.card L-1)) ≤ t := by
  classical
  obtain ⟨xs,rfl,works⟩ := (list_works L _).mp hw
  obtain ⟨v,A,S,route,_,hn,ha⟩ := normal L xs
  have slope (x : V n) : A*ch v x = 1 := by
    have hh := hn x 1
    simp only [works,zero_add,mul_one] at hh
    exact add_right_cancel hh.symm
  have hA : A = 1 := by simpa [ch_zero_r] using slope 0
  have hv : v = 0 := by
    funext i
    have hh := slope (single i)
    rw [ch_single_r,hA,one_mul] at hh
    change v i = 0
    by_contra he
    rw [show sign2 (v i) = -1 by simp [sign2,he]] at hh
    exact (by decide : (-1 : F) ≠ 1) hh
  have eqf : (fun x => run xs x 0) = fail L := funext (fun x => by simp [works])
  have cover (u : V n) (hu : u ∈ L) : u ∈ S := by
    by_cases hz : u = 0
    · simpa [hz] using route.1
    · by_contra h
      exact amp_fail L ⟨u,hu⟩ hz (eqf ▸ ha u h)
  have marked : Mark L S = (L : Set (V n)).toFinset := by
    ext u
    simp only [Mark,Finset.mem_filter,Set.mem_toFinset]
    exact ⟨And.right,fun h => ⟨cover _ h,h⟩⟩
  have hcard : (Mark L S).card = Nat.card L := by
    rw [marked,Set.toFinset_card,← Nat.card_eq_fintype_card]
    rfl
  have h1 := Finset.card_filter_le S (fun u => u ∈ L)
  change (Mark L S).card ≤ _ at h1
  obtain ⟨_,_,hsize,d,hd,walk⟩ := route
  rw [marked,Set.coe_toFinset,hv] at walk
  obtain ⟨p,p0,pt,ps,pc⟩ := walk
  have h2 := lower L true p d p0 ps pc (fun _ => pt)
  rw [hcard] at h1 hd
  have := Nat.card_pos (α := L)
  omega

def act (a b : F) (h : a ≠ 0) : Equiv.Perm F := (Equiv.mulLeft₀ a h).trans (Equiv.addRight b)

theorem sign_ne (y : ZMod 2) : sign2 y ≠ 0 := by fin_cases y <;> decide

theorem compile_path {n} (p : ℕ → V n) (hp : p 0 = 0) (t : ℕ)
    (unit : ∀ j < t, wt (p (j+1)-p j) = 1) (d : ℕ → F) :
    ∃ xs : List (Read n), xs.length = t ∧ ∀ x s, run xs x s =
      ch (p t) x*s + ∑ j ∈ Finset.range t, d j*ch (p j) x := by
  induction t with
  | zero => exact ⟨[],rfl,by simp [run,hp,ch_zero]⟩
  | succ t ih =>
    obtain ⟨xs,hlen,hxs⟩ := ih (fun j hj => unit j (by omega))
    obtain ⟨i,hi⟩ := unit_single (unit t (by omega))
    have he : p (t+1) = p t + single i := by rw [← hi]; abel
    let g : Read n := (i,fun y => act (sign2 y) (d t) (sign_ne y))
    refine ⟨g::xs,by simp [hlen],?_⟩
    intro x s
    change run xs x (sign2 (x i)*s + d t) = _
    rw [hxs,Finset.sum_range_succ,he,ch_add,ch_single]
    ring

theorem cost_back {n} (L : Space n) : price L true =
    ∑ h ∈ Finset.range n, if 1 < q L h then q L h else 0 := by
  unfold price
  apply Finset.sum_congr rfl
  intro h _
  simp only [true_and]
  split <;> omega

theorem read_upper {n} (L : Space n) : Works L (price L true) := by
  classical
  let t := price L true
  obtain ⟨v,⟨p,p0,pt,unit,cover⟩,hv⟩ := upper L true
  have pend : p t = 0 := pt.trans (hv rfl)
  change ∀ z ∈ L, ∃ j ≤ t, p j = z at cover
  apply (list_works L t).mpr
  by_cases ht : t = 0
  · refine ⟨[],ht.symm,?_⟩
    intro x s
    have hp : pass L x := by
      intro u hu
      obtain ⟨j,hj,h⟩ := cover u hu
      have hu0 : u = 0 := h.symm.trans (by rw [show j = 0 by omega,p0])
      simp [hu0,dot]
    simp [run,fail,hp]
  have slots (u : L) : ∃ j < t, p j = u.val := by
    obtain ⟨j,hj,he⟩ := cover u.val u.property
    rcases lt_or_eq_of_le hj with hj|rfl
    · exact ⟨j,hj,he⟩
    · exact ⟨0,by omega,p0.trans (pend.symm.trans he)⟩
  choose slot hslot heq using slots
  let d (j : ℕ) : F := (if j = 0 then 1 else 0) -
    (Nat.card L : F)⁻¹ * ∑ u : L, if j = slot u then 1 else 0
  obtain ⟨xs,hlen,hxs⟩ := compile_path p p0 t unit d
  refine ⟨xs,hlen,?_⟩
  intro x s
  rw [hxs,pend,ch_zero,one_mul,expansion]
  congr 1
  simp only [d,sub_mul,ite_mul,one_mul,zero_mul,Finset.sum_sub_distrib,Finset.sum_ite_eq',
    Finset.mem_range,ite_eq_left (show 0 < t by omega),p0,ch_zero,mul_assoc,← Finset.mul_sum]
  congr 2
  simp only [Finset.sum_mul,ite_mul,one_mul,zero_mul]
  rw [Finset.sum_comm]
  simp [hslot,heq]



abbrev Site (d m : ℕ) := V d × Fin m

def enc {d m n} (e : Fin n ≃ Site d m) : V d →ₗ[ZMod 2] V n where
  toFun v i := dot v (e i).1
  map_add' u v := by funext i; simp [dot,add_mul,Finset.sum_add_distrib]
  map_smul' c v := by funext i; simp [dot,Finset.mul_sum,mul_assoc]

theorem dot_single_r {n} (v : V n) (i : Fin n) : dot v (single i) = v i := by
  simp [dot,single,Pi.single_apply,mul_ite]

theorem dot_single {n} (i : Fin n) (v : V n) : dot (single i) v = v i := by
  simp [dot,single,Pi.single_apply,ite_mul]

theorem enc_inj {d m n} (e : Fin n ≃ Site d m) (hm : 0 < m) : Function.Injective (enc e) := by
  intro a b h
  funext j
  have hh := congrFun h (e.symm (single j,⟨0,hm⟩))
  simpa [enc,dot_single_r] using hh

theorem space_card {d m n} (e : Fin n ≃ Site d m) (hm : 0 < m) :
    Nat.card (LinearMap.range (enc e)) = 2^d := by
  rw [← Nat.card_congr (LinearEquiv.ofInjective (enc e) (enc_inj e hm)).toEquiv]
  simp [Nat.card_eq_fintype_card,ZMod.card]

theorem add_one_zero {a : ZMod 2} : a+1 = 0 ↔ a ≠ 0 := by
  exact (by decide : ∀ a : ZMod 2, a+1 = 0 ↔ a ≠ 0) a

theorem pop {n} (v : V n) (i : Fin n) (hi : v i ≠ 0) : wt (v+single i)+1 = wt v := by
  classical
  let S := Finset.univ.filter (fun j => v j ≠ 0)
  have he : Finset.univ.filter (fun j => (v+single i) j ≠ 0) = S.erase i := by
    ext j
    by_cases hj : j = i
    · subst j
      constructor
      · intro h
        exact ((Finset.mem_filter.mp h).2 (by change v i + single i i = 0; simpa [single] using add_one_zero.mpr hi)).elim
      · intro h
        exact (Finset.notMem_erase _ _ h).elim
    · simp [S,single,Pi.single_apply,hj]
  have hh := Finset.card_erase_add_one (show i ∈ S from Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
  unfold wt
  rw [he]
  exact hh

theorem half_bits {d} (v : V d) (hv : v ≠ 0) :
    (Finset.univ.filter (fun a : V d => dot v a ≠ 0)).card = 2^(d-1) := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by by_contra! h; exact hv (funext h)
  let S := Finset.univ.filter (fun a : V d => dot v a ≠ 0)
  let z := single i
  have h1 : v i = 1 := (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ hi
  have dot_shift (a : V d) : dot v (a+z) = dot v a + 1 := by
    simp [dot,Pi.add_apply,mul_add,Finset.sum_add_distrib,z,single,Pi.single_apply,mul_ite,h1]
  have he : S.image (fun a => a+z) = Sᶜ := by
    ext a
    simp only [Finset.mem_compl,Finset.mem_image]
    constructor
    · rintro ⟨b,hb,rfl⟩
      have hn := (Finset.mem_filter.mp hb).2
      simp [S,dot_shift,add_one_zero.mpr hn]
    · intro ha
      have hh : dot v a = 0 := by simpa [S] using ha
      refine ⟨a+z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [dot_shift,hh]⟩,?_⟩
      simp [add_assoc,twice]
  have hc := congrArg Finset.card he
  rw [Finset.card_image_of_injective _ (add_left_injective z),Finset.card_compl] at hc
  have total : Fintype.card (V d) = 2^d := by simp [ZMod.card]
  rw [total] at hc
  have hle := (Finset.card_le_univ S).trans total.le
  have hd := i.isLt
  have hp : 2^d = 2^(d-1)*2 := by nth_rw 1 [show d = (d-1)+1 by omega]; rw [pow_succ]
  rw [hp] at hc hle
  change S.card = _
  omega

theorem enc_wt {d m n} (e : Fin n ≃ Site d m) (v : V d) (hv : v ≠ 0) :
    wt (enc e v) = m*2^(d-1) := by
  classical
  have he := Equiv.sum_comp e (fun a : Site d m => if dot v a.1 ≠ 0 then (1 : ℕ) else 0)
  have hh : (∑ i, if dot v (e i).1 ≠ 0 then 1 else 0) = wt (enc e v) :=
    Finset.sum_boole (R := ℕ) (fun i => dot v (e i).1 ≠ 0) Finset.univ
  rw [← hh]
  rw [he,Fintype.sum_prod_type]
  change (∑ a : V d, ∑ _ : Fin m, if dot v a ≠ 0 then 1 else 0) = _
  rw [Finset.sum_comm]
  have hh2 : (∑ a : V d, if dot v a ≠ 0 then (1 : ℕ) else 0) = 2^(d-1) :=
    (Finset.sum_boole (R := ℕ) _ _).trans (half_bits v hv)
  simp only [hh2,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]

theorem meet_bits {d} (v w : V d) (hv : v ≠ 0) (hw : w ≠ 0) :
    ∃ a, dot v a ≠ 0 ∧ dot w a ≠ 0 := by
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by by_contra! h; exact hv (funext h)
  obtain ⟨j,hj⟩ : ∃ j, w j ≠ 0 := by by_contra! h; exact hw (funext h)
  by_cases hm : w i = 0
  · by_cases hn : v j = 0
    · have add (u : V d) : dot u (single i+single j) = u i+u j := by
        unfold dot
        simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
        exact congrArg₂ (·+·) (dot_single_r u i) (dot_single_r u j)
      exact ⟨single i+single j,by simpa only [add,hn,add_zero] using hi,by simpa only [add,hm,zero_add] using hj⟩
    · exact ⟨single j,by simpa [dot_single_r] using hn,by simpa [dot_single_r] using hj⟩
  · exact ⟨single i,by simpa [dot_single_r] using hi,by simpa [dot_single_r] using hm⟩

theorem simple_tour {d m n} (e : Fin n ≃ Site d m) (hd : 0 < d) (hm : 0 < m) :
    price (LinearMap.range (enc e)) true = 2^d*(m*2^(d-1)) := by
  classical
  let L := LinearMap.range (enc e)
  let w := m*2^(d-1)
  have hcard : Nat.card L = 2^d := space_card e hm
  have flat (u : V n) (hu : u ∈ L) (hn : u ≠ 0) : wt u = w := by
    obtain ⟨v,rfl⟩ := hu
    exact enc_wt e v (fun h => hn (by simp [h]))
  have cut h (hh : h < w) : layer L h = ⊥ := by
    apply le_bot_iff.mp
    apply Submodule.span_le.mpr
    intro u hu
    by_contra ho
    have hn : u ≠ 0 := fun he => ho (by simp [he])
    have hh' := flat _ hu.1 hn
    have := hu.2
    omega
  have full h (hh : w ≤ h) : layer L h = L := by
    apply le_antisymm (layer_le _ _) _
    intro u hu
    by_cases hz : u = 0
    · simp [hz]
    · exact Submodule.subset_span ⟨hu,(flat _ hu hz).le.trans hh⟩
  have hw : w ≤ n := by
    have hi : single (⟨0,hd⟩ : Fin d) ≠ 0 := by intro h; have := congrFun h ⟨0,hd⟩; simp [single] at this
    unfold w
    rw [← enc_wt e _ hi]
    exact wt_le _
  rw [cost_back]
  change (∑ h ∈ Finset.range n, if 1 < q L h then q L h else 0) = _
  calc
    _ = ∑ h ∈ Finset.range n, 2^d * (if h < w then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro h _
      by_cases hh : h < w
      · have he : q L h = 2^d := by rw [q,cut h hh,hcard]; simp
        have large : 1 < 2^d := Nat.one_lt_pow (by omega) (by decide)
        simp [hh,he,large]
      · have he : q L h = 1 := by rw [q,full h (by omega),Nat.div_self Nat.card_pos]
        simp [hh,he]
    _ = _ := by rw [← Finset.mul_sum,count_lt hw]


theorem signs {n} (v : V n) : ∃ xs : List (Read n), xs.length = wt v ∧ ∀ x s, run xs x s = ch v x*s := by
  obtain ⟨p,h0,ht,hu,_⟩ := jump v
  obtain ⟨xs,hlen,hh⟩ := compile_path p h0 (wt v) hu (fun _ => 0)
  exact ⟨xs,hlen,by simpa [ht] using hh⟩

theorem run_app {n} (a b : List (Read n)) (x : V n) (s : F) : run (a++b) x s = run b x (run a x s) := by
  simp [run,List.foldl_append]

theorem const_shift {n} (xs : List (Read n)) (hh : xs ≠ []) (c : F) :
    ∃ ys : List (Read n), ys.length = xs.length ∧ ∀ x s, run ys x s = run xs x (s+c) := by
  cases xs with
  | nil => contradiction
  | cons g xs =>
    exact ⟨(g.1,fun y => (Equiv.addRight c).trans (g.2 y))::xs,rfl,fun _ _ => rfl⟩

def proxy {n} (M : ℕ) (p : ℕ → V n) (s : ℕ → Fin n) (j : ℕ) :=
  if 0 < j ∧ j < M then p j+single (s j) else p j

theorem dist_proxy {n M} (w : ℕ) (p : ℕ → V n) (s : ℕ → Fin n)
    (edge : ∀ j < M, wt (p (j+1)-p j) = w)
    (touch : ∀ j, 0 < j → j < M →
      (p j-p (j-1)) (s j) ≠ 0 ∧ (p (j+1)-p j) (s j) ≠ 0)
    (apart : ∀ j, 0 < j → j+1 < M → s j ≠ s (j+1)) (j : ℕ) (hj : j < M) :
    wt (proxy M p s (j+1)-proxy M p s j) + (if 0 < j then 1 else 0) +
      (if j+1 < M then 1 else 0) = w := by
  let D := p (j+1)-p j
  have hd : wt D = w := edge _ hj
  by_cases hl : 0 < j <;> by_cases hr : j+1 < M
  · have h1 := pop D (s j) (touch j hl hj).2
    have h2 : (D+single (s j)) (s (j+1)) ≠ 0 := by
      have hh := (touch (j+1) (by omega) hr).1
      simpa [D,single,Ne.symm (apart _ hl hr)] using hh
    have h3 := pop _ _ h2
    have he : proxy M p s (j+1)-proxy M p s j = (D+single (s j))+single (s (j+1)) := by
      simp [proxy,hl,hr,hj,D,sub_eq_add_neg,self_neg,add_comm,add_left_comm]
    rw [he,ite_eq_left hl,ite_eq_left hr]
    omega
  · have h1 := pop D (s j) (touch j hl hj).2
    have he : proxy M p s (j+1)-proxy M p s j = D+single (s j) := by
      simp [proxy,hl,hr,hj,D,sub_eq_add_neg,self_neg,add_comm,add_left_comm]
    simp only [he,ite_eq_left hl,ite_eq_right hr,Nat.add_zero]
    omega
  · have h1 := pop D (s (j+1)) (by simpa [D] using (touch (j+1) (by omega) hr).1)
    have he : proxy M p s (j+1)-proxy M p s j = D+single (s (j+1)) := by
      simp [proxy,hl,hr,D,sub_eq_add_neg,self_neg,add_comm,add_left_comm]
    simp only [he,ite_eq_right hl,ite_eq_left hr,Nat.add_zero]
    omega
  · simpa [proxy,hl,hr] using hd

theorem spliced {n M} (w : ℕ) (p : ℕ → V n) (s : ℕ → Fin n) (c : F) (h0 : p 0 = 0)
    (edge : ∀ j < M, wt (p (j+1)-p j) = w)
    (touch : ∀ j, 0 < j → j < M →
      (p j-p (j-1)) (s j) ≠ 0 ∧ (p (j+1)-p j) (s j) ≠ 0)
    (apart : ∀ j, 0 < j → j+1 < M → s j ≠ s (j+1)) (k : ℕ) (hk : k ≤ M) :
    ∃ xs : List (Read n), xs.length + min k (M-1) = k*w ∧
      ∀ x b, run xs x b = ch (proxy M p s k) x*b +
        ∑ j ∈ Finset.range k, if 0 < j then c*ch (p j) x else 0 := by
  induction k with
  | zero => exact ⟨[],by simp,by simp [proxy,h0,ch_zero,run]⟩
  | succ k ih =>
    obtain ⟨xs,hlen,hxs⟩ := ih (by omega)
    let v := proxy M p s k
    let z := proxy M p s (k+1)
    have hvz : v+(z-v) = z := by abel
    obtain ⟨ys,hy,hy'⟩ := signs (z-v)
    have dist := dist_proxy w p s edge touch apart k (by omega)
    change wt (z-v) + _ + _ = w at dist
    by_cases h : 0 < k
    · let g : Read n := (s k,fun y => Equiv.addRight (c*sign2 y))
      have vk : v+single (s k) = p k := by simp [v,proxy,h,show k<M by omega,add_assoc,twice]
      refine ⟨ys++g::xs,?_,?_⟩
      · simp only [List.length_append,List.length_cons,hy,Nat.succ_mul]
        split_ifs at dist <;> omega
      · intro x b
        rw [run_app,hy']
        change run xs x (ch (z-v) x*b+c*sign2 (x (s k))) = _
        rw [hxs,Finset.sum_range_succ,ite_eq_left h]
        change ch v x * _ + _ = ch z x*b + _
        have hch := ch_add v (z-v) x
        rw [hvz] at hch
        have hc := ch_add v (single (s k)) x
        rw [vk,ch_single] at hc
        rw [hch,hc]
        ring
    · refine ⟨ys++xs,?_,?_⟩
      · simp only [List.length_append,hy,Nat.succ_mul]
        split_ifs at dist <;> omega
      · intro x b
        rw [run_app,hy',hxs,Finset.sum_range_succ,ite_eq_right h,add_zero]
        change ch v x * _ + _ = ch z x*b + _
        have hch := ch_add v (z-v) x
        rw [hvz] at hch
        rw [hch]
        ring

theorem exact_prog {d m n} (e : Fin n ≃ Site d m) (hd : 2 ≤ d) (hm : 2 ≤ m) :
    ∃ t, t ≤ 2^d*(m*2^(d-1))-(2^d-1) ∧ Works (LinearMap.range (enc e)) t := by
  classical
  let M := 2^d
  let w := m*2^(d-1)
  let L := LinearMap.range (enc e)
  have hM : 1 < M := Nat.one_lt_pow (by omega) (by decide)
  let zeroI : Fin M := ⟨0,by omega⟩
  let E : Fin M ≃ V d := (Fintype.equivFinOfCardEq (by simp [M,ZMod.card])).symm
  let ord := E.trans (Equiv.swap (E zeroI) 0)
  have ord0 : ord zeroI = 0 := by simp [ord]
  let raw (j : ℕ) := ord ⟨j % M,Nat.mod_lt _ (by omega)⟩
  let p (j : ℕ) := enc e (raw j)
  have r0 : raw 0 = 0 := by apply Eq.trans _ ord0; apply congrArg ord; apply Fin.ext; exact Nat.zero_mod M
  have rM : raw M = 0 := by apply Eq.trans _ ord0; apply congrArg ord; apply Fin.ext; exact Nat.mod_self M
  have p0 : p 0 = 0 := by simp [p,r0]
  have pM : p M = 0 := by simp [p,rM]
  have ne (j : ℕ) (hj : j < M) : raw (j+1)-raw j ≠ 0 := by
    intro he
    have hh := congrArg Fin.val (ord.injective (sub_eq_zero.mp he))
    change (j+1) % M = j % M at hh
    rw [Nat.mod_eq_of_lt hj] at hh
    by_cases h : j+1 < M
    · rw [Nat.mod_eq_of_lt h] at hh
      omega
    · rw [show j+1 = M by omega,Nat.mod_self] at hh
      omega
  have edge (j) (hj : j < M) : wt (p (j+1)-p j) = w := by
    change wt (enc e _ - enc e _) = _
    rw [← map_sub]
    exact enc_wt e _ (ne _ hj)
  let rep (j : ℕ) : Fin m := ⟨j % 2,by omega⟩
  have tags (j : ℕ) : ∃ i : Fin n, (e i).2 = rep j ∧ (0 < j → j < M →
      (p j-p (j-1)) i ≠ 0 ∧ (p (j+1)-p j) i ≠ 0) := by
    by_cases h : 0 < j ∧ j < M
    · have hprev := ne (j-1) (by omega)
      rw [show j-1+1 = j by omega] at hprev
      obtain ⟨a,ha,hb⟩ := meet_bits _ _ hprev (ne j h.2)
      refine ⟨e.symm (a,rep j),by simp,fun _ _ => ?_⟩
      change (enc e _-enc e _) _ ≠ 0 ∧ (enc e _-enc e _) _ ≠ 0
      rw [← map_sub (enc e) (raw j) (raw (j-1)),← map_sub (enc e) (raw (j+1)) (raw j)]
      simpa [enc] using And.intro ha hb
    · exact ⟨e.symm (0,rep j),by simp,fun hj hm => (h ⟨hj,hm⟩).elim⟩
  choose s hs using tags
  have apart (j) (_ : 0 < j) (_ : j+1 < M) : s j ≠ s (j+1) := by
    intro he
    have hh := (hs j).1.symm.trans ((congrArg (fun i => (e i).2) he).trans (hs (j+1)).1)
    have hv := congrArg Fin.val hh
    change j % 2 = (j+1) % 2 at hv
    omega
  let c : F := -(Nat.card L : F)⁻¹
  obtain ⟨xs,hlen,hxs⟩ := spliced w p s c p0 edge (fun j => (hs j).2) apart M le_rfl
  rw [Nat.min_eq_right (by omega)] at hlen
  have hw : 2 ≤ w := by
    have hpos := Nat.two_pow_pos (d-1)
    dsimp [w]
    nlinarith only [hm,hpos,Nat.mul_le_mul hm hpos]
  have hxsne : xs ≠ [] := by
    rintro rfl
    simp only [List.length_nil,zero_add] at hlen
    nlinarith [Nat.mul_le_mul_left M hw,Nat.sub_le M 1]
  obtain ⟨ys,hy,runy⟩ := const_shift xs hxsne (1+c)
  refine ⟨ys.length,by change ys.length ≤ M*w-(M-1); omega,(list_works L _).mpr ⟨ys,rfl,?_⟩⟩
  intro x b
  let EL : Fin M ≃ L := ord.trans (LinearEquiv.ofInjective (enc e) (enc_inj e (by omega))).toEquiv
  have sum1 : ∑ j ∈ Finset.range M, ch (p j) x = ∑ u : L, ch u.val x := by
    rw [← Fin.sum_univ_eq_sum_range]
    have h := Equiv.sum_comp EL (fun u : L => ch u.val x)
    convert h using 1
    apply Finset.sum_congr rfl
    intro i _
    simp [p,raw,Nat.mod_eq_of_lt i.isLt,EL]
  have sum2 : (∑ j ∈ Finset.range M, if 0 < j then c*ch (p j) x else 0) =
      c * ∑ u : L, ch u.val x - c := by
    rw [← sum1,Finset.mul_sum]
    have pt (j : ℕ) : (if 0 < j then c*ch (p j) x else 0) =
        c*ch (p j) x - (if j = 0 then c else 0) := by
      by_cases he : j = 0
      · simp [he,p0,ch_zero]
      · simp [he,show 0 < j by omega]
    simp only [pt,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_range,ite_eq_left (show 0 < M by omega)]
  change run ys x b = b + fail L x
  rw [runy,hxs,sum2,expansion]
  simp only [proxy,lt_irrefl,and_false,ite_false,pM,ch_zero,one_mul,c]
  ring_nf
  congr!

def testSite {d m} (x : Site d m → ZMod 2) :=
  ∀ j : Fin d, (∑ a : Site d m, a.1 j*x a) = 0

theorem enc_pass {d m n} (e : Fin n ≃ Site d m) (x : Site d m → ZMod 2) :
    pass (LinearMap.range (enc e)) (fun i => x (e i)) ↔ testSite x := by
  classical
  have hd (v : V d) : dot (enc e v) (fun i => x (e i)) =
      ∑ j, v j * ∑ a : Site d m, a.1 j * x a := by
    unfold dot enc
    simp only [LinearMap.coe_mk,AddHom.coe_mk,dot,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.mul_sum]
    exact congrArg _ (Equiv.sum_comp e (fun a : Site d m => a.1 j*x a))
  constructor
  · intro h j
    have hh := h _ ⟨single j,rfl⟩
    rw [hd] at hh
    simpa [single,Pi.single_apply,ite_mul] using hh
  · rintro h _ ⟨v,rfl⟩
    rw [hd]
    unfold testSite at h
    simp [h]

def siteWork (d m t : ℕ) := ∃ (atSite : Fin t → Site d m) (next : Fin t → ZMod 2 → Equiv.Perm F),
  ∀ (x : Site d m → ZMod 2) (s : F),
    (List.finRange t).foldl (fun b j => next j (x (atSite j)) b) s = s+(if testSite x then 0 else 1)

theorem transfer {d m n} (e : Fin n ≃ Site d m) (t : ℕ) :
    Works (LinearMap.range (enc e)) t ↔ siteWork d m t := by
  classical
  constructor
  · rintro ⟨site,next,h⟩
    refine ⟨e ∘ site,next,?_⟩
    intro x s
    simpa only [Function.comp_apply,fail,enc_pass] using h (fun i => x (e i)) s
  · rintro ⟨site,next,h⟩
    refine ⟨e.symm ∘ site,next,?_⟩
    intro x s
    let y := fun a => x (e.symm a)
    have hp := enc_pass e y
    have he : (fun i => y (e i)) = x := by simp [y]
    rw [he] at hp
    simpa only [Function.comp_apply,y,fail,hp] using h y s

theorem exact_cost (d m : ℕ) (hd : 2 ≤ d) (hm : 2 ≤ m) (budget : ℕ) :
    (∃ t ≤ budget, siteWork d m t) ↔ 2^d*(m*2^(d-1))-(2^d-1) ≤ budget := by
  let e := (Fintype.equivFin (Site d m)).symm
  constructor
  · rintro ⟨t,ht,h⟩
    have hh := read_lower _ t ((transfer e t).mpr h)
    rw [simple_tour e (by omega) (by omega),space_card e (by omega)] at hh
    omega
  · intro h
    obtain ⟨t,ht,hw⟩ := exact_prog e hd hm
    exact ⟨t,ht.trans h,(transfer e t).mp hw⟩

theorem construct :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (d m : Nat), 2 ≤ d → 2 ≤ m →
  let Site := (Fin d → ZMod 2) × Fin m
  let pass := fun (x : Site → ZMod 2) =>
    ∀ j : Fin d, (∑ a : Site, a.1 j * x a) = 0
  ∀ budget : Nat,
    (∃ (t : Nat) (atSite : Fin t → Site)
        (next : Fin t → ZMod 2 → Equiv.Perm (ZMod 3)),
      t ≤ budget ∧ ∀ (x : Site → ZMod 2) (s : ZMod 3),
        (List.finRange t).foldl (fun b j => next j (x (atSite j)) b) s =
          s + (if pass x then 0 else 1)) ↔
      2^d * (m * 2^(d-1)) - (2^d - 1) ≤ budget := by
  classical
  intro d m hd hm
  dsimp only
  intro budget
  have hh := exact_cost d m hd hm budget
  constructor
  · rintro ⟨t,atSite,next,ht,hw⟩
    apply hh.mp
    refine ⟨t,ht,atSite,next,?_⟩
    intro x s
    specialize hw x s
    unfold testSite
    rw [hw]
    apply congrArg (s+·)
    congr!
  · intro h
    obtain ⟨t,ht,atSite,next,hw⟩ := hh.mpr h
    refine ⟨t,atSite,next,ht,?_⟩
    intro x s
    specialize hw x s
    unfold testSite at hw
    rw [hw]
    apply congrArg (s+·)
    congr!

end PEqualNP.Outside.L_lib_3175_aux

theorem PEqualNP.Outside.L_lib_3175 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (d m : Nat), 2 ≤ d → 2 ≤ m →
  let Site := (Fin d → ZMod 2) × Fin m
  let pass := fun (x : Site → ZMod 2) =>
    ∀ j : Fin d, (∑ a : Site, a.1 j * x a) = 0
  ∀ budget : Nat,
    (∃ (t : Nat) (atSite : Fin t → Site)
        (next : Fin t → ZMod 2 → Equiv.Perm (ZMod 3)),
      t ≤ budget ∧ ∀ (x : Site → ZMod 2) (s : ZMod 3),
        (List.finRange t).foldl (fun b j => next j (x (atSite j)) b) s =
          s + (if pass x then 0 else 1)) ↔
      2^d * (m * 2^(d-1)) - (2^d - 1) ≤ budget := by
  exact PEqualNP.Outside.L_lib_3175_aux.construct
