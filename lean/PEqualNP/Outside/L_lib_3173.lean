import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3173_aux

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

theorem construct :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n : Nat) (L : Submodule (ZMod 2) (Fin n → ZMod 2)),
  let V := Fin n → ZMod 2
  let weight := fun (v : V) =>
    ((Finset.univ : Finset (Fin n)).filter (fun i => v i ≠ 0)).card
  let indexAt := fun h : Nat =>
    let H := Submodule.span (ZMod 2) {v : V | v ∈ L ∧ weight v ≤ h}
    Nat.card L / Nat.card H
  ∀ (back : Bool) (budget : Nat),
    let price := ∑ h ∈ Finset.range n,
      let q := indexAt h
      if back = true ∧ 1 < q then q else q - 1
    (∃ (t : Nat) (pos : Nat → V), t ≤ budget ∧ pos 0 = 0 ∧
      (∀ j < t, weight (pos (j+1) - pos j) = 1) ∧
      (∀ v ∈ L, ∃ j ≤ t, pos j = v) ∧ (back = true → pos t = 0)) ↔
      price ≤ budget := by
  classical
  intro n L
  dsimp only
  intro back budget
  have hh := solved L back budget
  unfold price q layer wt at hh
  convert! hh using 1 <;> congr!

end PEqualNP.Outside.L_lib_3173_aux

theorem PEqualNP.Outside.L_lib_3173 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n : Nat) (L : Submodule (ZMod 2) (Fin n → ZMod 2)),
  let V := Fin n → ZMod 2
  let weight := fun (v : V) =>
    ((Finset.univ : Finset (Fin n)).filter (fun i => v i ≠ 0)).card
  let indexAt := fun h : Nat =>
    let H := Submodule.span (ZMod 2) {v : V | v ∈ L ∧ weight v ≤ h}
    Nat.card L / Nat.card H
  ∀ (back : Bool) (budget : Nat),
    let price := ∑ h ∈ Finset.range n,
      let q := indexAt h
      if back = true ∧ 1 < q then q else q - 1
    (∃ (t : Nat) (pos : Nat → V), t ≤ budget ∧ pos 0 = 0 ∧
      (∀ j < t, weight (pos (j+1) - pos j) = 1) ∧
      (∀ v ∈ L, ∃ j ≤ t, pos j = v) ∧ (back = true → pos t = 0)) ↔
      price ≤ budget := by
  exact PEqualNP.Outside.L_lib_3173_aux.construct
