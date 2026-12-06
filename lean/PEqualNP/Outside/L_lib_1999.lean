import PEqualNP.Defs
import Mathlib.Data.Fin.Tuple.Sort

namespace PEqualNP.Outside.L_lib_1999_aux

open Finset

abbrev O (k : ℕ) := Equiv.Perm (Fin k)
abbrev T (k n : ℕ) := Fin n → Finset (Fin k)
abbrev S (k n : ℕ) := Fin n → Fin (k+1)

def view {k n} (π : O k) (s : S k n) : T k n := fun i => univ.filter (fun x => (π x).val < (s i).val)

def valid (k n : ℕ) := univ.biUnion (fun π : O k => univ.image (view (n := n) π))

def Wd (n j : ℕ) := univ.filter (fun w : Fin n → Fin (j+2) => ∀ h : Fin j, ∃ i, (w i).val = h.val)

def On (k j : ℕ) := univ.filter (fun f : Fin k → Fin (j+1) => Function.Surjective f)

abbrev Code (k n : ℕ) := (j : Fin k) × (Wd n j.val × On k j.val)

def cut {k j} (f : Fin k → Fin (j+1)) (h : Fin j) := univ.filter (fun x => (f x).val ≤ h.val)

def read {k j} (f : Fin k → Fin (j+1)) (v : Fin (j+2)) : Finset (Fin k) :=
  if h : v.val < j then cut f ⟨v.val,h⟩ else if v.val = j then ∅ else univ

def decode {k n} (c : Code k n) : T k n := fun i => read c.2.2.val (c.2.1.val i)

def middle {k n} (t : T k n) := ((univ.image t).erase ∅).erase univ

theorem cutNe {k j} {f : Fin k → Fin (j+1)} (hf : Function.Surjective f) (h : Fin j) :
    cut f h ≠ ∅ ∧ cut f h ≠ univ := by
  obtain ⟨x,hx⟩ := hf 0
  obtain ⟨y,hy⟩ := hf (Fin.last j)
  have X : x ∈ cut f h := by simp [cut,hx]
  have Y : y ∉ cut f h := by simp [cut,hy, h.isLt]
  grind

theorem cutInj {k j} {f : Fin k → Fin (j+1)} (hf : Function.Surjective f) :
    Function.Injective (cut f) := by
  suffices lt : ∀ a b : Fin j, a<b → cut f a ≠ cut f b by
    intro a b eq
    rcases lt_trichotomy a b with h|h|h
    · exact (lt _ _ h eq).elim
    · exact h
    · exact (lt _ _ h eq.symm).elim
  intro a b ab he
  obtain ⟨x,hx⟩ := hf b.castSucc
  have A : x∉cut f a := by simp [cut,hx,show ¬b.val ≤ a.val by omega]
  have B : x∈cut f b := by simp [cut,hx]
  exact A (he ▸ B)

theorem midDecode {k n} (c : Code k n) :
    middle (decode c) = univ.image (cut c.2.2.val) := by
  obtain ⟨j,⟨⟨w,hw⟩,⟨f,hf⟩⟩⟩ := c
  have onto := (mem_filter.mp hf).2
  ext A
  simp only [middle, mem_erase,mem_image,mem_univ,true_and,decode]
  constructor
  · rintro ⟨hu,he,i,rfl⟩
    dsimp only [read] at *
    split
    next h => exact ⟨_,rfl⟩
    next h => split <;> grind
  · rintro ⟨h,rfl⟩
    obtain ⟨i,hi⟩ := (mem_filter.mp hw).2 h
    have ne := cutNe onto h
    refine ⟨ne.2,ne.1,i,?_⟩
    simp [read,hi,h.isLt]

theorem rankDecode {k n} (c : Code k n) (x : Fin k) :
    ((middle (decode c)).filter (fun A => x ∉ A)).card = (c.2.2.val x).val := by
  rw [midDecode,filter_image]
  rw [card_image_of_injective _ (cutInj (mem_filter.mp c.2.2.property).2)]
  let j := c.1.val
  let v := (c.2.2.val x).val
  change (univ.filter (fun h : Fin j => x ∉ cut c.2.2.val h)).card = v
  by_cases hv : v < j
  · have eq : univ.filter (fun h : Fin j => x ∉ cut c.2.2.val h) = Iio (⟨v,hv⟩ : Fin j) := by
      ext i
      simp [cut,Fin.lt_def,v]
    rw [eq,Fin.card_Iio]
  · have eq : univ.filter (fun h : Fin j => x ∉ cut c.2.2.val h) = univ := by
      ext i
      simp [cut]
      exact lt_of_lt_of_le i.isLt (Nat.le_of_not_gt hv)
    rw [eq,card_univ,Fintype.card_fin]
    have := (c.2.2.val x).isLt
    dsimp [v,j] at *
    omega

theorem readInj {k j} (hk : 0 < k) {f : Fin k → Fin (j+1)} (hf : Function.Surjective f) :
    Function.Injective (read f) := by
  intro a b eq
  by_cases ha : a.val < j <;> by_cases hb : b.val < j
  · simp only [read,ha,hb,↓reduceDIte] at eq
    exact Fin.ext (congrArg (fun z : Fin j => z.val) (cutInj hf eq))
  · obtain ⟨he,hu⟩ := cutNe hf (⟨a.val,ha⟩ : Fin j)
    by_cases b.val = j <;> simp_all [read]
  · obtain ⟨he,hu⟩ := cutNe hf (⟨b.val,hb⟩ : Fin j)
    by_cases a.val = j <;> simp_all [read,eq_comm]
  · have non : (univ : Finset (Fin k)) ≠ ∅ := by intro H; have hh := congrArg card H; simp at hh; omega
    by_cases ea : a.val=j <;> by_cases eb : b.val=j <;> simp_all [read] <;> omega

theorem decInj {k n} (hk : 0 < k) : Function.Injective (decode (k := k) (n := n)) := by
  intro c c' eq
  have card (d : Code k n) : (middle (decode d)).card = d.1.val := by
    rw [midDecode,card_image_of_injective _ (cutInj (mem_filter.mp d.2.2.property).2)]
    simp
  have J : c.1 = c'.1 := Fin.ext ((card c).symm.trans ((congrArg (fun t => (middle t).card) eq).trans (card c')))
  obtain ⟨j,⟨w,f⟩⟩ := c
  obtain ⟨j',⟨w',f'⟩⟩ := c'
  dsimp only at J
  subst j'
  have F : f=f' := by
    apply Subtype.ext
    funext x
    apply Fin.ext
    exact (rankDecode ⟨j,(w,f)⟩ x).symm.trans ((congrArg (fun t => ((middle t).filter (fun A => x∉A)).card) eq).trans (rankDecode ⟨j,(w',f')⟩ x))
  subst f'
  have W : w=w' := by
    apply Subtype.ext
    funext i
    exact readInj hk (mem_filter.mp f.property).2 (congrFun eq i)
  rw [W]

theorem prefixByCard {k} (A : Finset (Fin k)) (π : O k)
    (down : ∀ x ∈ A, ∀ y, π y ≤ π x → y ∈ A) (x : Fin k) : x∈A ↔ (π x).val < A.card := by
  constructor
  · intro hx
    have sub : Iic (π x) ⊆ A.image π := by
      intro z hz
      exact mem_image.mpr ⟨π.symm z,down _ hx _ (by simpa using hz),π.apply_symm_apply z⟩
    have H := card_le_card sub
    simpa [Fin.card_Iic,card_image_of_injective _ π.injective] using H
  · contrapose!
    intro hx
    have sub : A.image π ⊆ Iio (π x) := by
      intro z hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      exact mem_Iio.mpr (lt_of_not_ge (fun h => hx (down _ hy _ h)))
    simpa [Fin.card_Iio,card_image_of_injective _ π.injective] using card_le_card sub

theorem realized {k n} (c : Code k n) : decode c ∈ valid k n := by
  let f := c.2.2.val
  let π := (Tuple.sort f).symm
  let t := decode c
  let s (i : Fin n) : Fin (k+1) := ⟨(t i).card,by have := card_le_univ (t i); simp at this; omega⟩
  refine mem_biUnion.mpr ⟨π,mem_univ _,mem_image.mpr ⟨s,mem_univ _,?_⟩⟩
  funext i
  ext x
  simp only [view,mem_filter,mem_univ,true_and]
  symm
  apply prefixByCard (t i) π
  intro z hz y le
  have H : f y ≤ f z := by
    have := Tuple.monotone_sort f le
    simpa [π,Function.comp_def] using this
  change y ∈ read f _ 
  change z ∈ read f _ at hz
  dsimp only [read] at *
  split at hz <;> rename_i h
  · simp only [h,↓reduceDIte,cut,mem_filter,mem_univ,true_and] at hz ⊢
    exact le_trans H hz
  · simp only [h,↓reduceDIte]
    split at hz
    · exact (notMem_empty _ hz).elim
    · split <;> grind

theorem compression {k n} (hk : 0 < k) (π : O k) (s : S k n) :
    ∃ c : Code k n, decode c = view π s := by
  classical
  let K := (univ.image (fun i => (s i).val)).filter (fun v => 0<v ∧ v<k)
  let j := K.card
  let u := K.orderEmbOfFin (k := j) rfl
  have bounds (h : Fin j) : 0 < u h ∧ u h < k := (mem_filter.mp (K.orderEmbOfFin_mem rfl h)).2
  have jk : j < k := by
    have sub : K ⊆ Ioo 0 k := fun _ hv => mem_Ioo.mpr (mem_filter.mp hv).2
    have := card_le_card sub
    simp [Nat.card_Ioo] at this
    dsimp [j]
    omega
  let f (x : Fin k) : Fin (j+1) := ⟨(univ.filter (fun h : Fin j => u h ≤ (π x).val)).card,
    by have := card_filter_le (univ : Finset (Fin j)) (fun h => u h ≤ (π x).val); simp at this; omega⟩
  have test (x : Fin k) (h : Fin j) : (f x).val ≤ h.val ↔ (π x).val < u h := by
    constructor
    · contrapose!
      intro hu
      have sub : Iic h ⊆ univ.filter (fun z => u z ≤ (π x).val) :=
        fun i hi => mem_filter.mpr ⟨mem_univ _,(u.monotone (mem_Iic.mp hi)).trans hu⟩
      simpa [f,Fin.card_Iic] using card_le_card sub
    · intro hu
      have sub : univ.filter (fun z => u z ≤ (π x).val) ⊆ Iio h :=
        fun i hi => mem_Iio.mpr (u.lt_iff_lt.mp (lt_of_le_of_lt (mem_filter.mp hi).2 hu))
      simpa [f,Fin.card_Iio] using card_le_card sub
  have onto : Function.Surjective f := by
    intro v
    cases v using Fin.cases with
    | zero =>
      let z : Fin k := ⟨0,hk⟩
      refine ⟨π.symm z,Fin.ext ?_⟩
      have E : univ.filter (fun h : Fin j => u h ≤ (π (π.symm z)).val) = ∅ := by
        simp [z,filter_eq_empty_iff]
        exact fun {h} => (bounds h).1.ne'
      dsimp only [f]
      rw [E]
      rfl
    | succ h =>
      let z : Fin k := ⟨u h,(bounds h).2⟩
      refine ⟨π.symm z,Fin.ext ?_⟩
      have E : univ.filter (fun i : Fin j => u i ≤ (π (π.symm z)).val) = Iic h := by ext i; simp [z]
      dsimp only [f]
      rw [E,Fin.card_Iic]
      rfl
  have chooseRank (v : ℕ) (hv : v∈K) : ∃ h, u h = v := by
    have H := K.range_orderEmbOfFin (k := j) rfl
    exact (show v ∈ Set.range u from H ▸ hv)
  let w (i : Fin n) : Fin (j+2) :=
    if H : (s i).val ∈ K then ⟨(Classical.choose (chooseRank _ H)).val,by omega⟩
    else if (s i).val = 0 then ⟨j,by omega⟩ else ⟨j+1,by omega⟩
  have rank (i : Fin n) (h : Fin j) (eq : u h = (s i).val) : (w i).val = h.val := by
    have hm : (s i).val ∈ K := eq ▸ K.orderEmbOfFin_mem rfl h
    have e := u.injective ((Classical.choose_spec (chooseRank _ hm)).trans eq.symm)
    simp [w,hm,e]
  have cov (h : Fin j) : ∃ i, (w i).val = h.val := by
    obtain ⟨i,_,eq⟩ := mem_image.mp (mem_filter.mp (K.orderEmbOfFin_mem rfl h)).1
    exact ⟨i,rank i h eq.symm⟩
  refine ⟨⟨⟨j,jk⟩,⟨⟨w,mem_filter.mpr ⟨mem_univ _,cov⟩⟩,⟨f,mem_filter.mpr ⟨mem_univ _,onto⟩⟩⟩⟩,?_⟩
  funext i
  ext x
  change x ∈ read f (w i) ↔ _
  simp only [view,mem_filter,mem_univ,true_and]
  by_cases h : (s i).val∈K
  · obtain ⟨z,eq⟩ := chooseRank _ h
    have wh := rank i z eq
    simpa [read,wh,z.isLt,cut,eq] using test x z
  · have extreme : (s i).val=0 ∨ (s i).val=k := by
      have im : (s i).val ∈ univ.image (fun i => (s i).val) := mem_image_of_mem _ (mem_univ _)
      have neg : ¬(0<(s i).val ∧ (s i).val<k) := fun p => h (mem_filter.mpr ⟨im,p⟩)
      omega
    rcases extreme with e|e
    · have wh : (w i).val = j := by dsimp only [w]; simp only [h,↓reduceDIte]; simp [e]
      simp [read,wh,e]
    · have nz : (s i).val ≠ 0 := by omega
      have wh : (w i).val = j+1 := by simp only [w,h,↓reduceDIte,nz,↓reduceIte]
      simp [read,wh,e,(π x).isLt]

theorem viewInj {k n} (π : O k) : Function.Injective (view (n := n) π) := by
  have card (l : Fin (k+1)) : (univ.filter (fun x => (π x).val < l.val)).card = l.val := by
    let F := univ.filter (fun x => (π x).val < l.val)
    have E : F.image π = univ.filter (fun x : Fin k => x.val < l.val) := by
      ext x
      simp only [F,mem_image,mem_filter,mem_univ,true_and]
      exact ⟨fun ⟨y,hy,he⟩ => he ▸ hy,fun h => ⟨π.symm x,by simpa using h,π.apply_symm_apply _⟩⟩
    rw [← card_image_of_injective F π.injective,E]
    by_cases h : l.val < k
    · have H : univ.filter (fun x : Fin k => x.val < l.val) = Iio (⟨l.val,h⟩ : Fin k) := by
        ext x; simp [Fin.lt_def]
      rw [H,Fin.card_Iio]
    · have e : l.val=k := by omega
      simp [e]
  intro s t eq
  funext i
  apply Fin.ext
  exact (card (s i)).symm.trans ((congrArg Finset.card (congrFun eq i)).trans (card (t i)))

def traces {k n} (π : O k) := univ.image (view (n := n) π)

def owners {k n} (t : T k n) := univ.filter (fun π => t ∈ traces π)

theorem incidence {k n} (D : T k n → O k → ℚ) :
    ∑ π, ∑ s, D (view π s) π = ∑ t ∈ valid k n, ∑ π ∈ owners t, D t π := by
  classical
  simp only [owners,sum_filter]
  rw [sum_comm (s := valid k n)]
  apply sum_congr rfl
  intro π _
  rw [← sum_filter]
  have eq : (valid k n).filter (fun t => t∈traces π) = traces π := by
    ext t
    exact mem_filter.trans (and_iff_right_of_imp (fun ht => mem_biUnion.mpr ⟨π,mem_univ π,ht⟩))
  rw [eq]
  exact (sum_image (f := fun t => D t π) (viewInj π).injOn).symm

theorem sameOwners {k n} (π : O k) (s : S k n) :
    (owners (view π s)).card = (owners (view (1 : O k) s)).card := by
  classical
  apply card_equiv (Equiv.mulRight π.symm)
  intro τ
  simp only [owners,mem_filter,mem_univ,true_and,traces,mem_image,Equiv.coe_mulRight]
  have rule (α β : O k) (b c : S k n) : view α b = view β c ↔
      ∀ i x, ((α x).val < (b i).val ↔ (β x).val < (c i).val) := by
    constructor
    · intro h i x
      simpa only [view,mem_filter,mem_univ,true_and] using Finset.ext_iff.mp (congrFun h i) x
    · intro h
      funext i
      apply Finset.ext
      intro x
      simpa only [view,mem_filter,mem_univ,true_and] using h i x
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨z,(rule ..).mpr (fun i x => ?_)⟩
    simpa [Equiv.Perm.mul_apply] using (rule ..).mp hz i (π.symm x)
  · rintro ⟨z,hz⟩
    refine ⟨z,(rule ..).mpr (fun i x => ?_)⟩
    simpa [Equiv.Perm.mul_apply] using (rule ..).mp hz i (π x)

theorem game (k n : ℕ) (v : ℚ) :
    (∃ D : T k n → O k → ℚ, (∀ t, (∀ π, 0 ≤ D t π) ∧ ∑ π, D t π = 1) ∧
      ∀ π, v * ((k+1 : ℕ) : ℚ)^n ≤ ∑ s, D (view π s) π) ↔
    v*(k.factorial : ℚ)*((k+1 : ℕ) : ℚ)^n ≤ ((valid k n).card : ℚ) := by
  classical
  let V := v*((k+1 : ℕ) : ℚ)^n
  have cardO : Fintype.card (O k) = k.factorial := by simp [O,Fintype.card_perm]
  have lhs : v*(k.factorial : ℚ)*((k+1 : ℕ) : ℚ)^n = k.factorial*V := by dsimp [V]; ring
  rw [lhs]
  constructor
  · rintro ⟨D,hd,hπ⟩
    have h := sum_le_sum (s := univ) (fun π _ => hπ π)
    rw [incidence] at h
    have single (t) : ∑ π ∈ owners t, D t π ≤ 1 := (hd t).2 ▸ sum_le_univ_sum_of_nonneg (fun π => (hd t).1 π)
    have upper := sum_le_sum (s := valid k n) (fun t _ => single t)
    simpa [cardO,V] using h.trans upper
  · intro budget
    let D (t : T k n) (π : O k) : ℚ :=
      if (owners t).Nonempty then (if π∈owners t then ((owners t).card : ℚ)⁻¹ else 0)
      else if π=1 then 1 else 0
    have owner (π : O k) (s : S k n) : π ∈ owners (view π s) :=
      mem_filter.mpr ⟨mem_univ _,mem_image_of_mem _ (mem_univ _)⟩
    have validOwner (t) (ht : t∈valid k n) : (owners t).Nonempty := by
      obtain ⟨π,_,h⟩ := mem_biUnion.mp ht
      exact ⟨π,mem_filter.mpr ⟨mem_univ _,h⟩⟩
    have sumD (t) (h : (owners t).Nonempty) : ∑ π ∈ owners t, D t π = 1 := by
      have hp : ((owners t).card : ℚ) ≠ 0 := by exact_mod_cast (card_pos.mpr h).ne'
      simp [D,h,hp]
    have eq (π : O k) (s : S k n) : D (view π s) π = D (view (1 : O k) s) 1 := by
      simp only [D,show (owners (view π s)).Nonempty from ⟨π,owner π s⟩,
        show (owners (view (1 : O k) s)).Nonempty from ⟨1,owner 1 s⟩,
        owner,↓reduceIte,sameOwners π s]
    refine ⟨D,fun t => ⟨?_,?_⟩,?_⟩
    · intro π
      dsimp only [D]
      split <;> split <;> positivity
    · by_cases h : (owners t).Nonempty
      · rw [←sumD t h]
        apply (sum_subset (subset_univ _) ?_).symm
        intro π _ hn
        simp [D,h,hn]
      · simp [D,h]
    · intro π
      have all := incidence D
      have e : ∀ τ : O k, (∑ s : S k n, D (view τ s) τ) = ∑ s, D (view π s) π :=
        fun τ => sum_congr rfl (fun s _ => (eq τ s).trans (eq π s).symm)
      rw [sum_congr rfl (fun τ _ => e τ),sum_congr rfl (fun t ht => sumD t (validOwner t ht))] at all
      simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,cardO] at all
      exact le_of_mul_le_mul_left (budget.trans_eq all.symm) (by exact_mod_cast k.factorial_pos)

theorem validCard (k n : ℕ) (hk : 0 < k) :
    (valid k n).card = ∑ j ∈ range k, (Wd n j).card * (On k j).card := by
  classical
  have eq : valid k n = univ.image (decode (k := k) (n := n)) := by
    ext t
    constructor
    · intro ht
      obtain ⟨π,_,h⟩ := mem_biUnion.mp ht
      obtain ⟨s,_,rfl⟩ := mem_image.mp h
      obtain ⟨c,hc⟩ := compression hk π s
      exact mem_image.mpr ⟨c,mem_univ _,hc⟩
    · intro ht
      obtain ⟨c,_,rfl⟩ := mem_image.mp ht
      exact realized c
  rw [eq,card_image_of_injective _ (decInj hk),card_univ]
  simp only [Code,Fintype.card_sigma,Fintype.card_prod,Fintype.card_coe]
  rw [Finset.sum_fin_eq_sum_range]
  apply sum_congr rfl
  intro i hi
  simp [mem_range.mp hi]

theorem viewEq {k n} (π : O k) (s : S k n) :
    view π s = fun i => univ.filter (fun x => (π x).val < (s i).val) := rfl

theorem canon {α : Type} (s : Finset α) (p : α → Prop) (d : DecidablePred p) :
    @Finset.filter α p d s = @Finset.filter α p (fun x => Classical.propDecidable (p x)) s := by
  rw [Subsingleton.elim d (fun x => Classical.propDecidable (p x))]

noncomputable def allOf (α : Type) [Finite α] : Finset α := @Finset.univ α (Fintype.ofFinite α)

theorem canonAll (α : Type) (f : Fintype α) : @Finset.univ α f = allOf α := by
  unfold allOf
  rw [Subsingleton.elim f (Fintype.ofFinite α)]

end PEqualNP.Outside.L_lib_1999_aux

theorem PEqualNP.Outside.L_lib_1999 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ k n : Nat, 1 ≤ k →
let V := Fin k
let Order := Equiv.Perm V
let A := Finset V
let Cut := Fin (k+1)
let pref := fun (π : Order) (l : Cut) => (Finset.univ : A).filter (fun x => (π x).val < l.val)
let Trace := Fin n → A
let words := fun j : Nat =>
  ((Finset.univ : Finset (Fin n → Fin (j+2))).filter
    (fun s => ∀ h : Fin j, ∃ i, (s i).val = h.val)).card
let onto := fun j : Nat =>
  ((Finset.univ : Finset (V → Fin (j+1))).filter (fun s => Function.Surjective s)).card
let M := (Finset.range k).sum (fun j => words j * onto j)
∀ v : ℚ,
(∃ D : Trace → Order → ℚ,
  (∀ t, (∀ π, 0 ≤ D t π) ∧ Finset.univ.sum (D t) = 1) ∧
  ∀ π, v * ((k+1 : Nat) : ℚ)^n ≤
    (Finset.univ : Finset (Fin n → Cut)).sum (fun s => D (fun i => pref π (s i)) π)) ↔
v * (Nat.factorial k : ℚ) * ((k+1 : Nat) : ℚ)^n ≤ (M : ℚ) := by
  dsimp only
  intro k n hk v
  have h := PEqualNP.Outside.L_lib_1999_aux.game k n v
  rw [PEqualNP.Outside.L_lib_1999_aux.validCard k n hk] at h
  dsimp only [PEqualNP.Outside.L_lib_1999_aux.Wd,PEqualNP.Outside.L_lib_1999_aux.On,
    PEqualNP.Outside.L_lib_1999_aux.view] at h
  simpa only [PEqualNP.Outside.L_lib_1999_aux.viewEq,PEqualNP.Outside.L_lib_1999_aux.canon,PEqualNP.Outside.L_lib_1999_aux.canonAll] using h
